//! A hand-assembled loop, called from `main` and returning to it as a compiled `mul_range` loop does, whose iterations
//! take their `DEREF` pointers, write pointers and values from witness streams, run serially and as segments.

use std::collections::HashMap;

use super::super::execute::{Execution, Lanes, execute_as};
use super::super::{DerefMode, ExecError, Op, Program, to_scalar};
use super::{LOW, LOW_OWNED, SEGMENTS, WORKERS, forget};
use isa::{KeccakFlags, Loop, RHint, Split};
use primitives::field::{F64, F192, g_pow};
use rand::{Rng, SeedableRng, rngs::StdRng};

/// The first iteration's frame, above `LOW` so that the segments own their frames.
const FRAME0: usize = 70_000;
/// First frames below `LOW`, where only the first segment owns cells, and straddling it, where a later segment's own
/// cells start at `LOW`.
const LOWER: [usize; 2] = [6_000, LOW as usize - 20 * STRIDE];
const STRIDE: usize = 64;
const ITERATIONS: usize = 40;
/// Where the loop returns, in `main`, which halts there.
const RET: u32 = 11;
/// The loop's entry, the helper's first pc.
const LOOP: u32 = 16;
/// The extra path's first pc, past the loop's body.
const EXTRA: u32 = 48;
/// The last pc, where `main` halts.
const HALT: usize = 63;
/// Cells an iteration allocates, in two buffers.
const HEAP: usize = 16;

type Run = (Program, Vec<(String, Vec<Vec<F192>>)>);

fn address(i: usize) -> F192 {
    F192::from(g_pow(i))
}

fn word(v: u64) -> F192 {
    F192::new(v, 0, 0)
}

fn set(o: usize, k: F192) -> Op {
    Op::Set {
        o: o as u32,
        k: to_scalar(&k),
    }
}

fn deref(o1: u32, o3: u32) -> Op {
    Op::Deref {
        o1,
        o2: 0,
        o3,
        mode: DerefMode::Cell,
    }
}

/// One iteration's witness: the cells its four `DEREF`s equate with frame cells 24..28, the cells three heap hints
/// write, their values, and whether it takes the extra path.
#[derive(Clone)]
struct Iteration {
    ptrs: [usize; 4],
    wptrs: [usize; 3],
    values: [u64; 3],
    extra: bool,
}

/// Main's frame, past every iteration's: the loop's frames are reserved before it starts.
fn main(frame0: usize) -> usize {
    frame0 + (ITERATIONS + 2) * STRIDE
}

/// The loop over `iterations`, its first frame at `frame0`, with `prefix` run in main's frame before the call.
///
/// A frame holds the return pc and frame at cells 0 and 1, which every iteration writes into the next frame, and the
/// counter `g^i` at cell 2, which its `MUL` advances into the next frame (`isa::Loop`). Its `loop` entry, at cells 40
/// to 42, gives the cell its `DEREF` links with the word 7 at cell 4, the next frame and whether there is one. After
/// its `DEREF`s a hint writes the inverse of cell 26 into cell 46. With `heap`, each iteration allocates two buffers of
/// `HEAP / 2` cells, at its first instruction and after its `DEREF`s. With `keccak`, each runs a `KECCAK` of its `loop`
/// entry after its `DEREF`s, into its frame cell 50, its value slots at cells 52 and 53. One that takes the extra path
/// pops one more entry of `pad`, or with `heap` allocates one more buffer, in its frame and at the same frame cells as
/// the others. The last iteration writes the untaken call's frame and returns.
fn program(frame0: usize, iterations: &[Iteration], heap: bool, keccak: bool, prefix: [Op; 2]) -> Run {
    let mut code = vec![set(7, F192::ZERO); HALT + 1];
    code[..11].copy_from_slice(&[
        set(frame0, address(RET as usize)),
        set(frame0 + 1, F192::ONE),
        set(frame0 + 2, F192::ONE),
        set(2, F192::ONE),
        set(3, address(LOOP as usize)),
        set(4, address(frame0)),
        set(310, word(7)),
        set(9, address(HALT)),
        prefix[0],
        prefix[1],
        Op::Jump { oc: 2, od: 3, of: 4 },
    ]);
    code[RET as usize] = Op::Jump { oc: 2, od: 9, of: 2 };
    let mut body = vec![
        set(4, word(7)),
        set(5, address(1)),
        // The next frame's counter.
        Op::Mul {
            a: 2,
            b: 5,
            c: (STRIDE + 2) as u32,
        },
        deref(40, 4),
    ];
    body.extend((0..4).map(|k| deref(8 + k, 24 + k)));
    if keccak {
        // The value slots, which a row without `val` reads as zero.
        body.extend([set(52, F192::ZERO), set(53, F192::ZERO)]);
        body.push(Op::Keccak {
            m: [40, 41, 42, 4],
            tail: 8,
            b8: 5,
            cap: 8,
            out: 50,
            x: [52, 52],
            flags: KeccakFlags::default(),
        });
    }
    // To the extra path if cell 34 is nonzero, in this frame, whose address is cell 35.
    body.extend([set(33, address(EXTRA as usize)), Op::Jump { oc: 34, od: 33, of: 35 }]);
    let back = LOOP as usize + body.len();
    // The self-call: the next frame's return cells, then the jump to it while there is one.
    body.extend([
        set(6, address(LOOP as usize)),
        set(STRIDE, address(RET as usize)),
        set(STRIDE + 1, F192::ONE),
        Op::Jump { oc: 42, od: 6, of: 41 },
    ]);
    // The return, in the last iteration's frame.
    body.extend([set(30, address(5000)), deref(30, 31), Op::Jump { oc: 5, od: 0, of: 1 }]);
    code[LOOP as usize..][..body.len()].copy_from_slice(&body);
    code[EXTRA as usize] = set(36, address(back));
    code[EXTRA as usize + 1] = Op::Jump { oc: 5, od: 36, of: 35 };
    let stack = |name: &str, base, len| RHint::WitnessStack {
        name: name.into(),
        base,
        len,
    };
    let alloc = |ptr| RHint::Alloc {
        ptr,
        size: HEAP as u32 / 2,
    };
    let write = |q: u32| RHint::WitnessHeap {
        name: format!("v{q}"),
        ptr: 16 + q,
        lo: 0,
        len: 1,
    };
    let entry = [stack("loop", 40, 3)].into_iter().chain(heap.then(|| alloc(20)));
    let entry = entry.chain([stack("ptrs", 8, 4), stack("wptrs", 16, 3), stack("extra", 34, 2)]);
    let extra = if heap { alloc(37) } else { stack("pad", 37, 1) };
    let mut hints = HashMap::from([
        (LOOP, entry.collect()),
        (EXTRA, vec![extra]),
        (LOOP + 4, vec![write(0)]),
        (LOOP + 6, vec![write(1)]),
        (LOOP + 7, vec![write(2)]),
    ]);
    // A hint whose output is a function of a cell's value: the inverse of cell 26, which a `DEREF` linked, into cell
    // 46.
    let inverse = RHint::Inverse { value: 26, dst: 46 };
    hints.insert(LOOP + 8, [inverse].into_iter().chain(heap.then(|| alloc(21))).collect());
    let program = Program::from(isa::CompiledProgram {
        prog: code,
        hints,
        main_frame: main(frame0) as u32,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        loops: vec![Loop {
            entry: LOOP,
            frame: STRIDE as u32,
            count: Some(iterations.len() as u32),
        }],
    });
    let mut streams: Vec<_> = ["loop", "ptrs", "wptrs", "v0", "v1", "v2", "extra", "pad"]
        .map(|s| (s.to_string(), Vec::new()))
        .into();
    for (i, it) in iterations.iter().enumerate() {
        let more = F192::from(F64(u64::from(i + 1 < iterations.len())));
        streams[0]
            .1
            .push(vec![address(1000 + i), address(frame0 + (i + 1) * STRIDE), more]);
        streams[1].1.push(it.ptrs.iter().map(|&p| address(p)).collect());
        streams[2].1.push(it.wptrs.iter().map(|&p| address(p)).collect());
        for q in 0..3 {
            streams[3 + q].1.push(vec![word(it.values[q])]);
        }
        let fp = address(frame0 + i * STRIDE);
        streams[6].1.push(vec![F192::from(F64(u64::from(it.extra))), fp]);
        if it.extra {
            streams[7].1.push(vec![word(7)]);
        }
    }
    (program, streams)
}

/// A prefix that touches no cell of the loop's.
fn no_prefix() -> [Op; 2] {
    [set(311, word(9)), set(312, word(7))]
}

fn plain(frame0: usize, iterations: &[Iteration], heap: bool) -> Run {
    program(frame0, iterations, heap, false, no_prefix())
}

/// The run, with segments by `segments`' split or serially, and the `KECCAK` steps it handed on, in order.
fn execute((program, witness): &Run, segments: Option<&Split>) -> (Result<Execution, ExecError>, Vec<Lanes>) {
    let mut steps = Vec::new();
    let run = execute_as(
        program,
        witness,
        [F192::ZERO; 2],
        &mut |l: &Lanes| steps.push(*l),
        segments,
    );
    (run, steps)
}

/// How the run with segments differs from the serial one (memory image, counts, write states, rows, `KECCAK` steps, or
/// error), if it does, and the segments it dispatched and merged, as the program's first run.
fn divergence(run: &Run) -> (Option<String>, (usize, usize)) {
    forget();
    divergence_by(run, &[])
}

/// [`divergence`], by `split`, after whatever the thread's runs learned.
fn divergence_by(run: &Run, split: &Split) -> (Option<String>, (usize, usize)) {
    let (serial, serial_steps) = execute(run, None);
    SEGMENTS.set((0, 0));
    let (segmented, steps) = execute(run, Some(split));
    let d = match (serial, segmented) {
        (Ok(s), Ok(e)) => {
            // Every cell, past the used ones too: the proof commits them all.
            let cells = s.mem.len() == e.mem.len() && (0..s.mem.len()).all(|i| s.mem.cell(i) == e.mem.cell(i));
            let same = (s.cycles, s.mem_used, s.mem.len(), &s.unconstrained_reads, &s.trace)
                == (e.cycles, e.mem_used, e.mem.len(), &e.unconstrained_reads, &e.trace);
            (!cells || !same).then(|| "differs from serial".into())
        }
        (Err(s), Err(e)) => (s != e).then(|| format!("error `{e}`, serial error `{s}`")),
        (Ok(_), Err(e)) => Some(format!("error `{e}`, the serial run succeeds")),
        (Err(s), Ok(_)) => Some(format!("succeeds, serial error `{s}`")),
    };
    let d = d.or_else(|| (steps != serial_steps).then(|| "hands on other `KECCAK` steps".into()));
    (d, SEGMENTS.get())
}

/// `f` with dispatches of two, three, five, eight and fifteen segments at most, whatever the machine's workers.
fn at_each_split(mut f: impl FnMut()) {
    for split in [2, 3, 5, 8, 15] {
        WORKERS.set(Some(split));
        f();
    }
    WORKERS.set(None);
}

/// The segments a loop runs as, `n` its iterations past those that run alone: one per worker, at most one an iteration,
/// none if that leaves fewer than two, so a positive control holds only with two or more workers.
fn segments_over(n: usize) -> usize {
    let s = parallel::num_threads().min(n);
    if s < 2 { 0 } else { s }
}

/// The segments the test loop runs as, past its iteration 0.
fn segments() -> usize {
    segments_over(ITERATIONS - 1)
}

/// The segment iteration `k` falls in, its iterations all of one class: about as many each.
fn segment_of(k: usize) -> usize {
    let s = segments();
    (0..s).find(|&c| k < 1 + (c + 1) * (ITERATIONS - 1) / s).unwrap()
}

/// The segments that merge when iteration `k` alone is unalike: those before its segment, or every one when its
/// segment is the last, which merges where it ended.
fn merged_up_to(k: usize) -> usize {
    if segment_of(k) + 1 == segments() {
        segments()
    } else {
        segment_of(k)
    }
}

/// Pointers and writes to cells of the iteration's own, in a low range no other iteration reaches.
fn benign(i: usize) -> Iteration {
    Iteration {
        // The third links cell 26 with the first write's cell, written by then, whose inverse the hint takes.
        ptrs: std::array::from_fn(|k| if k == 2 { 2008 + 16 * i } else { 2000 + 16 * i + k }),
        wptrs: std::array::from_fn(|k| 2008 + 16 * i + k),
        values: [7; 3],
        extra: false,
    }
}

/// Positive control: the plain loop runs as segments, the last up to the loop's return, and every one merges, with
/// and without allocations, wherever its frames. A later run of the program dispatches iteration 0 too.
#[test]
fn plain_loop_runs_as_segments() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let warm = segments_over(ITERATIONS);
    for frame0 in [FRAME0, LOWER[0], LOWER[1]] {
        for heap in [false, true] {
            let run = plain(frame0, &iterations, heap);
            let name = format!("frame0 {frame0}, heap {heap}");
            assert_eq!(divergence(&run), (None, (segments(), segments())), "{name}");
            assert_eq!(divergence_by(&run, &[]), (None, (warm, warm)), "{name}, a later run");
        }
    }
}

/// A later run of the plain loop with its frames and heap below `LOW` merges every segment, the first owning the cells
/// of its frames and heap there that nothing touched; with them above it, the first owns none there.
#[test]
fn the_first_segment_owns_its_untouched_cells_below_low() {
    if segments() == 0 {
        return;
    }
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let warm = segments_over(ITERATIONS);
    for (frame0, owns) in [(LOWER[0], true), (FRAME0, false)] {
        let run = plain(frame0, &iterations, true);
        assert_eq!(divergence(&run).0, None, "frame0 {frame0}, the first run");
        LOW_OWNED.set(0);
        assert_eq!(
            divergence_by(&run, &[]),
            (None, (warm, warm)),
            "frame0 {frame0}, a later run"
        );
        assert_eq!(LOW_OWNED.get() > 0, owns, "frame0 {frame0}: cells owned below LOW");
    }
}

/// A loop whose iteration `k` alone pops one more entry of a stream, or allocates one more buffer, gives the serial
/// result: the segments before `k`'s merge, `k`'s and those after it are cleared, and the run goes on serially from
/// `k`'s segment, unless that is the last, which merges where it ended. Iteration `k` is the first or a later one of
/// its segment, in the first, a middle or the last segment.
#[test]
fn unalike_iteration_merges_the_segments_up_to_it() {
    if segments() == 0 {
        return;
    }
    for heap in [false, true] {
        for k in [1, 2, ITERATIONS / 2, ITERATIONS - 2] {
            let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
            iterations[k].extra = true;
            let run = plain(FRAME0, &iterations, heap);
            assert_eq!(
                divergence(&run),
                (None, (segments(), merged_up_to(k))),
                "heap {heap}, iteration {k}"
            );
        }
    }
}

/// Moves the frames of iterations `k..` a frame further: iteration i's `loop` entry gives iteration i + 1's frame.
fn shift_frames(run: &mut Run, frame0: usize, k: usize) {
    for (i, entry) in run.1[0].1.iter_mut().enumerate().skip(k - 1) {
        entry[1] = address(frame0 + (i + 2) * STRIDE);
    }
    for (i, entry) in run.1[6].1.iter_mut().enumerate().skip(k) {
        entry[1] = address(frame0 + (i + 1) * STRIDE);
    }
}

/// A loop whose frames lie a frame further from iteration `k` on gives the serial result: the segment that runs `k` and
/// every later one wrote frames where the serial run writes other words, which the merge clears.
#[test]
fn a_moved_start_merges_the_segments_up_to_it() {
    if segments() == 0 {
        return;
    }
    let iterations: Vec<_> = (0..ITERATIONS - 1).map(benign).collect();
    for k in [2, ITERATIONS / 2] {
        let mut run = plain(FRAME0, &iterations, false);
        shift_frames(&mut run, FRAME0, k);
        let (d, (dispatched, merged)) = divergence(&run);
        assert_eq!(d, None, "from iteration {k}");
        assert!(
            dispatched > 0 && merged < dispatched,
            "from iteration {k}: {merged} of {dispatched} merged"
        );
    }
}

/// A loop whose prefix writes iteration `k`'s counter, so that the cell's count is not the one a self-call leaves,
/// gives the serial result, and the segment that starts at iteration `k` does not merge. The frames lie below `LOW`,
/// where every segment but the first takes its first frame's arguments from iteration 0's.
#[test]
fn an_argument_written_before_is_not_merged() {
    if segments() == 0 {
        return;
    }
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let frame0 = LOWER[0];
    for c in 1..segments() {
        let k = 1 + c * (ITERATIONS - 1) / segments();
        let prefix = [set(frame0 + k * STRIDE + 2, address(k)), set(312, word(7))];
        let run = program(frame0, &iterations, false, false, prefix);
        assert_eq!(divergence(&run), (None, (segments(), c)), "iteration {k}");
    }
}

/// A loop with a `KECCAK` row an iteration hands on the serial run's steps, in order, when its segments merge and when
/// one iteration is unalike.
#[test]
fn keccak_steps_are_the_serial_ones() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let run = program(FRAME0, &iterations, false, true, no_prefix());
    let (serial, steps) = execute(&run, None);
    assert!(serial.is_ok(), "{:?}", serial.err());
    assert_eq!(steps.len(), ITERATIONS);
    assert_eq!(divergence(&run), (None, (segments(), segments())), "merged");
    let mut iterations = iterations;
    iterations[ITERATIONS / 2].extra = true;
    let run = program(FRAME0, &iterations, false, true, no_prefix());
    let merged = if segments() == 0 {
        0
    } else {
        merged_up_to(ITERATIONS / 2)
    };
    assert_eq!(divergence(&run), (None, (segments(), merged)), "partly merged");
}

/// What every one of `iterations` pops of the loop's streams, by name, and its shape: whether it takes the extra path,
/// which allocates more with a heap. The split a caller hands the prover. With a heap the program pops no `pad`, which
/// the prover, counting only the streams the program names, then ignores.
fn split_of(iterations: &[Iteration]) -> Vec<isa::Iteration> {
    let names = ["loop", "ptrs", "wptrs", "v0", "v1", "v2", "extra"];
    let pops = |it: &Iteration| {
        let mut pops: Vec<_> = names.iter().map(|n| (n.to_string(), 1)).collect();
        pops.push(("pad".to_string(), usize::from(it.extra)));
        isa::Iteration {
            pops,
            shape: u64::from(it.extra),
        }
    };
    iterations.iter().map(pops).collect()
}

/// The test loop with every third iteration from iteration 1 on of the other class, by the split.
fn two_classes(heap: bool) -> (Run, Vec<isa::Iteration>) {
    let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for it in iterations.iter_mut().skip(1).step_by(3) {
        it.extra = true;
    }
    (plain(FRAME0, &iterations, heap), split_of(&iterations))
}

/// A loop whose iterations pop alike in two classes, by the split, runs as segments that all merge, with or without a
/// heap: in its first run every iteration past the first of each class, which run alone.
#[test]
fn classes_of_a_split_run_as_segments() {
    for heap in [false, true] {
        let (run, split) = two_classes(heap);
        forget();
        let cold = segments_over(ITERATIONS - 2);
        assert_eq!(divergence_by(&run, &split), (None, (cold, cold)), "the first run");
        let warm = segments_over(ITERATIONS);
        assert_eq!(divergence_by(&run, &split), (None, (warm, warm)), "a later run");
    }
}

/// A third class, which runs as the second does but has a shape of its own, runs its first iteration alone too: in the
/// first run iterations 0, 1 and 2, the first of each class, run alone, and every third from there is of one or the
/// others.
#[test]
fn the_first_iteration_of_each_class_runs_alone() {
    let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for (i, it) in iterations.iter_mut().enumerate() {
        it.extra = i % 3 != 0;
    }
    let run = plain(FRAME0, &iterations, true);
    let mut split = split_of(&iterations);
    for it in split.iter_mut().skip(2).step_by(3) {
        it.shape = 2;
    }
    forget();
    let cold = segments_over(ITERATIONS - 3);
    assert_eq!(divergence_by(&run, &split), (None, (cold, cold)), "the first run");
    let warm = segments_over(ITERATIONS);
    assert_eq!(divergence_by(&run, &split), (None, (warm, warm)), "a later run");
}

/// A loop whose first two iterations are of one class and the rest of another, by the split, runs serially up to the
/// first of the second class in its first run, too few to dispatch before it, that one alone, and every iteration past
/// it as segments.
#[test]
fn a_short_class_before_another_runs_the_rest_as_segments() {
    let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for it in iterations.iter_mut().skip(2) {
        it.extra = true;
    }
    let run = plain(FRAME0, &iterations, false);
    forget();
    let cold = segments_over(ITERATIONS - 3);
    assert_eq!(divergence_by(&run, &split_of(&iterations)), (None, (cold, cold)));
}

/// A loop of two blocks of classes, by the split, runs in its first run iteration 0 alone, the rest of the first block
/// as segments, the last of which ends at the first iteration of the second, that one alone, and the rest as segments.
/// An iteration that pops other than the split says, the last before the second block among them, gives the serial
/// result in every run.
#[test]
fn blocks_of_classes_run_as_segments_up_to_each_new_class() {
    let half = ITERATIONS / 2;
    for heap in [false, true] {
        let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
        for it in iterations.iter_mut().skip(half) {
            it.extra = true;
        }
        let run = plain(FRAME0, &iterations, heap);
        let split = split_of(&iterations);
        forget();
        let cold = 2 * segments_over(half - 1);
        assert_eq!(
            divergence_by(&run, &split),
            (None, (cold, cold)),
            "heap {heap}: the first run"
        );
        let warm = segments_over(ITERATIONS);
        assert_eq!(
            divergence_by(&run, &split),
            (None, (warm, warm)),
            "heap {heap}: a later run"
        );
        for odd in [1, half - 1, half + 1, ITERATIONS - 1] {
            let mut iterations = iterations.clone();
            iterations[odd].extra ^= true;
            let run = plain(FRAME0, &iterations, heap);
            forget();
            for r in 0..3 {
                assert_eq!(
                    divergence_by(&run, &split).0,
                    None,
                    "heap {heap}, iteration {odd} odd: run {r}"
                );
            }
        }
    }
}

/// A link into a frame before it is dispatched gives the serial result: the first segment's first frame is its own, in
/// place, where its stores would not carry through a link the serial run made. Iteration 2, the first of its class,
/// links iteration 3's cell 4, which iteration 3 sets; on a later run, `main` links iteration 0's.
#[test]
fn a_link_into_the_first_segments_frame_is_serial() {
    let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for it in iterations.iter_mut().skip(2) {
        it.extra = true;
    }
    iterations[2].ptrs[0] = FRAME0 + 3 * STRIDE + 4;
    let run = plain(FRAME0, &iterations, false);
    forget();
    assert_eq!(
        divergence_by(&run, &split_of(&iterations)).0,
        None,
        "linked by the iteration before"
    );
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let run = program(
        FRAME0,
        &iterations,
        false,
        false,
        [set(311, address(FRAME0 + 4)), deref(311, 305)],
    );
    assert_eq!(divergence(&run).0, None, "the first run");
    assert_eq!(divergence_by(&run, &[]).0, None, "a later run, linked by main");
}

/// A run whose prefix writes or links a later iteration's frame or heap, or whose iteration 0 links one, gives the
/// serial result, whatever segment that iteration falls in and whether that segment merges. Writing a frame's argument
/// cell makes the iteration before it conflict at its `MUL`, writing a heap cell the iteration writes too makes it
/// conflict there; linking an own cell with a low cell carries the iteration's later write to the low cell.
#[test]
fn touching_own_cells_before_the_dispatch_is_serial() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for b in 1..ITERATIONS {
        let fp = FRAME0 + b * STRIDE;
        let argument = program(
            FRAME0,
            &iterations,
            false,
            false,
            [set(311, word(9)), set(fp + 2, word(9))],
        );
        assert_eq!(
            execute(&argument, None).0.err().map(|e| e.pc),
            Some(LOOP + 2),
            "frame {b}"
        );
        let mut linked = iterations.clone();
        linked[b].wptrs[0] = fp + 25;
        let link = program(
            FRAME0,
            &linked,
            false,
            false,
            [set(311, address(fp + 25)), deref(311, 305)],
        );
        assert_eq!(execute(&link, None).0.unwrap().mem.word(305), word(7), "frame {b}");
        let mut from0 = linked.clone();
        from0[0].ptrs[0] = fp + 25;
        let from0 = plain(FRAME0, &from0, false);
        let cell = main(FRAME0) + b * HEAP;
        let mut heap = iterations.clone();
        heap[b].wptrs[0] = cell;
        let heap = program(FRAME0, &heap, true, false, [set(311, word(9)), set(cell, word(9))]);
        assert!(execute(&heap, None).0.is_err(), "heap of iteration {b}");
        let runs = [
            ("argument", argument),
            ("link", link),
            ("iteration 0's link", from0),
            ("heap", heap),
        ];
        for (name, run) in runs {
            assert_eq!(divergence(&run).0, None, "{name} in frame {b}");
        }
    }
}

/// A run with segments gives the serial execution or error, whatever links and stores join the segments' own cells, the
/// low cells every iteration shares, a cell written before the loop and the next segment's frame. The pointers go to
/// the iteration's own low cells, shared ones and `310`, and in three cases in four also to its frame, the next frame
/// and with `heap` iteration 1's heap; in the fourth, cell 26 links to the cell the first write writes. With `heap`, a
/// quarter of the writes land in its first buffer; a value is rarely 9 rather than 7, for a write-once conflict. Two
/// cases in three put the frames below `LOW` or across it. Positive controls: some cases merge every segment, some only
/// some, and some fail serially.
#[test]
fn random_links_and_stores_merge_as_serial() {
    let (mut whole, mut part, mut failing) = (0, 0, 0);
    at_each_split(|| {
        let mut rng = StdRng::seed_from_u64(0x9e37_79b9_7f4a_7c15);
        for case in 0..1000 {
            let (heap, wild) = (case % 2 == 0, case % 4 != 1);
            let frame0 = [FRAME0, LOWER[0], LOWER[1]][case % 3];
            let iterations: Vec<_> = (0..ITERATIONS)
                .map(|i| {
                    let fp = frame0 + i * STRIDE;
                    let pick = |rng: &mut StdRng, slot: usize| match rng.random_range(0..11) {
                        0..=2 => 2000 + 16 * i + slot,
                        3..=5 => 300 + rng.random_range(0..4),
                        6..=7 if wild => fp + 24 + rng.random_range(0..6),
                        8 => 310,
                        // Iteration 1's heap, which the first segment, from iteration 1, owns even below `LOW`.
                        9 if wild && heap && i > 1 => main(frame0) + HEAP + rng.random_range(0..HEAP),
                        // Cells of the next frame no iteration writes, away from the loop's ends.
                        _ if wild && i >= 1 && i + 2 < ITERATIONS => fp + STRIDE + 44 + rng.random_range(0..2),
                        _ => 2000 + 16 * i + slot,
                    };
                    // The third links cell 26, whose inverse the hint takes: a tame case takes it written, as `benign`.
                    let ptrs = std::array::from_fn(|k| {
                        if k == 2 && !wild {
                            2008 + 16 * i
                        } else {
                            pick(&mut rng, k)
                        }
                    });
                    let wptrs = std::array::from_fn(|k| match heap && rng.random_range(0..4) == 0 {
                        _ if k == 0 && !wild => 2008 + 16 * i,
                        true => main(frame0) + i * HEAP + rng.random_range(0..HEAP / 2),
                        false => pick(&mut rng, 8 + k),
                    });
                    let values = std::array::from_fn(|_| if rng.random_range(0..400) == 0 { 9 } else { 7 });
                    Iteration {
                        ptrs,
                        wptrs,
                        values,
                        extra: false,
                    }
                })
                .collect();
            let run = plain(frame0, &iterations, heap);
            failing += usize::from(execute(&run, None).0.is_err());
            let (d, (dispatched, merged)) = divergence(&run);
            assert_eq!(d, None, "case {case}");
            whole += usize::from(dispatched > 0 && merged == dispatched);
            part += usize::from(merged < dispatched);
        }
    });
    assert!(whole > 0 && part > 0, "{whole} cases merged whole, {part} in part");
    assert!(failing > 0, "no case fails serially");
}

/// A run whose segments are refused for a frame written before the dispatch starts over serially, handing on only the
/// `KECCAK` steps the first run did not, so every step once.
#[test]
fn a_rerun_hands_on_each_keccak_step_once() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    // A cell no iteration touches, in a frame inside the first segment.
    let prefix = [set(311, word(9)), set(FRAME0 + 2 * STRIDE + 44, word(9))];
    let run = program(FRAME0, &iterations, false, true, prefix);
    let (serial, steps) = execute(&run, None);
    assert!(serial.is_ok(), "{:?}", serial.err());
    assert_eq!(steps.len(), ITERATIONS);
    assert_eq!(divergence(&run), (None, (0, 0)));
}

fn compiled(source: &str) -> Run {
    let program = Program::from(zkdsl_compiler::compile(&zkdsl_compiler::parse(source).unwrap()));
    (program, Vec::new())
}

/// A compiled loop runs as segments that all merge, with the compiler's calling convention: a constant count and a
/// runtime bound read from the frame, each with a counter past exponent 0. One whose iterations read what the one
/// before wrote merges its first segment, and the run does not dispatch it again; one whose first iteration alone
/// allocates is not dispatched.
#[test]
fn compiled_loops_run_as_segments() {
    let alike = compiled(
        r#"
def work(i, out):
    t = HeapBuf(4)
    t[1] = i
    t[GEN] = t[1] * i
    out[i] = t[GEN] + i
    return

def main():
    public = 1
    out = HeapBuf(GEN ** 124)
    for i in mul_range(GEN ** 2, GEN ** 62):
        work(i, out)
    for i in mul_range(GEN ** 3, public[GEN]):
        work(i * GEN ** 62, out)
    return
"#,
    );
    let program = &alike.0;
    assert_eq!(program.loops.len(), 2);
    let public = [F192::ZERO, F192::from(g_pow(59))];
    let segmented = |run: &Run| {
        forget();
        SEGMENTS.set((0, 0));
        let rows = |segments: bool| {
            execute_as(
                &run.0,
                &run.1,
                public,
                &mut |_: &Lanes| {},
                segments.then_some(&[] as &Split),
            )
            .map(|e| (e.cycles, e.mem_used, e.trace))
            .unwrap()
        };
        assert!(rows(true) == rows(false), "differs from serial");
        SEGMENTS.get()
    };
    // The loops' iterations past their first: 59 and 55 of them.
    let both = segments_over(59) + segments_over(55);
    assert_eq!(segmented(&alike), (both, both));
    let chained = compiled(
        r#"
def chain(buf):
    for i in mul_range(1, GEN ** 60):
        buf[i * GEN] = buf[i] * GEN
    return

def main():
    for k in unroll(0, 2):
        buf = HeapBuf(GEN ** 61)
        buf[1] = GEN
        chain(buf)
    return
"#,
    );
    let (dispatched, merged) = segmented(&chained);
    assert_eq!(dispatched, segments_over(59), "dispatched once");
    assert!(
        dispatched == 0 || merged < dispatched,
        "{merged} of {dispatched} merged"
    );
    // A first iteration that alone allocates, taken for what every iteration uses, gives a heap iteration 1 does not
    // grow, which it confirms first: the loop runs serially, with no table grown to that heap.
    let first = compiled(
        r#"
def main():
    out = HeapBuf(GEN ** 61)
    for i in mul_range(1, GEN ** 60):
        if i == 1:
            big = HeapBuf(GEN ** 20000)
            big[1] = i
        out[i] = i
    return
"#,
    );
    assert_eq!(segmented(&first), (0, 0));
    // Every iteration allocating a buffer as large, iteration 1 confirms the heap iteration 0 gave, and the rest run as
    // segments.
    let every = compiled(
        r#"
def main():
    out = HeapBuf(GEN ** 61)
    for i in mul_range(1, GEN ** 60):
        big = HeapBuf(GEN ** 4000)
        big[1] = i
        out[i] = i
    return
"#,
    );
    let rest = segments_over(58);
    assert_eq!(segmented(&every), (rest, rest));
}

/// Two programs of one bytecode, which shares their Fiat-Shamir IV, but other streams: what a run of the first learned
/// is not the second's, which runs as its own first run and gives the serial result.
#[test]
fn a_program_of_the_same_bytecode_with_other_streams_learns_anew() {
    let source = |second: &str| {
        format!(
            r#"
def main():
    out = HeapBuf(GEN ** 61)
    for i in mul_range(1, GEN ** 60):
        a = hint_witness("a")
        b = hint_witness("{second}")
        out[i] = a + b
    return
"#
        )
    };
    let entries = |n: usize| (0..n).map(|i| vec![word(i as u64)]).collect::<Vec<_>>();
    let (one, _) = compiled(&source("a"));
    let (two, _) = compiled(&source("b"));
    assert_eq!(one.bytecode().fiat_shamir_iv(), two.bytecode().fiat_shamir_iv());
    let one = (one, vec![("a".to_string(), entries(120))]);
    let two = (
        two,
        vec![("a".to_string(), entries(60)), ("b".to_string(), entries(60))],
    );
    forget();
    assert_eq!(divergence_by(&one, &[]).0, None, "the first program");
    assert_eq!(divergence_by(&two, &[]).0, None, "the second");
}

/// A loop whose iteration 0 reads a cell of iteration 1's frame that iteration 1 does not touch gives the serial
/// result, the run's highest count included.
#[test]
fn a_count_on_the_next_frame_is_kept() {
    let mut iterations: Vec<_> = (0..2).map(benign).collect();
    let cell = FRAME0 + STRIDE + 44;
    iterations[0].ptrs = [cell; 4];
    let mut run = plain(FRAME0, &iterations, false);
    run.1[0].1[0][0] = address(cell);
    assert_eq!(divergence(&run).0, None, "the first run");
    assert_eq!(divergence_by(&run, &[]).0, None, "a later run");
}

/// `run`, each iteration linking the cell its `yp` entry points to with its frame cell `cell` before its self-call,
/// and with `test` a hint then taking that cell's inverse into its cell 47.
fn linking_before_the_self_call((program, mut streams): Run, cell: usize, ys: &[usize], test: bool) -> Run {
    let c: &isa::CompiledProgram = &program;
    let mut code = c.prog.clone();
    // The body's self-call and return, past its `DEREF`s and its branch to the extra path, one op later.
    let back = LOOP as usize + 10;
    code.copy_within(back..back + 7, back + 1);
    code[back] = deref(12, cell as u32);
    let mut hints = c.hints.clone();
    let stack = RHint::WitnessStack {
        name: "yp".into(),
        base: 12,
        len: 1,
    };
    hints.insert(back as u32, vec![stack]);
    if test {
        let inverse = RHint::Inverse {
            value: cell as u32,
            dst: 47,
        };
        hints.insert(back as u32 + 1, vec![inverse]);
    }
    let program = Program::from(isa::CompiledProgram {
        prog: code,
        hints,
        ..c.clone()
    });
    streams.push(("yp".into(), ys.iter().map(|&y| vec![address(y)]).collect()));
    (program, streams)
}

/// A segment that tests a cell of the next segment's first frame it linked gives up: serially the cell linked to may
/// hold a value by then, another segment's. Every iteration links main's cell 2 with its next frame's cell 1, except
/// one, which links a cell iteration 1 wrote, wherever the segments end.
#[test]
fn a_test_of_a_linked_cell_of_the_next_frame_is_serial() {
    at_each_split(|| {
        let q = 4_000;
        for j in 2..ITERATIONS - 1 {
            let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
            iterations[1].wptrs[0] = q;
            iterations[1].values[0] = 1;
            // Its cell 26, linked with the first write's cell, now with the second's.
            iterations[1].ptrs[2] = 2_000 + 16 + 9;
            let mut ys = vec![2; ITERATIONS];
            ys[j] = q;
            let run = linking_before_the_self_call(plain(FRAME0, &iterations, false), STRIDE + 1, &ys, true);
            assert!(execute(&run, None).0.is_ok());
            assert_eq!(divergence(&run).0, None, "iteration {j}'s cell linked");
        }
    });
}

/// A segment that reaches a cell of a later segment's frames gives up: serially that segment's write reaches it
/// first. Every iteration links its cell 45 with a low cell of its own, except one, which links it with cell 4 of the
/// frame some iterations on, which that iteration sets, wherever the segments end.
#[test]
fn a_cell_of_a_later_segment_is_serial() {
    at_each_split(|| {
        for ahead in [2, 3, 6] {
            for j in 2..ITERATIONS - ahead - 1 {
                let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
                let ys: Vec<usize> = (0..ITERATIONS)
                    .map(|i| {
                        if i == j {
                            FRAME0 + (i + ahead) * STRIDE + 4
                        } else {
                            3_000 + i
                        }
                    })
                    .collect();
                let run = linking_before_the_self_call(plain(FRAME0, &iterations, false), 45, &ys, false);
                assert!(execute(&run, None).0.is_ok());
                assert_eq!(divergence(&run).0, None, "iteration {j}, {ahead} frames on");
            }
        }
    });
}

/// A segment's link of two cells that earlier segments wrote with different words, which it saw unwritten, is the
/// conflict the serial run reports, found by the link's replay.
#[test]
fn a_link_of_two_cells_written_before_is_the_serial_conflict() {
    let frame0 = LOWER[0];
    at_each_split(|| {
        for (i1, j) in [(5, 30), (2, 38), (10, 12), (1, 39), (20, 25)] {
            let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
            iterations[i1].wptrs[1] = 300;
            iterations[i1].values[1] = 9;
            iterations[i1].wptrs[2] = frame0 + j * STRIDE + 24;
            iterations[j].ptrs[0] = 300;
            let run = plain(frame0, &iterations, false);
            assert_eq!(execute(&run, None).0.err().map(|e| e.pc), Some(LOOP + 4));
            assert_eq!(divergence(&run).0, None, "({i1}, {j}), the first run");
            assert_eq!(
                divergence(&plain(frame0, &(0..ITERATIONS).map(benign).collect::<Vec<_>>(), false)).0,
                None
            );
            assert_eq!(divergence_by(&run, &[]).0, None, "({i1}, {j}), a later run");
        }
    });
}

/// The run's highest count can be a later segment's own cell's: the last iteration reads its own cell 44 more often
/// than any pc runs.
#[test]
fn the_highest_count_on_an_own_cell_is_kept() {
    at_each_split(|| {
        for n in [2, 3, 4] {
            let mut iterations: Vec<_> = (0..n).map(benign).collect();
            let cell = FRAME0 + (n - 1) * STRIDE + 44;
            iterations[n - 1].ptrs = [cell; 4];
            let mut run = plain(FRAME0, &iterations, false);
            run.1[0].1[n - 1][0] = address(cell);
            assert_eq!(divergence(&run).0, None, "{n} iterations, the first run");
            assert_eq!(divergence_by(&run, &[]).0, None, "{n} iterations, a later run");
        }
    });
}

/// A run without a split after runs that bound the loop to one gives the serial result.
#[test]
fn a_run_without_the_split_after_one_with_it_is_serial() {
    let (run, split) = two_classes(false);
    forget();
    assert_eq!(divergence_by(&run, &split).0, None, "with the split");
    assert_eq!(divergence_by(&run, &split).0, None, "with the split, again");
    assert_eq!(divergence_by(&run, &[]).0, None, "without it");
}

/// A program with a hint whose constants the run refuses, wherever it is, runs serially: a segment could reach it where
/// the serial run does not.
#[test]
fn a_hint_the_run_refuses_runs_the_program_serially() {
    let (program, streams) = plain(FRAME0, &(0..ITERATIONS).map(benign).collect::<Vec<_>>(), false);
    let c: &isa::CompiledProgram = &program;
    let mut hints = c.hints.clone();
    let wide = RHint::BitDecompose {
        value: 2,
        bits: isa::BitsDest::Stack(48),
        nbits: 200,
    };
    // A pc no run reaches.
    hints.insert(HALT as u32 - 1, vec![wide]);
    let program = Program::from(isa::CompiledProgram { hints, ..c.clone() });
    assert_eq!(divergence(&(program, streams)), (None, (0, 0)));
}

/// What a run learned of a program holds for the program built again, its hints in another `HashMap`.
#[test]
fn a_program_built_again_runs_as_what_was_learned() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let warm = segments_over(ITERATIONS);
    for _ in 0..8 {
        assert_eq!(divergence(&plain(FRAME0, &iterations, false)).0, None);
        assert_eq!(
            divergence_by(&plain(FRAME0, &iterations, false), &[]),
            (None, (warm, warm))
        );
    }
}

/// A loop whose entry is past the program, or whose iterations share one frame, is none: the run is the serial one.
#[test]
fn a_loop_past_the_program_or_in_one_frame_is_ignored() {
    let (program, streams) = plain(FRAME0, &(0..ITERATIONS).map(benign).collect::<Vec<_>>(), false);
    let c: &isa::CompiledProgram = &program;
    let past = Loop {
        entry: 1_000,
        frame: STRIDE as u32,
        count: Some(2),
    };
    let one_frame = Loop {
        entry: LOOP,
        frame: 0,
        count: Some(1 << 30),
    };
    for loops in [vec![c.loops[0], past], vec![one_frame]] {
        let program = Program::from(isa::CompiledProgram { loops, ..c.clone() });
        assert_eq!(divergence(&(program, streams.clone())).0, None);
    }
}
