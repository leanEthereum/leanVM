//! A hand-assembled loop whose iterations take their `DEREF` pointers, write pointers and values from witness streams,
//! run serially and as segments.

use std::collections::HashMap;

use super::super::execute::{Execution, Lanes, execute_as};
use super::super::{ExecError, Op, Program, to_scalar};
use super::{FIRST, LOOPS, LOW, may_be_loop};
use isa::{KeccakFlags, RHint};
use primitives::field::{F64, F192, g_pow};
use rand::{Rng, SeedableRng, rngs::StdRng};

/// The first iteration's frame, above `LOW` so that the segments own their frames.
const FRAME0: usize = 70_000;
/// First frames below `LOW`, where every cell is an overlay cell, and straddling it, where a segment's own cells start
/// at `LOW`.
const LOWER: [usize; 2] = [6_000, LOW as usize - 20 * STRIDE];
const STRIDE: usize = 64;
const ITERATIONS: usize = 40;
/// The loop's first pc, whose hints pop the stream `loop`.
const MARKER: u32 = 8;
/// The extra path's first pc, past the loop's body.
const EXTRA: u32 = 40;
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
    Op::Deref { o1, o2: 0, o3 }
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

/// The loop over `iterations`, its first frame at `frame0`, with `prefix` run in main's frame before it. With `heap`,
/// each iteration allocates two buffers of `HEAP / 2` cells, at its first instruction and after its `DEREF`s. With
/// `keccak`, each iteration runs a `KECCAK` of its hinted cells after its `DEREF`s, writing its first two cells into
/// its frame cells 50 and 51, both value slots the zero cells 52 and 53. An iteration that takes the extra path pops
/// one more entry of `pad`, or with `heap` allocates one more buffer, in its frame and at the same frame cells as the
/// others.
fn program(frame0: usize, iterations: &[Iteration], heap: bool, keccak: bool, prefix: [Op; 2]) -> Run {
    let mut code = vec![set(7, F192::ZERO); 64];
    code[0] = set(frame0, word(7));
    code[1] = set(2, F192::ONE);
    code[2] = set(3, address(MARKER as usize));
    code[3] = set(4, address(frame0));
    code[4] = set(310, word(7));
    code[5..7].copy_from_slice(&prefix);
    code[7] = Op::Jump { oc: 2, od: 3, of: 4 };
    let mut body = vec![
        set(4, word(7)),
        set(5, F192::ONE),
        // Back-solve the next frame's first cell: the loop's one argument.
        Op::Mul {
            a: STRIDE as u32,
            b: 5,
            c: 4,
        },
        deref(1, 0),
    ];
    body.extend((0..4).map(|k| deref(8 + k, 24 + k)));
    if keccak {
        // The value slots, which a row without `val` reads as zero.
        body.extend([set(52, F192::ZERO), set(53, F192::ZERO)]);
        body.push(Op::Keccak {
            m: [1, 2, 3, 4],
            tail: 8,
            b8: 5,
            cap: 8,
            out: 50,
            x: [52, 52],
            flags: KeccakFlags {
                two: true,
                ..KeccakFlags::default()
            },
        });
    }
    // To the extra path if cell 34 is nonzero, in this frame, whose address is cell 35.
    body.extend([set(33, address(EXTRA as usize)), Op::Jump { oc: 34, od: 33, of: 35 }]);
    let back = MARKER as usize + body.len();
    body.extend([set(6, address(MARKER as usize)), Op::Jump { oc: 3, od: 6, of: 2 }]);
    // The exit path, in the last iteration's frame.
    body.extend([
        set(7, address(63)),
        set(30, address(5000)),
        deref(30, 31),
        Op::Jump { oc: 5, od: 7, of: 5 },
    ]);
    code[MARKER as usize..][..body.len()].copy_from_slice(&body);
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
    let marker = [stack("loop", 1, 3)].into_iter().chain(heap.then(|| alloc(20)));
    let marker = marker.chain([stack("ptrs", 8, 4), stack("wptrs", 16, 3), stack("extra", 34, 2)]);
    let extra = if heap { alloc(37) } else { stack("pad", 37, 1) };
    let mut hints = HashMap::from([
        (MARKER, marker.collect()),
        (EXTRA, vec![extra]),
        (12, vec![write(0)]),
        (14, vec![write(1)]),
        (15, vec![write(2)]),
    ]);
    if heap {
        hints.insert(16, vec![alloc(21)]);
    }
    let program = Program::from(isa::CompiledProgram {
        prog: code,
        hints,
        main_frame: main(frame0) as u32,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        src_files: Vec::new(),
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

/// The run, and the `KECCAK` steps it handed on, in order.
fn execute((program, witness): &Run, segments: bool) -> (Result<Execution, ExecError>, Vec<Lanes>) {
    let mut steps = Vec::new();
    let run = execute_as(program, witness, [F192::ZERO; 2], &mut steps, segments);
    (run, steps)
}

/// How the run with segments differs from the serial one (memory image, counts, write states, rows, `KECCAK` steps, or
/// error), if it does, and the loops it dispatched and merged.
fn divergence(run: &Run) -> (Option<String>, (usize, usize)) {
    let (serial, serial_steps) = execute(run, false);
    LOOPS.set((0, 0));
    let (segmented, steps) = execute(run, true);
    let d = match (serial, segmented) {
        (Ok(s), Ok(e)) => {
            let cells = (0..s.mem_used).all(|i| s.mem.cell(i) == e.mem.cell(i));
            let same = (s.cycles, s.mem_used, s.mem.len(), &s.unconstrained_reads, &s.trace)
                == (e.cycles, e.mem_used, e.mem.len(), &e.unconstrained_reads, &e.trace);
            (!cells || !same).then(|| "differs from serial".into())
        }
        (Err(s), Err(e)) => (s != e).then(|| format!("error `{e}`, serial error `{s}`")),
        (Ok(_), Err(e)) => Some(format!("error `{e}`, the serial run succeeds")),
        (Err(s), Ok(_)) => Some(format!("succeeds, serial error `{s}`")),
    };
    let d = d.or_else(|| (steps != serial_steps).then(|| "hands on other `KECCAK` steps".into()));
    (d, LOOPS.get())
}

/// With one worker every loop runs serially, so a positive control holds only with two or more.
fn merges() -> usize {
    usize::from(parallel::num_threads() >= 2)
}

/// Pointers and writes to cells of the iteration's own, in a low range no other iteration reaches.
fn benign(i: usize) -> Iteration {
    Iteration {
        ptrs: std::array::from_fn(|k| 2000 + 16 * i + k),
        wptrs: std::array::from_fn(|k| 2008 + 16 * i + k),
        values: [7; 3],
        extra: false,
    }
}

/// `bench/tests/identical_proofs.rs` gives its mixed leaf 22 signatures of each scheme so that both signature loops
/// may run as segments, with the fewest signatures that allows.
#[test]
fn loops_of_22_iterations_may_run_as_segments() {
    assert!(may_be_loop(22) && !may_be_loop(21));
}

/// Positive control: the plain loop runs as segments and matches, with and without allocations, wherever its frames.
#[test]
fn plain_loop_runs_as_segments() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for frame0 in [FRAME0, LOWER[0], LOWER[1]] {
        for heap in [false, true] {
            assert_eq!(
                divergence(&plain(frame0, &iterations, heap)),
                (None, (merges(), merges())),
                "frame0 {frame0}, heap {heap}"
            );
        }
    }
}

/// Moves the frames of iterations `k..` a frame further: iteration i's `loop` entry gives iteration i + 1's frame.
fn shift_frames(run: &mut Run, frame0: usize, k: usize) {
    for (i, entry) in run.1[0].1.iter_mut().enumerate().skip(k - 1) {
        entry[1] = address(frame0 + (i + 2) * STRIDE);
    }
}

/// A loop whose frames lie a frame further from iteration `k` on runs serially, without dispatching a segment, when the
/// serial run checks iteration `k`'s start: for `k` from 3 to `FIRST`. From `FIRST + 1`, which a segment runs, it
/// dispatches and falls back.
#[test]
fn unpredicted_start_is_not_dispatched() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for k in 3..=FIRST + 1 {
        let mut run = plain(FRAME0, &iterations, false);
        shift_frames(&mut run, FRAME0, k);
        let dispatched = if k > FIRST { merges() } else { 0 };
        assert_eq!(divergence(&run), (None, (dispatched, 0)), "from iteration {k}");
    }
}

/// A loop whose iteration `k` alone runs in a spare frame, past the others, runs serially without dispatching a
/// segment, for `k` from 3 to `FIRST`. At `k = FIRST`
/// the check is what starts the first segment where the serial run is: without it the segments merge into another run.
#[test]
fn detoured_start_is_not_dispatched() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for k in 3..=FIRST {
        let mut run = plain(FRAME0, &iterations, false);
        run.1[0].1[k - 1][1] = address(FRAME0 + (ITERATIONS + 1) * STRIDE);
        assert_eq!(divergence(&run), (None, (0, 0)), "iteration {k}");
    }
}

/// A loop whose iteration `k - 1` alone pops one more entry of a stream, or allocates one more buffer, runs serially
/// without dispatching a segment, for `k` from 3 to `FIRST`: iteration `k`'s stream cursors or `next_free` are not the
/// predicted ones, though its frame and arguments are. From `FIRST + 1`, which a segment runs, it dispatches and falls
/// back.
#[test]
fn unalike_iteration_is_not_dispatched() {
    for heap in [false, true] {
        for k in 3..=FIRST + 1 {
            let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
            iterations[k - 1].extra = true;
            let dispatched = if k > FIRST { merges() } else { 0 };
            let run = plain(FRAME0, &iterations, heap);
            assert_eq!(divergence(&run), (None, (dispatched, 0)), "heap {heap}, iteration {k}");
        }
    }
}

/// A loop whose prefix accesses iteration `k`'s argument cell, so that the cell's count is not the predicted one, runs
/// serially without dispatching a segment, for `k` from 3 to `FIRST`. The frames lie below `LOW`, where every segment
/// takes its first frame's arguments from the prediction.
#[test]
fn unpredicted_argument_is_not_dispatched() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let frame0 = LOWER[0];
    for k in 3..=FIRST {
        let prefix = [set(311, address(frame0 + k * STRIDE)), deref(311, 310)];
        let run = program(frame0, &iterations, false, false, prefix);
        assert_eq!(divergence(&run), (None, (0, 0)), "iteration {k}");
    }
}

/// An iteration the serial run checks touches the frame of a segment, which writes that cell: it links a cell of the
/// first segment's frame, or writes the argument cell of a later segment's first frame. The segments see memory as
/// the dispatch finds it, so the run is the serial one. The frames lie above `LOW`, where a segment owns its frames.
#[test]
fn checked_iteration_touching_a_segment_frame_is_serial() {
    let fp = |i: usize| FRAME0 + i * STRIDE;
    for i in 2..FIRST {
        let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
        iterations[i].ptrs[0] = fp(FIRST) + 30;
        iterations[FIRST].wptrs[0] = fp(FIRST) + 30;
        let run = plain(FRAME0, &iterations, false);
        assert_eq!(divergence(&run).0, None, "link from iteration {i}");
        for b in FIRST + 1..ITERATIONS - 1 {
            let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
            iterations[i].wptrs[0] = fp(i) + 24;
            iterations[i].ptrs[0] = fp(b);
            let run = plain(FRAME0, &iterations, false);
            assert_eq!(divergence(&run).0, None, "write from iteration {i} into frame {b}");
        }
    }
}

/// A loop with a `KECCAK` row an iteration records the serial run's steps, in order, when its segments merge and when
/// they fall back to the serial rerun.
#[test]
fn keccak_steps_are_the_serial_ones() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    let mut run = program(FRAME0, &iterations, false, true, no_prefix());
    let (serial, steps) = execute(&run, false);
    assert!(serial.is_ok(), "{:?}", serial.err());
    assert_eq!(steps.len(), ITERATIONS);
    assert_eq!(divergence(&run), (None, (merges(), merges())), "merged");
    shift_frames(&mut run, FRAME0, FIRST + 1);
    assert_eq!(divergence(&run), (None, (merges(), 0)), "fallen back");
}

/// A loop whose every iteration takes its extra path in a frame of its own past the shared g-power table: two of its
/// heap writes put there the condition and the frame its `JUMP` back reads. Below `LOW` the segments own no cell and
/// reach that frame through their overlays, so they merge; above `LOW` it lies past every segment's cells, so they give
/// up. The run is the serial one either way.
#[test]
fn a_frame_past_the_g_power_table_is_serial() {
    const FAR: usize = 1 << 20;
    for (frame0, merged) in [(LOWER[0], merges()), (FRAME0, 0)] {
        let iterations: Vec<_> = (0..ITERATIONS)
            .map(|i| Iteration {
                wptrs: [FAR + i * STRIDE + 5, FAR + i * STRIDE + 35, 2008 + 16 * i],
                values: [1, g_pow(frame0 + i * STRIDE).0, 7],
                extra: true,
                ..benign(i)
            })
            .collect();
        let mut run = plain(frame0, &iterations, false);
        for (i, entry) in run.1[6].1.iter_mut().enumerate() {
            entry[1] = address(FAR + i * STRIDE);
        }
        assert!(execute(&run, false).0.is_ok(), "frame0 {frame0}");
        assert_eq!(divergence(&run), (None, (merges(), merged)), "frame0 {frame0}");
    }
}

/// A segment sees its own cells as memory holds them when the loop dispatches, so a run whose prefix writes or links a
/// later iteration's frame gives the serial result, for every frame a segment may start at. Writing a frame's argument
/// cell makes the iteration before it conflict at its `MUL`; linking an own cell with a low cell carries the
/// iteration's later write to the low cell.
#[test]
fn prefix_touching_own_cells_is_serial() {
    let iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
    for b in FIRST..ITERATIONS - 1 {
        let fp = FRAME0 + b * STRIDE;
        let argument = program(FRAME0, &iterations, false, false, [set(311, word(9)), set(fp, word(9))]);
        assert_eq!(execute(&argument, false).0.err().map(|e| e.pc), Some(10), "frame {b}");
        let mut linked = iterations.clone();
        linked[b].wptrs[0] = fp + 25;
        let link = program(
            FRAME0,
            &linked,
            false,
            false,
            [set(311, address(fp + 25)), deref(311, 305)],
        );
        assert_eq!(execute(&link, false).0.unwrap().mem.word(305), word(7), "frame {b}");
        for (name, run) in [("argument", argument), ("link", link)] {
            assert_eq!(divergence(&run).0, None, "{name} in frame {b}");
        }
    }
}

/// A run with segments gives the serial execution or error, whatever links and stores join the segments' own cells,
/// the low cells every iteration shares, a cell written before the loop and the next segment's frame. The pointers go
/// to the iteration's own low cells, shared ones, its frame, `310` and the next frame; with `heap`, a quarter of the
/// writes land in its first buffer; a value is rarely 9 rather than 7, for a write-once conflict. Two cases in three
/// put the frames below `LOW` or across it. Positive controls: some cases merge, some fall back to a serial rerun after
/// dispatching, and some fail serially.
#[test]
fn random_links_and_stores_merge_as_serial() {
    let (mut merged, mut fell_back, mut failing) = (0, 0, 0);
    let mut rng = StdRng::seed_from_u64(0x9e37_79b9_7f4a_7c15);
    for case in 0..1000 {
        let heap = case % 2 == 0;
        let frame0 = [FRAME0, LOWER[0], LOWER[1]][case % 3];
        let iterations: Vec<_> = (0..ITERATIONS)
            .map(|i| {
                let fp = frame0 + i * STRIDE;
                let pick = |rng: &mut StdRng, slot: usize| match rng.random_range(0..10) {
                    0..=2 => 2000 + 16 * i + slot,
                    3..=5 => 300 + rng.random_range(0..4),
                    6..=7 => fp + 24 + rng.random_range(0..6),
                    8 => 310,
                    // Away from the loop's ends, whose frames nothing predicts.
                    _ if i >= 2 && i + 2 < ITERATIONS => fp + STRIDE + 40 + rng.random_range(0..2),
                    _ => 2000 + 16 * i + slot,
                };
                let ptrs = std::array::from_fn(|k| pick(&mut rng, k));
                let wptrs = std::array::from_fn(|k| match heap && rng.random_range(0..4) == 0 {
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
        failing += usize::from(execute(&run, false).0.is_err());
        let (d, (dispatched, ok)) = divergence(&run);
        assert_eq!(d, None, "case {case}");
        (merged, fell_back) = (merged + ok, fell_back + dispatched - ok);
    }
    assert!(
        merges() == 0 || (merged > 0 && fell_back > 0),
        "{merged} cases merged, {fell_back} fell back"
    );
    assert!(failing > 0, "no case fails serially");
}

/// `run`, each iteration linking the cell its `yp` entry points to with the next frame's cell 44 before its self-call,
/// a hint then taking that cell's inverse into its cell 47, and the iteration then writing the cell.
fn testing_the_next_frame((program, mut streams): Run, ys: &[usize]) -> Run {
    let c: &isa::CompiledProgram = &program;
    let mut code = c.prog.clone();
    // The self-call and the exit path, past the `DEREF`s and the branch to the extra path, two ops later.
    let back = MARKER as usize + 10;
    code.copy_within(back..back + 6, back + 2);
    let held = (STRIDE + 44) as u32;
    code[back] = deref(12, held);
    code[back + 1] = set(held as usize, F192::ONE);
    let mut hints = c.hints.clone();
    let stack = RHint::WitnessStack {
        name: "yp".into(),
        base: 12,
        len: 1,
    };
    hints.insert(back as u32, vec![stack]);
    hints.insert(back as u32 + 1, vec![RHint::Inverse { value: held, dst: 47 }]);
    let program = Program::from(isa::CompiledProgram {
        prog: code,
        hints,
        ..c.clone()
    });
    streams.push(("yp".into(), ys.iter().map(|&y| vec![address(y)]).collect()));
    (program, streams)
}

/// A segment that tests a cell of the next segment's first frame it linked gives up: serially the cell linked to may
/// hold a value by then. Before the loop, main links cell `q` with cell 305, which an iteration past the serial ones
/// writes; every iteration links cell 2 with its next frame's cell 44, but one, which links `q`, wherever the
/// segments end, so that two segments suffice.
#[test]
fn a_test_of_a_linked_cell_of_the_next_frame_is_serial() {
    let (q, w) = (4_000, FIRST + 2);
    let mut dispatched = 0;
    for j in w + 1..ITERATIONS - 1 {
        let mut iterations: Vec<_> = (0..ITERATIONS).map(benign).collect();
        iterations[w].wptrs[0] = 305;
        iterations[w].values[0] = 1;
        let mut ys = vec![2; ITERATIONS];
        ys[j] = q;
        let prefix = [set(311, address(q)), deref(311, 305)];
        let run = testing_the_next_frame(program(FRAME0, &iterations, false, false, prefix), &ys);
        assert!(execute(&run, false).0.is_ok());
        let (d, (loops, _)) = divergence(&run);
        assert_eq!(d, None, "iteration {j}'s cell linked");
        dispatched += loops;
    }
    assert!(merges() == 0 || dispatched > 0, "no run dispatched its loop");
}
