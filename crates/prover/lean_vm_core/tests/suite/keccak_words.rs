//! `KECCAK` on hand-assembled programs: every read layout and write mode against the row model built from the
//! instruction's description (`keccak_model`), a stream of 20-byte values hashed over several blocks, a value written
//! by one row and read by the next, and the words and flag words that are refused.

#[path = "../../../../verifier/tests/support/keccak_model.rs"]
mod keccak_model;

use isa::{CompiledProgram, KeccakFlags, Op, Program, RateLayout, WriteMode};
use keccak_model::{Flags, Mode, Rate, Rng, Word, capacity_cells, message_words, state_bytes, word_of, writes};
use lean_vm_core::cpu::{Fault, ProveError, execute, prove, verify};
use primitives::field::F192;
use verifier::VerifierError;

/// A straight-line program in `main`'s frame: cells handed out from 2 on, past the public input's.
struct Asm {
    prog: Vec<Op>,
    next: u32,
}

impl Asm {
    fn new() -> Self {
        Self {
            prog: Vec::new(),
            next: 2,
        }
    }

    /// `n` fresh consecutive cells.
    fn alloc(&mut self, n: u32) -> u32 {
        self.next += n;
        self.next - n
    }

    fn set(&mut self, cell: u32, [c0, c1, c2]: Word) {
        self.prog.push(Op::Set {
            o: cell,
            k: verifier::E::new(c0, c1, c2),
        });
    }

    /// Fresh consecutive cells holding `words`.
    fn constants(&mut self, words: &[Word]) -> u32 {
        let at = self.alloc(words.len() as u32);
        for (word, cell) in words.iter().zip(at..) {
            self.set(cell, *word);
        }
        at
    }

    /// A fresh cell holding `a + b`.
    fn xor(&mut self, a: u32, b: u32) -> u32 {
        let c = self.alloc(1);
        self.prog.push(Op::Xor { a, b, c });
        c
    }

    fn keccak(&mut self, m: [u32; 9], cap: u32, out: u32, read: RateLayout, write: WriteMode) {
        self.prog.push(Op::Keccak {
            m,
            cap,
            out,
            flags: KeccakFlags { read, write },
        });
    }

    /// The program, padded to a power of two: it halts on reaching its last slot.
    fn program(mut self) -> Program {
        let filler = self.alloc(1);
        let size = (self.prog.len() + 2).next_power_of_two();
        while self.prog.len() < size - 1 {
            self.set(filler, [1, 0, 0]);
        }
        self.prog.push(Op::Xor { a: 0, b: 0, c: 0 });
        Program::from(CompiledProgram {
            prog: self.prog,
            hints: Default::default(),
            main_frame: self.next,
            fn_ranges: Vec::new(),
            src_lines: Vec::new(),
            src_files: Vec::new(),
        })
    }
}

const PI: [F192; 2] = [F192::new(7, 0, 0), F192::new(11, 0, 0)];

fn word_at(exec: &lean_vm_core::cpu::Execution, cell: u32) -> Word {
    exec.mem.word(cell as usize).to_limbs()
}

fn proves(program: &Program) {
    let (proof, _) = prove(program, &[], PI, lean_vm_core::pcs::TEST_LOG_INV_RATE).unwrap();
    verify(program, &PI, &proof).expect("the proof verifies");
}

fn layout(rate: Rate) -> RateLayout {
    match rate {
        Rate::Even => RateLayout::Even,
        Rate::Odd => RateLayout::Odd,
        Rate::Head => RateLayout::Head,
        Rate::Packed(s) => RateLayout::Packed(s),
    }
}

fn write_mode(mode: Mode) -> WriteMode {
    match mode {
        Mode::State(rate) => WriteMode::State(layout(rate)),
        Mode::Two => WriteMode::Two,
        Mode::Value => WriteMode::Value,
        Mode::Cut(t) => WriteMode::Cut(t),
    }
}

/// Nine consecutive cells from `at`.
fn run_of(at: u32) -> [u32; 9] {
    std::array::from_fn(|c| at + c as u32)
}

/// The Keccak-f permutation of `state`, as bytes.
fn permuted(state: &[u64; 25]) -> [u8; 200] {
    let mut out = *state;
    primitives::hash::keccak_f(&mut out);
    state_bytes(&out)
}

/// A row of every valid flag word, of a random state its words hold as the model lays them out, writes the words the
/// model gives, and nothing past them; the run of them all proves. Every read layout meets every write mode and every
/// output layout.
#[test]
fn rows_of_every_flag_word_follow_the_model() {
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    let words: Vec<u64> = (0..1u64 << 22).filter(|&w| Flags::valid(w)).collect();
    assert_eq!(words.len(), 112);
    let mut asm = Asm::new();
    let mut rows = Vec::new();
    for &word in &words {
        let model = Flags::of(word);
        let flags = KeccakFlags {
            read: layout(model.read),
            write: write_mode(model.mode),
        };
        assert_eq!(flags.word(), Some(word), "{model:?}");
        assert_eq!(KeccakFlags::of_word(word), Some(flags));
        let state: [u64; 25] = std::array::from_fn(|_| rng.next());
        let bytes = state_bytes(&state);
        // The message words at nine cells of their own, in reverse order, and the capacity run.
        let message = message_words(model.read, &bytes);
        let mut m = [0; 9];
        for c in (0..9).rev() {
            m[c] = asm.constants(&[message[c]]);
        }
        let cap = asm.constants(&capacity_cells(&bytes));
        let out = asm.alloc(13);
        asm.keccak(m, cap, out, flags.read, flags.write);
        rows.push((model, out, writes(model.mode, &permuted(&state))));
    }
    let program = asm.program();
    let exec = execute(&program, &[], PI).unwrap();
    assert_eq!(exec.rows()[5], words.len());
    assert!(exec.unconstrained_reads.is_empty());
    for (model, out, written) in &rows {
        let count = match model.mode {
            Mode::State(_) => 13,
            Mode::Two | Mode::Cut(_) => 2,
            Mode::Value => 1,
        };
        assert_eq!(written.len(), count);
        for k in 0..13 {
            let want = written.get(k).copied().unwrap_or([0; 3]);
            assert_eq!(word_at(&exec, out + k as u32), want, "{model:?}: written word {k}");
        }
    }
    proves(&program);
}

/// The Keccak-256 of `bytes` by rows: block 0 in the head layout, each later block in the packed layout of its offset,
/// its message words the stream's added to the state the block before wrote in that layout, an unused word the
/// state's own, the capacity read in place. The stream is laid out as words by the model: the header's three, then a
/// value a word, one that straddles two blocks as two words. Returns the cell of the digest's two words. `chained`
/// names a value of the stream that a row writes there first, with `value` or the cut its place asks for, and the
/// bytes that row hashes.
fn stream_hash(asm: &mut Asm, bytes: &[u8], chained: Option<(usize, &[u8])>) -> u32 {
    use primitives::hash::{PAD_FIRST, PAD_LAST, RATE, permutations};
    assert!(bytes.len() >= 42 && (bytes.len() - 42).is_multiple_of(20));
    let blocks = permutations(bytes.len());
    let mut padded = bytes.to_vec();
    padded.resize(blocks * RATE, 0);
    padded[bytes.len()] ^= PAD_FIRST;
    padded[blocks * RATE - 1] ^= PAD_LAST;
    let zeros = asm.constants(&[[0; 3]; 4]);
    let rate = |b: usize| {
        if b == 0 {
            Rate::Head
        } else {
            Rate::Packed((2 + 4 * b) % 20)
        }
    };
    // The chained value's bytes in the stream and the run of its one or two words, which its row writes: one block in
    // the even layout, of `preimage`.
    let chained = chained.map(|(v, preimage)| {
        assert!(preimage.len() < RATE);
        let mut block = [0u8; 200];
        block[..preimage.len()].copy_from_slice(preimage);
        block[preimage.len()] ^= PAD_FIRST;
        block[RATE - 1] ^= PAD_LAST;
        let message = asm.constants(&message_words(Rate::Even, &block));
        let at = 42 + 20 * v;
        let mode = if at / RATE == (at + 19) / RATE {
            WriteMode::Value
        } else {
            WriteMode::Cut(RATE - at % RATE)
        };
        let run = asm.alloc(2);
        asm.keccak(run_of(message), zeros, run, RateLayout::Even, mode);
        (at, run)
    });
    let (mut state, mut digest) = (0, 0);
    for b in 0..blocks {
        let mut block = [0u8; 200];
        block[..RATE].copy_from_slice(&padded[b * RATE..(b + 1) * RATE]);
        let ranges = keccak_model::ranges(rate(b));
        let mut m = [0; 9];
        for (c, word) in message_words(rate(b), &block).into_iter().enumerate() {
            let (from, to) = (b * RATE + ranges[c].0, b * RATE + ranges[c].1);
            // The stream's word: a word of the chained value is the one its row wrote, the first or the second.
            let stream = match chained {
                _ if from == to => None,
                Some((at, run)) if from >= at && to <= at + 20 => Some(run + u32::from(from > at)),
                _ => Some(asm.constants(&[word])),
            };
            m[c] = match (b, stream) {
                (0, None) => zeros,
                (0, Some(cell)) => cell,
                (_, None) => state + c as u32,
                (_, Some(cell)) => asm.xor(cell, state + c as u32),
            };
        }
        let cap = if b == 0 { zeros } else { state + 9 };
        if b + 1 == blocks {
            digest = asm.alloc(2);
            asm.keccak(m, cap, digest, layout(rate(b)), WriteMode::Two);
        } else {
            let next = asm.alloc(13);
            asm.keccak(m, cap, next, layout(rate(b)), WriteMode::State(layout(rate(b + 1))));
            state = next;
        }
    }
    digest
}

/// The digest's two words as its 32 bytes.
fn digest_bytes(exec: &lean_vm_core::cpu::Execution, cell: u32) -> Vec<u8> {
    [word_at(exec, cell), word_at(exec, cell + 1)]
        .iter()
        .flat_map(|w| {
            assert_eq!(w[2], 0);
            [w[0], w[1]]
        })
        .flat_map(u64::to_le_bytes)
        .collect()
}

/// A 42-byte header and `n` 20-byte values.
fn stream_bytes(n: usize, seed: u32) -> Vec<u8> {
    (0..42 + 20 * n as u32).map(|i| (i * seed + 5) as u8).collect()
}

/// A stream of values hashed over one to seven blocks is its Keccak-256: block 0 in the head layout, the later blocks
/// in every packed layout, the padding in a block of its own or beside the last value.
#[test]
fn a_stream_of_values_hashes_over_blocks() {
    let mut asm = Asm::new();
    // Streams of 1 to 7 blocks; 40 values pass every packed offset, 6, 10, 14, 18, 2, then 6 again.
    let streams: Vec<Vec<u8>> = [0, 1, 4, 5, 11, 18, 25, 40]
        .into_iter()
        .zip(1..)
        .map(|(n, seed)| stream_bytes(n, 2 * seed + 1))
        .collect();
    let digests: Vec<u32> = streams.iter().map(|s| stream_hash(&mut asm, s, None)).collect();
    let program = asm.program();
    let exec = execute(&program, &[], PI).unwrap();
    assert!(exec.unconstrained_reads.is_empty());
    for (stream, &digest) in streams.iter().zip(&digests) {
        let want = primitives::hash::hash(stream).to_vec();
        assert_eq!(digest_bytes(&exec, digest), want, "{} bytes", stream.len());
    }
    assert_eq!(exec.rows()[5], [1, 1, 1, 2, 2, 3, 4, 7].iter().sum::<usize>());
    proves(&program);
}

/// A value of a stream that a row writes there, whole (`value`) or cut where the blocks split it (every `cut_t`), is
/// read by the blocks holding it: the stream's hash is the hash of the bytes with that value in place.
#[test]
fn a_chained_value_is_written_into_a_stream() {
    let mut asm = Asm::new();
    let preimage: Vec<u8> = (0..100u32).map(|i| (i * 3 + 1) as u8).collect();
    let value = &primitives::hash::hash(&preimage)[..20];
    // Value 4 is cut at byte 14 of block 0, 11 at 10, 18 at 6, 25 at 2, 31 at 18 (it starts at byte 662); value 2
    // and value 7 lie whole in blocks 0 and 1.
    let mut cases = Vec::new();
    for (v, cut) in [
        (2, None),
        (7, None),
        (4, Some(14)),
        (11, Some(10)),
        (18, Some(6)),
        (25, Some(2)),
        (31, Some(18)),
    ] {
        let mut stream = stream_bytes(33, 7);
        let at = 42 + 20 * v;
        assert_eq!(cut, (at / 136 != (at + 19) / 136).then(|| 136 - at % 136));
        stream[at..at + 20].copy_from_slice(value);
        let digest = stream_hash(&mut asm, &stream, Some((v, &preimage)));
        cases.push((stream, digest));
    }
    let program = asm.program();
    let exec = execute(&program, &[], PI).unwrap();
    assert!(exec.unconstrained_reads.is_empty());
    for (stream, digest) in &cases {
        assert_eq!(digest_bytes(&exec, *digest), primitives::hash::hash(stream).to_vec());
    }
    proves(&program);
}

/// A signature hash's row: the header's three words, the values, the padding's words and the closing word, in the
/// head layout, its value written as one word. The message words of a hash of the 42-byte `header` and one or two
/// values at the cells `values`.
fn th(asm: &mut Asm, header: &[u8; 42], values: &[u32], out: u32) {
    let head = asm.constants(&[word_of(&header[..16]), word_of(&header[16..34]), word_of(&header[34..])]);
    // The padding's first byte follows the last value: a word of its own, `[0x01, 0, ...]`, or the first byte of
    // word 5.
    let one = asm.constants(&[[1, 0, 0]]);
    let zero = asm.constants(&[[0; 3]]);
    let mut close = [0u8; 14];
    close[13] = 0x80;
    let close = asm.constants(&[word_of(&close)]);
    let m = match *values {
        [x] => [head, head + 1, head + 2, x, one, zero, zero, close, zero],
        [x, y] => [head, head + 1, head + 2, x, y, one, zero, close, zero],
        _ => unreachable!("one or two values"),
    };
    let cap = asm.constants(&[[0; 3]; 4]);
    asm.keccak(m, cap, out, RateLayout::Head, WriteMode::Value);
}

/// A chain of hashes of one value, then a node of two: a value written by `value` is one word, which the next row
/// reads in the head layout, and each is the first 20 bytes of the Keccak-256 of its header and values.
#[test]
fn a_value_is_written_then_read_in_head() {
    let header = |tag: u8| -> [u8; 42] { std::array::from_fn(|i| (i as u8).wrapping_mul(13) ^ tag) };
    let native = |tag: u8, values: &[&[u8]]| -> Vec<u8> {
        primitives::hash::hash(&[&header(tag)[..], &values.concat()].concat())[..20].to_vec()
    };
    let x0: Vec<u8> = (0..20u8).map(|i| i * 11 + 3).collect();
    let mut asm = Asm::new();
    let x = asm.constants(&[word_of(&x0)]);
    let steps = asm.alloc(4);
    th(&mut asm, &header(1), &[x], steps);
    th(&mut asm, &header(2), &[steps], steps + 1);
    th(&mut asm, &header(3), &[steps + 1], steps + 2);
    th(&mut asm, &header(4), &[steps, steps + 2], steps + 3);
    let program = asm.program();
    let exec = execute(&program, &[], PI).unwrap();
    let s1 = native(1, &[&x0]);
    let s2 = native(2, &[&s1]);
    let s3 = native(3, &[&s2]);
    let node = native(4, &[&s1, &s3]);
    for (k, want) in [s1, s2, s3, node].iter().enumerate() {
        assert_eq!(word_at(&exec, steps + k as u32), word_of(want), "value {k}");
    }
    assert!(exec.unconstrained_reads.is_empty());
    proves(&program);
}

/// A message of 16-byte cells over two blocks: the cell `c` holding the even block's last eight bytes and the odd
/// block's first eight is split in two words, `low` and `high`, tied to it by `low + y high = c`, one `MUL` and one
/// `XOR`. The even block reads `low` as its ninth word and the odd block `high`, added to the state, as its first.
/// Returns the program and the cells of the digest, of `low` and of the odd block's first word.
fn split_cell_hash(msg: &[u8], low: Word, high: Word) -> (Program, u32, u32, u32) {
    use primitives::hash::{PAD_FIRST, PAD_LAST};
    assert!((136..264).contains(&msg.len()));
    let mut padded = msg.to_vec();
    padded.resize(272, 0);
    padded[msg.len()] ^= PAD_FIRST;
    padded[271] ^= PAD_LAST;
    let cells: Vec<Word> = padded.chunks(16).map(word_of).collect();
    let mut asm = Asm::new();
    let message = asm.constants(&cells);
    let zeros = asm.constants(&[[0; 3]; 4]);
    let (low_at, high_at) = (asm.constants(&[low]), asm.constants(&[high]));
    let y = asm.constants(&[[0, 1, 0]]);
    let shifted = asm.alloc(1);
    asm.prog.push(Op::Mul {
        a: high_at,
        b: y,
        c: shifted,
    });
    asm.prog.push(Op::Xor {
        a: low_at,
        b: shifted,
        c: message + 8,
    });
    let mut first = run_of(message);
    first[8] = low_at;
    let state = asm.alloc(13);
    asm.keccak(first, zeros, state, RateLayout::Even, WriteMode::State(RateLayout::Odd));
    let mut second = [0; 9];
    second[0] = asm.xor(high_at, state);
    for c in 1..9 {
        second[c] = asm.xor(message + 8 + c as u32, state + c as u32);
    }
    let digest = asm.alloc(2);
    asm.keccak(second, state + 9, digest, RateLayout::Odd, WriteMode::Two);
    (asm.program(), digest, low_at, second[0])
}

/// A lane-aligned message over two blocks is its Keccak-256 once the cell the blocks share is split, and the blocks'
/// reads pin the two halves to eight bytes each: other words with the same `low + y high` are refused by the block
/// that reads them, so the split needs no range check.
#[test]
fn a_cell_shared_by_two_blocks_is_split() {
    let msg: Vec<u8> = (0..200u32).map(|i| (i * 11 + 5) as u8).collect();
    let lanes = |at: usize| u64::from_le_bytes(msg[at..at + 8].try_into().unwrap());
    let (lo, hi) = (lanes(128), lanes(136));
    let (program, digest, ..) = split_cell_hash(&msg, [lo, 0, 0], [hi, 0, 0]);
    let exec = execute(&program, &[], PI).unwrap();
    assert!(exec.unconstrained_reads.is_empty());
    assert_eq!(digest_bytes(&exec, digest), primitives::hash::hash(&msg).to_vec());
    assert_eq!(exec.rows()[5], 2);
    proves(&program);
    // `(lo, x, 0) + y (hi + x, 0, 0)` is the cell too, and so is `(lo + x, 0, 0) + y (hi + x, 0, x)`, as `y^3 = y + 1`:
    // the even block refuses the first `low`, the odd block the second `high`.
    let x = 0x0123_4567_89ab_cdef;
    let (program, _, low_at, _) = split_cell_hash(&msg, [lo, x, 0], [hi ^ x, 0, 0]);
    let err = execute(&program, &[], PI).err().expect("a low half of sixteen bytes");
    assert_eq!(err.fault, Fault::KeccakInput { cell: low_at }, "{err}");
    let (program, _, _, odd_first) = split_cell_hash(&msg, [lo ^ x, 0, 0], [hi ^ x, 0, x]);
    let err = execute(&program, &[], PI).err().expect("a high half past eight bytes");
    assert_eq!(err.fault, Fault::KeccakInput { cell: odd_first }, "{err}");
    // Halves that are not the cell's fail the tie.
    let (program, ..) = split_cell_hash(&msg, [lo ^ 1, 0, 0], [hi, 0, 0]);
    let err = execute(&program, &[], PI)
        .err()
        .expect("a low half that is not the cell's");
    assert!(matches!(err.fault, Fault::Conflict { .. }), "{err}");
}

/// A row reading the words of a state in `read`, the nine message words then the four capacity cells, word `bad` with
/// the low bit of its byte `byte` set; and the cell of that word.
fn faulty(read: RateLayout, bad: usize, byte: usize) -> (Program, u32) {
    let rate = match read {
        RateLayout::Even => Rate::Even,
        RateLayout::Odd => Rate::Odd,
        RateLayout::Head => Rate::Head,
        RateLayout::Packed(s) => Rate::Packed(s),
    };
    let state: [u64; 25] = std::array::from_fn(|l| 0x0202_0202_0202_0202 * (l as u64 + 1));
    let bytes = state_bytes(&state);
    let mut words: Vec<Word> = message_words(rate, &bytes)
        .into_iter()
        .chain(capacity_cells(&bytes))
        .collect();
    words[bad][byte / 8] |= 1 << (8 * (byte % 8));
    let mut asm = Asm::new();
    let at = asm.constants(&words);
    let out = asm.alloc(13);
    asm.keccak(run_of(at), at + 9, out, read, WriteMode::Value);
    (asm.program(), at + bad as u32)
}

/// A word holding a byte beyond those its layout gives it has no row: the run fails at the `KECCAK`, naming the cell,
/// and nothing is proved. A bit set in the word's last byte runs.
#[test]
fn a_word_holding_a_byte_beyond_its_count_is_rejected() {
    use RateLayout::{Even, Head, Odd, Packed};
    // The layout, the word and the bytes it holds.
    #[rustfmt::skip]
    let cases = [
        (Even, 0, 16), (Even, 7, 16), (Even, 8, 8),
        (Odd, 0, 8), (Odd, 5, 16), (Odd, 8, 16),
        (Head, 0, 16), (Head, 1, 18), (Head, 2, 8), (Head, 3, 20), (Head, 6, 20), (Head, 7, 14), (Head, 8, 0),
        (Packed(2), 0, 2), (Packed(2), 1, 20), (Packed(2), 7, 14), (Packed(2), 8, 0),
        (Packed(6), 0, 6), (Packed(6), 7, 10), (Packed(6), 8, 0),
        (Packed(10), 0, 10), (Packed(10), 7, 6), (Packed(10), 8, 0),
        (Packed(14), 0, 14), (Packed(14), 3, 20), (Packed(14), 7, 2), (Packed(14), 8, 0),
        (Packed(18), 0, 18), (Packed(18), 6, 18), (Packed(18), 7, 0), (Packed(18), 8, 0),
        // The capacity cells.
        (Even, 9, 16), (Head, 12, 16), (Packed(2), 10, 16),
    ];
    for (read, bad, held) in cases {
        for byte in [held, 23] {
            let (program, cell) = faulty(read, bad, byte);
            let err = execute(&program, &[], PI)
                .err()
                .unwrap_or_else(|| panic!("{read:?} word {bad} runs with its byte {byte} set"));
            assert_eq!(err.fault, Fault::KeccakInput { cell }, "{read:?} word {bad}: {err}");
            assert_eq!(err.pc, 13, "{read:?} word {bad}: the KECCAK's pc");
            let refused = prove(&program, &[], PI, lean_vm_core::pcs::TEST_LOG_INV_RATE).err();
            assert!(matches!(refused, Some(ProveError::Execution(_))), "{read:?} word {bad}");
        }
        if held > 0 {
            let (program, _) = faulty(read, bad, held - 1);
            assert!(
                execute(&program, &[], PI).is_ok(),
                "{read:?} word {bad}: byte {} is its own",
                held - 1
            );
        }
    }
}

/// A flag word the description refuses is no program: flags that name no word, a `K` line of the text format, and a
/// bytecode holding the word in a `KECCAK`'s flag slot, which the verifier refuses to prepare.
#[test]
fn an_invalid_flag_word_is_rejected() {
    let row = |flags| CompiledProgram {
        prog: vec![
            Op::Keccak {
                m: [2; 9],
                cap: 2,
                out: 3,
                flags,
            },
            Op::Xor { a: 0, b: 0, c: 0 },
        ],
        hints: Default::default(),
        main_frame: 16,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        src_files: Vec::new(),
    };
    let unnamed = [
        (RateLayout::Packed(4), WriteMode::Two),
        (RateLayout::Packed(22), WriteMode::Two),
        (RateLayout::Even, WriteMode::Cut(0)),
        (RateLayout::Even, WriteMode::Cut(20)),
        (RateLayout::Even, WriteMode::State(RateLayout::Head)),
        (RateLayout::Even, WriteMode::State(RateLayout::Packed(5))),
    ];
    for (read, write) in unnamed {
        let refused = Program::new(row(KeccakFlags { read, write })).err();
        assert_eq!(refused, Some(VerifierError::BytecodeShape), "{read:?} {write:?}");
    }
    let valid = Program::new(row(KeccakFlags::even(WriteMode::Two))).expect("a program");
    let n = valid.prog.len();
    let flag_slot = verifier::KECCAK_BYTECODE_FLAG_SLOT * n;
    assert_eq!(valid.stacked_bytecode()[flag_slot], 1 | 1 << 15);
    let (even, state, two, value) = (1u64, 1 << 8, 1 << 15, 1 << 16);
    #[rustfmt::skip]
    let invalid = [
        0, even, 1 << 2, 1 << 7,                              // no write mode
        state, two, value, 1 << 21,                           // no read layout
        even | state | two, even | two | value, even | value | 1 << 17, even | 1 << 17 | 1 << 21, // two write modes
        even | state | 1 << 9, even | 1 << 10 | 1 << 14,      // a state in two layouts
        3 | two, even | 1 << 3 | two, 1 << 3 | 1 << 7 | two,  // two read layouts
        even | state | 1 << 22, even | two | 1 << 40, even | value | 1 << 63, // a bit past the flags
    ];
    for word in invalid {
        assert!(!keccak_model::Flags::valid(word), "{word:#x}");
        let mut stacked = valid.stacked_bytecode().to_vec();
        stacked[flag_slot] = word;
        assert_eq!(
            verifier::Bytecode::new(&stacked).err(),
            Some(VerifierError::BytecodeShape),
            "{word:#x}"
        );
        let text = format!("size 2\nmain_frame 16\nK 2 2 2 2 2 2 2 2 2 2 3 {word}\n");
        assert!(Program::__from_text(&text).is_err(), "{word:#x}");
    }
    // Every valid word is a program.
    for word in (0..1u64 << 22).filter(|&w| keccak_model::Flags::valid(w)) {
        let mut stacked = valid.stacked_bytecode().to_vec();
        stacked[flag_slot] = word;
        assert!(verifier::Bytecode::new(&stacked).is_ok(), "{word:#x}");
    }
}
