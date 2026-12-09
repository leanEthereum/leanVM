//! The write-once execution interpreter: run the compiled program to produce
//! the final memory image and the per-opcode [`Trace`]. Its Lean transcription is
//! `formal/Statement/Prover/Execute.lean`: a change here lands there too.

use std::collections::HashMap;
use std::mem::take;

use super::hints::{BitsDest, GPow, MAX_CELLS, MAX_INDEX, RHint, bounded_dlog};
use super::trace::{RowSet, Table};
use super::*;
use crate::keccak::Steps;
use isa::{pretty_f64, pretty_integer};
use primitives::field::{F64, F128};

/// A map keyed by cells or g-powers, probed per access in a segment ([`super::segments`]) and per link, where SipHash's
/// resistance to chosen keys buys nothing.
pub(super) type FastMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<Fold>>;

/// One folded multiply per key.
#[derive(Default)]
pub(super) struct Fold(u64);

impl std::hash::Hasher for Fold {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(b.into());
        }
    }
    #[inline(always)]
    fn write_u32(&mut self, k: u32) {
        self.write_u64(k.into());
    }
    #[inline(always)]
    fn write_u64(&mut self, k: u64) {
        let p = u128::from(self.0 ^ k) * 0x9e37_79b9_7f4a_7c15;
        self.0 = p as u64 ^ (p >> 64) as u64;
    }
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
}

/// The lanes a `KECCAK` row reads.
pub(super) type Lanes = [u64; primitives::hash::STATE_LANES];

/// The high limb of a token while the run lasts, its low limb the token's cell: the run does not know yet where its
/// writer's row lands, so the token's value, `g^(row + 1)`, is written once the run ends ([`keccak_order`]). A cell
/// holding a copy of the token gets it too, so a token may only be copied, never used as data. Drawn per run, so that
/// no input holds a word shaped like a token.
fn token_tag() -> u64 {
    use std::hash::{BuildHasher, RandomState};
    RandomState::new().hash_one(0u8).max(1)
}

/// The `KECCAK` table's row order ([`Trace::keccak_order`]): every state continued right after the row that wrote it,
/// chains whole and in the order their first rows ran, the rest in run order. Then each token's cell, and every cell
/// holding a copy of it, gets the token's value, `g^(p + 1)` for the row `p` that wrote it.
fn keccak_order(trace: &mut Trace, mem: &mut Memory, tag: u64) {
    use super::trace::NO_TOKEN;
    let rows = &trace.keccak;
    let n = rows.len();
    let mut writer: FastMap<u32, u32> = FastMap::default();
    for j in 0..n {
        let r = rows.get(j);
        if r.tok_out != NO_TOKEN {
            writer.insert(r.tok_out, j as u32);
        }
    }
    if writer.is_empty() {
        return;
    }
    let mut next = vec![u32::MAX; n];
    for j in 0..n {
        let r = rows.get(j);
        if r.tok_in != NO_TOKEN {
            next[writer[&r.tok_in] as usize] = j as u32;
        }
    }
    let mut order = Vec::with_capacity(n);
    for j in 0..n {
        if rows.get(j).tok_in == NO_TOKEN {
            let mut k = j as u32;
            loop {
                order.push(k);
                if next[k as usize] == u32::MAX {
                    break;
                }
                k = next[k as usize];
            }
        }
    }
    assert_eq!(order.len(), n, "every continued row follows its writer");
    let values: FastMap<u32, u64> = (order.iter().enumerate())
        .map(|(p, &j)| (rows.get(j as usize).tok_out, isa::g_pow(p as u32 + 1)))
        .filter(|&(tok, _)| tok != NO_TOKEN)
        .collect();
    mem.replace_tokens(&values, tag);
    let identity = order.iter().enumerate().all(|(p, &j)| p == j as usize);
    trace.keccak_order = (!identity).then_some(order);
}

pub struct Execution {
    pub mem: Memory,     // data memory after the run, write-once (size cells, power of two)
    pub cycles: usize,   // number of instructions the run executed (trace length)
    pub mem_used: usize, // cells actually touched, before the power-of-two pad of `mem`
    /// Cells an instruction read before anything wrote them, so the value it read was
    /// ZERO here and prover-chosen in a proof: memory is a committed array and the bus
    /// only forces accesses to one address to *agree*, never that the address was
    /// written. `zkDSL.md` says don't; this is what says whether the
    /// emitted code did. A non-empty list means a live value came from outside the
    /// constraint system, so an `assert` on it is vacuous and a published value is
    /// free: the source read a cell nothing stores, or the lowering dropped or
    /// misplaced a store the source asked for.
    ///
    /// Legitimate unconstrained cells are absent by construction, not by
    /// exemption: a range-check touch only links its two cells, reading neither,
    /// and an arithmetic back-solve writes its operand before reading it.
    pub unconstrained_reads: Vec<u32>,
    pub(crate) trace: Trace, // rows + final access-count columns, emitted in the same walk
}

impl Execution {
    /// Rows per table: the instructions of each opcode the run executed.
    pub fn rows(&self) -> [usize; crate::tables::N_TABLES] {
        self.trace.row_counts()
    }
}

/// `log2` of the cells a [`Memory`] page holds.
pub(super) const PAGE_LOG: usize = 16;
pub(super) const PAGE: usize = 1 << PAGE_LOG;

/// A cell's write state. A cell not `Written` holds ZERO; a `DEREF` between two
/// unwritten cells links them, and a write to either reaches the other at once.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum State {
    Unwritten = 0,
    Linked,
    Written,
}

/// One cell: its word, its access count as an exponent (the column holds `g^count`),
/// and its write state, side by side so one access touches one line. All zero is an
/// unwritten cell holding ZERO, never accessed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub(crate) struct Cell {
    pub(crate) word: F128,
    pub(crate) count: u32,
    pub(super) state: State,
}

impl Cell {
    pub(crate) const UNWRITTEN: Self = Self {
        word: F128::ZERO,
        count: 0,
        state: State::Unwritten,
    };
}

/// The write-once data memory: `len` cells, a power of two, in pages, so that the
/// image grows without moving what it holds. Cells past the last page are unwritten
/// and never accessed.
pub struct Memory {
    pages: Vec<Box<[Cell; PAGE]>>,
    len: usize,
}

impl Memory {
    /// Cells in the image, its power-of-two pad included.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The word in cell `i`.
    pub fn word(&self, i: usize) -> F128 {
        self.cell(i).word
    }

    /// Cell `i`, unwritten past the last page.
    pub(crate) fn cell(&self, i: usize) -> Cell {
        self.page(i >> PAGE_LOG).map_or(Cell::UNWRITTEN, |p| p[i & (PAGE - 1)])
    }

    /// Page `p`'s cells, `None` past the last one.
    pub(crate) fn page(&self, p: usize) -> Option<&[Cell]> {
        self.pages.get(p).map(|p| &p[..])
    }

    pub(crate) fn page_log() -> usize {
        PAGE_LOG
    }

    /// Every cell holding a token, of high limb `tag`, takes its value.
    fn replace_tokens(&mut self, values: &FastMap<u32, u64>, tag: u64) {
        let pages: Vec<parallel::SendPtr<Cell>> = self
            .pages
            .iter_mut()
            .map(|p| parallel::SendPtr(p.as_mut_ptr()))
            .collect();
        parallel::for_each(pages.len(), |p| {
            // SAFETY: each task owns one page.
            let page = unsafe { std::slice::from_raw_parts_mut(pages[p].0, PAGE) };
            for cell in page.iter_mut().filter(|c| c.word.c1 == tag) {
                if let Some(&v) = u32::try_from(cell.word.c0).ok().and_then(|tok| values.get(&tok)) {
                    cell.word = F128::new(v, 0);
                }
            }
        });
    }
}

/// Why a run has no execution the interpreter can find: the program, on this public
/// input and advice, asks for something the machine cannot do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecError {
    /// The instruction the run failed at, or whose hints it failed in.
    pub pc: u32,
    /// Its function and source line ([`isa::CompiledProgram::site_at`]).
    pub site: String,
    pub fault: Fault,
}

/// What the run asked for that the machine cannot do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// A second value for a written cell: a failed `assert`, two writes that disagree,
    /// or a write to a cell an instruction already read, unwritten, as zero. `hint`
    /// names the hint that wrote it, if one did.
    Conflict {
        cell: u32,
        had: F128,
        new: F128,
        hint: Option<&'static str>,
    },
    /// A `DEREF` whose address, the pointer times `g^o2`, is no g-power below `MAX_CELLS`: a wild
    /// pointer, a failed range check, or an address past any memory a stack can hold.
    WildPointer { value: F128 },
    /// A word that has to be in `K` is not: a `JUMP` operand, or one a hint reads.
    NotInK { what: &'static str, value: F128 },
    /// A word that has to be an address or a count is not a g-power in its range.
    NotAGPower { what: &'static str, value: F64 },
    /// A `MUL` asked to solve `a·x = c` for `x` with `a = 0`.
    BackSolveThroughZero,
    /// The advice does not fit the program: a witness stream is missing, given
    /// twice or exhausted, or an entry has the wrong length.
    Witness(String),
    /// The program allocates or accesses a cell past any memory a stack can hold (`MAX_CELLS`).
    OutOfMemory,
    /// The halt `pc` reached in a frame other than `main`'s.
    HaltOutsideMain { fp: u32 },
    /// Too many instructions: runaway recursion, or a loop that never ends.
    StepLimit,
    /// A continued `KECCAK` reads, in its token cell, no token, or one already continued.
    NotAToken { cell: u32 },
    /// A token used as data, read as or compared with a word: a token is only copied or continued.
    TokenAsData { cell: u32 },
    /// A `KECCAK` writes a token to a cell already written.
    TokenCellWritten { cell: u32 },
    /// A `KECCAK` cell holds bits its read form pins otherwise.
    KeccakInput { cell: u32 },
}

/// The longest run the interpreter executes, the longest a stack can commit: every step is a row
/// of at least `MIN_COMMITTED_COLUMNS` committed columns.
pub(super) const MAX_STEPS: usize = (1 << verifier::MAX_STACKED_LOG) / crate::tables::MIN_COMMITTED_COLUMNS;
// A row touches at most a `KECCAK` row's cells, so every access count fits the `u32` exponent.
const _: () = assert!(crate::keccak::ROW_CELLS * MAX_STEPS < u32::MAX as usize);

impl ExecError {
    #[cold]
    pub(super) fn new(program: &Program, pc: u32, fault: Fault) -> Self {
        Self {
            pc,
            site: program.site_at(pc),
            fault,
        }
    }
}

impl std::fmt::Display for ExecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} at pc {} (in {})", self.fault, self.pc, self.site)
    }
}

impl std::error::Error for ExecError {}

/// A word as its limbs, most significant first.
fn word(w: F128) -> String {
    format!("{:x}:{:x}", w.c1, w.c0)
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Conflict { cell, had, new, hint } => {
                write!(
                    f,
                    "write-once conflict at cell {cell}: had {}, new {}",
                    word(*had),
                    word(*new)
                )?;
                match hint {
                    Some(hint) => write!(f, " (hint {hint})"),
                    None => Ok(()),
                }
            }
            Self::WildPointer { value } => write!(
                f,
                "DEREF address is not a g-power below 2^{}: a wild pointer, a failed range check, or past any memory a stack can hold (pointer {})",
                MAX_CELLS.ilog2(),
                word(*value)
            ),
            Self::NotInK { what, value } => write!(f, "{what} is not a K-valued word ({})", word(*value)),
            Self::NotAGPower { what, value } => write!(f, "{what} is not a g-power in range (0x{:016x})", value.0),
            Self::BackSolveThroughZero => write!(f, "cannot back-solve MUL through a zero operand"),
            Self::Witness(problem) => write!(f, "{problem}"),
            Self::OutOfMemory => write!(
                f,
                "the program reaches past 2^{} cells, more memory than a stack can hold",
                MAX_CELLS.ilog2()
            ),
            Self::HaltOutsideMain { fp } => write!(f, "the halt pc reached in frame {fp}, not main's"),
            Self::StepLimit => write!(f, "step limit of {MAX_STEPS} exceeded (runaway recursion?)"),
            Self::KeccakInput { cell } => write!(f, "KECCAK: cell {cell} holds bits its form pins otherwise"),
            Self::NotAToken { cell } => {
                write!(f, "KECCAK: cell {cell} holds no token of a state not yet continued")
            }
            Self::TokenAsData { cell } => {
                write!(
                    f,
                    "cell {cell}: a KECCAK token used as data, where it is only copied or continued"
                )
            }
            Self::TokenCellWritten { cell } => {
                write!(f, "KECCAK: cell {cell} is written already, so no token goes there")
            }
        }
    }
}

/// A memory word that has to lie in K, or why it does not.
fn in_k(what: &'static str, v: F128) -> Result<F64, Fault> {
    v.as_base().ok_or(Fault::NotInK { what, value: v })
}

/// A named witness stream and the next entry `hint_witness` pops from it. Resolved
/// once per run, so a pop indexes it rather than hashing its name.
#[derive(Clone)]
pub(super) struct Stream<'a> {
    name: &'a str,
    entries: Option<&'a [Vec<F128>]>,
    pub(super) next: usize,
}

impl<'a> Stream<'a> {
    /// The next entry, of `len` values.
    fn pop(&mut self, len: u32) -> Result<&'a [F128], Fault> {
        let name = self.name;
        let entries = self
            .entries
            .ok_or_else(|| Fault::Witness(format!("no witness stream `{name}`")))?;
        let entry = entries.get(self.next).ok_or_else(|| {
            Fault::Witness(format!(
                "witness stream `{name}` exhausted (needs entry {}, has {})",
                self.next + 1,
                entries.len()
            ))
        })?;
        if entry.len() != len as usize {
            return Err(Fault::Witness(format!(
                "witness `{name}` entry {} holds {} values, the destination {len}",
                self.next,
                entry.len()
            )));
        }
        self.next += 1;
        Ok(entry)
    }

    /// Entries in the stream.
    pub(super) fn len(&self) -> usize {
        self.entries.map_or(0, <[_]>::len)
    }
}

/// The program, and its hints as per-pc tables. `program.hints` is keyed by pc, so probing it each
/// step costs a hash of the counter for what is almost always a miss; the program has one
/// bytecode slot per pc, so flatten the map into a dense table: 0 = no hints, otherwise the
/// 1-based index into `lists`, whose entries pair a pc's hints with where their streams
/// start in `streams`, and the stream a loop may pop there once per iteration
/// ([`super::segments`]), or `NO_MARK`.
pub(super) struct Plan<'a> {
    program: &'a Program,
    at: Vec<u32>,
    lists: Vec<(&'a [RHint], usize, u32)>,
    streams: Vec<u32>,
    /// Whether a hint prints.
    printing: bool,
    /// The high limb of a token while the run lasts ([`token_tag`]).
    tag: u64,
}

const NO_MARK: u32 = u32::MAX;

/// `x^-(8 - s)` for a `KECCAK` node address at shift `s`.
const SHIFT_SCALES: [F64; 8] = {
    let mut scales = [F64::ONE; 8];
    let mut s = 0;
    while s < 8 {
        let mut k = s;
        while k < 8 {
            scales[s] = primitives::field::div_by_g(scales[s]);
            k += 1;
        }
        s += 1;
    }
    scales
};

impl<'a> Plan<'a> {
    /// The plan, and the witness streams it indexes, resolved by name once so a pop indexes one.
    fn new(program: &'a Program, witness: &'a [(String, Vec<Vec<F128>>)]) -> (Self, Vec<Stream<'a>>) {
        let mut at = vec![0u32; program.prog.len()];
        let mut lists = Vec::with_capacity(program.hints.len());
        let mut hints = 0;
        for (&hpc, hs) in &program.hints {
            lists.push((hs.as_slice(), hints, NO_MARK));
            at[hpc as usize] = lists.len() as u32;
            hints += hs.len();
        }
        // Each list is its own allocation, so the pool reads them: a task numbers the streams of a run of lists in
        // first-pop order, with their pops, and the runs are renumbered in order.
        const LISTS: usize = 1 << 10;
        let parts = parallel::map_collect(lists.len().div_ceil(LISTS), |t| {
            let (mut names, mut index, mut printing) =
                (Vec::<(&str, usize)>::new(), FastMap::<&str, u32>::default(), false);
            let ids: Vec<u32> = lists[t * LISTS..lists.len().min((t + 1) * LISTS)]
                .iter()
                .flat_map(|&(hs, ..)| hs)
                .map(|h| match h {
                    RHint::WitnessStack { name, .. } | RHint::WitnessHeap { name, .. } | RHint::KeccakFree { name } => {
                        let s = *index.entry(name).or_insert_with(|| {
                            names.push((name.as_str(), 0));
                            names.len() as u32 - 1
                        });
                        names[s as usize].1 += 1;
                        s
                    }
                    _ => {
                        printing |= matches!(h, RHint::Print { .. });
                        NO_MARK
                    }
                })
                .collect();
            (names, ids, printing)
        });
        let mut streams: Vec<Stream> = Vec::new();
        let mut stream_of: FastMap<&str, u32> = FastMap::default();
        // The hints popping each stream.
        let mut pops: Vec<usize> = Vec::new();
        let mut hint_streams: Vec<u32> = Vec::with_capacity(hints);
        let mut printing = false;
        for (names, ids, p) in parts {
            printing |= p;
            let global: Vec<u32> = names
                .into_iter()
                .map(|(name, n)| {
                    let s = *stream_of.entry(name).or_insert_with(|| {
                        streams.push(Stream {
                            name,
                            entries: witness
                                .iter()
                                .find(|(w, _)| w == name)
                                .map(|(_, entries)| entries.as_slice()),
                            next: 0,
                        });
                        pops.push(0);
                        streams.len() as u32 - 1
                    });
                    pops[s as usize] += n;
                    s
                })
                .collect();
            hint_streams.extend(
                ids.into_iter()
                    .map(|s| if s == NO_MARK { s } else { global[s as usize] }),
            );
        }
        // A stream one hint pops, with enough entries, may be a loop's, one entry an iteration.
        for list in &mut lists {
            let (hs, first, _) = *list;
            list.2 = hint_streams[first..first + hs.len()]
                .iter()
                .copied()
                .find(|&s| {
                    s != NO_MARK && pops[s as usize] == 1 && super::segments::may_be_loop(streams[s as usize].len())
                })
                .unwrap_or(NO_MARK);
        }
        let plan = Self {
            program,
            at,
            lists,
            streams: hint_streams,
            printing,
            tag: token_tag(),
        };
        (plan, streams)
    }

    /// The stream marked at `pc`, which has hints.
    #[inline(always)]
    pub(super) fn mark(&self, pc: u32) -> Option<u32> {
        let mark = self.lists[self.at[pc as usize] as usize - 1].2;
        (mark != NO_MARK).then_some(mark)
    }
}

/// Where a walk stops early, before the hints of a pc.
#[derive(Clone, Copy)]
pub(super) enum Stop {
    Never,
    /// At a marked pc whose stream has popped nothing yet.
    First,
    /// At `pc` once stream `stream` has popped `pops` entries.
    At {
        pc: u32,
        stream: u32,
        pops: usize,
    },
}

/// The interpreter's registers, hint cursors and output, which a walk advances.
pub(super) struct Run<'w> {
    pub(super) pc: u32,
    pub(super) fp: u32,
    pub(super) next_free: u32,
    pub(super) steps: usize,
    pub(super) streams: Vec<Stream<'w>>,
    /// Per-pc execution count, as an exponent of `g`.
    pub(super) bytecode_count: Vec<u32>,
    pub(super) rows: RowSet,
    /// The states written as tokens and not yet continued, by token: their output lanes.
    pub(super) chains: FastMap<u32, Lanes>,
    /// The next `KECCAK`'s hinted value, popped by its `KeccakFree` hint.
    pub(super) free_value: Option<[F128; 2]>,
    /// `DBG_PROF=1`: per-pc step counts.
    prof: Option<Vec<u64>>,
}

impl<'w> Run<'w> {
    /// A run from `pc`, `fp` and `next_free`, with fresh output.
    pub(super) fn new(pc: u32, fp: u32, next_free: u32, streams: Vec<Stream<'w>>, pcs: usize) -> Self {
        Self {
            pc,
            fp,
            next_free,
            steps: 0,
            streams,
            bytecode_count: vec![0; pcs],
            rows: RowSet::new(),
            chains: FastMap::default(),
            free_value: None,
            prof: None,
        }
    }
}

/// What the interpreter reads and writes: memory and the g-power table. The run's own ([`Mem`])
/// and a segment's (`segments::Segment`) differ in where a cell lives and what they record of it.
pub(super) trait Machine {
    /// Cover cell `idx`.
    fn ensure(&mut self, idx: usize);
    /// Whether `cell` is written, when a hint or an instruction decides on it.
    fn written(&mut self, cell: u32) -> bool;
    /// A hint's read, which writes nothing: what a hint computes is advice the
    /// instructions go on to check.
    fn get(&mut self, cell: u32) -> F128;
    /// An instruction's read: the word and the access count before it, which it advances.
    fn read(&mut self, cell: u32) -> (F128, u32);
    /// Write-once store, carried to every cell linked to this one.
    fn put(&mut self, cell: u32, v: F128) -> Result<(), ExecError>;
    /// Read the running access count and advance it.
    fn bump(&mut self, cell: u32) -> u32;
    /// `DEREF` in cell mode: the equality `m[a2] == m[a3]`.
    fn deref_cell(&mut self, a2: u32, a3: u32) -> Result<(), ExecError>;
    /// The counts read since the last call went to row `row` of `table`.
    #[inline(always)]
    fn row(&mut self, _table: Table, _row: usize) {}
    /// The instruction and the hint about to run, for a conflict's report.
    #[inline(always)]
    fn at_pc(&mut self, _pc: u32) {}
    #[inline(always)]
    fn hint(&mut self, _hint: Option<&'static str>) {}
    /// Whether the walk has to stop: a segment met what it cannot run alone.
    #[inline(always)]
    fn abandoned(&self) -> bool {
        false
    }
    fn g_note(&mut self, k: usize);
    fn g_grow(&mut self, upto: usize);
    fn g_pow(&mut self, k: usize) -> F64;
    /// The discrete log of `x`, if it is a g-power below `bound` (at most `MAX_INDEX`).
    fn g_log_below(&mut self, x: F64, bound: usize) -> Option<u32>;

    /// The discrete log of `x`, if it is a g-power below `MAX_CELLS`: an address or a count.
    #[inline(always)]
    fn g_log(&mut self, x: F64) -> Option<u32> {
        self.g_log_below(x, MAX_CELLS as usize)
    }
    /// An instruction's write: `put`, then the access count before it, which it advances.
    #[inline(always)]
    fn put_counted(&mut self, cell: u32, v: F128) -> Result<u32, ExecError> {
        self.put(cell, v)?;
        Ok(self.bump(cell))
    }
}

/// The memory's pages, grown as the run reaches them, and the g-power table. Every method on
/// the hot path is `#[inline(always)]`: they sit in the interpreter's opcode loop.
pub(super) struct Mem<'a> {
    pages: Vec<Box<[Cell; PAGE]>>,
    /// One past the highest cell accessed or reserved: every cell below it is
    /// in a page.
    pub(super) used: usize,
    /// The highest access count any cell reached.
    pub(super) counts: u32,
    /// The cells a `DEREF` linked each cell to.
    pub(super) links: FastMap<u32, Vec<u32>>,
    /// Cells an instruction read before anything wrote them.
    unwritten_reads: Vec<u32>,
    /// To name where a conflict happened.
    program: &'a Program,
    /// The pc of the currently executing instruction, and the name of the
    /// computed-advice hint if the write comes from one, so a write-once
    /// conflict can report where it happened. Plain fields rather than
    /// thread-locals: this is written on every step, and a thread-local
    /// costs a lazy-init check each time.
    dbg_pc: u32,
    dbg_hint: Option<&'static str>,
    pub(super) g: GPow,
    /// The high limb of a token while the run lasts ([`token_tag`]).
    tag: u64,
}

impl Mem<'_> {
    #[cold]
    #[inline(never)]
    fn grow(&mut self, idx: usize) {
        self.used = idx + 1;
        self.reserve(idx);
    }
    /// Pages up to the one holding cell `upto`, leaving `used` alone.
    pub(super) fn reserve(&mut self, upto: usize) {
        while self.pages.len() <= upto >> PAGE_LOG {
            // SAFETY: all zero is a valid `Cell`, the unwritten one.
            self.pages
                .push(unsafe { Box::<[Cell; PAGE]>::new_zeroed().assume_init() });
        }
    }
    /// The pages, for the segments to write their own cells into.
    pub(super) fn page_ptrs(&mut self) -> Vec<parallel::SendPtr<Cell>> {
        self.pages
            .iter_mut()
            .map(|p| parallel::SendPtr(p.as_mut_ptr()))
            .collect()
    }
    /// Cell `c`, covered first.
    #[inline(always)]
    pub(super) fn at(&mut self, c: u32) -> &mut Cell {
        let c = c as usize;
        self.ensure(c);
        &mut self.pages[c >> PAGE_LOG][c & (PAGE - 1)]
    }
    #[inline(always)]
    fn covered(&self, c: u32) -> Option<&Cell> {
        let c = c as usize;
        (c < self.used).then(|| &self.pages[c >> PAGE_LOG][c & (PAGE - 1)])
    }
    /// Cell `c` as a hint sees it.
    #[inline(always)]
    pub(super) fn cell(&self, c: u32) -> Cell {
        self.covered(c).copied().unwrap_or(Cell::UNWRITTEN)
    }
    #[inline(always)]
    pub(super) fn is_written(&self, cell: u32) -> bool {
        self.covered(cell).is_some_and(|c| c.state == State::Written)
    }
    #[inline(always)]
    fn word(&self, cell: u32) -> F128 {
        self.covered(cell).map_or(F128::ZERO, |c| c.word)
    }
    // `put` on one cell; whether it was linked.
    #[inline(always)]
    fn store(&mut self, cell: u32, v: F128) -> Result<bool, ExecError> {
        let c = self.at(cell);
        let s = c.state;
        if s == State::Written && c.word != v {
            return Err(self.conflict(cell, v));
        }
        c.word = v;
        c.state = State::Written;
        Ok(s == State::Linked)
    }
    #[cold]
    fn spread(&mut self, cell: u32, v: F128) -> Result<(), ExecError> {
        let mut todo = vec![cell];
        while let Some(c) = todo.pop() {
            for p in self.links.remove(&c).unwrap_or_default() {
                if self.store(p, v)? {
                    todo.push(p);
                }
            }
        }
        Ok(())
    }
    fn link(&mut self, a: u32, b: u32) {
        for (x, y) in [(a, b), (b, a)] {
            let c = self.at(x);
            if c.state == State::Unwritten {
                c.state = State::Linked;
            }
            self.links.entry(x).or_default().push(y);
        }
    }
    #[cold]
    fn conflict(&self, cell: u32, v: F128) -> ExecError {
        let had = self.word(cell);
        let fault = if had.c1 == self.tag || v.c1 == self.tag {
            Fault::TokenAsData { cell }
        } else {
            Fault::Conflict {
                cell,
                had,
                new: v,
                hint: self.dbg_hint,
            }
        };
        ExecError::new(self.program, self.dbg_pc, fault)
    }
}

impl Machine for Mem<'_> {
    // All accessed cells satisfy cell < next_free after their frame's allocation, so
    // this only ever extends.
    #[inline(always)]
    fn ensure(&mut self, idx: usize) {
        if idx >= self.used {
            self.grow(idx);
        }
    }
    #[inline(always)]
    fn written(&mut self, cell: u32) -> bool {
        self.is_written(cell)
    }
    #[inline(always)]
    fn get(&mut self, cell: u32) -> F128 {
        self.word(cell)
    }
    // An unwritten cell reads as ZERO, which is then written there: the row is filled from
    // the final image, which has to agree.
    #[inline(always)]
    fn read(&mut self, cell: u32) -> (F128, u32) {
        let c = self.at(cell);
        let (word, count, fresh) = (c.word, c.count, c.state != State::Written);
        c.state = State::Written;
        c.count = count + 1;
        self.counts = self.counts.max(count + 1);
        if fresh {
            self.unwritten_reads.push(cell);
        }
        (word, count)
    }
    #[inline(always)]
    fn put(&mut self, cell: u32, v: F128) -> Result<(), ExecError> {
        if self.store(cell, v)? {
            self.spread(cell, v)?;
        }
        Ok(())
    }
    // The column's `×g`, on the exponent. A run makes fewer than `2^32` accesses in all, so
    // it cannot wrap.
    #[inline(always)]
    fn bump(&mut self, cell: u32) -> u32 {
        let c = self.at(cell);
        let count = c.count;
        c.count = count + 1;
        self.counts = self.counts.max(count + 1);
        count
    }
    // Carry a written side to the other (`put` checks it when both are), or link two
    // unwritten sides until either is written. A range-check touch may leave both
    // unwritten for good: only the validity of `a2` matters there.
    #[inline(always)]
    fn deref_cell(&mut self, a2: u32, a3: u32) -> Result<(), ExecError> {
        if self.is_written(a2) {
            self.put(a3, self.word(a2))
        } else if self.is_written(a3) {
            self.put(a2, self.word(a3))
        } else {
            self.link(a2, a3);
            Ok(())
        }
    }
    #[inline(always)]
    fn at_pc(&mut self, pc: u32) {
        self.dbg_pc = pc;
    }
    #[inline(always)]
    fn hint(&mut self, hint: Option<&'static str>) {
        self.dbg_hint = hint;
    }
    #[inline(always)]
    fn g_note(&mut self, k: usize) {
        self.g.note(k);
    }
    #[inline(always)]
    fn g_grow(&mut self, upto: usize) {
        self.g.grow_to(upto);
    }
    #[inline(always)]
    fn g_pow(&mut self, k: usize) -> F64 {
        self.g.pow(k)
    }
    #[inline(always)]
    fn g_log_below(&mut self, x: F64, bound: usize) -> Option<u32> {
        self.g.log_below(x, bound)
    }
}

// The cell a heap run starts at: read the pointer back out of memory and
// invert it. Shared by every hint that writes through one.
fn heap_base<M: Machine>(m: &mut M, cell: u32, what: &'static str) -> Result<u32, Fault> {
    let p = in_k(what, m.get(cell))?;
    m.g_log(p).ok_or(Fault::NotAGPower { what, value: p })
}

// The cell `base + offset`, if it lies in the address space.
fn cell_at(base: u32, offset: u32) -> Result<u32, Fault> {
    run_at(base, offset, 1)
}

// The first of the `len` cells from `base + offset`, if they lie in the address space.
fn run_at(base: u32, offset: u32, len: u32) -> Result<u32, Fault> {
    let start = u64::from(base) + u64::from(offset);
    if start + u64::from(len) <= u64::from(MAX_CELLS) {
        Ok(start as u32)
    } else {
        Err(Fault::OutOfMemory)
    }
}

// Where a computed-advice bit buffer of `len` cells starts: a frame run needs
// no lookup at all, which is the point of having one.
fn bits_base<M: Machine>(m: &mut M, fp: u32, dest: BitsDest, len: u32, what: &'static str) -> Result<u32, Fault> {
    match dest {
        BitsDest::Stack(base) => run_at(fp, base, len),
        BitsDest::Heap(ptr) => run_at(heap_base(m, cell_at(fp, ptr)?, what)?, 0, len),
    }
}

/// Run the program in write-once *fill* mode to produce its [`Execution`]:
/// the final memory image and the step count, or why it has none. The public
/// input seeds the first two memory cells `m[0], m[1]` (§sec:e2e-pi), and `witness`
/// names the streams of the program's `hint_witness` calls, each with one entry per
/// call, in the order they are popped, and no two with one name. It may dispatch on the
/// pool, so a pool task never calls it.
pub fn execute(
    program: &Program,
    witness: &[(String, Vec<Vec<F128>>)],
    public_input: [F128; 2],
) -> Result<Execution, ExecError> {
    execute_with(program, witness, public_input, &mut |_: &Lanes| {})
}

/// [`execute`], handing `keccak_step` the lanes each `KECCAK` row reads, in row order. A loop that pops a witness stream once per iteration may run as parallel
/// segments ([`super::segments`]); the result is the serial run's either way.
pub(crate) fn execute_with(
    program: &Program,
    witness: &[(String, Vec<Vec<F128>>)],
    public_input: [F128; 2],
    keccak_step: &mut dyn Steps,
) -> Result<Execution, ExecError> {
    execute_as(program, witness, public_input, keccak_step, true)
}

/// [`execute_with`], with segments or without: what a test compares.
pub(super) fn execute_as(
    program: &Program,
    witness: &[(String, Vec<Vec<F128>>)],
    public_input: [F128; 2],
    keccak_step: &mut dyn Steps,
    segments: bool,
) -> Result<Execution, ExecError> {
    let handed = match execute_once(program, witness, public_input, keccak_step, segments)? {
        Ok(e) => return Ok(e),
        Err(handed) => handed,
    };
    // A segment's check failed: run again serially, handing on only the steps the first run did not.
    let mut seen = 0;
    let rerun = execute_once(
        program,
        witness,
        public_input,
        &mut |lanes: &Lanes| {
            seen += 1;
            if seen > handed {
                keccak_step.step(lanes)
            }
        },
        false,
    )?;
    Ok(rerun.expect("a serial run has no segment to fail"))
}

/// One run, or the `KECCAK` steps it handed on before a segment's check failed.
fn execute_once(
    program: &Program,
    witness: &[(String, Vec<Vec<F128>>)],
    public_input: [F128; 2],
    keccak_step: &mut dyn Steps,
    segments: bool,
) -> Result<Result<Execution, usize>, ExecError> {
    if program.main_frame >= MAX_CELLS {
        return Err(ExecError::new(program, 0, Fault::OutOfMemory));
    }
    if let Some(i) = (1..witness.len()).find(|&i| witness[..i].iter().any(|(name, _)| *name == witness[i].0)) {
        let fault = Fault::Witness(format!("witness stream `{}` given twice", witness[i].0));
        return Err(ExecError::new(program, 0, fault));
    }

    // The write-once data memory, each cell's access count and write state with its word,
    // and g^j, covering the pcs and return targets and the main frame, then grown by each
    // reservation and each lookup past it, with its reverse index g^j ↦ j.
    let n0 = program.main_frame.max(2) as usize;
    let (plan, streams) = Plan::new(program, witness);
    let mut m = Mem {
        pages: Vec::new(),
        used: 0,
        counts: 0,
        links: FastMap::default(),
        unwritten_reads: Vec::new(),
        program,
        dbg_pc: 0,
        dbg_hint: None,
        g: GPow::new((program.prog.len() + 2).max(program.main_frame as usize)),
        tag: plan.tag,
    };
    m.ensure(n0 - 1);
    // Seed the public input into m[0], m[1] (addresses g^0, g^1, §sec:e2e-pi).
    m.put(0, public_input[0])?;
    m.put(1, public_input[1])?;

    let mut run = Run::new(0, 0, program.main_frame, streams, program.prog.len());
    // `DBG_PROF=1`: per-pc step counts, printed as a per-function cycle
    // profile after the run (needs `fn_ranges`, i.e. a compiled program).
    run.prof = std::env::var("DBG_PROF")
        .is_ok()
        .then(|| vec![0u64; program.prog.len()]);
    // A profile and a print see every step in serial order.
    if segments && run.prof.is_none() && !plan.printing {
        if !super::segments::run(&plan, &mut m, &mut run, keccak_step)? {
            return Ok(Err(run.rows.keccak.len()));
        }
    } else {
        walk(&plan, &mut m, &mut run, keccak_step, Stop::Never)?;
    }
    let Run {
        steps,
        bytecode_count,
        rows,
        prof,
        ..
    } = run;

    if let Some(p) = &prof {
        let mut rows: Vec<(String, u64)> = program
            .fn_ranges
            .iter()
            .map(|(name, entry, len)| {
                let total: u64 = p[*entry as usize..(*entry + *len) as usize].iter().sum();
                (name.clone(), total)
            })
            .collect();
        rows.sort_by_key(|(_, c)| std::cmp::Reverse(*c));
        // `DBG_PROF_DUMP=path`: also write the raw per-pc counts plus the
        // function table, so an offline pass can attribute the straight-line
        // cycles of one big function to its source regions (the call sites of
        // the lowered `for` helpers are the landmarks).
        if let Ok(path) = std::env::var("DBG_PROF_DUMP") {
            let mut out = format!("# steps {steps}\n");
            for (name, entry, len) in &program.fn_ranges {
                out += &format!("F {name} {entry} {len}\n");
            }
            for (pc, c) in p.iter().enumerate() {
                if *c > 0 {
                    out += &format!("{pc} {c}\n");
                }
            }
            let path = if std::path::Path::new(&path).exists() {
                format!("{path}.{}", std::process::id())
            } else {
                path
            };
            std::fs::write(&path, out).expect("write DBG_PROF_DUMP");
            eprintln!("== DBG_PROF: per-pc counts written to {path}");
        }
        eprintln!("== DBG_PROF: cycles by function ({} total) ==", pretty_integer(steps));
        for (name, c) in rows.iter().filter(|(_, c)| *c > 0) {
            eprintln!(
                "  {:>13}  {:>7}%  {name}",
                pretty_integer(c),
                pretty_f64(100.0 * *c as f64 / steps as f64)
            );
        }
    }

    let counts = bytecode_count.iter().copied().max().unwrap_or(0).max(m.counts) as usize + 1;
    let trace = Trace::new(rows, bytecode_count, counts);
    // The memory announced: the least power of two covering every cell the run touched
    // (the boundary tables read a dense image).
    let mem_used = m.used;
    let cells = mem_used.next_power_of_two();
    let mut execution = Execution {
        mem: Memory {
            pages: m.pages,
            len: cells,
        },
        cycles: steps,
        mem_used,
        unconstrained_reads: m.unwritten_reads,
        trace,
    };
    keccak_order(&mut execution.trace, &mut execution.mem, plan.tag);
    Ok(Ok(execution))
}

/// The interpreter loop: run from `r`'s registers until the program halts (`Ok(false)`) or
/// reaches `stop` (`Ok(true)`). A segment's machine that gives up ends it with an error.
pub(super) fn walk<M: Machine>(
    plan: &Plan<'_>,
    m: &mut M,
    r: &mut Run<'_>,
    keccak_step: &mut dyn Steps,
    stop: Stop,
) -> Result<bool, ExecError> {
    let program = plan.program;
    let ending_pc = (program.prog.len() - 1) as u32; // last bytecode slot, g^{B-1}
    // The loop runs on locals, which stay in registers, and hands them back when it stops.
    let (mut pc, mut fp, mut next_free, mut steps) = (r.pc, r.fp, r.next_free, r.steps);
    let (mut streams, mut bytecode_count, mut prof) =
        (take(&mut r.streams), take(&mut r.bytecode_count), r.prof.take());
    let (mut chains, mut free_value) = (take(&mut r.chains), r.free_value.take());
    let tag = plan.tag;
    // A word read as data: a token, of high limb `tag`, is refused.
    let data = |cell: u32, v: F128| {
        if v.c1 == tag {
            return Err(Fault::TokenAsData { cell });
        }
        Ok(v)
    };
    let RowSet {
        mut xor,
        mut mul,
        mut set,
        mut deref,
        mut jump,
        mut keccak,
    } = std::mem::replace(&mut r.rows, RowSet::new());
    let stopped = loop {
        if pc >= ending_pc {
            // The machine halts in the final STATE `(g^{B-1}, g^0)`, the one the state bus
            // pulls as its boundary (doc/leanvm sec:state).
            if fp == 0 && pc == ending_pc {
                break false;
            }
            if pc > ending_pc {
                // The last slot ran in another frame and fell through to `g^B`, no address.
                return Err(ExecError::new(program, ending_pc, Fault::HaltOutsideMain { fp }));
            }
        }
        if plan.at[pc as usize] != 0 {
            let reached = match stop {
                Stop::Never => false,
                Stop::First => plan.mark(pc).is_some_and(|s| streams[s as usize].next == 0),
                Stop::At { pc: at, stream, pops } => pc == at && streams[stream as usize].next == pops,
            };
            if reached {
                break true;
            }
        }
        if steps >= MAX_STEPS || m.abandoned() {
            return Err(ExecError::new(program, pc, Fault::StepLimit));
        }
        m.at_pc(pc);
        let fail = move |fault| ExecError::new(program, pc, fault);
        let at = move |base, offset| cell_at(base, offset).map_err(fail);
        let run = move |base, offset, len| run_at(base, offset, len).map_err(fail);
        if let Some(p) = prof.as_mut() {
            p[pc as usize] += 1;
        }

        // Apply the hints scheduled before this instruction.
        if plan.at[pc as usize] != 0 {
            let (hs, first, _) = plan.lists[plan.at[pc as usize] as usize - 1];
            for (h, &stream) in hs.iter().zip(&plan.streams[first..]) {
                m.hint(Some(match h {
                    RHint::FrameAddress { .. } => "FrameAddress",
                    RHint::AllocFrames { .. } => "AllocFrames",
                    RHint::Alloc { .. } => "Alloc",
                    RHint::AllocDyn { .. } => "AllocDyn",
                    RHint::AllocArm { .. } => "AllocArm",
                    RHint::CellAddress { .. } => "CellAddress",
                    RHint::WitnessStack { .. } => "WitnessStack",
                    RHint::WitnessHeap { .. } => "WitnessHeap",
                    RHint::Log2Ceil { .. } => "Log2Ceil",
                    RHint::BitDecompose { .. } => "BitDecompose",
                    RHint::BitDecomposeExp { .. } => "BitDecomposeExp",
                    RHint::DigitDecomposeExp { .. } => "DigitDecomposeExp",
                    RHint::WindowsExp { .. } => "WindowsExp",
                    RHint::FieldLimbs { .. } => "FieldLimbs",
                    RHint::Inverse { .. } => "Inverse",
                    RHint::Print { .. } => "Print",
                    RHint::KeccakFree { .. } => "KeccakFree",
                }));
                match h {
                    RHint::FrameAddress { offset } => {
                        m.g_note(at(fp, *offset)? as usize);
                    }
                    RHint::CellAddress { ptr, cell } => {
                        let cell = at(fp, *cell)? as usize;
                        m.g_grow(cell);
                        let address = m.g_pow(cell);
                        m.put(at(fp, *ptr)?, F128::from(address))?;
                    }
                    // A fresh region: write its base `g^{next_free}` into the
                    // pointer cell (once) and reserve `size` cells, the last below
                    // `MAX_CELLS`. `AllocDyn` and `AllocArm` read the size from a cell
                    // at runtime.
                    RHint::Alloc { .. }
                    | RHint::AllocDyn { .. }
                    | RHint::AllocFrames { .. }
                    | RHint::AllocArm { .. } => {
                        let dyn_size = |m: &mut M, size: u32| {
                            let sz = in_k("HeapBuf size", m.get(at(fp, size)?)).map_err(fail)?;
                            m.g_log(sz).ok_or_else(|| {
                                fail(Fault::NotAGPower {
                                    what: "HeapBuf size",
                                    value: sz,
                                })
                            })
                        };
                        let (ptr, size) = match *h {
                            RHint::Alloc { ptr, size } => (ptr, size),
                            RHint::AllocFrames {
                                ptr,
                                size,
                                end,
                                start_inverse,
                                tail,
                            } => {
                                let span =
                                    in_k("loop bound", m.get(at(fp, end)?)).map_err(fail)? * F64(start_inverse.0);
                                if span.is_zero() {
                                    return Err(fail(Fault::NotAGPower {
                                        what: "loop bound",
                                        value: span,
                                    }));
                                }
                                let n = m.g_log(span).ok_or_else(|| {
                                    fail(Fault::NotAGPower {
                                        what: "loop bound",
                                        value: span,
                                    })
                                })?;
                                let cells = size.checked_mul(n).and_then(|frames| frames.checked_add(tail));
                                (ptr, cells.ok_or_else(|| fail(Fault::OutOfMemory))?)
                            }
                            // A runtime size is carried in the exponent:
                            // the cell holds g^k, allocate k cells.
                            RHint::AllocDyn { ptr, size } => (ptr, dyn_size(m, size)?),
                            RHint::AllocArm { ptr, sel, ref sizes } => {
                                let x = in_k("dispatch selector", m.get(at(fp, sel)?)).map_err(fail)?;
                                let bad = || {
                                    fail(Fault::NotAGPower {
                                        what: "dispatch selector",
                                        value: x,
                                    })
                                };
                                let k = m.g_log(x).ok_or_else(bad)?;
                                (ptr, *sizes.get(k as usize).ok_or_else(bad)?)
                            }
                            _ => unreachable!(),
                        };
                        let cell = at(fp, ptr)?;
                        let base = next_free;
                        next_free = run_at(base, size, 0).map_err(fail)?;
                        m.g_grow(next_free as usize);
                        // The base is about to become a pointer in memory.
                        m.g_note(base as usize);
                        if next_free > base {
                            m.ensure(next_free as usize - 1);
                        }
                        let p = m.g_pow(base as usize);
                        m.put(cell, F128::from(p))?;
                    }
                    RHint::Print { label, cell } => {
                        let c = at(fp, *cell)?;
                        if m.written(c) {
                            let v = m.get(c);
                            // Small integers and small g-powers overlap (8 = x^3
                            // = g^3): show every reading that applies. Only a
                            // K-valued word (extension limb 0) can be a g-power. Read
                            // without growing the address table.
                            let k = v.as_base().and_then(|lo| bounded_dlog(lo, MAX_INDEX.ilog2()));
                            let small = v.as_base().is_some_and(|lo| lo.0 < 1 << 32);
                            match (k, small) {
                                (Some(k), true) => {
                                    eprintln!("[print] {label} = {} (g^{})", pretty_integer(v.c0), pretty_integer(k))
                                }
                                (Some(k), false) => {
                                    eprintln!("[print] {label} = g^{}", pretty_integer(k))
                                }
                                (None, true) => {
                                    eprintln!("[print] {label} = {}", pretty_integer(v.c0))
                                }
                                (None, false) => {
                                    eprintln!("[print] {label} = {:#x}:{:#x}", v.c1, v.c0)
                                }
                            }
                        } else {
                            eprintln!("[print] {label} = <unwritten>");
                        }
                    }
                    RHint::KeccakFree { .. } => {
                        let values = streams[stream as usize].pop(2).map_err(fail)?;
                        free_value = Some([values[0], values[1]]);
                    }
                    RHint::WitnessStack { base, len, .. } => {
                        let base = run(fp, *base, *len)?;
                        let values = streams[stream as usize].pop(*len).map_err(fail)?;
                        for (k, &value) in values.iter().enumerate() {
                            m.put(base + k as u32, value)?;
                        }
                    }
                    RHint::WitnessHeap { ptr, lo, len, .. } => {
                        let heap = heap_base(m, at(fp, *ptr)?, "hint_witness heap pointer").map_err(fail)?;
                        let b = run(heap, *lo, *len)?;
                        let values = streams[stream as usize].pop(*len).map_err(fail)?;
                        for (k, &value) in values.iter().enumerate() {
                            m.put(b + k as u32, value)?;
                        }
                    }
                    RHint::Log2Ceil {
                        bits,
                        dst,
                        nbits,
                        floor,
                    } => {
                        let b = bits_base(m, fp, *bits, *nbits, "log2_ceil pointer").map_err(fail)?;
                        let mut word: u128 = 0;
                        for j in 0..*nbits {
                            if !m.get(b + j).is_zero() {
                                word |= 1u128 << j;
                            }
                        }
                        let cl = if word <= 1 {
                            0
                        } else {
                            u128::BITS - (word - 1).leading_zeros()
                        };
                        let mu = cl.max(*floor);
                        m.put(at(fp, *dst)?, F128::from(primitives::field::g_pow(mu as usize)))?;
                    }
                    RHint::BitDecompose { value, bits, nbits } => {
                        assert!(*nbits <= 128, "a machine word has 128 bits");
                        let v = u128::from(m.get(at(fp, *value)?));
                        let bb = bits_base(m, fp, *bits, *nbits, "decompose pointer").map_err(fail)?;
                        for j in 0..*nbits {
                            m.put(bb + j, F128::from((v >> j) & 1))?;
                        }
                    }
                    RHint::BitDecomposeExp { value, bits, nbits } => {
                        const WHAT: &str = "hint_decompose_bits_exponent value";
                        let x = in_k(WHAT, m.get(at(fp, *value)?)).map_err(fail)?;
                        let n =
                            bounded_dlog(x, *nbits).ok_or_else(|| fail(Fault::NotAGPower { what: WHAT, value: x }))?;
                        let bb =
                            bits_base(m, fp, *bits, *nbits, "hint_decompose_bits_exponent pointer").map_err(fail)?;
                        for j in 0..*nbits {
                            let bit = ((n >> j) & 1) as u64;
                            m.put(bb + j, F128::new(bit, 0))?;
                        }
                    }
                    RHint::WindowsExp {
                        value,
                        dest,
                        at: offset,
                        start,
                        width,
                        count,
                    } => {
                        // In `u64`, where the sum cannot wrap back below the word's bits.
                        let end = u64::from(*start) + u64::from(*width) * u64::from(*count);
                        assert!(end <= 128, "a machine word has 128 bits");
                        let v = u128::from(m.get(at(fp, *value)?));
                        let bb =
                            bits_base(m, fp, *dest, offset.saturating_add(*count), "windows pointer").map_err(fail)?;
                        for i in 0..*count {
                            let mut n = 0usize;
                            for j in 0..*width {
                                n |= (((v >> (start + i * width + j)) & 1) as usize) << j;
                            }
                            m.put(bb + offset + i, F128::from(primitives::field::g_pow(n)))?;
                        }
                    }
                    RHint::DigitDecomposeExp {
                        value,
                        dst,
                        nbits,
                        ndigits,
                        digit_bits,
                        start,
                        start_cell,
                    } => {
                        const WHAT: &str = "hint_decompose_digits_exponent value";
                        let x = in_k(WHAT, m.get(at(fp, *value)?)).map_err(fail)?;
                        let n =
                            bounded_dlog(x, *nbits).ok_or_else(|| fail(Fault::NotAGPower { what: WHAT, value: x }))?;
                        let s = match start_cell {
                            None => *start,
                            Some(c) => {
                                const WHAT: &str = "hint_decompose_digits_exponent start";
                                let y = in_k(WHAT, m.get(at(fp, *c)?)).map_err(fail)?;
                                bounded_dlog(y, 7).ok_or_else(|| fail(Fault::NotAGPower { what: WHAT, value: y }))?
                                    as u32
                            }
                        };
                        let bb =
                            bits_base(m, fp, *dst, *ndigits, "hint_decompose_digits_exponent pointer").map_err(fail)?;
                        let mask = (1u128 << digit_bits) - 1;
                        for j in 0..*ndigits {
                            let from = u64::from(s) + u64::from(*digit_bits) * u64::from(j);
                            let d = if from >= 128 { 0 } else { (n >> from) & mask };
                            m.put(bb + j, F128::from(primitives::field::g_pow(d as usize)))?;
                        }
                    }
                    RHint::FieldLimbs { value, base, len } => {
                        assert!((1..=2).contains(len), "an F128 value has two K limbs");
                        let v = m.get(at(fp, *value)?);
                        let limbs = v.to_limbs();
                        let base = run(fp, *base, *len)?;
                        for j in 0..*len {
                            m.put(base + j, F128::new(limbs[j as usize], 0))?;
                        }
                    }
                    RHint::Inverse { value, dst } => {
                        let v = m.get(at(fp, *value)?);
                        m.put(at(fp, *dst)?, if v.is_zero() { F128::ZERO } else { v.inv() })?;
                    }
                }
                m.hint(None);
            }
        }
        // Cover the g-powers this step may index (g²·pc return target, g^fp).
        m.g_grow((pc as usize + 2).max(fp as usize));

        let bytecode_read = {
            let v = bytecode_count[pc as usize];
            bytecode_count[pc as usize] = v + 1;
            v
        };

        // Loaded once: the shared Xor/Mul arm needs the discriminant again,
        // and `Op` is wide enough that re-reading it costs a second load.
        let op = program.prog[pc as usize];
        match op {
            Op::Xor { a, b, c } | Op::Mul { a, b, c } => {
                let is_xor = matches!(op, Op::Xor { .. });
                let (aa, ab, ac) = (at(fp, a)?, at(fp, b)?, at(fp, c)?);
                // The row is the equality `m[c] = m[a] op m[b]` over write-once
                // memory. Normally the operands are known and the result is
                // computed forward; for a `MUL` whose result is already written
                // and exactly one of whose operands is not, the runner
                // back-solves that operand, which is what produces the
                // range-check complement `y = g^{k-1}·x^{-1}` from
                // `MUL x·y = g^{k-1}`, and the quotient of `a / b`, with no
                // dedicated hint.
                //
                // `XOR` deliberately does NOT deduce. Nothing asks it to (both
                // users are `MUL`), and an `XOR` into an already-written cell is
                // how `assert a == b` is spelled, so deducing there would define
                // the operand the assert exists to check instead of failing on it.
                if !is_xor && m.written(ac) {
                    let (ha, hb) = (m.written(aa), m.written(ab));
                    if ha ^ hb {
                        let vk = m.get(if ha { aa } else { ab });
                        if vk.is_zero() {
                            return Err(fail(Fault::BackSolveThroughZero));
                        }
                        let vc = m.get(ac);
                        m.put(if ha { ab } else { aa }, vc * vk.inv())?;
                    }
                }
                // Each access advances its cell's count, in flush order, so a cell two
                // operands alias still pairs each access with its own count.
                let (va, ra) = m.read(aa);
                let (vb, rb) = m.read(ab);
                let vc = if is_xor { va + vb } else { va * vb };
                // A token only rides a copy: the other operand the identity.
                let identity = if is_xor { F128::ZERO } else { F128::ONE };
                if va != identity && vb != identity {
                    for (cell, v) in [(aa, va), (ab, vb), (ac, vc)] {
                        data(cell, v).map_err(fail)?;
                    }
                }
                let rc = m.put_counted(ac, vc)?;
                let row = Xrow {
                    pc,
                    fp,
                    ra,
                    rb,
                    rc,
                    bytecode_read,
                };
                if is_xor {
                    m.row(Table::Xor, xor.len());
                    xor.push(row);
                } else {
                    m.row(Table::Mul, mul.len());
                    mul.push(row);
                }
                pc += 1;
            }
            Op::Set { o, k } => {
                let r = m.put_counted(at(fp, o)?, super::from_scalar(k))?;
                m.row(Table::Set, set.len());
                set.push(Srow {
                    pc,
                    fp,
                    r,
                    bytecode_read,
                });
                pc += 1;
            }
            Op::Deref { o1, o2, o3, mode } => {
                let a1 = at(fp, o1)?;
                let (p, r1) = m.read(a1);
                data(a1, p).map_err(fail)?;
                let p_addr = p.as_base().ok_or_else(|| fail(Fault::WildPointer { value: p }))?;
                // The AIR reads the cell at the product `p·g^o2`, so `p` need be no address:
                // the pointer's log when it has one in range (an allocation notes it), else
                // the product's.
                let a2 = match m.g_log(p_addr).map(|b| u64::from(b) + u64::from(o2)) {
                    Some(c) if c < u64::from(MAX_CELLS) => c as u32,
                    _ => m
                        .g_log(p_addr * F64::G.pow(u128::from(o2)))
                        .ok_or_else(|| fail(Fault::WildPointer { value: p }))?,
                };
                let a3 = at(fp, o3)?;
                match mode {
                    DerefMode::Cell => m.deref_cell(a2, a3)?,
                    DerefMode::Pc => {
                        // The return target and the frame base are stored as
                        // addresses, and JUMP reads them back.
                        m.g_note(pc as usize + 2);
                        let v = F128::from(m.g_pow(pc as usize + 2));
                        m.put(a2, v)?;
                    }
                    DerefMode::Fp => {
                        m.g_note(fp as usize);
                        let v = F128::from(m.g_pow(fp as usize));
                        m.put(a2, v)?;
                    }
                }
                let r2 = m.bump(a2);
                let r3 = m.bump(a3);
                m.row(Table::Deref, deref.len());
                deref.push(Drow {
                    pc,
                    fp,
                    r1,
                    r2,
                    r3,
                    bytecode_read,
                });
                pc += 1;
            }
            Op::Jump { oc, od, of } => {
                let (ac, ad, af) = (at(fp, oc)?, at(fp, od)?, at(fp, of)?);
                // All three cells are K-valued on EVERY row, taken or not: the
                // table commits one lane each and their memory flushes carry
                // literal zeros above it (§sec:tab-jump), which the bus would
                // otherwise not balance. A guest branches on g-powers; the one
                // idiom that once branched on a word, `assert a != b`, takes an
                // inverse hint instead (§sec:prog-div-ne).
                let mut read = |what, cell| {
                    let (v, count) = m.read(cell);
                    Ok::<_, Fault>((in_k(what, data(cell, v)?)?, count))
                };
                let (c, rc) = read("JUMP condition", ac).map_err(fail)?;
                let (d, rd) = read("JUMP target", ad).map_err(fail)?;
                let (f, rf) = read("JUMP fp", af).map_err(fail)?;
                // The is-nonzero witness `w = c⁻¹` is never used for control
                // flow, only recorded as a witness column, so it is not
                // computed here at all: `JumpTable::fill` batch-inverts every
                // row's condition at once (§the trace rows in `cpu::trace`).
                let taken = !c.is_zero();
                m.row(Table::Jump, jump.len());
                jump.push(Jrow {
                    pc,
                    fp,
                    rc,
                    rd,
                    rf,
                    bytecode_read,
                });
                if taken {
                    pc = m.g_log_below(d, program.prog.len()).ok_or_else(|| {
                        fail(Fault::NotAGPower {
                            what: "JUMP target",
                            value: d,
                        })
                    })?;
                    fp = m.g_log(f).ok_or_else(|| {
                        fail(Fault::NotAGPower {
                            what: "JUMP fp",
                            value: f,
                        })
                    })?;
                } else {
                    pc += 1;
                }
            }
            Op::Keccak { .. } => {
                use super::trace::NO_TOKEN;
                use crate::keccak::ROW_CELLS;
                let k = crate::tables::KeccakOp::of(&op);
                let fl = k.flags;
                let bad = |cell| fail(Fault::KeccakInput { cell });
                // The counts in flush order, so a cell two operands alias still pairs each access with its own count.
                // A cell not accessed keeps count 0.
                let mut r = [0; ROW_CELLS];
                let mut input = [F128::ZERO; isa::RATE_CELLS];
                let mut cells = [0u32; isa::RATE_CELLS];
                let unread = fl.unread();
                for (c, input) in input.iter_mut().enumerate() {
                    // A port a flag leaves unaccessed is not read.
                    if unread[c] {
                        continue;
                    }
                    let (offset, step) = k.cell_parts(c);
                    let cell = at(at(fp, offset)?, step)?;
                    cells[c] = cell;
                    let v;
                    (v, r[c]) = m.read(cell);
                    *input = data(cell, v).map_err(fail)?;
                }
                // The no-lane limb, before any flag changes the cells.
                let mut fill = [0u64; 2];
                if fl.in_odd {
                    fill[0] = input[0].c0;
                } else {
                    fill[0] = input[isa::RATE_CELLS - 1].c1;
                }
                let mem2_hi = input[2].c1;
                input[2].c1 ^= k.imm;
                let mut lanes = crate::keccak::state_of_cells(fl.in_odd, |c| input[c]);
                // An address word is its lane read big endian.
                if fl.kp {
                    lanes[3] = input[2].c0.swap_bytes();
                }
                if let Some(sh) = fl.shift {
                    lanes[4] = (F64(mem2_hi ^ k.imm) * SHIFT_SCALES[sh as usize]).0.swap_bytes();
                }
                // A hinted value is 18 bytes, an encoding's counter 4.
                let fv = if fl.free() {
                    let entry = free_value
                        .take()
                        .ok_or_else(|| fail(Fault::Witness("a KECCAK with no hinted value".into())))?;
                    let bytes = if fl.enc { 4 } else { 18 };
                    let value = crate::keccak::hinted_value(entry, bytes).ok_or_else(|| {
                        fail(Fault::Witness(format!(
                            "a KECCAK's hinted value sets a bit past its {bytes} bytes"
                        )))
                    })?;
                    Some(value)
                } else {
                    None
                };
                let mut tok_in = NO_TOKEN;
                let mut prev = None;
                if fl.linked() {
                    let cell = at(fp, k.tok())?;
                    let (token, count) = m.read(cell);
                    r[isa::RATE_CELLS] = count;
                    let tok = (token.c1 == tag).then(|| u32::try_from(token.c0).ok()).flatten();
                    let state =
                        (tok.and_then(|tok| chains.remove(&tok))).ok_or_else(|| fail(Fault::NotAToken { cell }))?;
                    tok_in = token.c0 as u32;
                    prev = Some(state);
                }
                let words = |state: &[u64; primitives::hash::STATE_LANES]| verifier::keccak::output_words(state);
                if fl.cont {
                    crate::keccak::continue_state(&mut lanes, prev.as_ref().expect("a continued row is linked"));
                }
                let low16 = |w: u64| w & 0xffff;
                if fl.chain || fl.node_l {
                    let p = words(prev.as_ref().expect("linked"));
                    lanes[5] ^= p[0];
                    lanes[6] ^= p[1];
                    if fl.chain {
                        lanes[7] ^= p[primitives::hash::STATE_LANES];
                        if fl.enc {
                            // The counter's bits must be free in the cell.
                            if lanes[7] >> 16 & 0xffff_ffff != 0 {
                                return Err(bad(cells[4]));
                            }
                            lanes[7] |= fv.expect("free")[0] << 16;
                        }
                    } else {
                        let sib = fv.expect("free");
                        let w = |s: isize| verifier::keccak::value_window(&sib, s);
                        // Lane 7: the current child's last two bytes, then the sibling's first six.
                        lanes[7] = p[primitives::hash::STATE_LANES] | w(-2);
                        lanes[8] = w(6);
                        if input[5].c0 & 0xffff_ffff != 0 {
                            return Err(bad(cells[5]));
                        }
                        lanes[9] = input[5].c0 ^ w(14);
                    }
                }
                if fl.start {
                    let v = fv.expect("free");
                    if low16(lanes[7]) != 0 {
                        return Err(bad(cells[4]));
                    }
                    lanes[5] = v[0];
                    lanes[6] = v[1];
                    lanes[7] |= v[2];
                }
                if fl.node_r {
                    let p = words(prev.as_ref().expect("linked"));
                    let v = fv.expect("free");
                    lanes[5] = v[0];
                    lanes[6] = v[1];
                    let rest = lanes[7] ^ p[verifier::keccak::window_word(-2)];
                    if low16(rest) != 0 {
                        return Err(bad(cells[4]));
                    }
                    lanes[7] = rest | v[2];
                    lanes[8] ^= p[verifier::keccak::window_word(6)];
                    lanes[9] ^= p[verifier::keccak::window_word(14)];
                }
                if fl.dig {
                    let v = fv.expect("free");
                    if low16(lanes[2]) != 0 {
                        return Err(bad(cells[1]));
                    }
                    lanes[0] = v[0];
                    lanes[1] = v[1];
                    lanes[2] |= v[2];
                }
                keccak_step.step(&lanes);
                primitives::hash::keccak_f(&mut lanes);
                let base = at(fp, k.out())?;
                // The written cells' counts follow the message cells' and the token read's.
                let writes = isa::RATE_CELLS + 1;
                if let Some(c) = fl.sw {
                    if input[0].c0 != 0 {
                        return Err(bad(cells[0]));
                    }
                    // The output's 18 bytes at byte 2c of the two cells, the others the cells' own.
                    let out = words(&lanes);
                    let (a, b) = (base, at(base, 1)?);
                    let (ca, cb) = (m.get(a), m.get(b));
                    let mut limbs = [ca.c0, ca.c1, cb.c0, cb.c1];
                    let o = 2 * (c as usize % 4);
                    let first = usize::from(c >= 4);
                    let mask = |lo: usize, hi: usize| -> u64 {
                        let bits = |b: usize| if b >= 8 { u64::MAX } else { (1u64 << (8 * b)) - 1 };
                        bits(hi) & !bits(lo)
                    };
                    let own = [
                        (out[verifier::keccak::window_word(-(o as isize))], mask(o, 8)),
                        (out[verifier::keccak::window_word(8 - o as isize)], u64::MAX),
                        (out[verifier::keccak::window_word(16 - o as isize)], mask(0, o + 2)),
                    ];
                    let fill_lo = limbs[first] & mask(0, o);
                    let fill_hi = limbs[first + 2] & mask(o + 2, 8);
                    fill = [limbs[if c >= 4 { 0 } else { 3 }], fill_lo | fill_hi];
                    for (j, (word, m_own)) in own.into_iter().enumerate() {
                        let l = &mut limbs[first + j];
                        *l = (*l & !m_own) | (word & m_own);
                    }
                    r[writes] = m.put_counted(a, F128::new(limbs[0], limbs[1]))?;
                    r[writes + 1] = m.put_counted(b, F128::new(limbs[2], limbs[3]))?;
                } else {
                    if fl.w0 {
                        r[writes] = m.put_counted(base, F128::new(lanes[0], lanes[1]))?;
                    }
                    if fl.w1 {
                        let second = if fl.trunc {
                            F128::new(lanes[verifier::keccak::PIECE_LANE] & 0xFFFF, 0)
                        } else {
                            F128::new(lanes[2], lanes[3])
                        };
                        r[writes + 1] = m.put_counted(at(base, 1)?, second)?;
                    }
                }
                let mut tok_out = NO_TOKEN;
                if fl.more {
                    let cell = at(base, 2)?;
                    if m.written(cell) {
                        return Err(fail(Fault::TokenCellWritten { cell }));
                    }
                    r[writes + 2] = m.put_counted(cell, F128::new(u64::from(cell), tag))?;
                    chains.insert(cell, lanes);
                    tok_out = cell;
                }
                m.row(Table::Keccak, keccak.len());
                keccak.push(Krow {
                    pc,
                    fp,
                    r,
                    bytecode_read,
                    tok_in,
                    tok_out,
                    fill,
                });
                pc += 1;
            }
        }
        steps += 1;
    };
    (r.pc, r.fp, r.next_free, r.steps) = (pc, fp, next_free, steps);
    (r.streams, r.bytecode_count, r.prof) = (streams, bytecode_count, prof);
    (r.chains, r.free_value) = (chains, free_value);
    r.rows = RowSet {
        xor,
        mul,
        set,
        deref,
        jump,
        keccak,
    };
    Ok(stopped)
}
