# The merge's `step`: plan and lemma list

Working notes for item 1.4 of the segment executor's proof: `step` of `dispatchSound_of_merges`
for `segMachine`. Delete this file when `DispatchSoundRel plan (segMachine plan) threads` is proved.

## The obligation

`Segments/Inv.lean` proves `mergeInv_start` and `mergeInv_fin`. What is left is

```lean
theorem mergeInv_step (A : Arms T) {plan threads v p n gs c m t g m'}
    (h : MergeInv plan threads v p n gs c m t) (hg : gs[c]? = some g)
    (hm : segMerge m g p (bound n segs (c + 1)) (Nat.beq (c + 1) segs) = some m') :
    ∃ t', Walk (execInterp plan) (p.stop (bound n segs (c + 1))) t (.ok (true, t')) ∧
      MergeInv plan threads v p n gs (c + 1) m' t'
-- segs := segmentCount n threads
```

and then `dispatchSoundRel_segMachine (A : Arms T) : DispatchSoundRel plan (segMachine plan) threads`
from `dispatchSound_of_merges` with `mergeInv_start`, `mergeInv_step` and `mergeInv_fin`, at
`T := GPow` (`Segments/GPowTable.lean`: every table class has an instance there).

From `MergeInv` (through `runSegs_get`): segment `c` walked from `segInit si p bs c` to
`(si', g)`, stopped at `p.stop (bs.getD (c + 1) 0)`, and `g` did not give up; `si` is the
dispatch's start `s0` changed only in earlier segments' cells, `s'` is `si'` changed only in later
ones'. From `hm`, every check of the merge held (seeds, next frame, `init ≤ count`, step limit,
the segment's end at `p.start b`) and the replay of the events from `m` succeeded.

## Why a plain lockstep against the merge does not work

The merge does not replay the segment's history in the segment's order. It installs the segment's
own cells as they are at the segment's *end* (they are in memory already, written in place), adds
the own cells' links, and only then replays the events on overlay cells. A `DEREF` link event
between an own cell and an overlay cell is replayed against the own cell's final state (written
by a later instruction, say), where serially it met the own cell unwritten and linked it. Both
orders end in the same memory, as classes of linked cells with one value each, but no prefix of
the merge's replay is a serial state. So the proof has two parts:

1. **Lockstep (segment ↔ serial).** The segment's walk is matched step by step by the serial walk
   from `t`, under a relation that says nothing about the merge (B). The segment's observations
   agree with the serial ones because of the merge's checks on the *events* (the `Unwritten`
   checks, the conflicts a replayed `put` would hit), which are replayed in the segment's order on
   overlay cells.
2. **Reordering (serial ↔ merge).** The serial memory at the segment's end and the merge's result
   are equal as classes (O): a batch of puts and links that succeeds in one order succeeds in every
   order and gives the same classes and values.

## Pieces

### A. `Segments/Simulate.lean`: one machine simulating another (Machine, in progress)

Relation-agnostic. `Esc` is an escape on the simulated machine `N` that every operation keeps
(here: the segment gave up, or its events are no longer a prefix of the final ones).

```lean
structure Simulates {M N} [Machine M] [Machine N] (Esc : N → Prop) (R : M → N → Prop) : Prop where
  esc : Preserves Esc
  ensure : ∀ m n c, R m n → Esc (Machine.ensure n c) ∨ R (Machine.ensure m c) (Machine.ensure n c)
  written : ∀ m n c b n', R m n → Machine.written n c = (b, n') →
    Esc n' ∨ ∃ m', Machine.written m c = (b, m') ∧ R m' n'
  get, read, bump, gPow, gLogBelow : -- the same shape, the result equal
  put, derefCell : ∀ m n … n', R m n → Machine.put n c v = .ok n' →
    Esc n' ∨ ∃ m', Machine.put m c v = .ok m' ∧ R m' n'
  row, gNote, gGrow : -- the shape of `ensure`
  abandoned : ∀ m n, R m n → Machine.abandoned m = false

theorem walkStepM_sim (hS : Simulates Esc R) (h : R m n)
    (hs : walkStepM plan ks n r = .ok (n', r', ks')) (hlim : d + r.steps < maxSteps) :
    Esc n' ∨ ∃ m', walkStepM plan (pre ++ ks) m (r.shift d b) = .ok (m', r'.shift d b, pre ++ ks') ∧
      R m' n'
-- Run.shift d b r: d more steps, bytecode counts b more (the serial run against a segment's)
```

The proof goes through the interpreter piece by piece (`runHintM_sim`, `runOpM_sim`, ...). The
current do-notation definitions make each piece a long case analysis; rewriting the generic
interpreter (`Execute/Machine.lean`) in a state monad over the machine, with `bind`, `op` and
`lift` combinators, makes both `Preserves` and `Simulates` one syntax-directed tactic. Decision
pending on whether to do that refactor (it changes `Machine.lean` and re-proves its bridges and
`Preserve.lean`).

### O. `Segments/Reorder.lean`: order-independence of puts and links (done)

Self-contained, on the statement's memory (`LeanVM.Prover.Exec.Mem`, `formal/Spec/Prover/Execute.lean`).

```lean
inductive MemOp | put (c : Nat) (v : E) | link (a b : Nat)
def MemOp.apply : MemOp → Exec.Mem → Except Exec.Fault Exec.Mem  -- `put`, `specDerefCell`
def applyAll (ops : List MemOp) (m : Exec.Mem) : Except Exec.Fault Exec.Mem :=
  ops.foldlM (fun m o ↦ o.apply m) m

def Exec.Mem.SameClass (m : Mem) (a b : Nat) : Prop := ∃ k, m.clsOf a = some k ∧ m.clsOf b = some k
def Exec.Mem.Equiv (m m' : Mem) : Prop :=
  (∀ c, m.get c = m'.get c) ∧ m.used = m'.used ∧
    ∀ a b, m.get a = none → m.get b = none → (m.SameClass a b ↔ m'.SameClass a b)
structure Exec.Mem.Good (m : Mem) : Prop where   -- `MemRel`'s `wf` and `above`
  wf : m.WF
  above : ∀ c, m.used ≤ c → m.get c = none ∧ m.clsOf c = none

theorem applyAll_perm (hm : m.Good) (hp : ops.Perm ops') (h : applyAll ops m = .ok m1) :
    ∃ m2, applyAll ops' m = .ok m2 ∧ m1.Equiv m2
theorem applyAll_congr (he : m.Equiv m') (hm : m.Good) (hm' : m'.Good)
    (h : applyAll ops m = .ok m1) : ∃ m2, applyAll ops m' = .ok m2 ∧ m1.Equiv m2
theorem applyAll_good (hm : m.Good) (h : applyAll ops m = .ok m1) : m1.Good
```

`m.WF` alone, as first stated, is too weak for `used`: a link from a written cell `a` covers only
the other cell (`put b`), so a cell can be written without being counted. With a class `{3, 9}`
without a value and `used = 0` (`WF` holds), `put 3 v; link 9 1` gives `used = 4` (cell 9 is
written by the put, and the link puts `v` in cell 1), and `link 9 1; put 3 v` gives `used = 10`.
`Good` adds `MemRel.above`, so `⟨h.wf, h.above⟩` from `MemRel h`. `Equiv` is an equivalence
(`Equiv.refl`, `symm`, `trans`).

The proof reads a memory as a record of what was done to it (`Reorder.Abs`: links as edges, writes
as values given to cells, `used`), which a batch extends the same way in every order. A memory
`Models` a record when each cell holds the value its component was given and two unwritten cells
share a class when they are one touched component; each operation keeps that, or fails exactly
when the record gives a component two values (`Models.step`).

### B. `Segments/SegSim.lean`: the lockstep relation (Machine, after A and O's statements)

Between the serial memory `u` and the segment's state `y` (memory with its own cells, and the
`Segment`), for the serial state `t` at the segment's first iteration and the final segment `g`:

- own cells: `u.cells k = y.mem.cells k` (own ranges are disjoint across segments:
  `ready_owns_disjoint`; no earlier link reaches an own cell: `unseenIsEmpty` and the earlier
  segments' foreign-cell rule);
- overlay cells: a written overlay cell is written serially with the same word; serial count =
  overlay count + `δ k`, where `δ k = t`'s count − the overlay's `init` (the merge's `delta`);
- a cell the segment saw not written (an `Unwritten` event) is not written serially, as long as the
  events so far are a prefix of `g`'s (the merge checks it in the segment's order);
- `used`: `u.used = max t.used y.seg.used`; counts; no unwritten read (a segment's read of an
  unwritten cell gives up);
- the serial links connect `t`'s classes and the segment's links; non-written cells hold word 0 on
  both sides;
- the tables: `Inv` of the serial table and of the shared one (`s0`), the segment's cache sound
  (`cache x = some k → g ^ k = x ∧ k < maxIndex`);
- `SegMem.Clean` (`MemInv.lean`) on the segment and `Mem.Clean` on `u`.

### C. Per-operation lemmas, `Segments/Sim/*.lean` (hand out after B)

Each: the `Simulates` field for `SegSim`.

| # | Module | Lemma | Operation (Rust) | Notes |
|---|---|---|---|---|
| C1 | `Sim/Ensure` | `sim_ensure` | `ensure` | `used` |
| C2 | `Sim/Observe` | `sim_written`, `sim_get` | `observe` (`segments.rs:572`) | `Unwritten` events; word 0 when not written |
| C3 | `Sim/Store` | `sim_put` | `store`, `spread`, `put` | serial spread through links the segment does not see |
| C4 | `Sim/Bump` | `sim_bump`, `sim_read` | `bump`, `read` | counts `count + δ` |
| C5 | `Sim/Link` | `sim_derefCell` | `link`, `deref_cell` | `Link` events; the next frame (`skip`) |
| C6 | `Sim/Row` | `sim_row` | `row` | memory unchanged |
| C7 | `Sim/GPow` | `sim_gNote`, `sim_gGrow`, `sim_gPow`, `sim_gLogBelow` | `g_*` | `LawfulSharedGPowTable` (`GPowTable.lean`), discrete logs unique below `2^64 - 1` (`Hints.gpow_inj`) |
| C8 | `Simulate` | `simulates_segSim` | all | assembles C1-C7 |

### D, E. The walk and the end

`segWalk_sim`: `walkStepM_sim` along the segment's walk to its stop; the serial walk reaches the
same stop (`reached` reads the pc and the cursors). `segSim_merge`: `SegSim` at the segment's end,
the merge's success and O give `MergeRel (c + 1)`.

## Facts to use

- Own ranges are disjoint across segments: `ready_owns_disjoint` (needs `Arms`), from the
  prediction's `reserved` test (`Prediction.owns_disjoint`). Seeds at or above `low` are own
  (`Prediction.seed_owned`); the next segment's first frame is the next segment's
  (`Prediction.next_owned`).
- `MemInv`: `Mem.Clean`, `SegMem.Clean`, `spread` is its unbounded loop.
- `Frame`: `segWalk_frame`, `runSegs_get`, `segInit_frame`.
- `GPowTable`: `LawfulSharedGPowTable`, and the instances for `GPow`.

## Traps

- `pres_step`-style macros, not `solve_by_elim`; never let `assumption` see
  `keccakWriteM … (keccakF1600 _)`.
- A pair match in an instance field (`(Machine.written s c).2`) does not reduce to
  `(s.observe c).2` by `rfl`: `show (match … ) …`, then `rcases s.observe c with ⟨x, s1⟩`.
- `segMerge` never sets the run's `pc`: the serial `pc` at each bound is `p.pc`, from `reached`.
