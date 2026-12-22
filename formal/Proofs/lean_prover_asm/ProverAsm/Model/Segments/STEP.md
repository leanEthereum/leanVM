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

### A. `Segments/Simulate.lean`: one machine simulating another (done)

Relation-agnostic, over the interpreter in the state monad (`Execute/Machine.lean`, `MachineM`).
`Esc` is an escape on the simulated machine `N` that every operation keeps (here: the segment
gave up, or its events are no longer a prefix of the final ones).

- `Simulates Esc R`: `esc : Preserves Esc`, and one field per `Machine` operation, in projection
  form (`(Machine.get m c).1 = (Machine.get n c).1 ∧ R (Machine.get m c).2 (Machine.get n c).2`,
  unless `Esc (Machine.get n c).2`; for `put` and `derefCell`, `Machine.put n c v = .ok n'` gives
  `Esc n'` or `∃ m', Machine.put m c v = .ok m' ∧ R m' n'`), and `abandoned : R m n →
  Machine.abandoned m = false`.
- `SimS Esc R Q x y`: `PresS Esc y` and the simulation of `y` by `x` with results related by `Q`.
- `walkStepM_sim (hS : Simulates Esc R) (h : R m n) (hs : walkStepM plan ks n r = .ok (n', r', ks'))
  (hlim : d + r.steps < maxSteps) : Esc n' ∨ ∃ m', walkStepM plan (pre ++ ks) m (r.shift d bc) =
  .ok (m', r'.shift d bc, pre ++ ks') ∧ R m' n'`, where `Run.shift d bc r` adds `d` steps and the
  bytecode counts `bc`.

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

### B. `Segments/SegSim.lean`: the lockstep relation (written)

`SegSim.lean` defines (namespace `ProverAsm.Model.Segments`):

- `MergeView E own ownEnd ownLinks`: what the proof takes from the merge's success: a record `record evs :
  Reorder.Abs` of the merge's memory after each prefix `evs` of the final events `E`, with `step`
  (an event adds its operation, `Event.op?`), `ok` (no cell given two values), `unwritten` (a cell an
  `unwritten` event saw has no value where the merge replays it), `ownEnd` (the own cells written at
  the segment's end hold their words from the start), `ownLinks` (the own cells' links at the end
  are connected from the start).
- `SegCtx T`: `t` (serial memory at the segment's first iteration), `E`, `own`, `ownEnd`,
  `ownLinks`, `view`, `shared` (the shared table).
- `SegEsc ctx y`: the segment gave up, its events are no longer a prefix of `ctx.E`, or `OwnOff`
  (an own cell written off `ownEnd`, or two own cells linked that end neither linked in
  `ownLinks` nor written with one word).
- `Sub s t` on records: every value of `s` is in `t`, and every link between touched cells is a
  connection of `t` or one value of `t` at both ends.
- `SegSim ctx u y`, between the serial memory `u : Mem T` and the segment `y : SegMem T`: own cells
  equal unless held linked (`ownEq`, `ownCount`); overlay cells written as the segment saw them
  (`overWritten`), serial count `t`'s plus the segment's accesses (`overCount`); untouched cells
  (`freshCount`, `freshWritten`); `unwrittenZero` (a non-own cell the segment sees not written holds
  `0`); `overMono`, `overKeys`; `used`; `counts` (`overMax`); `reads`; `spec` (a statement's
  memory `σ` with `MemRel u σ`, `Models σ s`, `Sub s (ctx.view.record events)`, the segment's links
  connected in `s`); `own`; `cleanU`, `cleanY` (`MemInv`); the tables (`tableU`, `shared`,
  `sharedInv`, `cache`).
- `SegSimulates ctx := Simulates (SegEsc ctx) (SegSim ctx)` (C8).

`Simulates` pairs each `g_pow` with the `g_note` or `g_grow` of its index before it
(`gNotePowS`, `gGrowPowS`: every `g_pow` of the executor follows one, `allocate`'s `ensure` moved
past its `g_pow`): the serial table holds `g^k` only after one. `Simulates.gLogBelow` asks
`b ≤ maxIndex`; `walkStepM_sim` and `segWalk_sim` take `plan.prog.size ≤ maxIndex`.
`LawfulSharedGPowTable.covers_lt`: a covered index is below `maxIndex`.

`DispatchSoundRel names C plan M threads` now assumes the dispatch's start related to a statement's
state, and asks a past-unwritten-read start to give a past-unwritten-read merged state
(`Bisim.lean`).

The relation may lack an invariant a lemma below needs: report it to Machine, who owns
`SegSim.lean`, rather than changing it in a lemma's branch.

### C. Per-operation lemmas, `Segments/Sim/*.lean` (ready to hand out)

Context for all: `variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
[LawfulSharedGPowTable T] (ctx : SegCtx T)`; `Machine` is `Execute.Machine`; `u : Mem T`,
`y y' : SegMem T`. Each is the field of `Execute.Simulates (SegEsc ctx) (SegSim ctx)` for its
operation (`Simulate.lean`), so C8 is their assembly.

| # | Module | Lemma and statement | Rust |
|---|---|---|---|
| C0 | `Sim/Esc` | `segEsc_preserves (ctx) : Execute.Preserves (SegEsc ctx)` (`abandoned` only rises, events only grow, `OwnOff` lasts) | all |
| C1 | `Sim/Ensure` | `sim_ensure : SegSim ctx u y → SegEsc ctx (Machine.ensure y c) ∨ SegSim ctx (Machine.ensure u c) (Machine.ensure y c)` | `ensure` |
| C2 | `Sim/Observe` | `sim_written : SegSim ctx u y → SegEsc ctx (Machine.written y c).2 ∨ (Machine.written u c).1 = (Machine.written y c).1 ∧ SegSim ctx (Machine.written u c).2 (Machine.written y c).2`; `sim_get`, the same for `Machine.get` | `observe` (`segments.rs:572`) |
| C3 | `Sim/Store` | `sim_put : SegSim ctx u y → Machine.put y c v = .ok y' → SegEsc ctx y' ∨ ∃ u', Machine.put u c v = .ok u' ∧ SegSim ctx u' y'` | `store`, `spread`, `put` |
| C4 | `Sim/Bump` | `sim_bump : SegSim ctx u y → SegEsc ctx (Machine.bump y c).2 ∨ SegSim ctx (Machine.bump u c).2 (Machine.bump y c).2`; `sim_read : … ∨ (Machine.read u c).1 = (Machine.read y c).1 ∧ SegSim ctx (Machine.read u c).2.2 (Machine.read y c).2.2` | `bump`, `read` |
| C5 | `Sim/Link` | `sim_derefCell : SegSim ctx u y → Machine.derefCell y a b = .ok y' → SegEsc ctx y' ∨ ∃ u', Machine.derefCell u a b = .ok u' ∧ SegSim ctx u' y'` | `link`, `deref_cell` |
| C6 | `Sim/Row` | `sim_row : SegSim ctx u y → SegEsc ctx (Machine.row y t) ∨ SegSim ctx (Machine.row u t) (Machine.row y t)` | `row` |
| C7 | `Sim/GPow` | `sim_gNote`, `sim_gGrow` (shape of C1), `sim_gNotePow`, `sim_gGrowPow`, `sim_gLogBelow` (with `b ≤ maxIndex`) (the `Simulates` fields) | `g_*` |
| C8 | `Sim/Assemble` | `segSimulates : SegSimulates ctx` (with `abandoned` by `rfl` on `Mem`) | all |

Notes per lemma:

- C2: a non-own cell the segment sees not written appends an `unwritten` event; if the events stay
  a prefix of `E`, `MergeView.unwritten` and `Sub` make it unwritten serially. A linked own cell, or
  a linked cell of the next frame, gives up.
- C3: a store on a cell the segment sees unwritten appends a `put` event; `MergeView.step`, `ok` and
  `Sub` (with `Abs.Ok.anti`) make the serial store succeed. The serial spread runs through `t`'s links,
  which the segment does not see; `Mem.Clean.spreadLoop_eq` / `SegMem.Clean.spreadLoop_eq` take the
  pass limits off both spreads.
- C4: counts: `overCount` and `ownCount`; `read` of a cell the segment sees not written gives up.
- C7: discrete logarithms are unique below `2^64 - 1` (`Hints.gpow_inj`); the shared table's reads
  are `LawfulSharedGPowTable`; the cache holds logarithms (`SegSim.cache`).

### D. `SegWalk.lean` (done)

`segWalk_sim`: under `SegSimulates ctx`, a segment's walk to its stop is the serial walk to it,
from the serial run shifted by `t`'s steps and bytecode counts with `t`'s Keccak steps first,
where the segment ends without the escape and within the step limit.

### The end (`Step.lean`, done)

`dispatchSoundRel_of_step`: `DispatchSoundRel` from MergeInv's step at starts related to a
statement's state (`dispatchSound_of_merges_of`); other starts keep their unwritten reads
(`dispatch_reads`). Left: that step, `mergeInv_step`, from E1-E3 and D.

### E. The merge (next)

Fix segment `c` with `runSegs_get`: its walk from `segInit si p bs c` to `(si', g)`, `g` not
abandoned. The context: `t := t.1`, `E := g.seg.events.toList`, `own := ownIn g.seg.own`,
`ownEnd := si'.1.cells`, `ownLinks := g.seg.links`, `shared := s0.1.g`.

- MergeInv's step needs `t` related to a statement's memory: carry `∃ σ, MemRel t.1 σ` in the
  invariant (`StRelG` at `v` gives it at the start; `SegSim.spec` at the end), and that a cell
  outside `Later c` written in `s0` is written in `t` with its word (merges only write: `MemGrows`).
- **E1 `segSim_init`**: `SegSim ctx t.1 (toSegMem (segInit si p bs c))`. Own cells from
  `MergeRel.cellsNow` and `ready_owns_disjoint` (`si` is `s0` off earlier segments' cells); seeds
  from the merge's seed check and `MergeRel.cellsOut` (seeds are below `low`, not `Later`); other
  fresh cells are below `parLo` or `low`, hence `s0`'s, hence `t`'s (the bullet above);
  `unwrittenZero` from `MemRel` on `t` and the seed check; `spec`: `Models.ofMem` of `t`'s
  statement memory, and `Sub` of it into `view.record []`.
- **E2 `mergeView_of_merge`**. The merge's memory before its events, `m0` (`m` ensured, own
  links installed), has no statement memory in general: it installs an own cell's link to a
  non-own cell from the own side only (`m.links k ++ seg.links k` for own `k`), while `MemRel.conn`
  asks a class to be connected by links both ways. That link is completed by its `link` event.
  So E2 goes through `m0⁻`, `m0` without those one-way links:
  - **E2a** `MemRel m0⁻ σ0` for a statement memory `σ0`: `MemRel` moves from `t` to `m` along
    `MergeRel`'s links (`linksIn`: an edge of `m` is a path of `t`, so in one class and pending;
    `linksOut`: paths of `t` are paths of `m`) and cells (`cellsOut`); the `Later` cells written
    in `m` (the segments' own cells, unwritten and unlinked in `t`: `cellsNow`, `cellsAfter`) and
    the own-to-own links of segment `c` are puts and links on `σ_t`.
  - **E2b** the replay from `m0` succeeds only where the replay from `m0⁻` does, with fewer
    cells written and links: a one-way link adds to a spread, never removes a write or a
    failure (a store's conflict).
  - **E2c** `record evs := (Models.ofMem σ0).addAll (eventOps evs)` tracks the replay from
    `m0⁻` (`MemFacts.put`, `MemFacts.derefCell`, `Models.step`): `ok` from success, `unwritten`
    from the replay's check, `ownEnd` and `ownLinks` (own to own) from `m0⁻`.
- **E3 `mergeRel_of_merge`**: from `SegSim` at the walk's end (D) and the merge: the serial
  memory and the merge's result model records with the same operations up to order
  (`addAll_perm`), so they are `Exec.Mem.Equiv` (`Models.equiv`), which with the counts
  (`overCount`, `putCount`'s `delta`), `used` and `counts` gives `MergeRel (c + 1)`'s cells and
  links; the run from `segWalk_sim` and `segMerge`'s run update (`pc` from `reached`).

### E3-discharge: the hypotheses of `mergeRel_of_merge` (`E3.lean`)

`mergeInv_step` (Machine) calls `segSim_init` (E1), `segWalk_sim` (D) with `segSimulates` (C8),
the merge view (E2c) and `mergeRel_of_merge` (E3). Its context: `MergeInvG … c m t` (with `σt`,
`StartKept`, `Inv t.g`, `t.Clean`), `StRelG v σ`, `v.Clean`, `prep … (.ready p n v)`,
`runSegs_get`'s pieces for segment `c` (`si`, `si'`, `g`, `hw`, `SegKeeps`, the `MemOff`s),
`segMerge m g p (bound … (c+1)) last = some m'`, and `Arms T`. A fact that must hold at every
segment goes into `MergeInvG` (Step.lean), proved at the start and kept by the step.

**Group P: prediction and frame** (SegE1), with `bs := bounds n segs`, `b := bs.getD (c+1) 0`:
- `hargsOwn : ∀ k, SegCells p bs c k → ownIn (segOwn p bs c) k = true`
- `hownL : ∀ k, ownIn (segOwn p bs c) k = true → ¬ Later p bs (c + 1) k`
- `hheldL : ∀ k, mergeSkip g.2.1 last k = true → Later p bs (c + 1) k`,
  `hheldS : … → SegCells p bs (c + 1) k`
- `hSegL : c + 1 + 1 < bs.length → ∀ k, SegCells p bs (c + 1) k → Later p bs (c + 1) k`
- `hpredLinked : ∀ k, (predCell p b k).state ≠ .linked`
- `hpred : ∀ x ∈ predArgs p b, x.2.count ≤ m.1.counts`
- `hheldInit : ∀ k o, mergeSkip g.2.1 last k = true → g.2.1.overlay k = some o → o.init = 0`
- `hs0 : ∀ k, Later p bs (c + 1) k → ¬ SegCells p bs c k →
  (s0.1.cells k).state = .unwritten ∧ (s0.1.cells k).count = 0`
- `hinit : ∀ k, SegCells p bs (c + 1) k → (segInit s0 p bs (c + 1)).1.1.cells k =
  if mergeSkip g.2.1 last k then predCell p b k else s0.1.cells k`
- run: `hpc : g.1.pc = p.pc`, `htpc : t.2.1.pc = p.pc`,
  `hentries : g.1.streams.map (·.entries) = t.2.1.streams.map (·.entries)`

**Group L: links and later cells** (SegE3):
- `hmLinks : ∀ a b, b ∈ m.1.links a → ¬ Later p bs (c+1) a ∧ ¬ Later p bs (c+1) b`,
  `htLinks` (same on `t`), `htLinks' : ∀ a b, b ∈ t'.1.links a → ¬ Later p bs (c+1) a`
- `hlinkG`, `hovG`: a link event's ends and an overlay cell are not later or held
- `htLinked : ∀ x, (t'.1.cells x).state = .linked → ∃ z, z ∈ t'.1.links x`
- `hheldW`: a held cell written in `m` is written serially with its word
- `htpages : t.1.used ≤ t.1.pages * page` (`MemRel.pages`)

**E2c (`E2c.lean`, done)**: `mergeView` builds the `MergeView` from the replay's success, with
record `mergeRecord m.1 g.2.1` (so `hR0e`, `hR0v` hold by `absOf`'s definition). Its hypotheses,
left to discharge in `mergeInv_step`: E2b's `hl` (links of `mergeMem0'` join linked cells of `m`),
`hr` (each such link is reached back), `hs` (a put event into a held cell stores the word `m`
holds there), and `hown` (an own cell written at the segment's end is written in `mergeMem0'`
with that word). `hl`/`hr` for the own links need segment facts no lemma states yet: an own cell
with segment links is linked at the segment's end, and links between own cells go both ways (a
`Preserves` over `SegMem`, like SegE3's planned segment-walk invariant).

**Group M: Machine**: `hspec` (from `SegSim.spec` at the walk's end), `hE2`, `hR0e`, `hR0v`
(E2c with SegE2b's E2b), `hsim`, `hrun`, `hks` (D), `hoff`, `hkeep` (`runSegs_get`).

`hspec` asks more than `SegSim.spec` gives, in two places:
- `Refl` (with `Touched`) for `t`'s links, own-to-own segment links and link events, and a self-edge
  of `s` touched in the merge's record. `Conn x y` with `x ≠ y` gives `Touched` at both ends
  (`Abs.conn_eq_or`), so only self-links (`link x x`, a `DEREF` whose two cells are one) need
  more. A serial self-link comes from `t`, from an own segment link (`mergeMem0'`'s links, so an
  edge of `record []` by `hR0e`), or from a `link x x` event (`MergeView.step`). Recording that
  needs a fact on the serial links' origin, which `SegSim` does not keep: `serialLinks : b ∈
  u.links a → b ∈ t.links a ∨ (own a ∧ b ∈ y.seg.links a) ∨ link a b or link b a ∈ events`.
- The link events in the strong form: at the walk's end, a link event whose first cell was written
  was followed by a put event on the other cell (not own) or `ownEq` (own).
Rather than a fourth `SegSim` round (every C lemma again), such facts go in a second relation,
`SegHist ctx u y` (`SegHist.lean`: `serialLinks`), with its own per-operation lemmas:

```lean
theorem segHist_keeps (ctx : SegCtx T) : KeepsWith (SegEsc ctx) (SegSim ctx) (SegHist ctx)
```

then `(segSimulates ctx).and (segHist_keeps ctx) : Simulates (SegEsc ctx) (fun u y ↦ SegSim ctx
u y ∧ SegHist ctx u y)` (`Simulates.and`, `Simulate.lean`), and `segWalk_sim` takes any relation.
At the start `SegHist` holds with `u = t` (`serialLinks` by its first case). `hspec` then follows at
the walk's end from `SegSim.spec`, `serialLinks`, `hR0e` and the events.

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
