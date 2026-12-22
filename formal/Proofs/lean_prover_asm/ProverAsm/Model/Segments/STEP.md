# The merge's `step`: plan and lemma list

Working notes for item 1.4 of the segment executor's proof: `step` of `dispatchSound_of_merges`
for `segMachine`. Delete this file when `DispatchSoundRel plan (segMachine plan) threads` is proved.

## The obligation

`Segments/Inv.lean` has `MergeInv`, `MergeRel`, `mergeInv_start` and `mergeInv_fin`. What is
left is

```lean
theorem mergeInv_step (A : Arms T) {plan threads v p n gs c m t g m'}
    (h : MergeInv plan threads v p n gs c m t) (hg : gs[c]? = some g)
    (hm : segMerge m g p (bound n segs (c + 1)) (Nat.beq (c + 1) segs) = some m') :
    ∃ t', Walk (execInterp plan) (p.stop (bound n segs (c + 1))) t (.ok (true, t')) ∧
      MergeInv plan threads v p n gs (c + 1) m' t'
-- segs := segmentCount n threads
```

and then `dispatchSoundRel_segMachine (A : Arms T) : DispatchSoundRel plan (segMachine plan) threads`
from `dispatchSound_of_merges` with `mergeInv_start`, `mergeInv_step` and `mergeInv_fin`.

From `MergeInv` (through `runSegs_get`): segment `c` walked from `segInit si p bs c` to
`(si', g)`, stopped at `p.stop (bs.getD (c + 1) 0)`, and `g` did not give up; `si` is the
dispatch's start `s0` changed only in earlier segments' cells, `s'` is `si'` changed only in later
ones'.

## Architecture

The serial run from `t` is simulated step by step by the segment's walk. Each serial state `u`
is related to the segment's state `y` by `SegSim t g y u` (B). Since the generic interpreter
(`walkStepM`) touches its machine only through `Machine`, a pass of the segment's loop is matched
by a pass of the serial loop once every operation commutes with the relation (A, C). The walk
lifts (D), and at the segment's end the merge's result is related to the serial state (E).

### A. `Segments/Simulate.lean`: relational `Preserves`

```lean
/-- Every operation of `N` is matched by `M`'s, with the same result, while `N` does not give up. -/
structure Simulates {M N} [Machine M] [Machine N] (R : M → N → Prop) : Prop where
  ensure : ∀ m n c, R m n → Machine.abandoned (Machine.ensure n c) = false →
    R (Machine.ensure m c) (Machine.ensure n c)
  written : ∀ m n c b n', R m n → Machine.written n c = (b, n') → Machine.abandoned n' = false →
    ∃ m', Machine.written m c = (b, m') ∧ R m' n'
  get, read, bump, gPow, gLogBelow : (same shape, the result equal)
  put, derefCell : ∀ …, Machine.put n c v = .ok n' → abandoned n' = false →
    ∃ m', Machine.put m c v = .ok m' ∧ R m' n'
  row, gNote, gGrow : (same shape as ensure)

theorem walkStepM_sim (hR : Simulates R) (hab : Preserves fun n ↦ Machine.abandoned n = true)
    (h : R m n) (hs : walkStepM plan ks n r = .ok (n', r', ks'))
    (hn : Machine.abandoned n' = false) :
    ∃ m', walkStepM plan ks m r = .ok (m', r', ks') ∧ R m' n'
```

The proof mirrors `Preserve.lean` piece by piece (`runHintM_sim`, `runOpM_sim`, ...). The
abandoned flag only rises (`SegMem.abandoned_mono`), so every intermediate state of a pass whose
end has not given up has not given up.

### B. `Segments/SegSim.lean`: the relation

`y : WalkState T × SegOut` is the segment's state, `u : WalkState T` the serial one, `t` the serial
state at the segment's first iteration, `skip` the next segment's first frame (`held`).

```lean
/-- Memory as the merge would leave it now: the segment's own cells and their links installed,
its overlay counts made serial, then its events so far replayed. -/
def mergeNow (skip) (t : Mem T) (y : SegMem T) : Option (Mem T)

structure SegSim (t : WalkState T) (y : WalkState T × SegOut) (u : WalkState T) : Prop where
  run : u.2.1 = { y.2.1 with steps := t.2.1.steps + y.2.1.steps,
    bytecodeCount := fun i ↦ t.2.1.bytecodeCount i + y.2.1.bytecodeCount i }
  ks : u.2.2 = t.2.2 ++ y.2.2.2
  mem : ∃ r, mergeNow skip t.1 (toSegMem y) = some r ∧ MemEquiv r u.1 -- links as connectivity
  clean : (toSegMem y).Clean            -- MemInv
  …                                    -- non-written cells hold word 0, on both sides
```

To be validated first on `store`/`spread` (C3), the hardest case: a put on an overlay cell spreads
serially through memory's links, which the segment does not see, and the merge's replay of the
`Event.put` does the same. If `MemEquiv` (equal cells) proves too strong for the links' order, the
fallback is to relate both sides to the statement's `Exec.Mem` through `MemRel` (class-based).

The merge's success on the whole event list gives success on every prefix (a `foldlM` that
succeeds succeeds on each prefix): that is how a serial conflict is excluded where the segment saw
an overlay cell unwritten.

### C. Per-operation commutation lemmas, `Segments/Sim/*.lean`

Each lemma: `SegSim t (x, (r, y, l)) u`, the segment's operation result `y'` not given up ⇒ the
serial operation on `u.1` gives the same result, and `SegSim` holds after.

| # | Module | Lemma | Operation (Rust) | Notes |
|---|---|---|---|---|
| C1 | `Sim/Ensure` | `sim_ensure` | `ensure` | `used` |
| C2 | `Sim/Observe` | `sim_written`, `sim_get` | `observe` (`segments.rs:572`) | `Event.unwritten` prefix check; word 0 when not written |
| C3 | `Sim/Store` | `sim_store`, `sim_spread`, `sim_put` | `store`, `spread`, `put` | links reached serially but not by the segment |
| C4 | `Sim/Bump` | `sim_bump`, `sim_read` | `bump`, `read` | overlay counts `count + delta` |
| C5 | `Sim/Link` | `sim_link`, `sim_derefCell` | `link`, `deref_cell` | `Event.link`; `skip` cases |
| C6 | `Sim/Row` | `sim_row` | `row` | memory unchanged |
| C7 | `Sim/GPow` | `sim_gNote`, `sim_gGrow`, `sim_gPow`, `sim_gLogBelow` | `g_*` | serial table = shared table + notes; `logBelow` is the discrete log on both (`LawfulGPowTable`, `SharedGPowTable` lawful: needs a `LawfulSharedGPowTable`) |
| C8 | `Simulate` | `simulates_segSim : Simulates (SegSim …)` | all | assembles C1-C7 |

### D. The walk

`segWalk_sim`: from the segment's walk to its stop, not given up, and `SegSim` at its start, the
serial walk from `u` reaches the same stop (`reached` reads the pc and the cursors, which `run`
equates) with `SegSim` at the end. Start: `SegSim t (segInit si p bs c) t`, from `MergeRel`'s
`cellsNow`/`cellsAfter`/`atStart` and `segInit_clean`.

### E. The end

`segSim_merge`: `SegSim` at the segment's end and `segMerge m g … = some m'` ⇒ `MergeRel (c + 1)
s0 s' m' t'`. The merge's checks give the next segment's start (`runStart r = p.start b`), its
seeds and its first frame (`held`); `segMerge_clean` and `MemInv` cover the cells past `used`.

## Facts to use

- Own ranges are disjoint across segments: `ready_owns_disjoint` (needs `Arms`), from the
  prediction's `reserved` test (`Prediction.owns_disjoint`). Seeds at or above `low` are own
  (`Prediction.seed_owned`); the next segment's first frame is the next segment's
  (`Prediction.next_owned`).
- `MemInv`: `Mem.Clean`, `SegMem.Clean`, `spread` is its unbounded loop.
- `Frame`: `segWalk_frame`, `runSegs_get`, `segInit_frame`.

## Traps

- `pres_step`-style macros, not `solve_by_elim`; never let `assumption` see
  `keccakWriteM … (keccakF1600 _)`.
- A pair match in an instance field (`(Machine.written s c).2`) does not reduce to
  `(s.observe c).2` by `rfl`: `show (match … ) …`, then `rcases s.observe c with ⟨x, s1⟩`.
- `segMerge` never sets the run's `pc`: the serial `pc` at each bound is `p.pc`, from `reached`.
