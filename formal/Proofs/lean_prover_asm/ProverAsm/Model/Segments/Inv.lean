module

public import ProverAsm.Model.Segments.Bisim
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MemInv

/-!
# The merge's invariant

The merge's claim (`DispatchSoundRel`) reduces to one obligation per segment
(`dispatchSound_of_merges`): an invariant `MergeInv v p n gs c m t` between the state `m` the
merges of the first `c` segments reached and the serial state `t` at segment `c`'s first
iteration, which the segments' runs establish (`mergeInv_start`), each merge keeps while the serial
run goes through the segment's iterations (`step`), and which after the last merge gives
`WalkRel` (`mergeInv_fin`).

`MergeRel` is the invariant's content, for the dispatch's start `s0` (memory reserved and the
table grown to `reach`) and the segments' memory `s'` (every segment's own cells written in
place):

- a cell no later segment writes is the serial one; one a later segment writes is the segments'
  (`s'`); a cell of segment `c` is, serially, as segment `c` started (`segInit`), and a cell of a
  later segment only is as the dispatch found it;
- `used`, the counts and the unwritten reads are the serial ones, the links connect the serial
  cells, and the pages cover `used` where the serial ones do;
- the table is the dispatch's (`s0`), which the segments share and the merge does not touch;
- the run is the serial one but for the bytecode counts and Keccak steps of the segments merged
  but not finished (`segFinish`), and is at segment `c`'s first iteration.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable)

@[expose] public section

variable {T : Type}

/-- Cell `k` is one a segment from `c` on writes (`SegCells`), of the segments the bounds `bs`
delimit. -/
def Later (p : Prediction Arg) (bs : List Nat) (c k : Nat) : Prop :=
  ∃ j, c ≤ j ∧ j + 1 < bs.length ∧ SegCells p bs j k

/-- **The merge's invariant's content**: the merged state `m` against the serial state `t` at
segment `c`'s first iteration, for the dispatch's start `s0`, the segments' memory `s'` and their
outs `gs`. -/
structure MergeRel (p : Prediction Arg) (bs : List Nat) (gs : List SegOut) (c : Nat)
    (s0 s' m t : WalkState T) : Prop where
  cellsOut : ∀ k, ¬ Later p bs c k → m.1.cells k = t.1.cells k
  cellsLater : ∀ k, Later p bs c k → m.1.cells k = s'.1.cells k
  cellsNow : c + 1 < bs.length → ∀ k, SegCells p bs c k →
    t.1.cells k = (segInit s0 p bs c).1.1.cells k
  cellsAfter : ∀ k, Later p bs (c + 1) k → ¬ SegCells p bs c k → t.1.cells k = s0.1.cells k
  used : m.1.used = t.1.used
  counts : m.1.counts = t.1.counts
  reads : m.1.unwrittenReads = t.1.unwrittenReads
  linksIn : ∀ x y, y ∈ m.1.links x → x ≠ y → Relation.TransGen (fun a b ↦ b ∈ t.1.links a) x y
  linksSelf : ∀ x, x ∈ m.1.links x → (t.1.cells x).state = .linked
  linksSelfOut : ∀ x, x ∈ t.1.links x → ∃ z, z ∈ m.1.links x
  linksOut : ∀ x y, y ∈ t.1.links x → Relation.ReflTransGen (fun a b ↦ b ∈ m.1.links a) x y
  pages : t.1.used ≤ t.1.pages * Execute.page → m.1.used ≤ m.1.pages * Execute.page
  g : m.1.g = s0.1.g
  run : t.2.1 = { m.2.1 with
    bytecodeCount := fun i ↦ m.2.1.bytecodeCount i + ((gs.take c).map (·.1.bytecodeCount i)).sum }
  ks : t.2.2 = (gs.take c).foldl (fun ks g ↦ ks ++ g.2.2) m.2.2
  atStart : runStart m.2.1 = p.start (bs.getD c 0)

variable [GPowTable T] [SharedGPowTable T]

/-- The dispatch's start: memory reserved and the table grown to `reach` (`segments.rs:246`). -/
abbrev dispatchStart (plan : Plan) (v : WalkState T) (p : Prediction Arg) (n : Nat) :
    WalkState T :=
  (execDriver plan).prepare v (reach p n)

/-- **The merge's invariant**: a dispatch from `v` of the loop `p`, whose stream has `n` entries,
whose segments ran to the memory `s'` and the outs `gs`, has merged the first `c` of them into `m`,
`MergeRel`-related to the serial `t`. -/
def MergeInv (plan : Plan) (threads : Nat) (v : WalkState T) (p : Prediction Arg) (n : Nat)
    (gs : List SegOut) (c : Nat) (m t : WalkState T) : Prop :=
  ∃ s s', prep (execDriver plan) threads s (.ready p n v) ∧
    RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0 (dispatchStart plan v p n)
      (some (s', gs)) ∧
    MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t

omit [GPowTable T] [SharedGPowTable T] in
/-- A segment's start for the first segment writes nothing. -/
theorem segInit_zero (s : WalkState T) (p : Prediction Arg) (bs : List Nat) :
    (segInit s p bs 0).1 = s := by
  simp only [segInit, ↓reduceIte]

/-- **The segments' runs establish the invariant** at the first segment. -/
theorem mergeInv_start {plan : Plan} {threads : Nat} {s v s' : WalkState T} {p : Prediction Arg}
    {n : Nat} {gs : List SegOut} (hq : prep (execDriver plan) threads s (.ready p n v))
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hself : ∀ x, x ∈ v.1.links x → (v.1.cells x).state = .linked) :
    MergeInv plan threads v p n gs 0 s' v := by
  refine ⟨s, s', hq, hr, ?_⟩
  obtain ⟨hrun, hoff, -⟩ := runSegs_get hr
  have hrun' : s'.2 = v.2 := hrun
  obtain ⟨hcells, hrest⟩ := hoff
  -- Memory but for its cells is the dispatch's start: `v`'s, reserved, with the table grown.
  have hused : s'.1.used = v.1.used := by
    have := congrArg Mem.used hrest; exact this
  have hcounts : s'.1.counts = v.1.counts := by
    have := congrArg Mem.counts hrest; exact this
  have hreads : s'.1.unwrittenReads = v.1.unwrittenReads := by
    have := congrArg Mem.unwrittenReads hrest; exact this
  have hlinks : s'.1.links = v.1.links := by
    have := congrArg Mem.links hrest; exact this
  have hpages : s'.1.pages = max v.1.pages (reach p n / Execute.page + 1) := by
    have := congrArg Mem.pages hrest; exact this
  have hg : s'.1.g = (dispatchStart plan v p n).1.g := by
    have := congrArg Mem.g hrest; exact this
  obtain ⟨-, -, -, -, -, -, hat, -, -⟩ := prep_ready hq
  refine
    { cellsOut := fun k hk ↦ hcells k (fun ⟨j, hj, hj', hk'⟩ ↦ hk ⟨j, hj, hj', hk'⟩)
      cellsLater := fun _ _ ↦ rfl
      cellsNow := fun _ k _ ↦ by rw [segInit_zero]; rfl
      cellsAfter := fun _ _ _ ↦ rfl
      used := hused
      counts := hcounts
      reads := hreads
      linksIn := fun x y hy _ ↦ .single (hlinks ▸ hy)
      linksSelf := fun x hx ↦ hself x (hlinks ▸ hx)
      linksSelfOut := fun x hx ↦ ⟨x, hlinks ▸ hx⟩
      linksOut := fun x y hy ↦ .single (hlinks ▸ hy)
      pages := fun h ↦ by
        rw [hpages, hused]
        exact le_trans h (Nat.mul_le_mul_right _ (le_max_left _ _))
      g := hg
      run := by
        rw [hrun']
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      ks := by rw [hrun']; rfl
      atStart := by
        rw [hrun']
        simp only [bounds, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (Nat.succ_pos _), Option.map_some, Option.getD_some, bound_zero]
        exact hat }

/-- A cell no segment writes, after the last. -/
theorem not_later_length {p : Prediction Arg} {bs : List Nat} {k : Nat} :
    ¬ Later p bs (bs.length - 1) k := fun ⟨_, hj, hj', _⟩ ↦ by omega

/-- **After the last merge the invariant gives `WalkRel`**, with the table grown from `v`'s. -/
theorem mergeInv_fin [LawfulGPowTable T] {plan : Plan} {threads : Nat} {v : WalkState T}
    {p : Prediction Arg} {n : Nat} {gs : List SegOut} {m t : WalkState T}
    (h : MergeInv plan threads v p n gs gs.length m t) :
    WalkRel t (segFinish m gs) ∧
      (LawfulGPowTable.Inv v.1.g → LawfulGPowTable.Inv (segFinish m gs).1.g) := by
  obtain ⟨s, s', hq, hr, hm⟩ := h
  have hlen : gs.length = (bounds n (segmentCount n threads)).length - 1 := by
    obtain ⟨-, -, hget⟩ := runSegs_get hr
    have := RunSegs.length hr
    simp only [Nat.zero_add] at this
    omega
  obtain ⟨_, _, -, -, -, hq', -, -, -⟩ := prep_ready hq
  obtain ⟨-, -, -, hreach⟩ := qualifies_eq_true.mp hq'
  refine ⟨⟨?_, ?_⟩, fun hv ↦ ?_⟩
  · exact
      { cells := funext fun k ↦ hm.cellsOut k (by rw [hlen]; exact not_later_length)
        used := hm.used
        counts := hm.counts
        linksIn := hm.linksIn
        linksSelf := hm.linksSelf
        linksSelfOut := hm.linksSelfOut
        linksOut := hm.linksOut
        reads := hm.reads
        pages := hm.pages }
  · have hr := hm.run
    have hk := hm.ks
    rw [List.take_length] at hr hk
    exact Prod.ext hr.symm hk.symm
  · show LawfulGPowTable.Inv m.1.g
    rw [hm.g]
    exact LawfulGPowTable.inv_growTo hv
      (lt_trans hreach (by decide : Execute.maxCells < Execute.maxIndex))

end

end ProverAsm.Model.Segments
