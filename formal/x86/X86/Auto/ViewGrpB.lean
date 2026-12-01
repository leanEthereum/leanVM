module

public import X86.Auto.ViewGrp
public import X86.Auto.ProverStateV
public import X86.Auto.ViewMem
public import X86.Std.VecPush

/-!
# Groups and the old movement kits as instances

`Grp`: a group's fixed cells `hdr`, its moving cells `cells d` and its decoding `dec d`; `GV d own ro Gs` the views
over a list of groups (`Grp.hdrs Gs` after the owned cells, then `Grp.at Gs d`). Instances: `Grp.hints` (the header a
fixed cell, the hints' blocks), `Grp.vec` (a `Vec` whose header is a cell of its own), `Grp.ps` (the prover state's
stream: its header inside the state's owned cell), `Grp.mem` (`Mem`: the 144-byte header fixed, the pages moving).
A pair or record of vectors is the list of their groups (`Grp.at [G1, G2] d = G1.cells d ++ G2.cells d`).

Bridges, so nothing proved breaks: `HintsMov.mov`/`Mov.hints` (nothing moved in), `VecMov.mov`/`Mov.vec`,
`HintsV.gv`/`GV.hintsV`, `PSV.gv`/`GV.psv`, `MemV.gv`.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny)
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall

@[expose] public section

/-- **A group**: fixed cells (a header that is a cell of its own), cells that move with the memory, a decoding. -/
structure Grp where
  hdr : List Rng
  cells : DataMem → List Rng
  dec : DataMem → Prop

/-- The groups' fixed cells. -/
def Grp.hdrs (Gs : List Grp) : List Rng := Gs.flatMap (·.hdr)

/-- The groups' moving cells at `d`. -/
def Grp.at (Gs : List Grp) (d : DataMem) : List Rng := Gs.flatMap (·.cells d)

theorem Grp.at_one (G : Grp) (d : DataMem) : Grp.at [G] d = G.cells d := by simp [Grp.at]

theorem Grp.hdrs_one (G : Grp) : Grp.hdrs [G] = G.hdr := by simp [Grp.hdrs]

theorem Grp.at_cons (G : Grp) (Gs : List Grp) (d : DataMem) : Grp.at (G :: Gs) d = G.cells d ++ Grp.at Gs d := by
  simp [Grp.at]

section
variable [AllocModel] {d d' : DataMem} {own ro F : List Rng}

/-- **The views over groups**: owned cells, the groups' fixed cells, their moving cells at `d`, separated; every
group decoding. -/
structure GV (d : DataMem) (own ro : List Rng) (Gs : List Grp) : Prop where
  sep : Sep d (own ++ Grp.hdrs Gs ++ Grp.at Gs d) ro
  dec : ∀ G ∈ Gs, G.dec d

/-- The hints at `v` holding `hs`. -/
def Grp.hints (v : BitVec 64) (hs : List Strm) : Grp := ⟨[(v, 24)], fun d => hintsCells d v hs, fun d => HintsAt d v hs⟩

/-- A `Vec` at `v` of `e`-byte items, its header a cell of its own. -/
def Grp.vec (v : BitVec 64) (e : Nat) : Grp := ⟨[(v, 24)], fun d => blkCells d v e, fun d => VecAt d v e⟩

/-- The prover state at `s` (transcript `t`, stream `xs`): the stream's block; the header inside the state's cell. -/
def Grp.ps (s : BitVec 64) (t : X86.Pilot.ProverTr.T) (xs : List (List (BitVec 64))) : Grp :=
  ⟨[], fun d => blkCells d (vS s) 16, fun d => PSAt d s t xs⟩

/-- A `Mem` at `M` decoding to `mw`: the 144-byte header fixed, its blocks moving. -/
def Grp.mem (M : BitVec 64) (mw : MemW) : Grp :=
  ⟨[(M, 144)], fun d => memCells d M, fun d => memOf d M = mw ∧ MemInv d M⟩

/-! ## Hints -/

section
variable {v : BitVec 64} {hs hs' : List Strm}

omit [AllocModel] in
theorem inHints_iff {a : BitVec 64} : InHints d v hs a ↔ InC (hintsCells d v hs) a :=
  ⟨inHints_cells, fun ⟨c, hc, h⟩ => ⟨c, (mem_hintsCells.mp hc).1, h⟩⟩

/-- **`HintsMov` with nothing moved in is a `Mov`** of the hints' cells, the header written. -/
theorem HintsMov.mov (h : HintsMov d d' v hs (base, 0) F hs') :
    Mov d d' (hintsCells d v hs) (hintsCells d' v hs') ((v, 24) :: F) := by
  refine ⟨fun a ha => h.same a fun h' => ha ?_, fun a ha => ?_,
    fun a hc hs => h.kept a (fun h' => hc (inHints_iff.mp h')) hs,
    fun a hs hc => h.live a hs fun h' => hc (inHints_iff.mp h')⟩
  · rcases h' with h' | h' | h' | ⟨c, hc, h'⟩ | h' | h'
    · exact .inr (.inl ⟨_, List.mem_cons_self .., h'⟩)
    · exact .inl (inHints_iff.mp h')
    · exact absurd h' not_in_empty
    · exact .inr (.inl ⟨c, List.mem_cons_of_mem _ hc, h'⟩)
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · obtain ⟨r, hr, hin⟩ := ha
    obtain ⟨i, hi, rfl⟩ := in_off_eq hin
    rcases h.new r hr i hi with h' | h' | h'
    · exact .inl (inHints_iff.mp h')
    · exact absurd h' not_in_empty
    · exact .inr h'

/-- **A `Mov` of the hints' cells is a `HintsMov`** with nothing moved in. -/
theorem Mov.hints (h : Mov d d' (hintsCells d v hs) (hintsCells d' v hs') ((v, 24) :: F)) :
    HintsMov d d' v hs (base, 0) F hs' := by
  refine ⟨fun a ha => h.same a fun h' => ha ?_, fun r hr i hi => ?_,
    fun a hc hs => h.kept a (fun h' => hc (inHints_iff.mpr h')) hs,
    fun a hs hc => h.live a hs fun h' => hc (inHints_iff.mpr h')⟩
  · rcases h' with h' | ⟨c, hc, h'⟩ | h' | h'
    · exact .inr (.inl (inHints_iff.mpr h'))
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact .inl h'
      · exact .inr (.inr (.inr (.inl ⟨c, hc, h'⟩)))
    · exact .inr (.inr (.inr (.inr (.inl h'))))
    · exact .inr (.inr (.inr (.inr (.inr h'))))
  · rcases h.new _ ⟨r, hr, in_off r.1 hi⟩ with h' | h'
    · exact .inl (inHints_iff.mpr h')
    · exact .inr (.inr h')

omit [AllocModel] in
theorem hdrPerm (pre post : List Rng) (x : Rng) : (pre ++ x :: post).Perm (pre ++ post ++ [x]) := by
  have h : (x :: (pre ++ post)).Perm (pre ++ post ++ [x]) := List.perm_append_comm (l₁ := [x])
  exact List.perm_middle.trans h

/-- The hints' cells after a push, well formed. -/
theorem HintsEff.cellsOk {B : Rng} (he : HintsEff d d' v hs B F hs') : CellsOk d' (hintsCells d' v hs') :=
  ⟨fun c hc => (STHLv.blks_live he.hat c (mem_hintsCells.mp hc).1 (mem_hintsCells.mp hc).2).2.1,
    fun c hc => (STHLv.blks_live he.hat c (mem_hintsCells.mp hc).1 (mem_hintsCells.mp hc).2).1,
    fun c hc => (STHLv.blks_live he.hat c (mem_hintsCells.mp hc).1 (mem_hintsCells.mp hc).2).2.2.1,
    cells_of_adSep he.sep⟩

/-- **`HintsV` as the views over the hints' group**, the header moved after the other owned cells. -/
theorem HintsV.gv {pre post : List Rng} (hV : HintsV d (pre ++ (v, 24) :: post) ro v hs) :
    GV d (pre ++ post) ro [Grp.hints v hs] := by
  refine ⟨?_, fun G hG => by rw [List.mem_singleton.mp hG]; exact hV.hat⟩
  rw [Grp.hdrs_one, Grp.at_one]
  exact Sep.perm ((hdrPerm pre post (v, 24)).append_right _) hV.sep

theorem GV.hintsV {pre post : List Rng} (hV : GV d (pre ++ post) ro [Grp.hints v hs]) :
    HintsV d (pre ++ (v, 24) :: post) ro v hs := by
  have hS := hV.sep
  rw [Grp.hdrs_one, Grp.at_one] at hS
  exact ⟨Sep.perm ((hdrPerm pre post (v, 24)).append_right _).symm hS,
    hV.dec _ (List.mem_singleton_self _)⟩

end

/-! ## Vectors, the prover state, `Mem` -/

section
variable {v : BitVec 64} {e : Nat}

theorem VecMov.mov (h : VecMov d d' v e F) : Mov d d' (blkCells d v e) (blkCells d' v e) F :=
  ⟨h.same, h.new, h.kept, h.live⟩

theorem Mov.vec (h : Mov d d' (blkCells d v e) (blkCells d' v e) F) : VecMov d d' v e F :=
  ⟨h.same, h.new, h.kept, h.live⟩

/-- **`grow_one`'s effect as a move** of the vector's block, its header's first 16 bytes and its window written. -/
theorem Grown.mov {m m' : MachineData} {a w : Nat} (hG : RustStd.Grown a e w v m m') (he0 : 0 < e) :
    Mov m.dmem m'.dmem (blkCells m.dmem v e) (blkCells m'.dmem v e) [(v, 16), (GrowOne.W m, stack + 216)] := by
  obtain ⟨-, hc, -, -, hmv, hfr, -, hk, -⟩ := hG
  obtain ⟨-, hnw, -, -, -, -, hnew, -, -, -, hlv⟩ := hmv
  have hold : ∀ q, InC (blkCells m.dmem v e) q ↔ InRange (ptrAt m.dmem v) (blkAt m.dmem v e) q := fun _ => inBlk_iff
  have hn : ∀ q, InC (blkCells m'.dmem v e) q → InRange (ptrAt m'.dmem v) (ncap e (capAt m.dmem v) * e) q :=
    fun q h => by
      have := (inBlk_iff (d := m'.dmem)).mp h
      unfold blkAt at this
      rw [hc] at this
      split at this
      · unfold InRange at this; omega
      · exact this
  have hnew' : ∀ q, InRange (ptrAt m'.dmem v) (ncap e (capAt m.dmem v) * e) q →
      InRange (ptrAt m.dmem v) (blkAt m.dmem v e) q ∨ m.dmem.get? q = none := fun q h => by
    by_cases ho : InRange (ptrAt m.dmem v) (blkAt m.dmem v e) q
    · exact .inl ho
    · have h' := (inRange_iff hnw).mp h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
      exact .inr (hnew i hi ho)
  refine ⟨hfr.mono fun q h => ?_, fun q h => (hnew' q (hn q h)).imp_left (hold q).mpr,
    fun q hq hs => hk q (fun h => hq ((hold q).mpr h)) hs, fun q hs hq => hlv q (fun h0 he' => hq ?_) fun he' => ?_⟩
  · rcases h with h | h | h | h | h
    · exact .inr (.inl ⟨_, List.mem_cons_self .., h⟩)
    · exact .inl ((hold q).mpr h)
    · rcases hnew' q h with h | h
      · exact .inl ((hold q).mpr h)
      · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩)
  · rw [he']
    refine (hold _).mpr ?_
    show (ptrAt m.dmem v - ptrAt m.dmem v).toNat < blkAt m.dmem v e
    rw [BitVec.sub_self]
    exact Nat.pos_of_ne_zero h0
  · have hpos : 0 < ncap e (capAt m.dmem v) * e := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) he0
    have hin : InRange (ptrAt m'.dmem v) (ncap e (capAt m.dmem v) * e) q := by
      rw [he']
      show (ptrAt m'.dmem v - ptrAt m'.dmem v).toNat < _
      rw [BitVec.sub_self]
      exact hpos
    rcases hnew' q hin with h | h
    · exact hq ((hold q).mpr h)
    · rw [h] at hs
      cases hs

/-- **A vector through writes** keeping its header, its block and the block's registry entry (the rest of the
registry and of data memory may change: a callee may allocate or free elsewhere). -/
theorem VecAt.keepAt {m0 : DataMem} {d' : DataMem} (h : VecAt m0 v e) (hc : word d' v = word m0 v)
    (hp : ptrAt d' v = ptrAt m0 v) (hl : lenAt d' v = lenAt m0 v)
    (hlive : capAt m0 v ≠ 0 → live d' (ptrAt m0 v) = live m0 (ptrAt m0 v))
    (hB : ∀ c ∈ blkCells m0 v e, SameOn m0 d' c) : VecAt d' v e := by
  have hc' : capAt d' v = capAt m0 v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  have hb : (ptrAt m0 v, capAt m0 v * e) ∈ blkCells m0 v e := by unfold blkCells; simp [h0]
  exact ⟨o1, by rw [hlive h0]; exact o2, fun i hi => by rw [hB _ hb _ (in_off _ hi)]; exact o3 i hi, o4, o5, o6⟩

/-- **The prover state through a change** keeping its 256 bytes, its stream's block and that block's registry entry
(not the whole registry nor all data memory: a callee may allocate or free elsewhere). -/
theorem PSAt.keepAt {s : BitVec 64} {t : X86.Pilot.ProverTr.T} {xs : List (List (BitVec 64))} (h : PSAt d s t xs)
    (hS : SameOn d d' (s, 256)) (hB : ∀ c ∈ blkCells d (vS s) 16, SameOn d d' c)
    (hl : capAt d (vS s) ≠ 0 → live d' (ptrAt d (vS s)) = live d (ptrAt d (vS s))) : PSAt d' s t xs := by
  have hw : ∀ o, o + 8 ≤ 256 → word d' (s + BitVec.ofNat 64 o) = word d (s + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hS _ (in_off s (by omega))
  have hv : SameOn d d' (vS s, 24) := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := in_off_eq ha
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hS _ (in_off s (by dsimp only at hi; omega))
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  obtain ⟨hc, hp, hn⟩ := hdr_same hv
  have hv0 : word d' (vS s) = word d (vS s) := word_congr fun i hi => hv _ (in_off _ (by omega))
  refine ⟨h0.trans h.ground, ⟨fun j hj => (hw _ (by omega)).trans (h.tr.1 j hj), (hw 224 (by decide)).trans h.tr.2⟩,
    h.n4, VecAt.keepAt h.vec hv0 hp hn hl hB, ?_⟩
  rw [← h.it]
  unfold RustStd.items
  rw [hp, hn]
  refine RustStd.itemsAt_keep (X := fun a => d'.get? a ≠ d.get? a) (fun a ha => Classical.byContradiction ha)
    fun i hi hne => hne ?_
  have hl0 := h.vec.le
  have hi' : i < 16 * lenAt d (vS s) := hi
  have hc0 : capAt d (vS s) ≠ 0 := by omega
  exact hB (ptrAt d (vS s), capAt d (vS s) * 16) (by unfold blkCells; simp [hc0]) _ (in_off _ (by omega))

theorem PSV.gv {s : BitVec 64} {t : X86.Pilot.ProverTr.T} {xs : List (List (BitVec 64))} (h : PSV d own ro s t xs) :
    GV d own ro [Grp.ps s t xs] :=
  ⟨by rw [Grp.hdrs_one, Grp.at_one]; simpa [Grp.ps] using h.sep,
    fun G hG => by rw [List.mem_singleton.mp hG]; exact h.ps⟩

theorem GV.psv {s : BitVec 64} {t : X86.Pilot.ProverTr.T} {xs : List (List (BitVec 64))}
    (h : GV d own ro [Grp.ps s t xs]) :
    PSV d own ro s t xs :=
  ⟨by have hS := h.sep; rw [Grp.hdrs_one, Grp.at_one] at hS; simpa [Grp.ps] using hS,
    h.dec _ (List.mem_singleton_self _)⟩

end

end

end

end X86.Auto.V
