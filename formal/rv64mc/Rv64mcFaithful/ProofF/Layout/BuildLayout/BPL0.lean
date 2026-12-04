/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BPL0

  **The placements' loop, its facts** (for `GPL`): which columns take which arm of `placementRust`
  (`col_class`), the next placement from the guards (`pls_step`), a placements' buffer owning its block only
  (`pel_blocks`), and `Pl0` split into `Post1` and the slots it adds (`PlX`, `pl0_split`, `pl0_join`).

  ## Main results

  * `col_class`, `pls_step`, `pl_own`, `pl_slot`, `pl_none`, `mapM_length`, `pls_length`, `pel_blocks`
  * `bv_c1`, `hd_lo`, `hd_spare`, `hd_in`, `hd_hi`, `hd_out`, `hd_a1`
  * `PlX`, `pl0_split`, `pl0_join`, `pl0_regs`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BIx

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)

/-- **The arms of `placementRust` by column**, as the code's comparisons split them: own below `66`, at `80` and
from `131`, the spare Keccak slots `c - 16` for `66` to `79`, the input slots `c - 81` for `81` to `105`, the output
lanes for `106` to `130`. -/
theorem col_class : ∀ c, c < 158 →
    ((c ≤ 65 ∨ c = 80 ∨ 131 ≤ c) → qkeccakSlotRust c = none ∧ isOutputLaneRust c = false) ∧
    (66 ≤ c ∧ c ≤ 79 → qkeccakSlotRust c = some (c - 16)) ∧
    (81 ≤ c ∧ c ≤ 105 → qkeccakSlotRust c = some (c - 81)) ∧
    (106 ≤ c ∧ c ≤ 130 → qkeccakSlotRust c = none ∧ isOutputLaneRust c = true) := by
  decide +kernel

/-- **The next placement exists** where all `158` do, and extends the first `c`. -/
theorem pls_step {K : List Nat} (hK : K.length = 158) {c : Nat} (hc : c < 158)
    (hall : ∃ ps, pls K 158 = some ps) {ps : List (Option PlacementRust)} (hps : pls K c = some ps) :
    ∃ p, placementRust (stackRust K).1 (K.getD c 0, c) = some p ∧ pls K (c + 1) = some (ps ++ [p]) := by
  obtain ⟨qs, hqs⟩ := hall
  have hz : K.zipIdx[c]? = some (K.getD c 0, c) := by
    rw [List.getElem?_zipIdx, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    simp
  have ht : K.zipIdx.take (c + 1) = K.zipIdx.take c ++ [(K.getD c 0, c)] := by
    rw [List.take_add_one, hz]; rfl
  have hall' : K.zipIdx = K.zipIdx.take (c + 1) ++ K.zipIdx.drop (c + 1) := (List.take_append_drop _ _).symm
  unfold pls at hqs hps ⊢
  rw [List.take_of_length_le (by simp [hK]), hall', List.mapM_append, ht, List.mapM_append, hps] at hqs
  rw [ht, List.mapM_append, hps]
  rcases hp : placementRust (stackRust K).1 (K.getD c 0, c) with _ | p
  · rw [List.getD_eq_getElem?_getD] at hp; simp [hp] at hqs
  · refine ⟨p, rfl, ?_⟩
    rw [List.getD_eq_getElem?_getD] at hp
    simp [hp]

/-- **Column `c` with a block of its own**: its offset exists, and is its placement's index. -/
theorem pl_own {K : List Nat} (hK : K.length = 158) {c : Nat} (hc : c < 158)
    (hall : ∃ ps, pls K 158 = some ps) {ps : List (Option PlacementRust)} (hps : pls K c = some ps)
    (hq : qkeccakSlotRust c = none) (ho : isOutputLaneRust c = false) :
    ∃ v, (stackRust K).1[c]? = some (some v) ∧ pls K (c + 1) = some (ps ++ [some ⟨K.getD c 0, v⟩]) := by
  obtain ⟨p, hp, hp1⟩ := pls_step hK hc hall hps
  simp only [placementRust, hq, ho, Bool.false_eq_true, ↓reduceIte] at hp
  rw [List.getD_eq_getElem?_getD (l := (stackRust K).1)] at hp
  rcases h : (stackRust K).1[c]? with _ | o
  · rw [h] at hp; simp at hp
  rcases o with _ | v
  · rw [h] at hp; simp at hp
  rw [h] at hp
  simp only [Option.getD_some, Option.map_some, Option.some.injEq] at hp
  exact ⟨v, rfl, by rw [hp1, ← hp]⟩

/-- **Column `c` in a Keccak slot `s`**: `offsets[4]` exists, and the index is it plus `s` shifted by the kappa. -/
theorem pl_slot {K : List Nat} (hK : K.length = 158) {c : Nat} (hc : c < 158)
    (hall : ∃ ps, pls K 158 = some ps) {ps : List (Option PlacementRust)} (hps : pls K c = some ps) {s : Nat}
    (hq : qkeccakSlotRust c = some s) :
    ∃ v, (stackRust K).1[4]? = some (some v) ∧
      pls K (c + 1) = some (ps ++ [some ⟨K.getD c 0, v + (BitVec.ofNat 64 s <<< (K.getD c 0 % 64))⟩]) := by
  obtain ⟨p, hp, hp1⟩ := pls_step hK hc hall hps
  simp only [placementRust, hq] at hp
  rw [List.getD_eq_getElem?_getD (l := (stackRust K).1)] at hp
  rcases h : (stackRust K).1[4]? with _ | o
  · rw [h] at hp; simp at hp
  rcases o with _ | v
  · rw [h] at hp; simp at hp
  rw [h] at hp
  simp only [Option.getD_some, Option.map_some, Option.some.injEq] at hp
  exact ⟨v, rfl, by rw [hp1, ← hp]⟩

/-- **An output lane**: no placement. -/
theorem pl_none {K : List Nat} (hK : K.length = 158) {c : Nat} (hc : c < 158)
    (hall : ∃ ps, pls K 158 = some ps) {ps : List (Option PlacementRust)} (hps : pls K c = some ps)
    (hq : qkeccakSlotRust c = none) (ho : isOutputLaneRust c = true) : pls K (c + 1) = some (ps ++ [none]) := by
  obtain ⟨p, hp, hp1⟩ := pls_step hK hc hall hps
  simp only [placementRust, hq, ho, ↓reduceIte, Option.some.injEq] at hp
  rw [hp1, ← hp]

/-- An `Option` `mapM` keeps the length. -/
theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
    ys.length = l.length
  | [], ys, h => by simp at h; simp [← h]
  | x :: l, ys, h => by
    rw [List.mapM_cons] at h
    rcases hx : f x with _ | y
    · simp [hx] at h
    rcases hl : l.mapM f with _ | zs
    · simp [hx, hl] at h
    simp [hx, hl] at h
    rw [← h, List.length_cons, mapM_length hl, List.length_cons]

/-- **The first `c` placements are `c`.** -/
theorem pls_length {K : List Nat} {c : Nat} (hc : c ≤ K.length) {ps : List (Option PlacementRust)}
    (h : pls K c = some ps) : ps.length = c := by
  rw [mapM_length h, List.length_take, List.length_zipIdx]; omega

/-! ## The arms' comparisons, as the code computes them from `s7 = c + 1` -/

theorem bv_c1 {c k : Nat} (hc : c < 158) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 (c + 1) + BitVec.ofNat 64 k).toNat = (c + 1 + k) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

/-- Below `66`. -/
theorem hd_lo {c : Nat} (hc : c < 158) (h1 : 1 ≤ c)
    (h : BitVec.ofNat 64 (c + 1) + 18446744073709551614#64 < 65#64) : c ≤ 65 := by
  rw [BitVec.lt_def, bv_c1 hc (by decide)] at h; simp only [BitVec.toNat_ofNat] at h; omega

/-- The spare Keccak slots. -/
theorem hd_spare {c : Nat} (hc : c < 158) (h1 : 1 ≤ c)
    (ha : 65#64 ≤ BitVec.ofNat 64 (c + 1) + 18446744073709551614#64)
    (hb : BitVec.ofNat 64 (c + 1) + 18446744073709551614#64 ≤ 78#64) : 66 ≤ c ∧ c ≤ 79 := by
  rw [BitVec.le_def, bv_c1 hc (by decide)] at ha hb; simp only [BitVec.toNat_ofNat] at ha hb; omega

/-- The input Keccak slots. -/
theorem hd_in {c : Nat} (hc : c < 158) (h1 : 1 ≤ c)
    (hd : BitVec.ofNat 64 (c + 1) + 18446744073709551534#64 ≤ 24#64) : 81 ≤ c ∧ c ≤ 105 := by
  rw [BitVec.le_def, bv_c1 hc (by decide)] at hd
  simp only [BitVec.toNat_ofNat] at hd; omega

/-- From `80` on, past the input slots: `80` and the columns from `131` have blocks of their own. -/
theorem hd_hi {c : Nat} (hc : c < 158) (h1 : 1 ≤ c)
    (hb : 78#64 < BitVec.ofNat 64 (c + 1) + 18446744073709551614#64)
    (hd : 24#64 < BitVec.ofNat 64 (c + 1) + 18446744073709551534#64)
    (he : 25#64 ≤ BitVec.ofNat 64 (c + 1) + 18446744073709551509#64) : c = 80 ∨ 131 ≤ c := by
  rw [BitVec.lt_def, bv_c1 hc (by decide)] at hb hd; rw [BitVec.le_def, bv_c1 hc (by decide)] at he
  simp only [BitVec.toNat_ofNat] at hb hd he; omega

/-- The output lanes. -/
theorem hd_out {c : Nat} (hc : c < 158) (h1 : 1 ≤ c)
    (he : BitVec.ofNat 64 (c + 1) + 18446744073709551509#64 < 25#64) : 106 ≤ c ∧ c ≤ 130 := by
  rw [BitVec.lt_def, bv_c1 hc (by decide)] at he
  simp only [BitVec.toNat_ofNat] at he; omega

/-- `a1 = s7 - 1`. -/
theorem hd_a1 {c : Nat} (hc : c < 158) : BitVec.ofNat 64 (c + 1) + 18446744073709551615#64 = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq; rw [bv_c1 hc (by decide)]; simp only [BitVec.toNat_ofNat]; omega

/-- **A placements' buffer owns its block only.** -/
theorem pel_blocks {M : MachineState} {ptr : Word} {c : Nat} {xs : List (Option PlacementRust)} {bs : List Hole}
    (h : BufW 24 PEl M ptr c xs bs) : bs = Alloc.Hyps.oldBlocks c ptr.toNat 24 := by
  obtain ⟨buf, ebs, -, -, -, hbuf, hl, he, rfl⟩ := h
  have : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (hl ▸ hk) hk).2
  rw [this, List.append_nil]
  exact FReserve.bufH_old hbuf (by decide)

/-- **The slots `Pl0` adds to `Post1`**: the kappas' capacity, the offsets' size and buffer, the stack's log, the
allocator's `HoleList`, `t1` the `sret`, and the zero at `sp + 0xe8`. -/
def PlX (V : Frame.Ent) (rows : List Word) (r : Reg → Word) (M : MachineState) (bO : List Hole) : Prop :=
  M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    M.getMem (sl V.sp 0xd8) = BitVec.ofNat 64 (16 * 158) ∧
    BufW 16 OEl M (r .x19) 158 (stackRust (kapE V.R0 V.m0 rows 6)).1 bO ∧
    M.getMem (sl V.sp 0xe0) = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 rows 6)).2 ∧
    M.getMem (sl V.sp 0xc8) = 0xa0002010#64 ∧ r .x6 = V.R0 .x10 ∧ M.getMem (sl V.sp 0xe8) = 0#64

/-- **`Pl0` as `Post1`** at any registers agreeing on `sp`, the kappas' and with `s4 = 6`. -/
theorem pl0_split {V : Frame.Ent} {rows : List Word} {D : Nat} {Bt : List Hole} {r r0 : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : Pl0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv) (h2 : r0 .x2 = r .x2) (h21 : r0 .x21 = r .x21)
    (h22 : r0 .x22 = r .x22) (h20 : r0 .x20 = 6#64) :
    ∃ bO, Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D (bO ++ Bt) r0 M g lv ∧ PlX V rows r M bO := by
  obtain ⟨bK, bO, hP0, hd0, hK, e22, hd8, hO, he0, hc8, h6, he8⟩ := h
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hR⟩ := hP0
  rw [List.append_assoc bK] at hB
  refine ⟨bO, ⟨bK, ⟨bh, bT, bu, bl, bc, ⟨{ hB with hsp := h2.trans hB.hsp }, hF, hH⟩, by simpa using hR⟩,
    by rw [h21]; exact hK, by rw [h22, e22, kap_length_six], h20⟩, hd0, hd8, hO, he0, hc8, h6, he8⟩

/-- **`Post1` and the slots as `Pl0`.** -/
theorem pl0_join {V : Frame.Ent} {rows : List Word} {D : Nat} {Bt bO : List Hole} {r r0 : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D (bO ++ Bt) r0 M g lv) (hX : PlX V rows r M bO)
    (h2 : r .x2 = r0 .x2) (h21 : r .x21 = r0 .x21) (h22 : r .x22 = r0 .x22) :
    Pl0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv := by
  obtain ⟨bK, hP0, hK, e22, -⟩ := h
  obtain ⟨hd0, hd8, hO, he0, hc8, h6, he8⟩ := hX
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hR⟩ := hP0
  rw [← List.append_assoc bK] at hB
  refine ⟨bK, bO, ⟨bh, bT, bu, bl, bc, ⟨{ hB with hsp := h2.trans hB.hsp }, hF, hH⟩, by simpa using hR⟩, hd0,
    by rw [h21]; exact hK, by rw [h22, e22, kap_length_six], hd8, hO, he0, hc8, h6, he8⟩

/-- **`Pl0` at new registers** agreeing on `sp`, `t1`, the offsets' and the kappas'. -/
theorem pl0_regs {V : Frame.Ent} {rows : List Word} {D : Nat} {Bt : List Hole} {r r' : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : Pl0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv) (h2 : r' .x2 = r .x2) (h6 : r' .x6 = r .x6)
    (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22) :
    Pl0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r' M g lv := by
  obtain ⟨bK, bO, hP0, hd0, hK, e22, hd8, hO, he0, hc8, e6, he8⟩ := h
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hR⟩ := hP0
  exact ⟨bK, bO, ⟨bh, bT, bu, bl, bc, ⟨{ hB with hsp := h2.trans hB.hsp }, hF, hH⟩, hR⟩, hd0, by rw [h21]; exact hK,
    h22.trans e22, hd8, by rw [h19]; exact hO, he0, hc8, h6.trans e6, he8⟩

end Rv64mc.ProofF.Layout.BuildLayout
