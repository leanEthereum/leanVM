/-
  LeanVM.Guest.B1.Sig.SphincsHonestHyper

  `verify_lean_sphincs`'s hypertree paths hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestFors
import LeanVM.Guest.B1.Sig.ThRow
import LeanVM.Guest.B1.Sig.ClaimHint
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The hypertree's paths, honestly

Layer `l`'s path's slots hold the climb from its key `shKey l` over its siblings (`shPathNode`,
`shPathSib`), the lower layers' roots the next layer's signed slot, the top root the digest
input's cells at byte `8`. A node row holds over them (`pathNode_row`), so does a lower layer's
arm (`lowArm_sat`), a top window's (`topArm_sat`) and the whole hypertree (`spLayers_sat`), given
the layers' calls.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak

@[expose] public section

section Hyper

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E} {l : ℕ}

/-! ## The layers' positions -/

theorem shTreeL_zero : shTreeL pk m σ 0 = 32 * shTop pk m σ + shL1 pk m σ := shTree_eq
theorem shLeafL_zero : shLeafL pk m σ 0 = shL0 pk m σ := shLeaf_eq

theorem shTreeL_one : shTreeL pk m σ 1 = shTop pk m σ := by
  simp only [shTreeL, Sphincs.position, Sphincs.layerHeights, shTop]
  norm_num [Nat.div_div_eq_div_mul]

theorem shLeafL_one : shLeafL pk m σ 1 = shL1 pk m σ := by
  simp only [shLeafL, Sphincs.position, Sphincs.layerHeights, shL1]
  norm_num

theorem shTreeL_two : shTreeL pk m σ 2 = 0 := by
  have := shIndex_lt (pk := pk) (m := m) (σ := σ)
  simp only [shTreeL, Sphincs.position, Sphincs.layerHeights]
  norm_num [Nat.div_div_eq_div_mul]
  omega

theorem shLeafL_two : shLeafL pk m σ 2 = shTop pk m σ := by
  have := shTop_lt (pk := pk) (m := m) (σ := σ)
  simp only [shLeafL, Sphincs.position, Sphincs.layerHeights, shTop] at this ⊢
  norm_num [Nat.div_div_eq_div_mul]
  omega

theorem shTreeL_lt {l : ℕ} (hl : l < 3) : shTreeL pk m σ l < 2 ^ 32 := by
  have := shTop_lt (pk := pk) (m := m) (σ := σ)
  have := shL1_lt (pk := pk) (m := m) (σ := σ)
  interval_cases l
  · rw [shTreeL_zero]; omega
  · rw [shTreeL_one]; omega
  · rw [shTreeL_two]; omega

theorem shLeafL_lt {l : ℕ} (hl : l < 3) : shLeafL pk m σ l < 2 ^ 20 := by
  have := shTop_lt (pk := pk) (m := m) (σ := σ)
  have := shL1_lt (pk := pk) (m := m) (σ := σ)
  have := shL0_lt (pk := pk) (m := m) (σ := σ)
  interval_cases l
  · rw [shLeafL_zero]; omega
  · rw [shLeafL_one]; omega
  · rw [shLeafL_two]; omega

theorem shWin_zero : shWin pk m σ 0 = shL0 pk m σ := rfl
theorem shWin_one : shWin pk m σ 1 = shL1 pk m σ := rfl

theorem shWin_low {l : ℕ} (hl : l < 2) : shWin pk m σ l = shLeafL pk m σ l := by
  interval_cases l
  · rw [shLeafL_zero]; rfl
  · rw [shLeafL_one]; rfl

theorem shWin_top {w : ℕ} (hw : w < 3) :
    shWin pk m σ (w + 2) = shTop pk m σ / 2 ^ (7 * w) % 2 ^ (7 - w / 2) := by
  interval_cases w <;> simp [shWin]

theorem shHeight_le (l : ℕ) : shHeight l ≤ 20 := by unfold shHeight; split_ifs <;> omega

theorem shHeight_low {l : ℕ} (hl : l < 2) : shHeight l = 5 := by unfold shHeight; split_ifs <;> omega

/-! ## What a verifying signature gives the paths -/

/-- The layers' keys are values and the top path reaches the key's root. -/
structure HyperOk (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : Prop where
  key : ∀ l < 3, (shKey pk m σ l).length = 20
  root : shPathNode pk m σ 2 20 = shRoot pk

theorem hyperOk_of_verify (hv : Sphincs.verifyWithKeccak pk m σ = true) : HyperOk pk m σ := by
  obtain ⟨hw, hr⟩ := sph_verify_parts hv
  exact ⟨fun l hl => length_shKey_of (hw l hl), hr⟩

theorem length_shPathNode (hk : (shKey pk m σ l).length = 20) (z : ℕ) :
    (shPathNode pk m σ l z).length = 20 := by
  show (climbAt _ _ _ _ z).length = 20
  cases z
  · exact hk
  · exact length_tweakableHash _ _ _

/-- A tree node over two children's 40 bytes is one step. -/
theorem treeNode_kstep {P : List UInt8} (hP : P.length = 20) (layer tree z i : ℕ) {x : List UInt8}
    (hx : x.length ≤ 40) :
    Id.run (Sphincs.treeNode (m := Id) keccakF1600 P layer tree z i x) =
      kstep (P ++ HashSig.address layer tree Sphincs.AddressType.tree 0 z i) x := by
  show Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 P _ x) = _
  refine sp_th_kstep ?_
  simp [HashSig.address, hP]
  omega

theorem shPathNode_kstep {l z : ℕ} (hl : l < 3) (hk : (shKey pk m σ l).length = 20) (hz : z < shHeight l) :
    shPathNode pk m σ l (z + 1) = kstep (shP pk ++ HashSig.address l (shTreeL pk m σ l)
      Sphincs.AddressType.tree 0 (z + 1) (shLeafL pk m σ l / 2 ^ (z + 1)))
      (if shLeafL pk m σ l / 2 ^ z % 2 = 0 then shPathNode pk m σ l z ++ shPathSib σ l z
        else shPathSib σ l z ++ shPathNode pk m σ l z) := by
  show Id.run (Sphincs.treeNode (m := Id) keccakF1600 (shP pk) l (shTreeL pk m σ l) (z + 1) _ _) = _
  refine treeNode_kstep length_shP _ _ _ _ ?_
  have h1 := length_shPathNode (z := z) hk
  have h2 := length_shPathSib (σ := σ) hl hz
  unfold shPathNode at h1
  split_ifs <;> (rw [List.length_append]; omega)

/-! ## The slots -/

theorem hyper_cur_even (l z : ℕ) :
    sphHonest pk m σ rd bb p (.cur l (2 * z)) = slotCell (shPathNode pk m σ l z) 0 := by
  show slotCell (shPathNode pk m σ l (2 * z / 2)) (2 * z % 2) = _
  rw [show 2 * z / 2 = z by omega, show 2 * z % 2 = 0 by omega]

theorem hyper_cur_odd (l z : ℕ) :
    sphHonest pk m σ rd bb p (.cur l (2 * z + 1)) = slotCell (shPathNode pk m σ l z) 1 := by
  show slotCell (shPathNode pk m σ l ((2 * z + 1) / 2)) ((2 * z + 1) % 2) = _
  rw [show (2 * z + 1) / 2 = z by omega, show (2 * z + 1) % 2 = 1 by omega]

theorem hyper_sib_even (l z : ℕ) :
    sphHonest pk m σ rd bb p (.sib l (2 * z)) = slotCell (shPathSib σ l z) 0 := by
  show slotCell (shPathSib σ l (2 * z / 2)) (2 * z % 2) = _
  rw [show 2 * z / 2 = z by omega, show 2 * z % 2 = 0 by omega]

theorem hyper_sib_odd (l z : ℕ) :
    sphHonest pk m σ rd bb p (.sib l (2 * z + 1)) = slotCell (shPathSib σ l z) 1 := by
  show slotCell (shPathSib σ l ((2 * z + 1) / 2)) ((2 * z + 1) % 2) = _
  rw [show (2 * z + 1) / 2 = z by omega, show (2 * z + 1) % 2 = 1 by omega]

theorem hyper_spCur_even (l z : ℕ) :
    (spCur l (2 * z) : Tm SphName).eval (sphHonest pk m σ rd bb p) = slotCell (shPathNode pk m σ l z) 0 := by
  by_cases h : z = 0
  · subst h
    show slotCell (shKey pk m σ l) 0 = slotCell (shPathNode pk m σ l 0) 0
    rfl
  · have : ¬ 2 * z < 2 := by omega
    simp only [spCur, this, ↓reduceIte]
    exact hyper_cur_even l z

theorem hyper_spCur_odd (l z : ℕ) :
    (spCur l (2 * z + 1) : Tm SphName).eval (sphHonest pk m σ rd bb p) =
      slotCell (shPathNode pk m σ l z) 1 := by
  by_cases h : z = 0
  · subst h
    show slotCell (shKey pk m σ l) 1 = slotCell (shPathNode pk m σ l 0) 1
    rfl
  · have : ¬ 2 * z + 1 < 2 := by omega
    simp only [spCur, this, ↓reduceIte]
    exact hyper_cur_odd l z

/-! ## The prefix cells -/

theorem rho_tl {l : ℕ} (hl : l < 3) : (spTl l : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (leNat (shP pk) / 2 ^ 128 +
      2 ^ 32 * (l + 2 ^ 40 * be4 (shTreeL pk m σ l) + 2 ^ 72 * Sphincs.AddressType.tree)) := by
  have hp := p4_lt (pk := pk)
  interval_cases l
  · rw [tl0_eval rho_h4 hp shHx_idx shTop_lt shL1_lt, shTreeL_zero]
    refine congrArg eOfNat192 ?_
    simp only [Sphincs.AddressType.tree]
    ring
  · rw [tl1_eval rho_h4 hp shHx_idx shTop_lt, shTreeL_one]
    refine congrArg eOfNat192 ?_
    simp only [Sphincs.AddressType.tree]
    ring
  · rw [tl2_eval rho_h4 hp, shTreeL_two, be4_zero]
    refine congrArg eOfNat192 ?_
    simp only [Sphincs.AddressType.tree]
    ring

theorem rho_tl_limb2 {l : ℕ} (hl : l < 3) :
    ((spTl l : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0 := by
  rw [rho_tl hl]
  have := p4_lt (pk := pk)
  have := be4_lt (shTreeL pk m σ l)
  exact eOfNat192_limb2 (by simp only [Sphincs.AddressType.tree]; omega)

/-- **A path node's prefix cells spell `P ‖ ADRS`** of its address, when its address cell is the
number of the address's height and index. -/
theorem hyperPre {l z j : ℕ} (hl : l < 3) (hz : z < 256) {a : Tm SphName}
    (ha : a.eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * 0 + 2 ^ 40 * z + 2 ^ 48 * be4 j)) :
    thPre ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p))
      ((spTl l : Tm SphName).eval (sphHonest pk m σ rd bb p)) (a.eval (sphHonest pk m σ rd bb p)) =
      shP pk ++ HashSig.address l (shTreeL pk m σ l) Sphincs.AddressType.tree 0 z j :=
  pre_of length_shP (p4 := leNat (shP pk) / 2 ^ 128) (by omega) (shTreeL_lt hl)
    (by simp [Sphincs.AddressType.tree]) (by norm_num) hz rho_c0 rfl (rho_tl hl) ha

/-! ## A node's row -/

/-- **A path node's row holds** over the honest slots, its children in the order of its leaf's
bit, its output cells holding the node at byte `p'`. -/
theorem pathNode_row {l z : ℕ} (hl : l < 3) (hk : (shKey pk m σ l).length = 20) (hz1 : 1 ≤ z)
    (hz : z ≤ shHeight l) {a : Tm SphName} {j : ℕ}
    (ha : a.eval (sphHonest pk m σ rd bb p) = eOfNat192 (2 ^ 8 * 0 + 2 ^ 40 * z + 2 ^ 48 * be4 j))
    (hj : j = shLeafL pk m σ l / 2 ^ z)
    {bit p' : ℕ} (hbit : bit = shLeafL pk m σ l / 2 ^ (z - 1) % 2) {outs : List (Tm SphName)}
    (hlen : outs.length = placedCells (placeAt p'))
    (hp : placedBytes (placeAt p') (outs.map (Tm.eval (sphHonest pk m σ rd bb p))) = shPathNode pk m σ l z)
    (ho : ∀ x ∈ outs.map (Tm.eval (sphHonest pk m σ rd bb p)), x.limb 2 = 0) :
    (if bit = 0 then thNode spC0 (spTl l) a [spCur l (2 * z - 2), spCur l (2 * z - 1)]
        [sv (.sib l (2 * z - 2)), sv (.sib l (2 * z - 1))] outs p'
      else thNode spC0 (spTl l) a [sv (.sib l (2 * z - 2)), sv (.sib l (2 * z - 1))]
        [spCur l (2 * z - 2), spCur l (2 * z - 1)] outs p').Sat rd (sphHonest pk m σ rd bb p) := by
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  have e2 : 2 * (z + 1) - 2 = 2 * z := by omega
  have e1 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
  rw [e2, e1]
  subst hj
  have h20 := shHeight_le l
  have hpre := hyperPre (pk := pk) (m := m) (σ := σ) (rd := rd) (bb := bb) (p := p) hl (z := z + 1) (by omega) ha
  have hv := shPathNode_kstep (pk := pk) (m := m) (σ := σ) hl hk (z := z) (by omega)
  have hN : 2 ^ 8 * 0 + 2 ^ 40 * (z + 1) + 2 ^ 48 * be4 (shLeafL pk m σ l / 2 ^ (z + 1)) < 2 ^ 80 :=
    addr_lt (l0 := 0) (by norm_num) (by omega)
  have hW : (shPathNode pk m σ l z).length = 20 := length_shPathNode hk z
  have hY : (shPathSib σ l z).length = 20 := length_shPathSib hl (by omega)
  rw [Nat.add_sub_cancel] at hbit
  by_cases hb : bit = 0
  · rw [ite_eq_left hb]
    refine nodePlaced_sat hpre ha hN rho_c0_limb2 (rho_tl_limb2 hl) hW hY (hyper_spCur_even l z)
      (hyper_spCur_odd l z) (hyper_sib_even l z) (hyper_sib_odd l z) hlen ?_ ho
    rw [hp, hv, ite_eq_left (by omega)]
  · rw [ite_eq_right hb]
    refine nodePlaced_sat hpre ha hN rho_c0_limb2 (rho_tl_limb2 hl) hY hW (hyper_sib_even l z)
      (hyper_sib_odd l z) (hyper_spCur_even l z) (hyper_spCur_odd l z) hlen ?_ ho
    rw [hp, hv, ite_eq_right (by omega)]

/-- The output cells of a node written to its slot `cur l (2 z)`. -/
theorem curOut_facts (hk : (shKey pk m σ l).length = 20) (z : ℕ) :
    ([spCur l (2 * z), spCur l (2 * z + 1)] : List (Tm SphName)).length = placedCells (placeAt 0) ∧
    placedBytes (placeAt 0) (([spCur l (2 * z), spCur l (2 * z + 1)] : List (Tm SphName)).map
      (Tm.eval (sphHonest pk m σ rd bb p))) = shPathNode pk m σ l z ∧
    ∀ x ∈ (([spCur l (2 * z), spCur l (2 * z + 1)] : List (Tm SphName)).map
      (Tm.eval (sphHonest pk m σ rd bb p))), x.limb 2 = 0 := by
  refine ⟨by rw [placedCells_zero]; rfl, ?_, ?_⟩
  · show placedBytes (placeAt 0) [(spCur l (2 * z) : Tm SphName).eval (sphHonest pk m σ rd bb p),
      (spCur l (2 * z + 1) : Tm SphName).eval (sphHonest pk m σ rd bb p)] = _
    rw [hyper_spCur_even, hyper_spCur_odd]
    exact length_slotCell_placed _ (length_shPathNode hk z)
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show ((spCur l (2 * z) : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0
      rw [hyper_spCur_even]; exact slotCell_limb2 _ _
    · show ((spCur l (2 * z + 1) : Tm SphName).eval (sphHonest pk m σ rd bb p)).limb 2 = 0
      rw [hyper_spCur_odd]; exact slotCell_limb2 _ _

/-! ## A lower layer's arm -/

theorem acc_low {l : ℕ} (hl : l < 2) :
    (spAccEq 1 (34 + l) (shWin pk m σ l * 2 ^ (80 - 8 * l))).Sat rd (sphHonest pk m σ rd bb p) := by
  have hw : spWrites 1 (34 + l) = true := by interval_cases l <;> decide
  have := acc_sat (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) (q := 1) (s := 34 + l)
    (by norm_num) (by omega) hw
  have hk : shKv pk m σ (34 + l) = shWin pk m σ l := (shWin_kv (by omega)).symm
  rw [hk] at this
  have hc : spCst (34 + l) (shWin pk m σ l) 1 = shWin pk m σ l * 2 ^ (80 - 8 * l) := by
    interval_cases l <;> simp [spCst]
  rwa [hc] at this

/-- **A lower layer's arm holds** at its leaf. -/
theorem lowArm_sat {l : ℕ} (hl : l < 2) (h : HyperOk pk m σ) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (spLowArm l (shWin pk m σ l)) := by
  have hk := h.key l (by omega)
  have hb := shWin_low (pk := pk) (m := m) (σ := σ) hl
  have hlt := shLeafL_lt (pk := pk) (m := m) (σ := σ) (l := l) (by omega)
  unfold spLowArm
  rw [Cmd.satList_append]
  refine ⟨?_, ?_⟩
  · rw [spLowPath, Cmd.satList_unroll]
    intro z hz1 hz6
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
    have ha : (spInner z (shWin pk m σ l / 2 ^ z) : Tm SphName).eval (sphHonest pk m σ rd bb p) =
        eOfNat192 (2 ^ 8 * 0 + 2 ^ 40 * z + 2 ^ 48 * be4 (shWin pk m σ l / 2 ^ z)) := lowPath_a (by omega)
    have hj : shWin pk m σ l / 2 ^ z = shLeafL pk m σ l / 2 ^ z := by rw [hb]
    have hbit : shWin pk m σ l / 2 ^ (z - 1) % 2 = shLeafL pk m σ l / 2 ^ (z - 1) % 2 := by rw [hb]
    by_cases h5 : z = 5
    · subst h5
      have hS : shSigned pk m σ (l + 1) = shPathNode pk m σ l 5 := by
        have : shHeight l = 5 := shHeight_low hl
        show shSigned pk m σ (l + 1) = _
        rw [← this]; rfl
      simp only [↓reduceIte]
      refine pathNode_row (l := l) (by omega) hk (by omega) (by rw [shHeight_low hl]) ha hj hbit
        (outs := [sv (.signed (l + 1) 0), sv (.signed (l + 1) 1)]) (p' := 0) ?_ ?_ ?_
      · rw [placedCells_zero]; rfl
      · show placedBytes (placeAt 0) [slotCell (shSigned pk m σ (l + 1)) 0, slotCell (shSigned pk m σ (l + 1)) 1] = _
        rw [hS]
        exact length_slotCell_placed _ (length_shPathNode hk 5)
      · intro x hx
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact slotCell_limb2 _ _
    · simp only [h5, ↓reduceIte]
      obtain ⟨c1, c2, c3⟩ := curOut_facts (rd := rd) (bb := bb) (p := p) (pk := pk) (m := m) (σ := σ) hk z
      exact pathNode_row (l := l) (by omega) hk (by omega) (by rw [shHeight_low hl]; omega) ha hj hbit c1 c2 c3
  · refine ⟨?_, ?_⟩
    · show sphHonest pk m σ rd bb p (.hx l) = word (shWin pk m σ l) 0
      have hw : shWin pk m σ l < 2 ^ 64 := by rw [hb]; omega
      have hx : sphHonest pk m σ rd bb p (.hx l) = eOfNat192 (shWin pk m σ l) := by
        interval_cases l
        · exact shHx_idx.h0
        · exact shHx_idx.h1
      rw [hx, word_eq0 (by omega)]
    · exact ⟨acc_low hl, trivial⟩

end Hyper

end
end LeanVM.Guest.B1.Sig
