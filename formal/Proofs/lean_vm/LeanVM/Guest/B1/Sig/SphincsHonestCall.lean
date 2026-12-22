/-
  LeanVM.Guest.B1.Sig.SphincsHonestCall

  A layer's call of `sp_layer` holds at the honest words of a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestRef
public import LeanVM.Guest.B1.Sig.SpLayerHonest
import Mathlib.Tactic.IntervalCases

/-!
# A layer's call, honestly

`spLayerCall_sat`: layer `l`'s call `sp_layer(c0, t_l, kp_l, signed_l, tabs, edges)` holds at the
honest words of a verifying signature, by `sl_honest` at the call's data (`shSlData`): `P`, the
index, the layer, the layer's part of the signature and the slot it signs. The call's cells spell
`P ‖ ADRS` (`shLayerCells`), the slot is the signed value's cells, the digits sum to the target
(`sph_verify_parts`) and the edges are the layer's key stream's.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

section Call

/-! ## The cells -/

/-- **A layer's cells from its prefix**: if `c0`, `t` and `kp` spell `P ‖ ADRS` of type zero, the
call's cells are `SpLayerCells`. -/
theorem spLayerCells_of_pre {ρ : LName → E} {c0 t kp : E} (h0 : ρ .c0 = c0) (h1 : ρ .t = t)
    (h2 : ρ .kp = kp) {P : List UInt8} {l tree leaf : ℕ} (hP : P.length = 20)
    (h : thPre c0 t kp = P ++ HashSig.address l tree 0 leaf 0 0) : SpLayerCells ρ P l tree leaf := by
  rw [spl_thPre_eq] at h
  have e : P ++ HashSig.address l tree 0 leaf 0 0 = P.take 16 ++ (P.drop 16 ++ HashSig.bigEndian 1 l ++
      HashSig.bigEndian 8 tree ++ 0 :: (HashSig.bigEndian 4 leaf).take 2) ++
      ((HashSig.bigEndian 4 leaf).drop 2 ++ List.replicate 8 0) := by
    have hb : HashSig.bigEndian 4 0 = [0, 0, 0, 0] := by native_decide
    rw [HashSig.address, hb, show HashSig.bigEndian 1 0 = [0] from by native_decide]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ,
      List.replicate_zero]
    rw [← List.append_assoc (List.take 16 P), List.take_append_drop,
      ← List.append_assoc (List.take 2 _), List.take_append_drop]
  rw [e] at h
  obtain ⟨h12, hk⟩ := List.append_inj h (by simp [hP])
  obtain ⟨hc, ht⟩ := List.append_inj h12 (by simp [hP])
  have hl : P.length = 20 := hP
  refine ⟨hP, ?_, ?_, ?_⟩
  · rw [h0, hc]
  · rw [h1]; simpa using ht
  · rw [h2]; simpa using hk

/-! ## The numbers of a layer's cells -/

theorem spAdr_layer (l tree leaf : ℕ) :
    spAdr l tree 0 leaf 0 0 = l + 2 ^ 40 * be4 tree + 2 ^ 80 * be4 leaf := by
  unfold spAdr
  rw [be4_zero]
  simp

/-- The T cell's number: `P`'s last word, the layer, the tree and the key pair's first two bytes. -/
theorem tcell_num {p4 l tree leaf : ℕ} (hl : l < 256) (hleaf : leaf < 2 ^ 24) :
    p4 + 2 ^ 32 * (spAdr l tree 0 leaf 0 0 % 2 ^ 96) =
      p4 + 2 ^ 32 * l + 2 ^ 72 * be4 tree + 2 ^ 120 * (leaf / 2 ^ 16 % 256) := by
  rw [spAdr_layer]
  have h := be4_lt tree
  have e : be4 leaf = 2 ^ 8 * (leaf / 2 ^ 16 % 256) + 2 ^ 16 * (leaf / 2 ^ 8 % 256) +
      2 ^ 24 * (leaf % 256) := by unfold be4; omega
  rw [e]
  generalize be4 tree = B at *
  omega

/-- The key pair's cell's number: the key pair's last two bytes. -/
theorem kcell_num {l tree leaf : ℕ} (hl : l < 256) (hleaf : leaf < 2 ^ 24) :
    spAdr l tree 0 leaf 0 0 / 2 ^ 96 = leaf / 2 ^ 8 % 256 + 2 ^ 8 * (leaf % 256) := by
  rw [spAdr_layer]
  have h := be4_lt tree
  have e : be4 leaf = 2 ^ 8 * (leaf / 2 ^ 16 % 256) + 2 ^ 16 * (leaf / 2 ^ 8 % 256) +
      2 ^ 24 * (leaf % 256) := by unfold be4; omega
  rw [e]
  generalize be4 tree = B at *
  omega

section Honest

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

theorem rho_tcell {l : ℕ} (hl : l < 3) : (spTc l : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (leNat (shP pk) / 2 ^ 128 + 2 ^ 32 * (spAdr l (shTreeL pk m σ l) 0 (shLeafL pk m σ l) 0 0 %
      2 ^ 96)) := by
  have hp := p4_lt (pk := pk)
  have h0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have h1 := shL1_lt (pk := pk) (m := m) (σ := σ)
  have h2 := shTop_lt (pk := pk) (m := m) (σ := σ)
  interval_cases l
  · rw [tc0_eval rho_h4 hp shHx_idx h2 h1, shTreeL_zero, shLeafL_zero, tcell_num (by norm_num) (by omega)]
    congr 1
    omega
  · rw [tc1_eval rho_h4 hp shHx_idx h2, shTreeL_one, shLeafL_one, tcell_num (by norm_num) (by omega)]
    congr 1
    omega
  · rw [tc2_eval rho_h4 hp shHx_idx h2, shTreeL_two, shLeafL_two, tcell_num (by norm_num) (by omega), be4_zero]
    congr 1

theorem rho_kcell {l : ℕ} (hl : l < 3) : (spKp l : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (spAdr l (shTreeL pk m σ l) 0 (shLeafL pk m σ l) 0 0 / 2 ^ 96) := by
  have h0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have h1 := shL1_lt (pk := pk) (m := m) (σ := σ)
  have h2 := shTop_lt (pk := pk) (m := m) (σ := σ)
  interval_cases l
  · rw [kp0_eval shHx_idx h0, shLeafL_zero, kcell_num (by norm_num) (by omega)]
    congr 1
    omega
  · rw [kp1_eval shHx_idx h1, shLeafL_one, kcell_num (by norm_num) (by omega)]
    congr 1
    omega
  · rw [kp2_eval shHx_idx h2, shLeafL_two, kcell_num (by norm_num) (by omega)]
    congr 1
    omega

/-- **A layer's prefix cells spell `P ‖ ADRS`** of its tree and key pair. -/
theorem layer_pre {l : ℕ} (hl : l < 3) :
    thPre ((spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p))
      ((spTc l : Tm SphName).eval (sphHonest pk m σ rd bb p))
      ((spKp l : Tm SphName).eval (sphHonest pk m σ rd bb p)) =
      shP pk ++ HashSig.address l (shTreeL pk m σ l) 0 (shLeafL pk m σ l) 0 0 := by
  have hl3 := shLeafL_lt (pk := pk) (m := m) (σ := σ) hl
  exact thPre_adr length_shP (by omega) (shTreeL_lt hl) (by norm_num) rho_c0 (rho_tcell hl) (rho_kcell hl)

/-! ## The call's data -/

/-- **Layer `l`'s call's data**, as `Prover.sphincsLayer` reads it. -/
def shSlData (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) (l : ℕ) : SlData :=
  ⟨shP pk, shIndex pk m σ, l, shPart σ l, shSigned pk m σ l⟩

/-- The call's arguments' words. -/
noncomputable def shArgs (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature)
    (rd : Reader) (bb p : E) (l : ℕ) : List E :=
  (spLayerArgs l).map (Tm.eval (sphHonest pk m σ rd bb p))

theorem shSlData_ctr (l : ℕ) : (shSlData pk m σ l).ctr = (shPart σ l).take 4 := by
  show ((shPart σ l).take (4 + Sphincs.chainCount * HashSig.valueBytes)).take 4 = _
  rw [List.take_take]
  rfl

theorem shSlData_digits (l : ℕ) : (shSlData pk m σ l).digits = shDigits pk m σ l := by
  unfold SlData.digits shDigits
  rw [shSlData_ctr]
  rfl

theorem shSlData_ends (l : ℕ) : (shSlData pk m σ l).ends = (shEnds pk m σ l).flatten := by
  unfold SlData.ends shEnds
  rw [shSlData_digits]
  rfl

theorem length_shSigned (h : HyperOk pk m σ) : ∀ l < 4, (shSigned pk m σ l).length = 20
  | 0, _ => length_kHash _
  | l + 1, hl => length_shPathNode (l := l) (h.key l (by omega)) (shHeight l)

/-- **The layer's key is the hash of its chains' ends**: what its WOTS+C signature reaches. -/
theorem shKey_tweak (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 (shP pk)
      (HashSig.address l (shTreeL pk m σ l) Sphincs.OverPermutation.AddressType.wotsPublicKey (shLeafL pk m σ l))
      (shEnds pk m σ l).flatten) = shKey pk m σ l := by
  obtain ⟨hw, -⟩ := sph_verify_parts hv
  have h := hw l hl
  have hs := (shWots_some h).2
  unfold shWots Sphincs.OverPermutation.wotsPublicKeyFromSignature at h
  simp only [Id.run_bind] at h
  have e : ((shPart σ l).take (4 + Sphincs.chainCount * HashSig.valueBytes)).take 4 =
      (shPart σ l).take 4 := by rw [List.take_take]; rfl
  rw [e] at h
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, Id.run_bind, Id.run_map, Option.some.injEq] at h
  rw [← h]
  unfold shEnds shDigits
  rw [mapM_id']

theorem shSlData_key (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    (shSlData pk m σ l).key = shKey pk m σ l := by
  rw [← shKey_tweak hv hl, ← shSlData_ends]
  rfl

/-- The edges `sp_layer` reads are its key stream's. -/
theorem shEdge_layer {l : ℕ} (hl : l < 3) :
    shEdgeE pk m σ (2 * l + 2) = (Prover.keyStream (shEnds pk m σ l).flatten).2.getD 0 0 ∧
      shEdgeE pk m σ (2 * l + 3) = (Prover.keyStream (shEnds pk m σ l).flatten).2.getD 1 0 := by
  interval_cases l <;> exact ⟨rfl, rfl⟩

/-- **A layer's commands hold at the call's honest words** of a verifying signature: `sl_honest` at the
call's data. -/
theorem spLayer_sl (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hbb : ∀ v < 256, LoadHolds rd bb v (word v 0)) (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ}
    (hl : l < 3) :
    Cmd.SatList rd (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l)) spLayerRef.body := by
  have hy := hyperOk_of_verify hv
  obtain ⟨hslot, htail, hz3, hz4⟩ := slot_facts (length_shSigned hy l (by omega))
  have hpart := length_shPart (σ := σ) hl
  have hsig : 804 ≤ (shSlData pk m σ l).sig.length := by
    show 804 ≤ (shPart σ l).length
    rw [hpart]
    split_ifs <;> omega
  have hsum : (shSlData pk m σ l).digits.sum = Sphincs.targetSum := by
    rw [shSlData_digits]
    exact (shWots_some ((sph_verify_parts hv).1 l hl)).2
  have hl3 := shLeafL_lt (pk := pk) (m := m) (σ := σ) hl
  have hkc : (spKp l : Tm SphName).eval (sphHonest pk m σ rd bb p) =
      eOfNat192 (shLeafL pk m σ l / 2 ^ 8 % 256 + 2 ^ 8 * (shLeafL pk m σ l % 256)) := by
    rw [rho_kcell hl, kcell_num (by omega) (by omega)]
  have e0 : (shArgs pk m σ rd bb p l).getD 0 0 = (spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p) := rfl
  have e1 : (shArgs pk m σ rd bb p l).getD 1 0 = (spTc l : Tm SphName).eval (sphHonest pk m σ rd bb p) := rfl
  have e2 : (shArgs pk m σ rd bb p l).getD 2 0 = (spKp l : Tm SphName).eval (sphHonest pk m σ rd bb p) := rfl
  have e3 : (shArgs pk m σ rd bb p l).getD 3 0 = slotCell (shSigned pk m σ l) 0 := rfl
  have e4 : (shArgs pk m σ rd bb p l).getD 4 0 = slotCell (shSigned pk m σ l) 1 := rfl
  have e5 : (shArgs pk m σ rd bb p l).getD 5 0 = bb := rfl
  have e6 : (shArgs pk m σ rd bb p l).getD 6 0 = shEdgeE pk m σ (2 * l + 2) := rfl
  have e7 : (shArgs pk m σ rd bb p l).getD 7 0 = shEdgeE pk m σ (2 * l + 3) := rfl
  exact sl_honest (rd := rd) (D := shSlData pk m σ l) (args := shArgs pk m σ rd bb p l) hm
    (by rw [e5]; exact hbb) hsig
    (spLayerCells_of_pre (c0 := (spC0 : Tm SphName).eval (sphHonest pk m σ rd bb p))
      (t := (spTc l : Tm SphName).eval (sphHonest pk m σ rd bb p))
      (kp := (spKp l : Tm SphName).eval (sphHonest pk m σ rd bb p)) e0 e1 e2 length_shP (layer_pre hl))
    (by rw [e3, e4]; exact hslot) (by rw [e4]; exact htail) hsum
    (fun j hj => by
      interval_cases j
      · rw [e0]; exact rho_c0_limb2
      · rw [e1, rho_tcell hl]
        have := p4_lt (pk := pk)
        have := Nat.mod_lt (spAdr l (shTreeL pk m σ l) 0 (shLeafL pk m σ l) 0 0) (show 2 ^ 96 > 0 by positivity)
        exact eOfNat192_limb2 (by omega)
      · rw [e2, hkc]; exact eOfNat192_limb2 (by omega)
      · rw [e3]; exact slotCell_limb2 _ _
      · rw [e4]; exact slotCell_limb2 _ _)
    (by rw [e2, hkc]; exact limb1_shr16 (by omega))
    (by rw [e6, shSlData_ends]; exact (shEdge_layer hl).1)
    (by rw [e7, shSlData_ends]; exact (shEdge_layer hl).2)

/-- **A layer's call holds at the honest words** of a verifying signature: `sp_layer`'s commands hold
at the call's data (`spLayer_sl`), and it returns the layer's key's slot. -/
theorem spLayerCall_sat (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hbb : ∀ v < 256, LoadHolds rd bb v (word v 0)) (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ}
    (hl : l < 3) : (spLayerCall l).Sat rd (sphHonest pk m σ rd bb p) := by
  have hsl := spLayer_sl (p := p) hm hbb hv hl
  show spLayerR rd _ _
  refine ⟨slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l), rfl, hsl, ?_⟩
  show [slotCell (shSlData pk m σ l).key 0, slotCell (shSlData pk m σ l).key 1] = _
  rw [shSlData_key hv hl]
  rfl

end Honest

end Call

end
end LeanVM.Guest.B1.Sig
