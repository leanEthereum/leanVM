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

`spLayerCall_sat`: layer `l`'s call `sp_layer(c0, tk_l, signed_l, ctrs[l])` holds at the honest words
of a verifying signature, by `sl_honest` at the call's data (`shSlData`): `P`, the index, the layer,
the layer's part of the signature and the value it signs. The call's words are `P` and the layer's
address up to its key pair (`rho_tk`), the signed value's word and the counter's, and the digits sum
to the target (`sph_verify_parts`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak

@[expose] public section

section Honest

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-- **A layer's key pair's word `1`**. -/
theorem rho_tk {l : ℕ} (hl : l < 3) : (spTk l : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (addrWord1 (leNat (shP pk) / 2 ^ 128) l (shTreeL pk m σ l) 0 (shLeafL pk m σ l)) := by
  interval_cases l
  · rw [shTreeL_zero, shLeafL_zero]; exact tk0_eval rho_h4 shP4_lt shHx_idx shTop_lt shL0_lt shL1_lt
  · rw [shTreeL_one, shLeafL_one]; exact tk1_eval rho_h4 shP4_lt shHx_idx shTop_lt shL1_lt
  · rw [shTreeL_two, shLeafL_two]; exact tk2_eval rho_h4 shP4_lt shHx_idx shTop_lt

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

/-- A layer's part of the signature holds its WOTS+C signature. -/
theorem length_shSl_sig {l : ℕ} (hl : l < 3) : SlData.wotsBytes ≤ (shSlData pk m σ l).sig.length := by
  show SlData.wotsBytes ≤ (shPart σ l).length
  rw [length_shPart (σ := σ) hl, show SlData.wotsBytes = 804 from rfl]
  split_ifs <;> omega

theorem shSlData_digits (l : ℕ) : (shSlData pk m σ l).digits = shDigits pk m σ l := by
  unfold SlData.digits shDigits
  rw [shSlData_ctr]
  rfl

theorem shSlData_ends (l : ℕ) : (shSlData pk m σ l).ends = shEnds pk m σ l := by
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
  rw [mapM_id]

theorem shSlData_key (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    (shSlData pk m σ l).key = shKey pk m σ l := by
  rw [← shKey_tweak hv hl, SlData.key, SlData.keyInput, shSlData_ends]
  rfl

/-- **A layer's commands hold at the call's honest words** of a verifying signature: `sl_honest` at the
call's data. -/
theorem spLayer_sl (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    Cmd.SatList rd (slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l)) spLayerRef.body := by
  have hsum : (shSlData pk m σ l).digits.sum = Sphincs.targetSum := by
    rw [shSlData_digits]
    exact (shWots_some ((sph_verify_parts hv).1 l hl)).2
  exact sl_honest (D := shSlData pk m σ l) hm (length_shSl_sig hl) length_shP (show l < 256 by omega) (shTreeL_lt hl)
    rho_c0 (rho_tk hl) rfl (length_shSigned (hyperOk_of_verify hv) l (by omega))
    (congrArg Prover.lowBytesWord (shSlData_ctr l).symm) hsum

/-- **A layer's call holds at the honest words** of a verifying signature: `sp_layer`'s commands hold
at the call's data (`spLayer_sl`), and it returns the layer's key's word. -/
theorem spLayerCall_sat (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) {l : ℕ} (hl : l < 3) :
    (spLayerCall l).Sat rd (sphHonest pk m σ rd bb p) := by
  have hsl := spLayer_sl (bb := bb) (p := p) hm hv hl
  show spLayerR rd _ _
  refine ⟨slHonest rd (shSlData pk m σ l) (shArgs pk m σ rd bb p l), rfl, hsl, ?_⟩
  show [valueWord (shSlData pk m σ l).key] = _
  rw [shSlData_key hv hl]
  rfl

end Honest

end
end LeanVM.Guest.B1.Sig
