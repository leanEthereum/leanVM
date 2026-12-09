/-
  LeanVM.Guest.B1.KeccakGkr.VkChain

  `verify_keccak`'s twenty-four steps: the layers, one after the other, on the claim
  chain at `claims`.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkStep
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The steps

`stepsLT_holds`, by induction on the number of steps: the later steps from `s` run
`keccakLayers (List.range' s k)` on the claim chain, each step's capacity and cursor the six values
before the next one's first. `vkStepsT_holds`: the first step, then the twenty-three others.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {rd : Reader} {σ : Val}

/-- The first value after the later steps `s .. s + k - 1` from `b`. -/
def stepsLEnd : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k + 1, s, b => stepsLEnd k (s + 1) (stepLEnd s b)

/-- **The later steps** `s .. s + k - 1`, by induction on `k`. -/
theorem stepsLT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4))
    (h33 : σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep))
    (h47 : σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep))
    (hK : keccak_layer_Spec rd) (htabs : WinTabs rd (σ (.n (val% «verify_keccak» "tabs"))))
    {next : Prop} {kret : List E → Prop} :
    ∀ (k s b cv ov : ℕ) (c : KeccakClaim), 1 ≤ s → s + k ≤ 24 →
      σ (.n cv) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s - 1)) →
      σ (.n ov) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s) →
      ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s)) c (τ - 4) →
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (stepsLT k s b cv ov) next kret →
      ∃ (xs : List E) (c' : KeccakClaim), ReadsAt rd (σ (.n (b - 1))) xs ∧
        RunsTo (keccakLayers (List.range' s k) c) ⟨(cap5 (b - 6)).map σ, []⟩ xs c'
          ⟨(cap5 (stepsLEnd k s b - 6)).map σ, []⟩ ∧
        ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + k))) c' (τ - 4) ∧
        σ (.n (stepsLEnd k s b - 1)) = σ (.n (b - 1)) * gen ^ xs.length ∧ next := by
  intro k
  induction k with
  | zero =>
    intro s b cv ov c _ _ _ _ hcr h
    exact ⟨[], c, readsAt_nil _ _, runsTo_keccakLayers_nil _ _, by simpa using hcr,
      by simp [stepsLEnd], by simpa [stepsLT, Stmt.HoldsList] using h⟩
  | succ k ih =>
    intro s b cv ov c hs1 hsk hcv hov hcr h
    rw [stepsLT, holdsList_append] at h
    obtain ⟨xs1, c1, cap1, hx1, hr1, hc1, hov1, hcap, hcur, h⟩ :=
      stepLT_holds hs1 (by omega) hτ1 hτ2 h17 h33 h47 hcv hov hcr hK htabs h
    obtain ⟨xs2, c2, hx2, hr2, hc2, hcur2, hn⟩ := ih (s + 1) (stepLEnd s b) ov (iotaLV s b + 4) c1
      (by omega) (by omega) (by simpa using hov) hov1 hc1 h
    refine ⟨xs1 ++ xs2, c2, readsAt_append.2 ⟨hx1, by rw [← hcur]; exact hx2⟩, ?_, ?_, ?_, hn⟩
    · rw [List.range'_succ]
      rw [← hcap] at hr1
      exact runsTo_keccakLayers_cons hr1 hr2
    · rwa [show s + (k + 1) = s + 1 + k by omega]
    · rw [show stepsLEnd (k + 1) s b = stepsLEnd k (s + 1) (stepLEnd s b) from rfl, hcur2, hcur,
        List.length_append, pow_add, mul_assoc]

theorem stepsLEnd_vk :
    stepsLEnd 23 1 (val% «verify_keccak» "claim_flips@1") - 6 = val% «verify_keccak» "fs0@25" ∧
      stepsLEnd 23 1 (val% «verify_keccak» "claim_flips@1") - 1 = val% «verify_keccak» "cursor@25" := by
  decide +kernel

/-- **The twenty-four steps**: each layer reads the claim at `claims·g^(22 s)` and writes the next
one `KC_SIZE = 22` words on. -/
theorem vkStepsT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4))
    (h33 : σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep))
    (h47 : σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep))
    {c : KeccakClaim} {L : ℕ → E}
    (hcr : ClaimRec rd true (σ (.n (val% «verify_keccak» "claims"))) c (τ - 4))
    (hL : ∀ w < 64, ∀ v, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + w) v → v = L w)
    (hw : ∀ z < 64, c.weights.getD z 0 =
      L 0 * eOfNat (2 ^ z) + L (25 + z / 16) * eOfNat (2 ^ (z % 16)))
    (hK : keccak_layer_Spec rd) (htabs : WinTabs rd (σ (.n (val% «verify_keccak» "tabs"))))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkStepsT next kret) :
    ∃ (xs : List E) (c' : KeccakClaim), ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@1"))) xs ∧
      RunsTo (keccakLayers (List.range 24) c) ⟨(cap5 (val% «verify_keccak» "nxt[8]@6")).map σ, []⟩
        xs c' ⟨(cap5 (val% «verify_keccak» "fs0@25")).map σ, []⟩ ∧
      ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ 528) c' (τ - 4) ∧
      σ (.n (val% «verify_keccak» "cursor@25")) =
        σ (.n (val% «verify_keccak» "cursor@1")) * gen ^ xs.length ∧ next := by
  rw [vkStepsT, holdsList_append] at h
  obtain ⟨xs0, c1, cap1, hx0, hr0, hc1, hov, hcap, hcur, h⟩ :=
    step0T_holds hτ1 hτ2 h17 h33 h47 hcr hL hw hK htabs h
  obtain ⟨xs1, c2, hx1, hr1, hc2, hcur1, hn⟩ := stepsLT_holds hτ1 hτ2 h17 h33 h47 hK htabs 23 1 _ _ _
    c1 le_rfl (by norm_num) (by simp) hov hc1 h
  obtain ⟨e6, e1⟩ := stepsLEnd_vk
  rw [e6] at hr1
  rw [e1] at hcur1
  refine ⟨xs0 ++ xs1, c2, readsAt_append.2 ⟨hx0, by rw [← hcur]; exact hx1⟩, ?_, ?_, ?_, hn⟩
  · rw [show List.range 24 = 0 :: List.range' 1 23 from rfl]
    rw [← hcap] at hr0
    exact runsTo_keccakLayers_cons hr0 hr1
  · simpa using hc2
  · rw [hcur1, hcur, List.length_append, pow_add, mul_assoc]

end
end LeanVM.Guest.B1.VerifySub
