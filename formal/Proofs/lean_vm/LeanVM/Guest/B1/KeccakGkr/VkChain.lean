/-
  LeanVM.Guest.B1.KeccakGkr.VkChain

  `verify_keccak`'s twelve steps: the layers, one after the other, on the claim
  chain at `claims`.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkStep
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import Mathlib.Logic.Equiv.PartialEquiv
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {rd : Reader} {σ : Val}

/-- The end of the steps: the last returned pointer and cursor are the values `layers_fs` and `cursor@13`. -/
theorem stepB_last : stepB 12 = v% "gamma_cap" := by decide +kernel

/-- **Steps `s, …, s + n - 1`**, `s ≥ 1`: from the pointer naming `S` and the cursor step `s - 1` returns and the
claim `c` at `claims·g^(22 s)`, the layers run one after the other, and step `s + n - 1` leaves the same for
step `s + n`. -/
theorem steps_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h12 : σ (.n v% "pack_g") = gen ^ (τ - 4))
    (h28 : σ (.n v% "step_g@2") = gen ^ ((τ - 3) / krStep)) (h42 : σ (.n v% "rem_g@3") = gen ^ ((τ - 3) % krStep))
    (hK : keccak_layer_Spec rd) {next : Prop} {kret : List E → Prop} :
    ∀ {n s : ℕ}, 1 ≤ s → s + n ≤ 12 → ∀ {S : KeccakState} {c : KeccakClaim},
      PtrOf rd (σ (.n (stepB s - 2))) S →
      ClaimRec rd ((0 : ℕ) = 1) (σ (.n v% "claims") * gen ^ (22 * s)) c (τ - 3) →
      σ (.n (claimV (s - 1))) = σ (.n v% "claims") * gen ^ (22 * (s - 1)) →
      σ (.n (claimV s)) = σ (.n v% "claims") * gen ^ (22 * s) →
      Stmt.HoldsList (coreProgram.Rel rd) rd σ ((List.range' s n).map stepS).flatten next kret →
      ∃ (xs : List E) (c' : KeccakClaim) (S' : KeccakState), ReadsAt rd (σ (.n (stepB s - 1))) xs ∧
        RunsTo (keccakLayers τ (List.range' s n) c) ⟨S, []⟩ xs c' ⟨S', []⟩ ∧
        PtrOf rd (σ (.n (stepB (s + n) - 2))) S' ∧
        ClaimRec rd ((0 : ℕ) = 1) (σ (.n v% "claims") * gen ^ (22 * (s + n))) c' (τ - 3) ∧
        σ (.n (stepB (s + n) - 1)) = σ (.n (stepB s - 1)) * gen ^ xs.length ∧ next
  | 0, s, _, _, S, c, ht, hcr, _, _, h =>
    ⟨[], c, S, fun _ h ↦ absurd h (by simp), runsTo_keccakLayers_nil _ _ _, ht, hcr, by simp, h⟩
  | n + 1, s, h1, hs, S, c, ht, hcr, hcb, hpn, h => by
    rw [List.range'_succ, List.map_cons, List.flatten_cons, holdsList_append] at h
    obtain ⟨xs, c1, S1, hx, r, t, hc1, o, u, h⟩ :=
      stepT_holdsL h1 (by omega) ht hτ1 hτ2 h12 h28 h42 hcb hpn hcr hK h
    rw [← stepB_succ h1] at t o u
    obtain ⟨ys, c', S', hy, r', t', hc', u', hn⟩ := steps_holds hτ1 hτ2 h12 h28 h42 hK (n := n) (s := s + 1)
      (by omega) (by omega) t hc1 hpn o h
    rw [show s + 1 + n = s + (n + 1) by omega] at t' hc' u'
    exact ⟨xs ++ ys, c', S', readsAt_append.2 ⟨hx, u ▸ hy⟩, runsTo_keccakLayers_cons r r', t', hc',
      by rw [u', u, List.length_append, pow_add, mul_assoc], hn⟩

/-- **The twelve steps**: each layer reads the claim at `claims·g^(22 s)` and writes
the next one `KC_SIZE = 22` words on, from the segment's run `seg_run` holding `S` with the committed
outputs' value `committed` waiting; the last returns the pointer `layers_fs` and the cursor `cursor@13`. -/
theorem vkStepsT_holds {S : KeccakState}
    (ht : RunOf σ (vRun v% "seg_run" 12) S) {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h12 : σ (.n v% "pack_g") = gen ^ (τ - 4))
    (h28 : σ (.n v% "step_g@2") = gen ^ ((τ - 3) / krStep)) (h42 : σ (.n v% "rem_g@3") = gen ^ ((τ - 3) % krStep))
    {c : KeccakClaim} {cs : List E}
    (hcr : ClaimRec rd ((1 : ℕ) = 1) (σ (.n v% "claims")) c (τ - 3))
    (hg0 : σ (.n v% "seg_w[0]") = (eqKernel [c.point.getD (τ - 4) 0]).getD 0 0)
    (hg1 : σ (.n v% "seg_w[1]") = (eqKernel [c.point.getD (τ - 4) 0]).getD 1 0)
    (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n v% "weights")) cs)
    (hw0 : ∀ i < 7, c.weights.getD (2 ^ i - 1) 0 = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1))
    (hpk : FsPackOk σ (.n v% "committed") v% "committed~0" dsObserve)
    (hK : keccak_layer_Spec rd)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkStepsT next kret) :
    ∃ (xs : List E) (c' : KeccakClaim) (S' : KeccakState), ReadsAt rd (σ (.n v% "cursor@1") * gen) xs ∧
      RunsTo (keccakLayers τ (List.range keccakDepth) c) ⟨S, [(σ (.n v% "committed"), dsObserve)]⟩ xs c'
        ⟨S', []⟩ ∧ PtrOf rd (σ (.n v% "layers_fs")) S' ∧
      ClaimRec rd ((0 : ℕ) = 1) (σ (.n v% "claims") * gen ^ (22 * 12)) c' (τ - 3) ∧
      σ (.n v% "cursor@13") = σ (.n v% "cursor@1") * gen * gen ^ xs.length ∧ next := by
  rw [vkStepsT, holdsList_append] at h
  obtain ⟨xs, c1, S1, hx, r, t, hc1, o, u, h⟩ :=
    stepT_holds0 ht hτ1 hτ2 h12 h28 h42 hcr hg0 hg1 hcsL hcs hw0 hpk hK h
  obtain ⟨ys, c', S', hy, r', t', hc', u', hn⟩ :=
    steps_holds hτ1 hτ2 h12 h28 h42 hK le_rfl (by norm_num) t hc1 (by simp [claimV]) o h
  rw [stepB_last] at t' u'
  change σ (.n (stepB 1 - 1)) = _ at u
  exact ⟨xs ++ ys, c', S', readsAt_append.2 ⟨hx, u ▸ hy⟩, runsTo_keccakLayers_cons r r', t', hc',
    by rw [u', u, List.length_append, pow_add, mul_assoc], hn⟩

end
end LeanVM.Guest.B1.VerifySub
