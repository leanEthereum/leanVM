/-
  LeanVM.Protocol.Keccak.ShiftComplete

  The honest prover of the shift sumcheck: it follows `verifyShift`, and the output and input
  words' claims it returns are true.
-/

module

public import LeanVM.Protocol.Keccak.Shift

/-!
# The honest shift sumcheck

For a candidate whose output, input and previous words' claims hold at `tau` (`ShiftClaims`), the
honest prover `hShift` draws the batching challenges, runs the sumcheck of `shiftF` (its claim is
the verifier's, the batch's mismatches being zero, `shiftDelta_zero`), then sends the input words'
share `I` at the point it leaves (`inputShare`). `follows_shift`: it follows `verifyShift`, every
check passing, and the output and input words' claims it returns hold (`OutComb`, `InComb`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Prover (Script)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Whir.Complete Finset

@[expose] public section

variable (n : ℕ)

/-- A zero table has a zero extension wherever its coordinates are bound. -/
theorem zeroOn_of_zero {δ : ℕ → E} (h : ∀ u, δ u = 0) (acc : List E) (m : ℕ) : ZeroOn δ acc m :=
  fun v _ ↦ by simp [foldT, h]

/-- True claims leave no mismatch in the batch. -/
theorem shiftDelta_zero {O I : ℕ → ℕ → K} {tau out input prev : List E}
    (hc : ShiftClaims n O I tau out input prev) (u : ℕ) :
    shiftDelta n O I tau out input prev u = 0 := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hw : ∀ (b L : ℕ) (f : ℕ → E), (∀ v < L, f v = 0) → win b L f u = 0 := by
    intro b L f hf
    unfold win
    split_ifs with h
    · exact hf _ (by omega)
    · rfl
  rw [shiftDelta, hw _ _ _ fun w hw' ↦ by rw [h1 w hw', CharTwo.add_self_eq_zero],
    hw _ _ _ fun v hv ↦ by rw [h2 v hv, CharTwo.add_self_eq_zero],
    hw _ _ _ fun p hp ↦ by rw [h3 p hp, CharTwo.add_self_eq_zero], add_zero, add_zero]

/-- The input words' share at `pt`, under the batching weights of `a`. -/
noncomputable def inputShare (I : ℕ → ℕ → K) (a pt : List E) : E :=
  ∑ v ∈ range keccakInputWords,
    (((eqKernel a).drop shiftInputBase).take keccakInputWords).getD v 0 *
      stepMle n pt (fun x ↦ I x v)

/-- **The output words' claim at the sumcheck's point**: the last claim and the input words'
share. -/
theorem shift_split (O I : ℕ → ℕ → K) {tau a pt : List E} (hpt : pt.length = n)
    (ha : a.length = 7) :
    OutComb n O pt (shiftWords tau a pt)
      (shiftF n O I tau (eqKernel a) pt + eqEval tau pt * inputShare n I a pt) := by
  have e := shiftEnd n O I (tau := tau) hpt ha
    (value := ∑ w ∈ range keccakOutputWords, (shiftWords tau a pt).getD w 0 *
      stepMle n pt (fun x ↦ O x w) + eqEval tau pt * inputShare n I a pt)
    (inputValue := inputShare n I a pt)
    (by rw [OutComb]; linear_combination (-(eqEval tau pt * inputShare n I a pt)) *
      (CharTwo.two_eq_zero (R := E)))
    rfl
  rw [OutComb, ← e]
  linear_combination (-(eqEval tau pt * inputShare n I a pt)) * (CharTwo.two_eq_zero (R := E))

/-- **The honest shift sumcheck**, returning what the verifier returns. -/
noncomputable def hShift (O I : ℕ → ℕ → K) (tau : List E) :
    Script (List E × (List E × E) × (List E × E)) :=
  Script.sampleN shiftWordBits >>= fun a ↦
  hSumcheck 3 (shiftF n O I tau (eqKernel a)) (List.replicate tau.length none) [] >>= fun r ↦
  Script.sendE (inputShare n I a r.1) >>= fun _ ↦
  Script.ret (r.1, (keccakOutputWeights (shiftWords tau a r.1),
      r.2 + eqEval tau r.1 * inputShare n I a r.1),
    (((eqKernel a).drop shiftInputBase).take keccakInputWords, inputShare n I a r.1))

/-- What the honest shift sumcheck returns: its point, and true output and input words' claims
there. -/
def ShiftTrue (O I : ℕ → ℕ → K) (r : List E × (List E × E) × (List E × E)) : Prop :=
  r.1.length = n ∧ (∃ words, r.2.1.1 = keccakOutputWeights words ∧ OutComb n O r.1 words r.2.1.2) ∧
    InComb n I r.1 r.2.2.1 r.2.2.2

/-- **Completeness of the shift sumcheck**: on true claims at `tau`, the honest prover follows
`verifyShift` (every check passes, for every challenge), and the claims it returns hold. -/
theorem follows_shift (O I : ℕ → ℕ → K) {tau out input prev : List E} (htau : tau.length = n)
    (hout : out.length = keccakOutputWords) (hin : input.length = keccakInputWords)
    (hprev : prev.length = keccakPrevWords.length)
    (hc : ShiftClaims n O I tau out input prev) (cs : Commits) :
    Follows (fun cs' x r ↦ cs' = cs ∧ x = r ∧ ShiftTrue n O I r)
      (hShift n O I tau) (verifyShift tau out input prev) cs := by
  rw [verifyShift_eq]
  unfold hShift shiftTail
  refine Follows.bind_of (Follows.sampleN_sampleN cs shiftWordBits) fun cs₁ a a' h₁ ↦ ?_
  obtain ⟨rfl, rfl, ha⟩ := h₁
  have hclaim : shiftClaim a out input prev = shiftF n O I tau (eqKernel a) [] := by
    have e := sum_shiftDelta n O I htau ha hout hin hprev
    rw [Finset.sum_eq_zero fun u _ ↦ by rw [shiftDelta_zero n hc u, mul_zero]] at e
    linear_combination e + (shiftClaim a out input prev) * (CharTwo.two_eq_zero (R := E))
  rw [hclaim]
  have hfam := shiftF_plainFamily n (fun _ : Unit ↦ O) (fun _ ↦ I) tau (eqKernel a)
  refine Follows.bind_of (follows_sumcheck 3 (by norm_num) (shiftF n O I tau (eqKernel a))
    (List.replicate tau.length none) [] cs₁
    (fun ext hext ↦ by simpa using (hfam () ext (by simpa [htau] using hext)).1)
    (fun ext hext ↦ by
      simp only [List.getElem_replicate, RoundSplit, List.nil_append]
      exact (hfam () ext (by simpa [htau] using hext)).2.symm)) fun cs₂ r r' h₂ ↦ ?_
  obtain ⟨rfl, rfl, hl, hv⟩ := h₂
  rw [List.nil_append] at hv
  have hl' : r.1.length = n := by simpa [htau] using hl
  refine Follows.bind_of (Follows.sendE_readE _ cs₂) fun cs₃ _ iv h₃ ↦ ?_
  obtain ⟨rfl, rfl⟩ := h₃
  refine ⟨rfl, rfl, hl', ⟨shiftWords tau a r.1, by dsimp only, ?_⟩, rfl⟩
  rw [hv]
  exact shift_split n O I hl' ha

end

end LeanVM.Protocol.KeccakGkr
