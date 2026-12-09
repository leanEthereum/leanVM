/-
  LeanVM.Guest.B1.Shift.RunShape

  The shape of an accepting run of `verifyShift`: its point's length, its claims' weights, the
  sponge it leaves.
-/

module

public import LeanVM.Guest.B1.Shift.Layout
import LeanVM.Guest.B1.Gkr.SpecInv
import LeanVM.Protocol.Verifier.EqKernel

/-!
# An accepting shift sumcheck's shape

`vsh_shape`: an accepting run of `verifyShift tau out input prev` from `⟨S, []⟩` has a point of
`tau.length` coordinates; the output words' claim is the bit weights of `35` words `cs`, the
input words' `39` weights, and `vshWts S tau point` is `cs` then those; it leaves the input
words' value waiting, nothing else.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Tables LeanVM.Guest.B1.VerifySub

@[expose] public section

private theorem plainRun_fst_length : ∀ (ms : List (E × E)) (v : E) (s : Fs),
    (plainRun ms v s).1.length = ms.length
  | [], _, _ => rfl
  | (_, _) :: ms, v, s => by simp [plainRun, plainRun_fst_length ms]

/-- Plain rounds leave nothing waiting, from a sponge with nothing waiting. -/
theorem plainRun_pend : ∀ (ms : List (E × E)) (v : E) (s : Fs), s.pend = [] → (plainRun ms v s).2.2.pend = []
  | [], _, _, h => h
  | (_, _) :: ms, _, _, _ => plainRun_pend ms _ _ rfl

private theorem squeezeN_pend' : ∀ (n : ℕ) (s : Fs), s.pend = [] → (s.squeezeN n).2.pend = []
  | 0, _, h => h
  | n + 1, s, _ => squeezeN_pend' n s.squeeze.2 rfl

/-- Absorbing into a sponge with nothing waiting. -/
theorem absorb_of_pend {s : Fs} (h : s.pend = []) (x : E) (t : ℕ) : s.absorb x t = ⟨s.state, [(x, t)]⟩ := by
  obtain ⟨st, pd⟩ := s
  simp only at h
  subst h
  simp [Fs.absorb, rateScalars]

/-- An accepting run of `verifyShift` ends absorbing the input words' value into a sponge with
nothing waiting. -/
theorem vsh_end {S : KeccakState} {tau out input prev xs point : List E} {oc ic : List E × E} {s' : Fs}
    (h : RunsTo (verifyShift tau out input prev) ⟨S, []⟩ xs (point, oc, ic) s') :
    ∃ X : Fs, X.pend = [] ∧ s' = X.absorb ic.2 dsObserve := by
  have hsp : (⟨S, []⟩ : Fs).Carries ⟨S, [], none⟩ := ⟨rfl, rfl, rfl⟩
  have e := RunsTo.toT h hsp []
  rw [List.append_nil] at e
  unfold verifyShift at e
  obtain ⟨rs, st1, h1, h2⟩ := runT_bind_some e
  rw [runT_sampleN] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨pv, st2, h3, h4⟩ := runT_bind_some h2
  obtain ⟨ms, rest, -, -, rfl, rfl⟩ := runT_sumcheck3_some _ _ _ _ _ _ _ _ h3
  obtain ⟨I, st3, h5, h6⟩ := runT_bind_some h4
  obtain ⟨rest', -, rfl⟩ := runT_readE_some h5
  obtain ⟨e1, e2⟩ := runT_pure_some h6
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl⟩ := e1
  simp only [TSt.mk.injEq] at e2
  obtain ⟨rfl, -⟩ := e2
  exact ⟨_, plainRun_pend _ _ _ (squeezeN_pend' _ _ rfl), rfl⟩

/-- **An accepting run of `verifyShift`, its shape**: a point of `tau.length` coordinates, the
output words' claim the bit weights of `35` words `cs`, the input words' `39` weights, the weights
`vshWts` the guest writes `cs` then the input words', and the input words' value waiting. -/
theorem vsh_shape {S : KeccakState} {tau out input prev xs point : List E} {oc ic : List E × E} {s' : Fs}
    (h : RunsTo (verifyShift tau out input prev) ⟨S, []⟩ xs (point, oc, ic) s') :
    point.length = tau.length ∧ ic.1.length = keccakInputWords ∧
      (∃ cs, oc.1 = keccakOutputWeights cs ∧ cs.length = keccakOutputWords ∧
        vshWts S tau point = cs ++ ic.1) ∧
      s' = ⟨s'.state, [(ic.2, dsObserve)]⟩ := by
  obtain ⟨X, hX, rfl⟩ := vsh_end h
  obtain ⟨ms, I, hml, -, hpt, hoc, hic, -⟩ := vsh_inv h
  refine ⟨by rw [hpt, plainRun_fst_length, hml], ?_,
    ⟨vshWordsOf (vshRs S) (eqEval tau point) (nextEval point tau), by rw [hoc], by simp [vshWordsOf],
      by rw [hic]; rfl⟩, by rw [absorb_of_pend hX]⟩
  rw [hic, List.length_take, List.length_drop, LeanVM.Protocol.Verifier.eqKernel_length, vshRs_length]; rfl

end
end LeanVM.Guest.B1
