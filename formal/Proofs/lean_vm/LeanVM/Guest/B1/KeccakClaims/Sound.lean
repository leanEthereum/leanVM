/-
  LeanVM.Guest.B1.KeccakClaims.Sound

  `keccak_claims` is the statement's `keccakClaims`.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.InterfaceP
public import LeanVM.Guest.B1.KeccakClaims.Body
import LeanVM.Guest.B1.Common.Run
import LeanVM.Core.Value.KeccakDuplex
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import Mathlib.Data.List.GetD
import LeanVM.Facts.LayoutNumbers

/-!
# `keccak_claims`, soundly

`keccak_claims`' condition (`KcCond`) gives the statement's weights and sums
(`keccak_claims_holds`: `kcPw_getD`, `kcIn_eq`, `kcOut_eq`), and under a sponge whose challenge is
`rWord` they are a run of the statement's `keccakClaims` (`runsTo_keccakClaims`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem squeezeN_length (n : ℕ) (s : Fs) : (s.squeezeN n).1.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Fs.squeezeN_succ, List.length_cons, ih]

/-- The output words' weights: the first `keccakOutputWords` powers of the challenge. -/
def kcCs (rWord : E) : List E :=
  (powers rWord (keccakOutputWords + keccakInputWords)).take keccakOutputWords

/-- The input words' weights: the powers of the challenge from `keccakOutputWords`. -/
def kcEs (rWord : E) : List E :=
  (powers rWord (keccakOutputWords + keccakInputWords)).drop keccakOutputWords

/-- **The word places from `p`**: the words read lie at `words·g^p`, the weights `kcPw rWord` written
at `weights`. -/
theorem kcW_sound {rd : Reader} {words weights rWord : E} {k : List E → Prop} :
    ∀ (n p : ℕ) (acc : List E), KcW rd words weights rWord k p n acc →
      ∃ xs : List E, xs.length = n ∧ ReadsAt rd (words * gen ^ p) xs ∧
        (∀ j < n, LoadHolds rd weights (p + j) (kcPw rWord (p + j))) ∧ k (acc ++ xs)
  | 0, _, acc, h => ⟨[], rfl, readsAt_nil _ _, fun _ hj ↦ absurd hj (by omega), by rwa [List.append_nil]⟩
  | n + 1, p, acc, ⟨hw, x, hx, h⟩ => by
    obtain ⟨xs, hl, hr, hws, hk⟩ := kcW_sound n (p + 1) _ h
    refine ⟨x :: xs, by simp [hl], readsAt_cons_pow.mpr ⟨hx, hr⟩, fun j hj ↦ ?_, by simpa using hk⟩
    rcases j with _ | j
    · simpa using hw
    · rw [show p + (j + 1) = p + 1 + j by omega]
      exact hws j (by omega)

/-- **The statement's `keccakClaims`** as a run: the challenge, then the weights and sums. -/
theorem runsTo_keccakClaims (s : Fs) (out input : List E) :
    RunsTo (keccakClaims out input) s []
      ((keccakOutputWeights (kcCs s.squeeze.1), dot (kcCs s.squeeze.1) out),
        (kcEs s.squeeze.1, dot (kcEs s.squeeze.1) input)) s.squeeze.2 :=
  RunsTo.of_eq ((runsTo_sampleE _).bind (runsTo_ret _ _)) rfl rfl rfl rfl

/-- **`keccak_claims` is sound** at `coreProgram`. -/
theorem keccak_claims_holds (rd : Reader) : keccak_claims_SpecP coreProgram rd := by
  intro args rets h
  obtain ⟨rWord, words, weights, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «keccak_claims») rfl)] at h
    obtain ⟨σ, hp, -⟩ := h
    exact ⟨_, _, _, hp.symm⟩
  rw [keccak_claims_cond, KcCond] at h
  intro outs ins ho hi hw
  -- the word places
  obtain ⟨xs, hxl, hxr, hwts, hk⟩ := kcW_sound lit% nVirtualCols 0 [] h
  rw [pow_zero, mul_one] at hxr
  have hxs : xs = outs ++ ins :=
    readsAt_unique hxr hw (by rw [hxl, List.length_append, ho, hi]; rfl)
  rw [List.nil_append, hxs] at hk
  -- the outcome
  have hcl : (kcCs rWord).length = keccakOutputWords := by
    rw [kcCs, List.length_take, kcPowers_length]; rfl
  have hel : (kcEs rWord).length = keccakInputWords := by
    rw [kcEs, List.length_drop, kcPowers_length]; rfl
  refine ⟨kcCs rWord, kcEs rWord, rfl, rfl, fun j hj ↦ ?_, ?_⟩
  · have hj' : j < keccakOutputWords + keccakInputWords := by rwa [List.length_append, hcl, hel] at hj
    rw [← List.getD_eq_getElem _ 0 hj, kcCs, kcEs, List.take_append_drop, ← kcPw_getD _ hj']
    have := hwts j hj'
    rwa [Nat.zero_add] at this
  · rw [← hk, kcIn_eq _ ho hi, kcOut_eq _ ho]
    rfl

end
end LeanVM.Guest.B1.VerifySub
