/-
  LeanVM.Guest.B1.KeccakClaims.Sound

  `keccak_claims` is the statement's `keccakClaims`.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.InterfaceP
public import LeanVM.Guest.B1.KeccakClaims.Body
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.Value.KeccakDuplex
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import Mathlib.Data.List.GetD

/-!
# `keccak_claims`, soundly

Through a pointer naming `S`, `keccak_claims`' condition (`KcCond`) is a run of the statement's
`keccakClaims` from `⟨S, []⟩` (`keccak_claims_holds`): its squeeze is `sampleChallenge`, its weights
and sums are the statement's (`kcPw_getD`, `kcIn_eq`, `kcOut_eq`), its returned run names the sponge
after the squeeze.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A squeeze from a sponge with nothing waiting: the permutation over the zero rate, its
challenge, and the sponge it leaves. -/
theorem squeeze_fst (S : KeccakState) : (⟨S, []⟩ : Fs).squeeze.1 = kcCh (⟨S, []⟩ : Fs).perm :=
  Keccak.challengeOf_cells _

theorem squeeze_snd (S : KeccakState) : (⟨S, []⟩ : Fs).squeeze.2 = ⟨(⟨S, []⟩ : Fs).perm, []⟩ := rfl

theorem squeezeN_length (n : ℕ) (s : Fs) : (s.squeezeN n).1.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Fs.squeezeN_succ, List.length_cons, ih]

/-- The challenge `keccak_claims` squeezes from `⟨S, []⟩`, and the sponge after it. -/
def kcRs (S : KeccakState) : E × Fs := (⟨S, []⟩ : Fs).squeeze

/-- The output words' weights: the first `keccakOutputWords` powers of the challenge. -/
def kcCs (S : KeccakState) : List E :=
  (powers (kcRs S).1 (keccakOutputWords + keccakInputWords)).take keccakOutputWords

/-- The input words' weights: the powers of the challenge from `keccakOutputWords`. -/
def kcEs (S : KeccakState) : List E :=
  (powers (kcRs S).1 (keccakOutputWords + keccakInputWords)).drop keccakOutputWords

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
theorem runsTo_keccakClaims (S : KeccakState) (out input : List E) :
    RunsTo (keccakClaims out input) ⟨S, []⟩ []
      ((keccakOutputWeights (kcCs S), dot (kcCs S) out), (kcEs S, dot (kcEs S) input)) (kcRs S).2 :=
  RunsTo.of_eq ((runsTo_sampleE _).bind (runsTo_ret _ _)) rfl rfl rfl rfl

/-- **`keccak_claims` is sound** at `coreProgram`. -/
theorem keccak_claims_holds (rd : Reader) : keccak_claims_SpecP coreProgram rd := by
  intro args rets h
  obtain ⟨fs0, words, weights, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «keccak_claims») rfl)] at h
    obtain ⟨σ, hp, -⟩ := h
    exact ⟨_, _, _, hp.symm⟩
  rw [keccak_claims_cond, KcCond, permFrom_iff (pend := []) (by simp)] at h
  intro S hS outs ins ho hi hw
  -- the squeeze
  obtain ⟨S0, hc0, hk⟩ := StartOf.of_ptrOf h hS
  rw [perm_congr_capOf hc0, ← squeeze_fst] at hk
  -- the word places
  obtain ⟨xs, hxl, hxr, hwts, hk⟩ := kcW_sound 63 0 [] hk
  rw [pow_zero, mul_one] at hxr
  have hxs : xs = outs ++ ins :=
    readsAt_unique hxr hw (by rw [hxl, List.length_append, ho, hi]; rfl)
  rw [List.nil_append, hxs] at hk
  obtain ⟨t', ht', hret⟩ := retRun_iff.mp hk
  -- the outcome
  have hcl : (kcCs S).length = keccakOutputWords := by
    rw [kcCs, List.length_take, kcPowers_length]; rfl
  have hel : (kcEs S).length = keccakInputWords := by
    rw [kcEs, List.length_drop, kcPowers_length]; rfl
  refine ⟨kcCs S, kcEs S, _, t', hcl, hel, fun j hj ↦ ?_, runsTo_keccakClaims S outs ins, ht'.ptrOf, ?_⟩
  · have hj' : j < keccakOutputWords + keccakInputWords := by rwa [List.length_append, hcl, hel] at hj
    rw [← List.getD_eq_getElem _ 0 hj, kcCs, kcEs, List.take_append_drop, ← kcPw_getD _ hj']
    have := hwts j hj'
    rwa [Nat.zero_add] at this
  · rw [← hret, kcIn_eq _ ho hi, kcOut_eq _ ho]
    rfl

end
end LeanVM.Guest.B1.VerifySub
