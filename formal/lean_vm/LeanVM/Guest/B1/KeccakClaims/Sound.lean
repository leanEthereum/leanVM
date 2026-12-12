/-
  LeanVM.Guest.B1.KeccakClaims.Sound

  `keccak_claims` is the statement's `keccakClaims`.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.InterfaceP
public import LeanVM.Guest.B1.KeccakClaims.Body
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.Value.KeccakDuplex
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import Mathlib.Data.List.GetD

/-!
# `keccak_claims`, soundly

Through a pointer naming `S`, `keccak_claims`' condition (`KcCond`) is a run of the statement's
`keccakClaims` from `⟨S, []⟩` (`keccak_claims_holds`): its squeezes are `sampleChallenges
keccakWordBits` (`kcSq_sound`), read back (`kcLd_sound`); its weights and sums are the statement's
(`kcWt_eq`, `kcIn_eq`, `kcOut_eq`); its returned run names the sponge after the squeezes.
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

/-- **The squeezes**: their challenges at `rw` from `i` are `squeezeN` from `⟨S, []⟩`, which ends
at a state with nothing waiting. -/
theorem kcSq_sound {rd : Reader} {fs0 rw : E} {k : KeccakState → Prop} :
    ∀ (n i : ℕ) (S : KeccakState), KcSq rd fs0 rw k i n S →
      ReadsAt rd (rw * gen ^ i) ((⟨S, []⟩ : Fs).squeezeN n).1 ∧
        ∃ S', ((⟨S, []⟩ : Fs).squeezeN n).2 = ⟨S', []⟩ ∧ k S'
  | 0, _, S, h => ⟨readsAt_nil _ _, S, rfl, h⟩
  | n + 1, i, S, h => by
    rw [KcSq, permFrom_iff (pend := []) (by simp), startOf_some] at h
    obtain ⟨hl, h⟩ := h
    obtain ⟨hr, S', he, hk⟩ := kcSq_sound n (i + 1) _ h
    rw [Fs.squeezeN_succ, squeeze_fst, squeeze_snd]
    exact ⟨readsAt_cons_pow.mpr ⟨hl, hr⟩, S', he, hk⟩

/-- **Loads from offset `i`**: the words read lie at `p·g^i`. -/
theorem kcLd_sound {rd : Reader} {p : E} {k : List E → Prop} :
    ∀ (n i : ℕ) (acc : List E), KcLd rd p k i n acc →
      ∃ xs : List E, xs.length = n ∧ ReadsAt rd (p * gen ^ i) xs ∧ k (acc ++ xs)
  | 0, _, acc, h => ⟨[], rfl, readsAt_nil _ _, by rwa [List.append_nil]⟩
  | n + 1, i, acc, ⟨x, hx, h⟩ => by
    obtain ⟨xs, hl, hr, hk⟩ := kcLd_sound n (i + 1) _ h
    exact ⟨x :: xs, by simp [hl], readsAt_cons_pow.mpr ⟨hx, hr⟩, by simpa using hk⟩

/-- **The word places from `p`**: the words read lie at `words·g^p`, the weights `kcWt` written
at `weights`. -/
theorem kcW_sound {rd : Reader} {words weights : E} {rs : List E} {k : List E → Prop} :
    ∀ (n p : ℕ) (acc : List E), KcW rd words weights rs k p n acc →
      ∃ xs : List E, xs.length = n ∧ ReadsAt rd (words * gen ^ p) xs ∧
        (∀ j < n, LoadHolds rd weights (p + j) (kcWt rs (p + j))) ∧ k (acc ++ xs)
  | 0, _, acc, h => ⟨[], rfl, readsAt_nil _ _, fun _ hj ↦ absurd hj (by omega), by rwa [List.append_nil]⟩
  | n + 1, p, acc, ⟨hw, x, hx, h⟩ => by
    obtain ⟨xs, hl, hr, hws, hk⟩ := kcW_sound n (p + 1) _ h
    refine ⟨x :: xs, by simp [hl], readsAt_cons_pow.mpr ⟨hx, hr⟩, fun j hj ↦ ?_, by simpa using hk⟩
    rcases j with _ | j
    · simpa using hw
    · rw [show p + (j + 1) = p + 1 + j by omega]
      exact hws j (by omega)

/-- **The statement's `keccakClaims`** as a run: the challenges, then the weights and sums. -/
theorem runsTo_keccakClaims (S : KeccakState) (out input : List E) :
    RunsTo (keccakClaims out input) ⟨S, []⟩ []
      ((keccakOutputWeights ((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).take keccakOutputWords),
          dot ((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).take keccakOutputWords) out),
        (((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).drop keccakInputBase).take keccakInputWords,
          dot (((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).drop keccakInputBase).take
            keccakInputWords) input))
      ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).2 := by
  have key : keccakClaims out input = (VerifierProgram.sampleChallenges keccakWordBits >>= fun rs ↦
      (pure ((keccakOutputWeights ((eqKernel rs).take keccakOutputWords), dot ((eqKernel rs).take keccakOutputWords) out),
        (((eqKernel rs).drop keccakInputBase).take keccakInputWords,
          dot (((eqKernel rs).drop keccakInputBase).take keccakInputWords) input)) :
        VerifierProgram ((List E × E) × (List E × E)))) := rfl
  rw [key]
  exact RunsTo.of_eq ((runsTo_sampleN _ _).bind (runsTo_ret _ _)) rfl rfl rfl rfl

/-- **`keccak_claims` is sound** at `coreProgram`. -/
theorem keccak_claims_holds (rd : Reader) : keccak_claims_SpecP coreProgram rd := by
  intro args rets h
  obtain ⟨fs0, words, weights, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «keccak_claims») rfl)] at h
    obtain ⟨σ, hp, -⟩ := h
    exact ⟨_, _, _, hp.symm⟩
  rw [keccak_claims_cond, KcCond, permFrom_iff (pend := []) (by simp)] at h
  intro S hS outs ins ho hi hw
  -- the squeezes
  obtain ⟨S0, hc0, rw, hl0, hsq⟩ := StartOf.of_ptrOf h hS
  rw [perm_congr_capOf hc0] at hl0 hsq
  obtain ⟨hrs, S', hS', hk⟩ := kcSq_sound 6 1 _ hsq
  have hrs7 : ReadsAt rd rw ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1 := by
    rw [show keccakWordBits = 6 + 1 from rfl, Fs.squeezeN_succ, squeeze_fst, squeeze_snd]
    exact readsAt_cons_zero.mpr ⟨hl0, hrs⟩
  have hS7 : ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).2 = ⟨S', []⟩ := by
    rw [show keccakWordBits = 6 + 1 from rfl, Fs.squeezeN_succ, squeeze_fst, squeeze_snd]
    exact hS'
  set rs := ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1 with hrsDef
  have hrsl : rs.length = keccakWordBits := squeezeN_length _ _
  -- the challenges read back, the word places
  obtain ⟨rs', hl', hr', hk⟩ := kcLd_sound 7 0 [] hk
  rw [pow_zero, mul_one] at hr'
  have hrs' : rs' = rs := readsAt_unique hr' hrs7 (by rw [hl', hrsl]; rfl)
  rw [List.nil_append, hrs'] at hk
  obtain ⟨xs, hxl, hxr, hwts, hk⟩ := kcW_sound 56 0 [] hk
  rw [pow_zero, mul_one] at hxr
  have hxs : xs = outs ++ ins :=
    readsAt_unique hxr hw (by rw [hxl, List.length_append, ho, hi]; rfl)
  rw [List.nil_append, hxs] at hk
  obtain ⟨t', ht', hret⟩ := retRun_iff.mp hk
  -- the outcome
  have hcl : ((eqKernel rs).take keccakOutputWords).length = keccakOutputWords := by
    rw [List.length_take, eqKernel_length, hrsl]; rfl
  have hel : (((eqKernel rs).drop keccakInputBase).take keccakInputWords).length = keccakInputWords := by
    rw [List.length_take, List.length_drop, eqKernel_length, hrsl]; rfl
  refine ⟨(eqKernel rs).take keccakOutputWords, ((eqKernel rs).drop keccakInputBase).take keccakInputWords,
    S', t', hcl, hel, fun j hj ↦ ?_, ?_, ht'.ptrOf, ?_⟩
  · have hj' : j < keccakOutputWords + keccakInputWords := by rwa [List.length_append, hcl, hel] at hj
    have := hwts j (by exact hj')
    rwa [Nat.zero_add, kcWt_eq hrsl hj', List.getD_eq_getElem _ _ hj] at this
  · exact (runsTo_keccakClaims S outs ins).of_eq rfl rfl rfl hS7
  · rw [← hret, kcIn_eq hrsl ho hi, kcOut_eq hrsl ho]

end
end LeanVM.Guest.B1.VerifySub
