/-
  Guest.Functions.KeccakClaims.Complete

  `keccak_claims`, completely: on a memory holding what the honest run writes, the function
  relates its arguments to a pointer to the sponge after its squeezes and the two sums.
-/

module

public import Guest.Functions.KeccakClaims.Sound
import Iop.Verifier.EqKernel
import Mathlib.Data.List.GetD

/-!
# `keccak_claims`, completely

Each of the function's permutations holds of the state the Spec's sponge reaches, so an honest
memory gives the rest (`keccak_claims_complete`): the capacity of the carried sponge `⟨S, []⟩` at
`fs0` (`PtrAt`), the words at `words`, the squeezed challenges in the `HeapBuf` `r_w` at any `rw`,
the statement's weights at `weights` and a run of the last state at the returned pointer `p`
(`StateAt`, the function's own frame run).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Iop
open Common Common.Parameters

@[expose] public section

/-- **The squeezes** hold when their challenges lie at `rw` from `i`. -/
theorem kcSq_complete {rd : Reader} {fs0 rw : E} {k : KeccakState → Prop} :
    ∀ (n i : ℕ) (S : KeccakState), ReadsAt rd (rw * gen ^ i) ((⟨S, []⟩ : Fs).squeezeN n).1 →
      k ((⟨S, []⟩ : Fs).squeezeN n).2.state → KcSq rd fs0 rw k i n S
  | 0, _, _, _, hk => hk
  | n + 1, i, S, hr, hk => by
    rw [Fs.squeezeN_succ, squeeze_fst, squeeze_snd] at hr hk
    obtain ⟨hl, hr⟩ := readsAt_cons_pow.mp hr
    rw [KcSq, permFrom_iff (pend := []) (by simp), startOf_some]
    exact ⟨hl, kcSq_complete n (i + 1) _ hr hk⟩

/-- **Loads from offset `i`** hold of the words at `p·g^i`. -/
theorem kcLd_complete {rd : Reader} {p : E} {k : List E → Prop} :
    ∀ (xs : List E) (i : ℕ) (acc : List E), ReadsAt rd (p * gen ^ i) xs → k (acc ++ xs) →
      KcLd rd p k i xs.length acc
  | [], _, acc, _, hk => by rw [List.append_nil] at hk; exact hk
  | x :: xs, i, acc, hr, hk => by
    obtain ⟨hx, hr⟩ := readsAt_cons_pow.mp hr
    exact ⟨x, hx, kcLd_complete xs (i + 1) _ hr (by simpa using hk)⟩

/-- **The word places from `p`** hold of the words at `words·g^p` and the weights `kcWt` at
`weights`. -/
theorem kcW_complete {rd : Reader} {words weights : E} {rs : List E} {k : List E → Prop} :
    ∀ (xs : List E) (p : ℕ) (acc : List E), ReadsAt rd (words * gen ^ p) xs →
      (∀ j < xs.length, LoadHolds rd weights (p + j) (kcWt rs (p + j))) → k (acc ++ xs) →
      KcW rd words weights rs k p xs.length acc
  | [], _, acc, _, _, hk => by rw [List.append_nil] at hk; exact hk
  | x :: xs, p, acc, hr, hw, hk => by
    obtain ⟨hx, hr⟩ := readsAt_cons_pow.mp hr
    refine ⟨by simpa using hw 0 (by simp), x, hx, kcW_complete xs (p + 1) _ hr (fun j hj ↦ ?_)
      (by simpa using hk)⟩
    rw [show p + 1 + j = p + (j + 1) by omega]
    exact hw (j + 1) (by simpa using hj)

/-- **`keccak_claims` is complete**: on a memory holding the capacity of `S` at `fs0`, the output
and input words at `words`, the challenges squeezed from `⟨S, []⟩` at `rw`, their equality
weights' output and input parts at `weights` and a run of the sponge's last state at `p`, it relates
its arguments to `p`, the input words' sum and the output words' sum. -/
theorem keccak_claims_complete {rd : Reader} {fs0 words weights rw p : E} {S : KeccakState}
    {outs ins : List E} (ho : outs.length = keccakOutputWords) (hi : ins.length = keccakInputWords)
    (hfs : PtrAt rd fs0 S) (hwd : ReadsAt rd words (outs ++ ins))
    (hrw : ReadsAt rd rw ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1)
    (hwt : ReadsAt rd weights
      ((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).take keccakOutputWords ++
        ((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).drop keccakInputBase).take keccakInputWords))
    (hp : StateAt rd p ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).2.state) :
    coreProgram.Rel rd fn_idx% «keccak_claims» [fs0, words, weights]
      [p, dot (((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).drop keccakInputBase).take
          keccakInputWords) ins,
        dot ((eqKernel ((⟨S, []⟩ : Fs).squeezeN keccakWordBits).1).take keccakOutputWords) outs] := by
  have hsq : (⟨S, []⟩ : Fs).squeezeN keccakWordBits =
      (cellsOfState (⟨S, []⟩ : Fs).perm false 0 :: ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN 6).1,
        ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN 6).2) := by
    rw [show keccakWordBits = 6 + 1 from rfl, Fs.squeezeN_succ, squeeze_fst, squeeze_snd]
  have hrsl : (cellsOfState (⟨S, []⟩ : Fs).perm false 0 :: ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN 6).1).length =
      keccakWordBits := by
    rw [List.length_cons, squeezeN_length]; rfl
  rw [hsq] at hrw hwt hp ⊢
  dsimp only at hrw hwt hp ⊢
  set rs := cellsOfState (⟨S, []⟩ : Fs).perm false 0 :: ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN 6).1 with hrsDef
  -- the word places
  have hW : KcW rd words weights rs (fun xs ↦ RetRun rd ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN 6).2.state
      fun x ↦ [x, kcIn rs xs, kcOut rs xs] = [p, dot (((eqKernel rs).drop keccakInputBase).take keccakInputWords) ins,
        dot ((eqKernel rs).take keccakOutputWords) outs]) 0 56 [] := by
    have hl : (outs ++ ins).length = 56 := by rw [List.length_append, ho, hi]; rfl
    rw [← hl]
    refine kcW_complete _ 0 [] (by rwa [pow_zero, mul_one]) (fun j hj ↦ ?_) ?_
    · have hj' : j < keccakOutputWords + keccakInputWords := by rw [hl] at hj; exact hj
      have hlen : j < ((eqKernel rs).take keccakOutputWords ++
          ((eqKernel rs).drop keccakInputBase).take keccakInputWords).length := by
        rw [List.length_append, List.length_take, List.length_take, List.length_drop, eqKernel_length, hrsl]
        exact hj'
      have := hwt j hlen
      rwa [Nat.zero_add, kcWt_eq hrsl hj', List.getD_eq_getElem _ _ hlen]
    · rw [List.nil_append, kcIn_eq hrsl ho hi, kcOut_eq hrsl ho]
      exact retRun_iff.mpr ⟨p, hp, rfl⟩
  -- the challenges read back, the squeezes
  have hL := kcLd_complete (p := rw) (k := fun ys ↦ KcW rd words weights ys
      (fun xs ↦ RetRun rd ((⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).squeezeN 6).2.state
        fun x ↦ [x, kcIn ys xs, kcOut ys xs] = [p, dot (((eqKernel rs).drop keccakInputBase).take
          keccakInputWords) ins, dot ((eqKernel rs).take keccakOutputWords) outs]) 0 56 [])
    rs 0 [] (by rw [pow_zero, mul_one]; exact hrw) (by rw [List.nil_append]; exact hW)
  rw [hrsl] at hL
  obtain ⟨hl0, hr6⟩ := readsAt_cons_zero.mp hrw
  rw [keccak_claims_cond, KcCond, permFrom_iff (pend := []) (by simp)]
  refine ⟨capOf S, hfs.capAt, ?_⟩
  beta_reduce
  rw [perm_congr_capOf (capOf_ofCap_capOf S)]
  exact ⟨rw, hl0, kcSq_complete 6 1 _ hr6 hL⟩

end
end LeanVM.Guest.Functions.VerifySub
