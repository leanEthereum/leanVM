/-
  Guest.Functions.KeccakGkr.VkChain

  `verify_keccak`'s twelve steps: the layers, one after the other, on the claim
  chain at `claims`.
-/

module

import Guest.Functions.KeccakGkr.VkStep
public import Guest.Functions.KeccakGkr.VkT
public import Guest.Functions.KeccakGkr.Interface
import Guest.Functions.KeccakGkr.VkSpec
import Mathlib.Logic.Equiv.PartialEquiv

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr
open Common

@[expose] public section

variable {rd : Reader} {σ : Val}

theorem step0I_eq : step0I = 248 := by decide +kernel
theorem stepEnd_1 : stepEnd 1 257 = 288 := by decide +kernel
theorem stepEnd_2 : stepEnd 2 288 = 318 := by decide +kernel
theorem stepEnd_3 : stepEnd 3 318 = 357 := by decide +kernel
theorem stepEnd_4 : stepEnd 4 357 = 394 := by decide +kernel
theorem stepEnd_5 : stepEnd 5 394 = 433 := by decide +kernel
theorem stepEnd_6 : stepEnd 6 433 = 462 := by decide +kernel
theorem stepEnd_7 : stepEnd 7 462 = 499 := by decide +kernel
theorem stepEnd_8 : stepEnd 8 499 = 533 := by decide +kernel
theorem stepEnd_9 : stepEnd 9 533 = 572 := by decide +kernel
theorem stepEnd_10 : stepEnd 10 572 = 609 := by decide +kernel
theorem stepEnd_11 : stepEnd 11 609 = 645 := by decide +kernel

/-- **The twelve steps**: each layer reads the claim at `claims·g^(22 s)` and writes
the next one `KC_SIZE = 22` words on, from the segment's run `68` holding `S` with the committed
outputs' value `81` waiting; the last returns the pointer `643` and the cursor `644`. -/
theorem vkStepsT_holds {S : KeccakState}
    (ht : RunOf σ (vRun 68 13) S) {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h12 : σ (.n 12) = gen ^ (τ - 4))
    (h28 : σ (.n 28) = gen ^ ((τ - 3) / krStep)) (h42 : σ (.n 42) = gen ^ ((τ - 3) % krStep))
    {c : KeccakClaim} {cs : List E}
    (hcr : ClaimRec rd ((1 : ℕ) = 1) (σ (.n 84)) c (τ - 3))
    (hg0 : σ (.n 161) = (eqKernel [c.point.getD (τ - 4) 0]).getD 0 0)
    (hg1 : σ (.n 162) = (eqKernel [c.point.getD (τ - 4) 0]).getD 1 0)
    (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n 4)) cs)
    (hw0 : ∀ i < 7, c.weights.getD (2 ^ i - 1) 0 = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1))
    (hpk : FsPackOk σ (.n 81) 82 dsObserve)
    (hK : keccak_layer_Spec rd) (htabs : WinTabs rd (σ (.n 9)))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkStepsT next kret) :
    ∃ (xs : List E) (c' : KeccakClaim) (S' : KeccakState), ReadsAt rd (σ (.n 1) * gen) xs ∧
      RunsTo (keccakLayers τ (List.range keccakDepth) c) ⟨S, [(σ (.n 81), dsObserve)]⟩ xs c'
        ⟨S', []⟩ ∧ PtrOf rd (σ (.n 643)) S' ∧
      ClaimRec rd ((0 : ℕ) = 1) (σ (.n 84) * gen ^ (22 * 12)) c' (τ - 3) ∧
      σ (.n 644) = σ (.n 1) * gen * gen ^ xs.length ∧ next := by
  rw [vkStepsT] at h
  simp only [List.append_assoc] at h
  rw [holdsList_append] at h
  obtain ⟨xs0, c1, S1, hx0, r0, t0, hc1, o0, u0, h⟩ :=
    stepT_holds0 ht hτ1 hτ2 h12 h28 h42 hcr hg0 hg1 hcsL hcs hw0 hpk hK htabs h
  rw [step0I_eq] at t0 o0 u0
  simp only [Nat.reduceAdd] at t0 o0 u0
  rw [holdsList_append] at h
  obtain ⟨xs1, c2, S2, hx1, r1, t1, hc2, o1, u1, h⟩ := stepT_holdsL (s := 1) (b := 257)
    (by norm_num) (by norm_num) t0 hτ1 hτ2 h12 h28 h42 (by simp) o0 hc1 hK htabs h
  rw [stepEnd_1] at t1 o1 u1
  simp only [Nat.reduceSub] at t1 o1 u1
  rw [holdsList_append] at h
  obtain ⟨xs2, c3, S3, hx2, r2, t2, hc3, o2, u2, h⟩ := stepT_holdsL (s := 2) (b := 288)
    (by norm_num) (by norm_num) t1 hτ1 hτ2 h12 h28 h42 o0 o1 hc2 hK htabs h
  rw [stepEnd_2] at t2 o2 u2
  simp only [Nat.reduceSub] at t2 o2 u2
  rw [holdsList_append] at h
  obtain ⟨xs3, c4, S4, hx3, r3, t3, hc4, o3, u3, h⟩ := stepT_holdsL (s := 3) (b := 318)
    (by norm_num) (by norm_num) t2 hτ1 hτ2 h12 h28 h42 o1 o2 hc3 hK htabs h
  rw [stepEnd_3] at t3 o3 u3
  simp only [Nat.reduceSub] at t3 o3 u3
  rw [holdsList_append] at h
  obtain ⟨xs4, c5, S5, hx4, r4, t4, hc5, o4, u4, h⟩ := stepT_holdsL (s := 4) (b := 357)
    (by norm_num) (by norm_num) t3 hτ1 hτ2 h12 h28 h42 o2 o3 hc4 hK htabs h
  rw [stepEnd_4] at t4 o4 u4
  simp only [Nat.reduceSub] at t4 o4 u4
  rw [holdsList_append] at h
  obtain ⟨xs5, c6, S6, hx5, r5, t5, hc6, o5, u5, h⟩ := stepT_holdsL (s := 5) (b := 394)
    (by norm_num) (by norm_num) t4 hτ1 hτ2 h12 h28 h42 o3 o4 hc5 hK htabs h
  rw [stepEnd_5] at t5 o5 u5
  simp only [Nat.reduceSub] at t5 o5 u5
  rw [holdsList_append] at h
  obtain ⟨xs6, c7, S7, hx6, r6, t6, hc7, o6, u6, h⟩ := stepT_holdsL (s := 6) (b := 433)
    (by norm_num) (by norm_num) t5 hτ1 hτ2 h12 h28 h42 o4 o5 hc6 hK htabs h
  rw [stepEnd_6] at t6 o6 u6
  simp only [Nat.reduceSub] at t6 o6 u6
  rw [holdsList_append] at h
  obtain ⟨xs7, c8, S8, hx7, r7, t7, hc8, o7, u7, h⟩ := stepT_holdsL (s := 7) (b := 462)
    (by norm_num) (by norm_num) t6 hτ1 hτ2 h12 h28 h42 o5 o6 hc7 hK htabs h
  rw [stepEnd_7] at t7 o7 u7
  simp only [Nat.reduceSub] at t7 o7 u7
  rw [holdsList_append] at h
  obtain ⟨xs8, c9, S9, hx8, r8, t8, hc9, o8, u8, h⟩ := stepT_holdsL (s := 8) (b := 499)
    (by norm_num) (by norm_num) t7 hτ1 hτ2 h12 h28 h42 o6 o7 hc8 hK htabs h
  rw [stepEnd_8] at t8 o8 u8
  simp only [Nat.reduceSub] at t8 o8 u8
  rw [holdsList_append] at h
  obtain ⟨xs9, c10, S10, hx9, r9, t9, hc10, o9, u9, h⟩ := stepT_holdsL (s := 9) (b := 533)
    (by norm_num) (by norm_num) t8 hτ1 hτ2 h12 h28 h42 o7 o8 hc9 hK htabs h
  rw [stepEnd_9] at t9 o9 u9
  simp only [Nat.reduceSub] at t9 o9 u9
  rw [holdsList_append] at h
  obtain ⟨xs10, c11, S11, hx10, r10, t10, hc11, o10, u10, h⟩ := stepT_holdsL (s := 10) (b := 572)
    (by norm_num) (by norm_num) t9 hτ1 hτ2 h12 h28 h42 o8 o9 hc10 hK htabs h
  rw [stepEnd_10] at t10 o10 u10
  simp only [Nat.reduceSub] at t10 o10 u10
  obtain ⟨xs11, c12, S12, hx11, r11, t11, hc12, o11, u11, h⟩ := stepT_holdsL (s := 11) (b := 609)
    (by norm_num) (by norm_num) t10 hτ1 hτ2 h12 h28 h42 o9 o10 hc11 hK htabs h
  rw [stepEnd_11] at t11 o11 u11
  simp only [Nat.reduceSub] at t11 o11 u11
  have run := runsTo_keccakLayers_cons r0 (runsTo_keccakLayers_cons r1 (runsTo_keccakLayers_cons r2
    (runsTo_keccakLayers_cons r3 (runsTo_keccakLayers_cons r4 (runsTo_keccakLayers_cons r5
    (runsTo_keccakLayers_cons r6 (runsTo_keccakLayers_cons r7 (runsTo_keccakLayers_cons r8
    (runsTo_keccakLayers_cons r9 (runsTo_keccakLayers_cons r10 (runsTo_keccakLayers_cons r11
    (runsTo_keccakLayers_nil τ c12 _))))))))))))
  have R11 : ReadsAt rd (σ (.n 608)) (xs11 ++ []) := by simpa using hx11
  have R10 : ReadsAt rd (σ (.n 571)) (xs10 ++ (xs11 ++ [])) :=
    readsAt_append.2 ⟨hx10, by rw [← u10]; exact R11⟩
  have R9 : ReadsAt rd (σ (.n 532)) (xs9 ++ (xs10 ++ (xs11 ++ []))) :=
    readsAt_append.2 ⟨hx9, by rw [← u9]; exact R10⟩
  have R8 : ReadsAt rd (σ (.n 498)) (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ [])))) :=
    readsAt_append.2 ⟨hx8, by rw [← u8]; exact R9⟩
  have R7 : ReadsAt rd (σ (.n 461)) (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ []))))) :=
    readsAt_append.2 ⟨hx7, by rw [← u7]; exact R8⟩
  have R6 : ReadsAt rd (σ (.n 432)) (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ [])))))) :=
    readsAt_append.2 ⟨hx6, by rw [← u6]; exact R7⟩
  have R5 : ReadsAt rd (σ (.n 393)) (xs5 ++ (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ []))))))) :=
    readsAt_append.2 ⟨hx5, by rw [← u5]; exact R6⟩
  have R4 : ReadsAt rd (σ (.n 356)) (xs4 ++ (xs5 ++ (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ [])))))))) :=
    readsAt_append.2 ⟨hx4, by rw [← u4]; exact R5⟩
  have R3 : ReadsAt rd (σ (.n 317)) (xs3 ++ (xs4 ++ (xs5 ++ (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ []))))))))) :=
    readsAt_append.2 ⟨hx3, by rw [← u3]; exact R4⟩
  have R2 : ReadsAt rd (σ (.n 287)) (xs2 ++ (xs3 ++ (xs4 ++ (xs5 ++ (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ [])))))))))) :=
    readsAt_append.2 ⟨hx2, by rw [← u2]; exact R3⟩
  have R1 : ReadsAt rd (σ (.n 256)) (xs1 ++ (xs2 ++ (xs3 ++ (xs4 ++ (xs5 ++ (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ []))))))))))) :=
    readsAt_append.2 ⟨hx1, by rw [← u1]; exact R2⟩
  have R0 : ReadsAt rd (σ (.n 1) * gen) (xs0 ++ (xs1 ++ (xs2 ++ (xs3 ++ (xs4 ++ (xs5 ++ (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ [])))))))))))) :=
    readsAt_append.2 ⟨hx0, by rw [← u0]; exact R1⟩
  refine ⟨xs0 ++ (xs1 ++ (xs2 ++ (xs3 ++ (xs4 ++ (xs5 ++ (xs6 ++ (xs7 ++ (xs8 ++ (xs9 ++ (xs10 ++ (xs11 ++ []))))))))))), c12, S12, R0, run, t11, hc12, ?_, h⟩
  rw [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  simp only [List.length_append, List.length_nil, Nat.add_zero, pow_add, mul_assoc]

end
end LeanVM.Guest.Functions.VerifySub
