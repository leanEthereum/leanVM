/-
  LeanVM.Guest.B1.VsC.VkCA

  `verify_keccak`'s head, completely: `y` in the exponent, the copies, the point, the segment's
  grind, the squeezes, the committed word (the archive's `VkCA`, on Hotwire's bits: `y = 16⌊y/16⌋ + y % 16`).
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkHead
public import LeanVM.Guest.B1.VsC.VkCSpec
public import LeanVM.Guest.B1.Bits.GrindFwd
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The head, completely

`vkBits_complete`: on a valuation satisfying the equations of `vkBitsT` but its pins, the bits of
`y = τ - 3` hinted, `y` in the exponent (`y_g` at `20`, `step_g = g^⌊y/16⌋` at `29` from bit `4`,
`rem_g = g^(y % 16)` at `48` from bits `0 .. 3`) is computed and the section holds (its pins and its
check). `vkGrind_cells`, `vkGrind_sq`: a grind's permutation and its challenge at any number of
bits. `vkHead_complete`: the head, its segment's grind of `3` bits (`vkGrindT`) holding on the
nonce at the cursor's word `0` passing the grind, a memory where the inlined `grind_check`'s range
checks pass and the tables at `tabs`, no store into its values and the oracle at its windows the
honest ones.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.VerifySub.KL

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem mulG {d x y : ℕ} (hx : x < d) (hy : y < d)
    (h : Good rd S w σ (.mul (.n d) (.n x) (.n y))) : σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

theorem div16_bits {y : ℕ} (hy : y < 32) :
    bitsVal (fun j ↦ y.testBit (j + 4)) 1 = y / 16 := by
  interval_cases y <;> rfl

theorem mod16_bits {y : ℕ} (hy : y < 32) :
    bitsVal (fun j ↦ y.testBit j) 4 = y % 16 := by
  interval_cases y <;> rfl

set_option maxRecDepth 20000 in
/-- **`y` in the exponent, completely**: `step_g = g^⌊y/16⌋` (value `29`), `rem_g = g^(y % 16)`
(`48`). -/
theorem vkBits_complete {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (hg : ∀ s ∈ vkBitsT, pinB s = false → GoodS rd S w σ s) (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    (hbits : ∀ j < 5, σ (.n (21 + j)) = bitE ((τ - 3).testBit j)) :
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧ σ (.n (val% «verify_keccak» "s5#1")) = gen ^ (τ - 3) ∧
      σ (.n 29) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 48) = gen ^ ((τ - 3) % krStep) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkBitsT next kret := by
  have gd : ∀ a, Stmt.atom a ∈ vkBitsT → pinB (.atom a) = false → Good rd S w σ a :=
    fun a h hp ↦ hg _ h hp
  have c17 := gd (.const (.n 17) (word 8070450532247928836 0)) (by simp [vkBitsT]) rfl
  have m18 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 18) (.n 6) (.n 17)) (by simp [vkBitsT]) rfl)
  have c19 := gd (.const (.n 19) (word 2 0)) (by simp [vkBitsT]) rfl
  have m20 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 20) (.n 18) (.n 19)) (by simp [vkBitsT]) rfl)
  have c26 := gd (.const (.n 26) (word 1 0)) (by simp [vkBitsT]) rfl
  have c27 := gd (.const (.n 27) (word 3 0)) (by simp [vkBitsT]) rfl
  have m28 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 28) (.n 25) (.n 27)) (by simp [vkBitsT]) rfl)
  have a29 := gd (.add (.n 29) (.n 26) (.n 28)) (by simp [vkBitsT]) rfl
  have c30 := gd (.const (.n 30) (word 1 0)) (by simp [vkBitsT]) rfl
  have c31 := gd (.const (.n 31) (word 3 0)) (by simp [vkBitsT]) rfl
  have m32 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 32) (.n 21) (.n 31)) (by simp [vkBitsT]) rfl)
  have a33 := gd (.add (.n 33) (.n 30) (.n 32)) (by simp [vkBitsT]) rfl
  have c34 := gd (.const (.n 34) (word 1 0)) (by simp [vkBitsT]) rfl
  have c35 := gd (.const (.n 35) (word 5 0)) (by simp [vkBitsT]) rfl
  have m36 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 36) (.n 22) (.n 35)) (by simp [vkBitsT]) rfl)
  have a37 := gd (.add (.n 37) (.n 34) (.n 36)) (by simp [vkBitsT]) rfl
  have m38 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 38) (.n 33) (.n 37)) (by simp [vkBitsT]) rfl)
  have c39 := gd (.const (.n 39) (word 1 0)) (by simp [vkBitsT]) rfl
  have c40 := gd (.const (.n 40) (word 17 0)) (by simp [vkBitsT]) rfl
  have m41 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 41) (.n 23) (.n 40)) (by simp [vkBitsT]) rfl)
  have a42 := gd (.add (.n 42) (.n 39) (.n 41)) (by simp [vkBitsT]) rfl
  have m43 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 43) (.n 38) (.n 42)) (by simp [vkBitsT]) rfl)
  have c44 := gd (.const (.n 44) (word 1 0)) (by simp [vkBitsT]) rfl
  have c45 := gd (.const (.n 45) (word 257 0)) (by simp [vkBitsT]) rfl
  have m46 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 46) (.n 24) (.n 45)) (by simp [vkBitsT]) rfl)
  have a47 := gd (.add (.n 47) (.n 44) (.n 46)) (by simp [vkBitsT]) rfl
  have m48 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 48) (.n 43) (.n 47)) (by simp [vkBitsT]) rfl)
  have m49 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 49) (.n 29) (.n 29)) (by simp [vkBitsT]) rfl)
  have m50 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 50) (.n 49) (.n 49)) (by simp [vkBitsT]) rfl)
  have m51 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 51) (.n 50) (.n 50)) (by simp [vkBitsT]) rfl)
  have m52 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 52) (.n 51) (.n 51)) (by simp [vkBitsT]) rfl)
  have m53 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 53) (.n 52) (.n 48)) (by simp [vkBitsT]) rfl)
  have c54 := gd (.const (.n 54) (word 2 0)) (by simp [vkBitsT]) rfl
  have m55 := mulG (by norm_num) (by norm_num) (gd (.mul (.n 55) (.n 18) (.n 54)) (by simp [vkBitsT]) rfl)
  simp only [Good] at c17 c19 c26 c27 a29 c30 c31 a33 c34 c35 a37 c39 c40 a42 c44 c45 a47 c54
  set y := τ - 3 with hy
  have hy32 : y < 32 := by omega
  have b0 := hbits 0 (by norm_num)
  have b1 := hbits 1 (by norm_num)
  have b2 := hbits 2 (by norm_num)
  have b3 := hbits 3 (by norm_num)
  have b4 := hbits 4 (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at b0 b1 b2 b3 b4
  have h18 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) := by
    rw [m18, h6, c17, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
      word_ginv4_mul, mul_one]
    congr 1
  have h20 : σ (.n (val% «verify_keccak» "s5#1")) = gen ^ (τ - 3) := by
    rw [m20, h18, c19, word_gen, ← pow_succ]; congr 1; omega
  have h29 : σ (.n 29) = gen ^ (y / 16) := by
    rw [a29, m28, c27, c26, b4, word_one, word_3, ← div16_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h48 : σ (.n 48) = gen ^ (y % 16) := by
    rw [m48, a47, m46, c45, c44, m43, a42, m41, c40, c39, m38, a37, m36, c35, c34, a33, m32, c31, c30,
      b0, b1, b2, b3, word_one, word_3, word_5, word_17, word_257, ← mod16_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h53 : σ (.n 53) = gen ^ y := by
    rw [m53, m52, m51, m50, m49, h29, h48]
    simp only [← pow_add]
    congr 1; omega
  refine ⟨h18, h20, by simpa only [krStep] using h29, by simpa only [krStep] using h48,
    fun {next kret} hn ↦ ?_⟩
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c17, m18, c19, m20, trivial, ?_, ?_, ?_, ?_, ?_, c26, c27, m28, a29, c30, c31, m32, a33,
    c34, c35, m36, a37, m38, c39, c40, m41, a42, m43, c44, c45, m46, a47, m48, m49, m50, m51, m52,
    m53, c54, m55, ?_, hn⟩
  · rw [b0, bitE_mul_self]
  · rw [b1, bitE_mul_self]
  · rw [b2, bitE_mul_self]
  · rw [b3, bitE_mul_self]
  · rw [b4, bitE_mul_self]
  · rw [h53, m55, c54, h18, word_gen, ← pow_succ, show τ - 4 + 1 = y by omega]
    exact e_add_self _

/-- **A squeeze with nothing waiting, completely.** -/
theorem sqZero_complete {capb o : ℕ} (hσ : ∀ v, σ v = σ (.n v.idx))
    (hr : resid (atomsL (sqZeroT capb o)) = [])
    (hg : ∀ s ∈ sqZeroT capb o, GoodS rd S w σ s) (hz : ∀ k < 4, σ (.n ((val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]") + k)) = 0) :
    σ (.n o) = (⟨(cap5 capb).map σ, []⟩ : Fs).squeeze.1 ∧
      (cap5 (o + 8)).map σ = (⟨(cap5 capb).map σ, []⟩ : Fs).squeeze.2.cap ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (sqZeroT capb o) next kret := by
  have hall : (sqZeroT capb o).all isAtom = true := by simp [sqZeroT, keccakA, isAtom]
  have H : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (sqZeroT capb o) next kret :=
    fun hn ↦ block_holds hall hσ hg (by rw [hr]; simp) hn
  obtain ⟨q1, q2, -⟩ := sqZeroT_holds rfl hz (H (next := True) (kret := fun _ ↦ True) trivial)
  exact ⟨q1, q2, H⟩

theorem sq_kernelL : ∀ i < 5,
    resid (atomsL (sqZeroT (if i = 0 then 85 else 150 + 13 * i) (155 + 13 * i))) = [] := by
  decide +kernel

/-- The permutation's output `1` of a grind's nonce passes the grind of `bits` bits. -/
theorem vkGrind_cell {s : Fs} {n : E} {b bits : ℕ} (hb : bits ≠ 0)
    (hout : ∀ k (hk : k < 13), σ (((List.range 13).map fun j ↦ V.n (b + j)).getD k default) =
      cellsOfState (s.nonceState n) false ⟨k, hk⟩)
    (hok : s.GrindOk bits n) : ((σ (.n (b + 1))).limb 0).lane.toNat % 2 ^ bits = 0 ∧
      σ (.n (b + 1)) = cellsOfState (s.nonceState n) false ⟨1, by omega⟩ := by
  have h1 := hout 1 (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : 1 < 13), Option.map_some, Option.getD_some] at h1
  rw [grindOk_iff hb] at hok
  rw [h1]
  exact ⟨hok, rfl⟩

/-- **A grind's permutation, then its challenge**, at `bits` bits: the grind holds and the
challenge, with the capacity cells `b + 8 ..`, is the grind's squeeze. -/
theorem vkGrind_sq {s : Fs} {n : E} {b bits : ℕ} (hb : bits ≠ 0)
    (hout : ∀ k (hk : k < 13), σ (((List.range 13).map fun j ↦ V.n (b + j)).getD k default) =
      cellsOfState (s.nonceState n) false ⟨k, hk⟩)
    (hpow : ((σ (.n (b + 1))).limb 0).lane.toNat % 2 ^ bits = 0) :
    s.GrindOk bits n ∧ s.grindSqueeze bits n = (σ (.n b), ⟨(cap5 (b + 8)).map σ, []⟩) := by
  have h0 := hout 0 (by omega)
  have h1 := hout 1 (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : 0 < 13),
    List.getElem?_range (by omega : 1 < 13), Option.map_some, Option.getD_some,
    Nat.add_zero] at h0 h1
  obtain ⟨hok, hc, hs⟩ := grindSqueeze_cells (s := s) hb n _ _ h0 h1 hpow
  have hcap := capOf_outs hout
  refine ⟨hok, Prod.ext ?_ ?_⟩
  · rw [hc]
  · rw [hs, hcap]
    rfl

set_option maxRecDepth 20000 in
/-- **`verify_keccak`'s head, completely**: on the nonce at the cursor's word `0` passing the
segment's grind and the committed word at its word `1`; its statements hold on a memory where the
inlined `grind_check`'s range checks pass. -/
theorem vkHead_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ vkHeadT, pinB s = false → GoodS rd S w σ s)
    (hS7 : ∀ d off, Atom.load d (.n (val% «verify_keccak» "chi")) off ∉ S) (hS5 : ∀ d off, Atom.load d (.n (val% «verify_keccak» "cursor@1")) off ∉ S)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    (hbits : ∀ j < 5, σ (.n (21 + j)) = bitE ((τ - 3).testBit j)) {chis : List E}
    (hchi : ReadsAt rd (σ (.n (val% «verify_keccak» "chi"))) chis) (h4 : 4 ≤ chis.length) {n committed : E}
    (hn : LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@1"))) 0 n)
    (hok : (⟨[σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))], []⟩ : Fs).GrindOk
      segGrindBits n)
    (ht : WinTabs rd (σ (.n (val% «verify_keccak» "tabs"))))
    (hSg : ∀ a ∈ S, loadInto 90 (90 + (gcLen 3 - 2)) a = false)
    (hwin : ∀ j ≤ gcW 3, w (90 + j) = gcWin 3 (cellsOfState ((⟨[σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))], []⟩ : Fs).nonceState
      n) false ⟨1, by omega⟩) j)
    (hcur : LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@1"))) 1 committed) :
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧ σ (.n (val% «verify_keccak» "s5#1")) = gen ^ (τ - 3) ∧
    σ (.n 29) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 48) = gen ^ ((τ - 3) % krStep) ∧
    (∀ i < 4, σ (.n ((val% «verify_keccak» "s14.u0.s0#0") + i)) = chis.getD i 0) ∧
    σ (.n (val% «verify_keccak» "s17#1")) = 1 + σ (.n (val% «verify_keccak» "pack_g")) ∧ σ (.n (val% «verify_keccak» "s17#2")) = 1 ∧ σ (.n (val% «verify_keccak» "s17#4")) = σ (.n (val% «verify_keccak» "chi")) * gen ^ 4 ∧
    σ (.n (val% «verify_keccak» "segment")) = σ (.n (val% «verify_keccak» "point")) * σ (.n (val% «verify_keccak» "pack_g")) ∧
    σ (.n 69) = n ∧
    σ (.n 78) = cellsOfState ((⟨[σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))], []⟩ : Fs).nonceState
      n) false ⟨1, by omega⟩ ∧
    (⟨[σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))], []⟩ : Fs).grindSqueeze segGrindBits n =
      (σ (.n (val% «verify_keccak» "nxt[0]@1")), ⟨(cap5 85).map σ, []⟩) ∧
    (⟨(cap5 85).map σ, []⟩ : Fs).squeezeN 5 =
      ((List.range 5).map (fun i ↦ σ (.n (155 + 13 * i))), ⟨(cap5 215).map σ, []⟩) ∧
    σ (.n (val% «verify_keccak» "x@1")) = committed ∧ FsPackOk σ (.n (val% «verify_keccak» "x@1")) ((val% «verify_keccak» "x@1") + 1) dsObserve ∧
    (σ (.n (val% «verify_keccak» "value_rate[0]")), σ (.n (val% «verify_keccak» "value_rate[1]"))) = Keccak.scalarCells committed dsObserve ∧
    ∀ {next : Prop} {kret : List E → Prop},
      (∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
        wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2) →
      (∀ i < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "z_vals"))) i (σ (.n ((val% «verify_keccak» "s14.u0.s0#0") + i)))) →
      LoadHolds rd (σ (.n (val% «verify_keccak» "segment"))) 0 (σ (.n (val% «verify_keccak» "nxt[0]@1"))) →
      (∀ i < 5, LoadHolds rd (σ (.n (val% «verify_keccak» "r_lane"))) i (σ (.n (155 + 13 * i)))) → next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkHeadT next kret := by
  have hnp2 : (copyWordsT (.n (val% «verify_keccak» "chi")) (.n (val% «verify_keccak» "z_vals")) 0 0 56 4 ++ vkPointT ++ vkSqueezesT ++
      fsNextT (.n (val% «verify_keccak» "cursor@1")) 1 (val% «verify_keccak» "x@1")).all (fun s ↦ !pinB s) = true := by decide +kernel
  have gx : ∀ s, s ∈ copyWordsT (.n (val% «verify_keccak» "chi")) (.n (val% «verify_keccak» "z_vals")) 0 0 56 4 ++ vkPointT ++ vkSqueezesT ++
      fsNextT (.n (val% «verify_keccak» "cursor@1")) 1 (val% «verify_keccak» "x@1") → GoodS rd S w σ s := fun s hs ↦
    hg s (by simp only [vkHeadT, List.mem_append] at hs ⊢; tauto)
      (by have := List.all_eq_true.mp hnp2 s hs; simpa using this)
  -- the copies
  have gcp : ∀ i < 5, σ (.n ((val% «verify_keccak» "sp[0]@1") + i)) = σ (.n i) := fun i hi ↦
    hg (.atom (.copy (.n (12 + i)) (.n i))) (by
      simp only [vkHeadT, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))))) rfl
  -- the bits
  obtain ⟨h18, h20, h29, h48, HB⟩ := vkBits_complete (C := fun _ _ _ ↦ True) hτ1 hτ2
    (fun s hs hp ↦ hg s (by simp only [vkHeadT, List.mem_append]; tauto) hp) h6 hbits
  -- the copied words
  have gcw : ∀ s ∈ copyWordsT (.n (val% «verify_keccak» "chi")) (.n (val% «verify_keccak» "z_vals")) 0 0 56 4, GoodS rd S w σ s := fun s hs ↦
    gx s (by simp only [List.mem_append]; tauto)
  have e55 : ∀ i < 4, σ (.n ((val% «verify_keccak» "s14.u0.s0#0") + i)) = chis.getD i 0 := by
    intro i hi
    have g := gcw (.atom (.load (.n (56 + i)) (.n (val% «verify_keccak» "chi")) (0 + i))) (by
      simp only [copyWordsT, List.mem_flatten, List.mem_map, List.mem_range]
      exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩)
    exact load_val (w := w) g (hS7 _ _)
      (by rw [zero_add, List.getD_eq_getElem _ _ (by omega)]; exact hchi i (by omega))
  -- the point
  have gp : ∀ s ∈ vkPointT, GoodS rd S w σ s := fun s hs ↦
    gx s (by simp only [List.mem_append]; tauto)
  have gp' := gp
  simp only [vkPointT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GoodS] at gp'
  obtain ⟨c59, m60, -, c62, a63, c64, c65, m66, -, m67⟩ := gp'
  have m60' := mulG (by norm_num) (by norm_num) m60
  have m66' := mulG (by norm_num) (by norm_num) m66
  have m67' := mulG (by norm_num) (by norm_num) m67
  simp only [Good] at c59 c62 a63 c64 c65
  have e63 : σ (.n (val% «verify_keccak» "s17#1")) = 1 + σ (.n (val% «verify_keccak» "pack_g")) := by rw [a63, c62, word_one]
  have e66 : σ (.n (val% «verify_keccak» "s17#4")) = σ (.n (val% «verify_keccak» "chi")) * gen ^ 4 := by rw [m66', c65, word_16]
  -- the squeezes
  have gsq : ∀ s ∈ vkSqueezesT, GoodS rd S w σ s := fun s hs ↦
    gx s (by simp only [List.mem_append]; tauto)
  have hcap12 : (cap5 12).map σ = [σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))] := by
    simp only [cap5, List.map_cons, List.map_nil]
    rw [gcp 0 (by omega), gcp 1 (by omega), gcp 2 (by omega), gcp 3 (by omega), gcp 4 (by omega)]
  -- the segment's grind
  set s0 : Fs := ⟨[σ (.n (val% «verify_keccak» "fs0@1")), σ (.n (val% «verify_keccak» "fs1@1")), σ (.n (val% «verify_keccak» "fs2@1")), σ (.n (val% «verify_keccak» "fs3@1")), σ (.n (val% «verify_keccak» "fs4@1"))], []⟩ with hs0d
  have gg : ∀ s ∈ vkGrindT, GoodS rd S w σ s := fun s hs ↦
    gsq s (List.mem_append_left _ (List.mem_append_left _ hs))
  have g1 : ∀ st ∈ fsNonceT (.n (val% «verify_keccak» "cursor@1")) 0 69, GoodS rd S w σ st :=
    fun st h ↦ gg st (by simp [vkGrindT, h])
  have gpd : ∀ st ∈ padRunT 72, GoodS rd S w σ st := fun st h ↦ gg st (by simp [vkGrindT, h])
  have gk : Good rd S w σ (.keccak ([.n 70, .n 71, .n 73, .n 73, .n 73, .n 74, .n 75, .n 76] ++ cap5 12)
      ((List.range 13).map fun k ↦ .n (77 + k)) false false) :=
    gg (.atom (.keccak ([V.n 70, V.n 71, V.n 73, V.n 73, V.n 73, V.n 74, V.n 75, V.n 76] ++ cap5 12)
      ((List.range 13).map fun k ↦ .n (77 + k)) false false)) (by simp [vkGrindT, keccakA])
  have e69 : σ (.n 69) = n := load_val (w := w) (g1 _ (List.mem_cons_self ..)) (hS5 _ _) hn
  have hp : FsPackOk σ (.n 69) (69 + 1) dsPowNonce :=
    fsPack_vals_of_good fun st h ↦ g1 st (List.mem_cons_of_mem _ h)
  have hpad : PadRunOk σ 72 := by
    simp only [padRunT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, GoodS, Good] at gpd
    obtain ⟨z0, z1, z2, z3, z4⟩ := gpd
    exact ⟨z0, by rw [z1, word_zero], by rw [z2, word_zero], by rw [z3, word_zero],
      by rw [z4, word_zero]⟩
  obtain ⟨z0, z1, z2, z3, z4⟩ := hpad
  have z73 : σ (.n 73) = 0 := z1
  have z74 : σ (.n 74) = 0 := z2
  have z75 : σ (.n 75) = 0 := z3
  have z76 : σ (.n 76) = 0 := z4
  have hk := keccakA_complete gk
  have hs' : SpOk σ (s0.absorb (σ (.n 69)) dsPowNonce) (cap5 12, [(.n 70, .n 71)]) := by
    have hne : s0.pend.length ≠ rateScalars := by simp [hs0d, rateScalars]
    simp only [Fs.absorb, hne, ↓reduceIte]
    exact ⟨by rw [hcap12], fsPackT_cells hp, trivial⟩
  obtain ⟨-, hout⟩ := spOk_perm hs' hk (zs := [.n 73, .n 73, .n 73, .n 74, .n 75, .n 76])
    (by decide) (by simp [z73, z74, z75, z76]) (by decide)
  rw [e69] at hout
  obtain ⟨hpow, h78⟩ := vkGrind_cell (s := s0) (b := 77) (bits := segGrindBits)
    (by rw [segGrindBits_eq]; decide) hout hok
  obtain ⟨-, hsq⟩ := vkGrind_sq (s := s0) (n := n) (b := 77) (bits := segGrindBits)
    (by rw [segGrindBits_eq]; decide) hout hpow
  have hgi : ∀ st ∈ gcInlineT 3 90 (.n 78) (.n (val% «verify_keccak» "tabs")), GoodS rd S w σ st :=
    fun st h ↦ gg st (by simp only [vkGrindT]; exact List.mem_append_right _ h)
  have HG : (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2) → ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkGrindT next kret := by
    intro hrc next kret hnx
    have HC : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ
        (gcInlineT 3 90 (.n 78) (.n (val% «verify_keccak» "tabs"))) next kret :=
      gcInline_holds_of_good (by decide) (by decide) (by decide) hgi hSg hrc ht
        (fun j hj ↦ by rw [h78]; exact hwin j hj) (by rw [← segGrindBits_eq]; exact hpow) hnx
    simp only [vkGrindT, holdsList_append, holds_fsNonceT, holds_padRunT, keccakA,
      Stmt.HoldsList, Stmt.Holds]
    exact ⟨⟨by rw [e69]; exact hn, hp⟩, ⟨z0, z1, z2, z3, z4⟩, hk, HC⟩
  have hz : ∀ k < 4, σ (.n ((val% «verify_keccak» "s19.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s2.t.s0#0[1]") + k)) = 0 := by
    intro k hk
    interval_cases k
    · exact z73
    · exact z74
    · exact z75
    · exact z76
  -- the lanes' squeezes
  have step : ∀ i < 5,
      σ (.n (155 + 13 * i)) =
          (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.1 ∧
        (cap5 (155 + 13 * i + 8)).map σ =
          (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2.cap ∧
        ∀ {next : Prop} {kret : List E → Prop}, next →
          Stmt.HoldsList (fun _ _ _ ↦ True) rd σ
            (sqZeroT (if i = 0 then 85 else 150 + 13 * i) (155 + 13 * i)) next kret := by
    intro i hi
    exact sqZero_complete hσ (sq_kernelL i hi)
      (fun s hs ↦ gsq s (List.mem_append_right _ (List.mem_flatten.mpr
        ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, List.mem_append_left _ hs⟩))) hz
  have q5 : (⟨(cap5 85).map σ, []⟩ : Fs).squeezeN 5 =
      ((List.range 5).map (fun i ↦ σ (.n (155 + 13 * i))), ⟨(cap5 215).map σ, []⟩) := by
    have st : ∀ i < 5, σ (.n (155 + 13 * i)) =
          (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.1 ∧
        (cap5 (163 + 13 * i)).map σ =
          (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2.cap := by
      intro i hi
      obtain ⟨a, b, -⟩ := step i hi
      exact ⟨a, by rw [← b]; congr 2; omega⟩
    have hs : ∀ i < 5, (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2 =
        ⟨(cap5 (163 + 13 * i)).map σ, []⟩ := by
      intro i hi
      rw [show (⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2 =
        ⟨(⟨(cap5 (if i = 0 then 85 else 150 + 13 * i)).map σ, []⟩ : Fs).squeeze.2.cap, []⟩ from rfl,
        ← (st i hi).2]
    have s0 := st 0 (by omega); have s1 := st 1 (by omega); have s2 := st 2 (by omega)
    have s3 := st 3 (by omega); have s4 := st 4 (by omega)
    have h0 := hs 0 (by omega); have h1 := hs 1 (by omega); have h2 := hs 2 (by omega)
    have h3 := hs 3 (by omega); have h4 := hs 4 (by omega)
    simp only [↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.one_ne_zero,
      OfNat.ofNat_ne_zero] at s0 s1 s2 s3 s4 h0 h1 h2 h3 h4
    simp only [Fs.squeezeN, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, Nat.reduceMul, Nat.reduceAdd]
    rw [h0, h1, h2, h3, h4, ← s0.1, ← s1.1, ← s2.1, ← s3.1, ← s4.1]
  -- the committed word
  have gfs : ∀ s ∈ fsNextT (.n (val% «verify_keccak» "cursor@1")) 1 (val% «verify_keccak» "x@1"), GoodS rd S w σ s := fun s hs ↦
    gx s (List.mem_append_right _ hs)
  obtain ⟨fv, fcells, FN⟩ := fsNext_complete (C := fun _ _ _ ↦ True) gfs (hS5 _ _) hcur
  have fpk : FsPackOk σ (.n (val% «verify_keccak» "x@1")) ((val% «verify_keccak» "x@1") + 1) dsObserve :=
    ((holds_fsNextT _ _ _ _ _).1 (FN (next := True) (kret := fun _ ↦ True) trivial)).1.2
  refine ⟨h18, h20, h29, h48, e55, e63, by rw [c64, word_one], e66, m67', e69, h78, hsq, q5, fv,
    fpk, fcells, fun {next kret} hrc lw l77 lr hn ↦ ?_⟩
  rw [vkHeadT, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append, holdsList_map_atoms]
  refine ⟨fun i hi ↦ by simp only [Atom.Holds]; exact gcp i hi, HB ?_⟩
  -- the copied words
  rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
    refine ⟨?_, by rw [zero_add]; exact lw i hi⟩
    rw [zero_add, e55 i hi, List.getD_eq_getElem _ _ (by omega)]
    exact hchi i (by omega)
  -- the point
  simp only [vkPointT, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c59, m60', trivial, c62, a63, c64, c65, m66', ?_, fun _ ↦ trivial, m67', ?_⟩
  · rw [e63, h18]
    exact isInK_add ((isInK_iff _).mpr ⟨1, ofK_one.symm⟩) ((isInK_iff _).mpr ⟨_, gen_pow_eq_ofK _⟩)
  -- the grind and the squeezes
  rw [vkSqueezesT, holdsList_append, holdsList_append, holdsList_range_flatten _ _ (fun _ ↦ rfl)]
  refine HG hrc ?_
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨l77, trivial, fun i hi ↦ ?_, ?_⟩
  · rw [holdsList_append]
    refine (step i hi).2.2 ?_
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
    exact lr i hi
  -- the committed word
  exact FN hn

end
end LeanVM.Guest.B1.VerifySub
