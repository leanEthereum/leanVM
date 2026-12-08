/-
  LeanVM.Guest.B1.KeccakGkr.VkCA

  `verify_keccak`'s head, completely: the capacity copied, `y` in the exponent, the output word's
  coordinates.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkHead
public import LeanVM.Guest.B1.KeccakGkr.VkCSpec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The head, completely

`vkBits_complete`: on a valuation satisfying the equations of `vkBitsT` but its pins, the bits of
`y = τ - 4` hinted, `y` in the exponent (`pack_g = y_g = g^y`, `step_g = g^(y/8)`, `rem_g = g^(y%8)`)
is computed and the section holds (its pins and its check). `vkHead_complete`: with the capacity's
copies. `vkWord_vals`: the output word's six squeezes with nothing waiting, from the equations
alone; `vkWord_complete`: the section holds once its stores at `r_word` do.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem bitE_mul_self (b : Bool) : bitE b * bitE b = bitE b := by cases b <;> simp [bitE]

theorem mulG {d x y : ℕ} (hx : x < d) (hy : y < d)
    (h : Good rd S w σ (.mul (.n d) (.n x) (.n y))) : σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

theorem div8_bits {y : ℕ} (hy : y < 32) :
    bitsVal (fun j ↦ y.testBit (j + 3)) 2 = y / 8 := by
  interval_cases y <;> rfl

theorem mod8_bits {y : ℕ} (hy : y < 32) :
    bitsVal (fun j ↦ y.testBit j) 3 = y % 8 := by
  interval_cases y <;> rfl

/-- **`y` in the exponent, completely**: `pack_g = g^y`, `step_g = g^(y/8)`, `rem_g = g^(y%8)`,
`y = τ - 4`. -/
theorem vkBits_complete {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (hg : ∀ s ∈ vkBitsT, pinB s = false → GoodS rd S w σ s) (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    (hbits : ∀ j < 5, σ (.n ((val% «verify_keccak» "y_bits[0]") + j)) = bitE ((τ - 4).testBit j)) :
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧
      σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep) ∧
      σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkBitsT next kret := by
  have gd : ∀ a, Stmt.atom a ∈ vkBitsT → pinB (.atom a) = false → Good rd S w σ a :=
    fun a h hp ↦ hg _ h hp
  have c16 := gd (.const (.n (val% «verify_keccak» "pack_g~0")) (word 8070450532247928836 0)) (by simp [vkBitsT]) rfl
  have m17 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "pack_g")) (.n (val% «verify_keccak» "tau_g")) (.n (val% «verify_keccak» "pack_g~0"))) (by simp [vkBitsT]) rfl)
  have c25 := gd (.const (.n (val% «verify_keccak» "step_g@1~0")) (word 1 0)) (by simp [vkBitsT]) rfl
  have c26 := gd (.const (.n (val% «verify_keccak» "step_g@1~1")) (word 3 0)) (by simp [vkBitsT]) rfl
  have m27 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "step_g@1~2")) (.n (val% «verify_keccak» "y_bits[3]")) (.n (val% «verify_keccak» "step_g@1~1"))) (by simp [vkBitsT]) rfl)
  have a28 := gd (.add (.n (val% «verify_keccak» "step_g@1")) (.n (val% «verify_keccak» "step_g@1~0")) (.n (val% «verify_keccak» "step_g@1~2"))) (by simp [vkBitsT]) rfl
  have c29 := gd (.const (.n (val% «verify_keccak» "step_g@2~0")) (word 1 0)) (by simp [vkBitsT]) rfl
  have c30 := gd (.const (.n (val% «verify_keccak» "step_g@2~1")) (word 5 0)) (by simp [vkBitsT]) rfl
  have m31 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "step_g@2~2")) (.n (val% «verify_keccak» "y_bits[4]")) (.n (val% «verify_keccak» "step_g@2~1"))) (by simp [vkBitsT]) rfl)
  have a32 := gd (.add (.n (val% «verify_keccak» "step_g@2~3")) (.n (val% «verify_keccak» "step_g@2~0")) (.n (val% «verify_keccak» "step_g@2~2"))) (by simp [vkBitsT]) rfl
  have m33 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "step_g@2")) (.n (val% «verify_keccak» "step_g@1")) (.n (val% «verify_keccak» "step_g@2~3"))) (by simp [vkBitsT]) rfl)
  have c34 := gd (.const (.n (val% «verify_keccak» "rem_g@1~0")) (word 1 0)) (by simp [vkBitsT]) rfl
  have c35 := gd (.const (.n (val% «verify_keccak» "rem_g@1~1")) (word 3 0)) (by simp [vkBitsT]) rfl
  have m36 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "rem_g@1~2")) (.n (val% «verify_keccak» "y_bits[0]")) (.n (val% «verify_keccak» "rem_g@1~1"))) (by simp [vkBitsT]) rfl)
  have a37 := gd (.add (.n (val% «verify_keccak» "rem_g@1")) (.n (val% «verify_keccak» "rem_g@1~0")) (.n (val% «verify_keccak» "rem_g@1~2"))) (by simp [vkBitsT]) rfl
  have c38 := gd (.const (.n (val% «verify_keccak» "rem_g@2~0")) (word 1 0)) (by simp [vkBitsT]) rfl
  have c39 := gd (.const (.n (val% «verify_keccak» "rem_g@2~1")) (word 5 0)) (by simp [vkBitsT]) rfl
  have m40 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "rem_g@2~2")) (.n (val% «verify_keccak» "y_bits[1]")) (.n (val% «verify_keccak» "rem_g@2~1"))) (by simp [vkBitsT]) rfl)
  have a41 := gd (.add (.n (val% «verify_keccak» "rem_g@2~3")) (.n (val% «verify_keccak» "rem_g@2~0")) (.n (val% «verify_keccak» "rem_g@2~2"))) (by simp [vkBitsT]) rfl
  have m42 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "rem_g@2")) (.n (val% «verify_keccak» "rem_g@1")) (.n (val% «verify_keccak» "rem_g@2~3"))) (by simp [vkBitsT]) rfl)
  have c43 := gd (.const (.n (val% «verify_keccak» "rem_g@3~0")) (word 1 0)) (by simp [vkBitsT]) rfl
  have c44 := gd (.const (.n (val% «verify_keccak» "rem_g@3~1")) (word 17 0)) (by simp [vkBitsT]) rfl
  have m45 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "rem_g@3~2")) (.n (val% «verify_keccak» "y_bits[2]")) (.n (val% «verify_keccak» "rem_g@3~1"))) (by simp [vkBitsT]) rfl)
  have a46 := gd (.add (.n (val% «verify_keccak» "rem_g@3~3")) (.n (val% «verify_keccak» "rem_g@3~0")) (.n (val% «verify_keccak» "rem_g@3~2"))) (by simp [vkBitsT]) rfl
  have m47 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "rem_g@3")) (.n (val% «verify_keccak» "rem_g@2")) (.n (val% «verify_keccak» "rem_g@3~3"))) (by simp [vkBitsT]) rfl)
  have m48 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "s11#0")) (.n (val% «verify_keccak» "step_g@2")) (.n (val% «verify_keccak» "step_g@2"))) (by simp [vkBitsT]) rfl)
  have m49 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "s11#1")) (.n (val% «verify_keccak» "s11#0")) (.n (val% «verify_keccak» "s11#0"))) (by simp [vkBitsT]) rfl)
  have m50 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "s11#2")) (.n (val% «verify_keccak» "s11#1")) (.n (val% «verify_keccak» "s11#1"))) (by simp [vkBitsT]) rfl)
  have m51 := mulG (by norm_num) (by norm_num) (gd (.mul (.n (val% «verify_keccak» "s11#3")) (.n (val% «verify_keccak» "s11#2")) (.n (val% «verify_keccak» "rem_g@3"))) (by simp [vkBitsT]) rfl)
  simp only [Good] at c16 c25 c26 a28 c29 c30 a32 c34 c35 a37 c38 c39 a41 c43 c44 a46
  set y := τ - 4 with hy
  have hy32 : y < 32 := by omega
  have b0 := hbits 0 (by norm_num)
  have b1 := hbits 1 (by norm_num)
  have b2 := hbits 2 (by norm_num)
  have b3 := hbits 3 (by norm_num)
  have b4 := hbits 4 (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at b0 b1 b2 b3 b4
  have h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ y := by
    rw [m17, h6, c16, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
      word_ginv4_mul, mul_one]
  have h33 : σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ (y / 8) := by
    rw [m33, a32, m31, c30, c29, a28, m27, c26, c25, b3, b4, word_one, word_3, word_5,
      ← div8_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h47 : σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ (y % 8) := by
    rw [m47, a46, m45, c44, c43, m42, a41, m40, c39, c38, a37, m36, c35, c34, b0, b1, b2, word_one,
      word_3, word_5, word_17, ← mod8_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h51 : σ (.n (val% «verify_keccak» "s11#3")) = gen ^ y := by
    rw [m51, m50, m49, m48, h33, h47]
    simp only [← pow_add]
    congr 1; omega
  refine ⟨h17, by simpa only [krStep] using h33, by simpa only [krStep] using h47,
    fun {next kret} hn ↦ ?_⟩
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c16, m17, trivial, ?_, ?_, ?_, ?_, ?_, c25, c26, m27, a28, c29, c30, m31, a32,
    m33, c34, c35, m36, a37, c38, c39, m40, a41, m42, c43, c44, m45, a46, m47, m48, m49, m50, m51,
    ?_, hn⟩
  · rw [b0, bitE_mul_self]
  · rw [b1, bitE_mul_self]
  · rw [b2, bitE_mul_self]
  · rw [b3, bitE_mul_self]
  · rw [b4, bitE_mul_self]
  · rw [h51, h17]
    exact e_add_self _

/-- **`verify_keccak`'s head, completely**: the capacity copied and `y` in the exponent. -/
theorem vkHead_complete {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (hg : ∀ s ∈ vkHeadT, pinB s = false → GoodS rd S w σ s) (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    (hbits : ∀ j < 5, σ (.n ((val% «verify_keccak» "y_bits[0]") + j)) = bitE ((τ - 4).testBit j)) :
    (cap5 (val% «verify_keccak» "sp[0]@1")).map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] ∧
      σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧
      σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep) ∧
      σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkHeadT next kret := by
  have gcp : ∀ i < 5, σ (.n ((val% «verify_keccak» "sp[0]@1") + i)) = σ (.n i) := fun i hi ↦
    hg (.atom (.copy (.n ((val% «verify_keccak» "sp[0]@1") + i)) (.n i))) (by
      simp only [vkHeadT, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩) rfl
  obtain ⟨h17, h33, h47, HB⟩ := vkBits_complete (C := C) hτ1 hτ2
    (fun s hs hp ↦ hg s (by simp only [vkHeadT, List.mem_append]; exact Or.inr hs) hp) h6 hbits
  refine ⟨?_, h17, h33, h47, fun {next kret} hn ↦ ?_⟩
  · simp only [cap5, List.map_cons, List.map_nil]
    rw [gcp 0 (by omega), gcp 1 (by omega), gcp 2 (by omega), gcp 3 (by omega), gcp 4 (by omega)]
  rw [vkHeadT, holdsList_append, holdsList_map_atoms]
  exact ⟨fun i hi ↦ by simp only [Atom.Holds]; exact gcp i hi, HB hn⟩

/-! ## The output word's coordinates -/

/-- The first zero cell of the output word's squeezes. -/
abbrev vkZ : ℕ := val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0" + 1

/-- **A squeeze with nothing waiting, completely**: by the equations, on zero cells. -/
theorem sqZero_complete {z capb o : ℕ} (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ sqZeroT z capb o, GoodS rd S w σ s) (hz : ∀ k < 4, σ (.n (z + k)) = 0) :
    σ (.n o) = (⟨(cap5 capb).map σ, []⟩ : Fs).squeeze.1 ∧
      (cap5 (o + 8)).map σ = (⟨(cap5 capb).map σ, []⟩ : Fs).squeeze.2.cap ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList C rd σ (sqZeroT z capb o) next kret := by
  have H : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (sqZeroT z capb o) next kret :=
    fun hn ↦ block_holds (by simp [sqZeroT, keccakA, isAtom]) hσ hg
      (by simp [sqZeroT, keccakA, atomsL, resid, needsSide]) hn
  obtain ⟨q1, q2, -⟩ := sqZeroT_holds rfl hz (H (next := True) (kret := fun _ ↦ True) trivial)
  exact ⟨q1, q2, H⟩

/-- The output word's coordinates: squeeze `k`'s value. -/
abbrev vkWp (σ : Val) : List E :=
  (List.range 6).map fun k ↦ σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * k))

theorem vkWord_mem {i : ℕ} (hi : i < 6) {s : Stmt}
    (h : s ∈ sqZeroT vkZ (wordCap i) (val% «verify_keccak» "nxt[0]@1" + 13 * i) ⧺
      [.atom (.load (.n (val% «verify_keccak» "nxt[0]@1" + 13 * i)) (.n (val% «verify_keccak» "r_word")) i)]) :
    s ∈ vkWordT := by
  rw [vkWordT]
  simp only [List.mem_append]
  exact Or.inr (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩)

/-- **The output word's coordinates, by the equations**: six squeezes with nothing waiting on the
capacity from `sp[0]@1`. -/
theorem vkWord_vals (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ vkWordT, GoodS rd S w σ s) :
    (⟨(cap5 (val% «verify_keccak» "sp[0]@1")).map σ, []⟩ : Fs).squeezeN 6 =
      (vkWp σ, ⟨(cap5 (val% «verify_keccak» "nxt[8]@6")).map σ, []⟩) ∧
      ∀ k < 4, σ (.n (vkZ + k)) = 0 := by
  have hz : ∀ k < 4, σ (.n (vkZ + k)) = 0 := fun k hk ↦ by
    have g := hg (.atom (.const (.n (vkZ + k)) (word 0 0))) (by
      rw [vkWordT]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨k, hk, rfl⟩))
    simp only [GoodS, Good] at g
    rw [g, word_zero]
  have step : ∀ i < 6,
      σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * i)) = (⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.1 ∧
        (⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.2 = ⟨(cap5 (wordCap (i + 1))).map σ, []⟩ := by
    intro i hi
    obtain ⟨q1, q2, -⟩ := sqZero_complete (C := fun _ _ _ ↦ True) hσ
      (fun s hs ↦ hg s (vkWord_mem hi (List.mem_append_left _ hs))) hz
    refine ⟨q1, ?_⟩
    rw [show (⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.2 =
      ⟨(⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.2.cap, []⟩ from rfl, ← q2]
    simp only [wordCap, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have chain : ∀ m j, j + m ≤ 6 → (⟨(cap5 (wordCap j)).map σ, []⟩ : Fs).squeezeN m =
      ((List.range m).map (fun k ↦ σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * (j + k)))),
        ⟨(cap5 (wordCap (j + m))).map σ, []⟩) := by
    intro m
    induction m with
    | zero => intro j _; rfl
    | succ m ih =>
      intro j hj
      obtain ⟨s1, s2⟩ := step j (by omega)
      rw [Fs.squeezeN, s2, ih (j + 1) (by omega), ← s1, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.add_zero, Function.comp_def,
        show ∀ k, j + 1 + k = j + (k + 1) from fun k ↦ by omega]
  refine ⟨?_, hz⟩
  have := chain 6 0 (by omega)
  simp only [Nat.zero_add] at this
  rw [show wordCap 0 = val% «verify_keccak» "sp[0]@1" from rfl,
    show wordCap 6 = val% «verify_keccak» "nxt[8]@6" from rfl] at this
  exact this

/-- **The output word's coordinates, completely**: the six squeezes hold, and their stores at
`r_word` once the memory holds them. -/
theorem vkWord_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ vkWordT, GoodS rd S w σ s)
    (hst : ∀ i < 6, LoadHolds rd (σ (.n (val% «verify_keccak» "r_word"))) i
      (σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * i)))) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkWordT next kret := by
  intro next kret hn
  have hz := (vkWord_vals hσ hg).2
  rw [vkWordT, holdsList_append, holdsList_append, holdsList_map_atoms,
    holdsList_range_flatten _ _ (fun _ ↦ rfl)]
  have g0 := hg (.atom (.const (.n (val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0")) (word 1 0)))
    (by rw [vkWordT]; simp)
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨trivial, g0, fun k hk ↦ ?_, fun i hi ↦ ?_, hn⟩
  · rw [hz k hk, word_zero]
  · rw [holdsList_append]
    exact (sqZero_complete hσ (fun s hs ↦ hg s (vkWord_mem hi (List.mem_append_left _ hs))) hz).2.2
      (by simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]; exact hst i hi)

end
end LeanVM.Guest.B1.VerifySub
