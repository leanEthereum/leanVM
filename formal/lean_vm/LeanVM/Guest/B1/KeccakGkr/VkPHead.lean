/-
  LeanVM.Guest.B1.KeccakGkr.VkPHead

  `verify_keccak`'s head and first claim's record, placed: their values and their loads.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkPlace
import LeanVM.Guest.B1.KeccakGkr.VkHead
import LeanVM.Guest.B1.KeccakGkr.EqTreeC
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The head and the first claim, placed

On an honest run `D`, a free reader and a memory holding the placed words `D.VL P`:

* `head_ok`: the head's values (`y` in the exponent from the hinted bits of `y = τ - 3`, the
  opening's records' size and base, the point `rho·g^4` and the segment's place `rho·g^τ`, the
  segment and the token after it, the committed word and its cells) and its two loads: the segment
  stored at `rho·g^τ`, word `τ` of the instance's words, and the committed word read at the cursor.
* `first_ok`: the first claim's record built in the claims' records (`cw0`): every load of the
  section reads a placed word (`firstCat`: the records, the instance's coordinates, the two
  equality tables, the segment), and the section holds, so each store writes the word placed there.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL)

@[expose] public section

/-! ## Kernel facts -/

/-- A load among `L`, or another statement. -/
private def hfLdIn (L : List Atom) (s : Stmt) : Bool :=
  match s with
  | .atom (.load d p off) => L.contains (.load d p off)
  | _ => true

/-- The head's loads. -/
private def headLds : List Atom := [.load (.n 63) (.n 59) 0, .load (.n 66) (.n 1) 0]

/-- The first claim's loads by pointer: the records (`69`), the instance's coordinates (`3`), the
instance's equality table (`73`), the segment (`59`) and its equality table (`144`). -/
private def firstCat (s : Stmt) : Bool :=
  match s with
  | .atom (.load _ p off) =>
    (p == .n 69 && decide (off < 22)) || (p == .n 3 && decide (off < 4)) ||
      (p == .n 73 && decide (off < 30)) || (p == .n 59 && off == 0) ||
      (p == .n 144 && decide (off < 2))
  | _ => true

/-- The first claim's reads: the loads that are not stores. -/
private def firstReads : List Atom :=
  eqtreeReads (.n 3) (.n 73) 0 74 4 ++ eqtreeReads (.n 59) (.n 144) 0 145 1 ++
    (List.range 16).map (fun i ↦ .load (.n (128 + i)) (.n 73) (14 + i)) ++
    [.load (.n 148) (.n 144) 1, .load (.n 66) (.n 1) 0]

private theorem head_lds : vkHeadT.all (hfLdIn headLds) = true := by decide +kernel

private theorem first_shape : vkFirstT.all firstCat = true ∧ vkFirstT.all isAtom = true ∧
    vkFirstT.all (!pinB ·) = true := by
  decide +kernel

/-- **No read of the two sections is a store.** -/
private theorem first_reads : firstReads.all (fun a ↦ !vkSt.contains a) = true := by decide +kernel

private theorem not_store {a : Atom} (h : a ∈ firstReads) : a ∉ vkSt := by
  have := List.all_eq_true.mp first_reads a h
  simpa using this

/-! ## Lists -/

private theorem getD_l {a b : List E} {n : ℕ} (h : n < a.length) : (a ++ b).getD n 0 = a.getD n 0 :=
  List.getD_append _ _ _ _ h

private theorem getD_r {a b : List E} {n : ℕ} (h : a.length ≤ n) :
    (a ++ b).getD n 0 = b.getD (n - a.length) 0 :=
  List.getD_append_right _ _ _ _ h

private theorem getD_take' (l : List E) {n i : ℕ} (h : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

namespace VkData

variable {D : VkData} {P : VkPlace} {rd : Reader}

private theorem q1_length : D.q.1.length = 1 := by simp [q, Fs.squeezeN]

private theorem rho_length (h : D.Ok) : (D.inst ++ D.q.1).length = D.τ + 1 := by
  rw [List.length_append, inst_length h, q1_length]

private theorem rho_seg (h : D.Ok) : (D.inst ++ D.q.1).getD D.τ 0 = D.q.1.getD 0 0 := by
  rw [getD_r (by rw [inst_length h]), inst_length h, Nat.sub_self]

private theorem rho_inst (h : D.Ok) {t : ℕ} (ht : t < 4) :
    (D.inst ++ D.q.1).getD t 0 = (D.inst.take 4).getD t 0 := by
  have := h.1
  rw [getD_l (by rw [inst_length h]; omega), getD_take' _ ht]

private theorem xs_zero : D.xs.getD 0 0 = D.committed := by simp [xs]

/-- Level `t` of the instance's equality table. -/
private theorem eqInstW_getD (h : D.Ok) {t i : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ 4) (hi : i < 2 ^ t) :
    D.eqInstW.getD (2 ^ t - 2 + i) 0 = (eqKernel (D.inst.take t)).getD i 0 := by
  have hτ := h.1
  have hl : ∀ k ≤ 4, (eqKernel (D.inst.take k)).length = 2 ^ k := fun k hk ↦ by
    rw [eqKernel_length, List.length_take, inst_length h]; congr 1; omega
  have he : D.eqInstW = eqKernel (D.inst.take 1) ++ (eqKernel (D.inst.take 2) ++
      (eqKernel (D.inst.take 3) ++ (eqKernel (D.inst.take 4) ++ []))) := by
    simp only [eqInstW, show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons,
      List.flatMap_nil]
  rw [he]
  have h1 : (eqKernel (D.inst.take 1)).length = 2 := hl 1 (by norm_num)
  have h2 : (eqKernel (D.inst.take 2)).length = 4 := hl 2 (by norm_num)
  have h3 : (eqKernel (D.inst.take 3)).length = 8 := hl 3 (by norm_num)
  interval_cases t
  · rw [show 2 ^ 1 - 2 + i = i by norm_num, getD_l (by rw [h1]; omega)]
  · rw [show 2 ^ 2 - 2 + i = 2 + i by norm_num, getD_r (by rw [h1]; omega), h1,
      getD_l (by rw [h2]; omega), show 2 + i - 2 = i by omega]
  · rw [show 2 ^ 3 - 2 + i = 6 + i by norm_num, getD_r (by rw [h1]; omega), h1,
      getD_r (by rw [h2]; omega), h2, getD_l (by rw [h3]; omega), show 6 + i - 2 - 4 = i by omega]
  · rw [show 2 ^ 4 - 2 + i = 14 + i by norm_num, getD_r (by rw [h1]; omega), h1,
      getD_r (by rw [h2]; omega), h2, getD_r (by rw [h3]; omega), h3,
      getD_l (by rw [hl 4 le_rfl]; omega), show 14 + i - 2 - 4 - 8 = i by omega]

private theorem eqInstW_length (h : D.Ok) : D.eqInstW.length = 30 := by
  have hτ := h.1
  have hl : ∀ k ≤ 4, (eqKernel (D.inst.take k)).length = 2 ^ k := fun k hk ↦ by
    rw [eqKernel_length, List.length_take, inst_length h]; congr 1; omega
  simp only [eqInstW, show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.length_append, hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num),
    hl 4 (by norm_num)]
  rfl

private theorem eqSegW_length : D.eqSegW.length = 2 := by
  rw [eqSegW, eqKernel_length, q1_length]; rfl

private theorem recW_getD (h : D.Ok) {i : ℕ} (hi : i < 22) :
    (D.recW P.fs P.rhoE P.wtsE P.fps).getD i 0 = (D.cw0 P.rhoE P.wtsE).getD i 0 := by
  rw [recW, getD_l (by rw [cw0_length D h]; exact hi)]

private theorem recW_length (h : D.Ok) : 22 ≤ (D.recW P.fs P.rhoE P.wtsE P.fps).length := by
  rw [recW, List.length_append, cw0_length D h]; omega

private theorem cw0_mu {rhoE wtsE i : ℕ} : (D.cw0 rhoE wtsE).getD (6 + i) 0 = D.c0.mu.getD i 0 := by
  rw [cw0, getD_r (by simp)]; simp

/-! ## Facts -/

private theorem mulG {S : List Atom} {w : ℕ → E} {σ : Val} {d x y : ℕ} (hx : x < d) (hy : y < d)
    (h : Good rd S w σ (.mul (.n d) (.n x) (.n y))) : σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

private theorem div8_bits {y : ℕ} (hy : y < 32) : bitsVal (fun j ↦ y.testBit (j + 3)) 2 = y / 8 := by
  interval_cases y <;> rfl

private theorem mod8_bits {y : ℕ} (hy : y < 32) : bitsVal (fun j ↦ y.testBit j) 3 = y % 8 := by
  interval_cases y <;> rfl

private theorem word16 : word 16 0 = gen ^ 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl]; exact word_two_pow (by decide)

/-- A load that holds, through a pointer to a placed word, is `LdGood`. -/
private theorem ldGood_holds (hm : MemL rd (D.VL P)) {σ : Val} {d p : V} {off : ℕ} {v : E}
    (hA : D.LdAt P σ p off v) (hH : (Atom.load d p off).Holds rd σ) :
    D.LdGood P σ (.load d p off) :=
  ⟨v, hA, fun _ ↦ loadHolds_unique hH (ldAt_load hm hA)⟩

private theorem loadsOk_of_list {sec : List Stmt} {L : List Atom} (hb : sec.all (hfLdIn L) = true)
    (hL : ∀ a ∈ L, D.LdGood P (D.val P rd) a) : D.LoadsOk P rd sec := by
  intro a ha
  have := List.all_eq_true.mp hb _ ha
  cases a with
  | load d p off => exact hL _ (by simpa [hfLdIn] using this)
  | _ => trivial

/-! ## The head -/

private theorem head_good {a : Atom} (ha : Stmt.atom a ∈ vkHeadT) (hp : pinB (.atom a) = false) :
    Good rd vkSt (D.orc P) (D.val P rd) a :=
  val_good (mem_vkT_head ha) hp

private theorem bits_good {a : Atom} (ha : Stmt.atom a ∈ vkBitsT) (hp : pinB (.atom a) = false) :
    Good rd vkSt (D.orc P) (D.val P rd) a :=
  head_good (by simp only [vkHeadT, List.mem_append]; exact Or.inl (Or.inl ha)) hp

private theorem seg_good {a : Atom} (ha : Stmt.atom a ∈ vkRoundsT ++ vkSegT) (hp : pinB (.atom a) = false) :
    Good rd vkSt (D.orc P) (D.val P rd) a :=
  head_good (by simp only [vkHeadT, List.mem_append] at ha ⊢; tauto) hp

/-- **`y` in the exponent**: `pack_g`, `y_g`, `step_g`, `rem_g` and their check. -/
private theorem head_bits (h : D.Ok) :
    D.val P rd (.n 12) = gen ^ (D.τ - 4) ∧ D.val P rd (.n 14) = gen ^ (D.τ - 3) ∧
      D.val P rd (.n 28) = gen ^ ((D.τ - 3) / 8) ∧ D.val P rd (.n 42) = gen ^ ((D.τ - 3) % 8) ∧
      D.val P rd (.n 46) = D.val P rd (.n 48) := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have c11 : D.val P rd (.n 11) = word 8070450532247928836 0 :=
    bits_good (a := .const (.n 11) _) (by simp [vkBitsT]) rfl
  have m12 := mulG (by norm_num) (by norm_num) (bits_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 12) (.n 2) (.n 11)) (by simp [vkBitsT]) rfl)
  have c13 : D.val P rd (.n 13) = word 2 0 := bits_good (a := .const (.n 13) _) (by simp [vkBitsT]) rfl
  have m14 := mulG (by norm_num) (by norm_num) (bits_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 14) (.n 12) (.n 13)) (by simp [vkBitsT]) rfl)
  have cst : ∀ d e, Stmt.atom (.const (.n d) e) ∈ vkBitsT → D.val P rd (.n d) = e :=
    fun d e hd ↦ bits_good (a := .const (.n d) e) hd rfl
  have mul : ∀ d x y, Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ vkBitsT → x < d → y < d →
      D.val P rd (.n d) = D.val P rd (.n x) * D.val P rd (.n y) := fun d x y hd hx hy ↦
    mulG hx hy (bits_good hd (by simp [pinB]; omega))
  have add : ∀ d x y, Stmt.atom (.add (.n d) (.n x) (.n y)) ∈ vkBitsT →
      D.val P rd (.n d) = D.val P rd (.n x) + D.val P rd (.n y) := fun d x y hd ↦
    bits_good (a := .add (.n d) (.n x) (.n y)) hd rfl
  have c20 := cst 20 (word 1 0) (by simp [vkBitsT]); have c21 := cst 21 (word 3 0) (by simp [vkBitsT])
  have m22 := mul 22 18 21 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a23 := add 23 20 22 (by simp [vkBitsT])
  have c24 := cst 24 (word 1 0) (by simp [vkBitsT]); have c25 := cst 25 (word 5 0) (by simp [vkBitsT])
  have m26 := mul 26 19 25 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a27 := add 27 24 26 (by simp [vkBitsT])
  have m28 := mul 28 23 27 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c29 := cst 29 (word 1 0) (by simp [vkBitsT]); have c30 := cst 30 (word 3 0) (by simp [vkBitsT])
  have m31 := mul 31 15 30 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a32 := add 32 29 31 (by simp [vkBitsT])
  have c33 := cst 33 (word 1 0) (by simp [vkBitsT]); have c34 := cst 34 (word 5 0) (by simp [vkBitsT])
  have m35 := mul 35 16 34 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a36 := add 36 33 35 (by simp [vkBitsT])
  have m37 := mul 37 32 36 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c38 := cst 38 (word 1 0) (by simp [vkBitsT]); have c39 := cst 39 (word 17 0) (by simp [vkBitsT])
  have m40 := mul 40 17 39 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a41 := add 41 38 40 (by simp [vkBitsT])
  have m42 := mul 42 37 41 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m43 := mul 43 28 28 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m44 := mul 44 43 43 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m45 := mul 45 44 44 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m46 := mul 46 45 42 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c47 := cst 47 (word 2 0) (by simp [vkBitsT])
  have m48 := mul 48 12 47 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have b0 := val_bit (D := D) (P := P) (rd := rd) (j := 0) (by norm_num)
  have b1 := val_bit (D := D) (P := P) (rd := rd) (j := 1) (by norm_num)
  have b2 := val_bit (D := D) (P := P) (rd := rd) (j := 2) (by norm_num)
  have b3 := val_bit (D := D) (P := P) (rd := rd) (j := 3) (by norm_num)
  have b4 := val_bit (D := D) (P := P) (rd := rd) (j := 4) (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at b0 b1 b2 b3 b4
  have hy : D.τ - 3 < 32 := by omega
  have h12 : D.val P rd (.n 12) = gen ^ (D.τ - 4) := by
    rw [m12, val_2, c11, show gen ^ D.τ = gen ^ (D.τ - 4) * gen ^ 4 by rw [← pow_add, Nat.sub_add_cancel (by omega)],
      mul_assoc, mul_comm (gen ^ 4), word_ginv4_mul, mul_one]
  have h14 : D.val P rd (.n 14) = gen ^ (D.τ - 3) := by
    rw [m14, h12, c13, word_gen, ← pow_succ, show D.τ - 4 + 1 = D.τ - 3 by omega]
  have h28 : D.val P rd (.n 28) = gen ^ ((D.τ - 3) / 8) := by
    rw [m28, a27, m26, c25, c24, a23, m22, c21, c20, b3, b4, word_one, word_3, word_5,
      ← div8_bits hy, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h42 : D.val P rd (.n 42) = gen ^ ((D.τ - 3) % 8) := by
    rw [m42, a41, m40, c39, c38, m37, a36, m35, c34, c33, a32, m31, c30, c29, b0, b1, b2, word_one,
      word_3, word_5, word_17, ← mod8_bits hy, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  refine ⟨h12, h14, h28, h42, ?_⟩
  rw [m46, m45, m44, m43, h28, h42, m48, h12, c47, word_gen, ← pow_succ]
  simp only [← pow_add]
  exact congrArg (fun n ↦ gen ^ n) (by omega)

/-- **The head.** -/
theorem head_ok (h : D.Ok) (_hf : rd.free = true) (hm : MemL rd (D.VL P)) : D.HeadOk P rd := by
  have hτ1 := h.1
  obtain ⟨h12, h14, h28, h42, hchk⟩ := head_bits (D := D) (P := P) (rd := rd) h
  -- the opening's rounds
  have c49 : D.val P rd (.n 49) = word 2 0 :=
    seg_good (a := .const (.n 49) _) (by simp [vkRoundsT]) rfl
  have m50 := mulG (by norm_num) (by norm_num) (seg_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 50) (.n 12) (.n 49)) (by simp [vkRoundsT]) rfl)
  have m51 := mulG (by norm_num) (by norm_num) (seg_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 51) (.n 50) (.n 50)) (by simp [vkRoundsT]) rfl)
  have m52 := mulG (by norm_num) (by norm_num) (seg_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 52) (.n 51) (.n 51)) (by simp [vkRoundsT]) rfl)
  have m53 := mulG (by norm_num) (by norm_num) (seg_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 53) (.n 52) (.n 50)) (by simp [vkRoundsT]) rfl)
  have a54 : D.val P rd (.n 54) = D.orc P 54 :=
    seg_good (a := .hint (.allocDyn (.n 54) (.n 53))) (by simp [vkRoundsT]) rfl
  have e50 : D.val P rd (.n 50) = gen ^ (D.τ - 3) := by
    rw [m50, h12, c49, word_gen, ← pow_succ, show D.τ - 4 + 1 = D.τ - 3 by omega]
  -- the point, the segment's place
  have c57 : D.val P rd (.n 57) = word 16 0 :=
    seg_good (a := .const (.n 57) _) (by simp [vkSegT]) rfl
  have m58 := mulG (by norm_num) (by norm_num) (seg_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 58) (.n 3) (.n 57)) (by simp [vkSegT]) rfl)
  have m59 := mulG (by norm_num) (by norm_num) (seg_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 59) (.n 58) (.n 12)) (by simp [vkSegT]) rfl)
  have e58 : D.val P rd (.n 58) = ptr (P.rhoE + 4) := by rw [m58, val_3, c57, word16, ptr_gen_pow]
  have e59 : D.val P rd (.n 59) = ptr (P.rhoE + D.τ) := by
    rw [m59, e58, h12, ptr_gen_pow, show P.rhoE + 4 + (D.τ - 4) = P.rhoE + D.τ by omega]
  -- the permutation
  have k63 : Good rd vkSt (D.orc P) (D.val P rd)
      (.keccak (permIns 1 [.n 55, .n 56] 61) (.n 0) [.n 63, .n 64, .n 65] 0 fsFlags) :=
    seg_good (by simp [vkSegT, permA]) rfl
  have e63 : D.val P rd (.n 63) = D.q.1.getD 0 0 := (k63.2.2 (.n 63) (by simp)).trans (orc_63 D P)
  have e65 : D.val P rd (.n 65) = 0 :=
    (k63.2.2 (.n 65) (by simp)).trans (orc_zero D P (by decide) (by decide) (by decide))
  -- the committed word
  have g66 : Good rd vkSt (D.orc P) (D.val P rd) (.load (.n 66) (.n 1) 0) :=
    seg_good (by simp [vkSegT, fsNextT]) rfl
  have A66 : D.LdAt P (D.val P rd) (.n 1) 0 D.committed := by
    have := ldAt_of (σ := D.val P rd) (p := .n 1) (j := 0) (off := 0) (mem_xs (D := D))
      (by rw [val_1, pow_zero, mul_one]) (by simp [xs])
    rwa [Nat.add_zero, xs_zero] at this
  have e66 : D.val P rd (.n 66) = D.committed :=
    load_val g66 (not_store (by simp [firstReads])) (ldAt_load hm A66)
  have p67 : D.val P rd (.n 67) = D.val P rd (.n 66) :=
    seg_good (a := .copy (.n 67) (.n 66)) (by simp [vkSegT, fsNextT, fsPackT]) rfl
  have c68 : D.val P rd (.n 68) = word 0 dsObserve :=
    seg_good (a := .const (.n 68) _) (by simp [vkSegT, fsNextT, fsPackT]) rfl
  -- the segment stored
  have A63 : D.LdAt P (D.val P rd) (.n 59) 0 (D.q.1.getD 0 0) := by
    have := ldAt_of (σ := D.val P rd) (p := .n 59) (j := D.τ) (off := 0) (mem_rho (D := D))
      (by rw [e59, ptr_gen_pow]) (by rw [rho_length h]; omega)
    rwa [Nat.add_zero, rho_seg h] at this
  refine ⟨loadsOk_of_list head_lds fun a ha ↦ ?_, h12, h14, h28, h42, hchk, ?_, a54.trans (orc_54 D P),
    e58, e59, e63, e65, e66, p67.trans e66, c68⟩
  · simp only [headLds, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, A63, fun _ ↦ e63⟩
    · exact ⟨_, A66, fun _ ↦ e66⟩
  · rw [m53, m52, m51, e50, ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (fun n ↦ gen ^ n) (by omega)

/-! ## The first claim -/

private theorem first_good {a : Atom} (ha : Stmt.atom a ∈ vkFirstT) (hp : pinB (.atom a) = false) :
    Good rd vkSt (D.orc P) (D.val P rd) a :=
  val_good (mem_vkT_first ha) hp

private theorem first_goodS : ∀ s ∈ vkFirstT, GoodS rd vkSt (D.orc P) (D.val P rd) s :=
  good_of_sec (fun _ h ↦ mem_vkT_first h) first_shape.2.2

private theorem sub_eqI {s : Stmt} (h : s ∈ eqtreeT (.n 3) (.n 73) 0 74 4) : s ∈ vkFirstT := by
  simp only [vkFirstT, List.mem_append]; tauto

private theorem sub_copy {s : Stmt} (h : s ∈ copyWordsT (.n 73) (.n 69) 14 6 128 16) : s ∈ vkFirstT := by
  simp only [vkFirstT, List.mem_append]; tauto

private theorem sub_eqS {s : Stmt} (h : s ∈ eqtreeT (.n 59) (.n 144) 0 145 1) : s ∈ vkFirstT := by
  simp only [vkFirstT, List.mem_append]; tauto

/-- **The first claim's record.** -/
theorem first_ok (h : D.Ok) (_hf : rd.free = true) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd) :
    D.FirstOk P rd := by
  have hτ1 := h.1
  have gS := first_goodS (D := D) (P := P) (rd := rd)
  have a69 : D.val P rd (.n 69) = ptr (D.recB P) :=
    (first_good (a := .hint (.alloc (.n 69) 286)) (by simp [vkFirstT]) rfl).trans (orc_69 D P)
  have a73 : D.val P rd (.n 73) = ptr (D.recB P + 286) :=
    (first_good (a := .hint (.alloc (.n 73) 30)) (by simp [vkFirstT]) rfl).trans (orc_73 D P)
  have a144 : D.val P rd (.n 144) = ptr (D.recB P + 316) :=
    (first_good (a := .hint (.alloc (.n 144) 2)) (by simp [vkFirstT]) rfl).trans (orc_144 D P)
  have c70 : D.val P rd (.n 70) = word 1 0 :=
    first_good (a := .const (.n 70) (word 1 0)) (by simp [vkFirstT]) rfl
  have c71 : D.val P rd (.n 71) = word 16 0 :=
    first_good (a := .const (.n 71) (word 16 0)) (by simp [vkFirstT]) rfl
  have m72 := mulG (by norm_num) (by norm_num) (first_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 72) (.n 3) (.n 71)) (by simp [vkFirstT]) rfl)
  have m149 := mulG (by norm_num) (by norm_num) (first_good (D := D) (P := P) (rd := rd)
    (a := .mul (.n 149) (.n 148) (.n 6)) (by simp [vkFirstT]) rfl)
  have a150 : D.val P rd (.n 150) = D.val P rd (.n 66) + D.val P rd (.n 149) :=
    first_good (a := .add (.n 150) (.n 66) (.n 149)) (by simp [vkFirstT]) rfl
  -- the placed words the section reads
  have A69 : ∀ i < 22, D.LdAt P (D.val P rd) (.n 69) i ((D.cw0 P.rhoE P.wtsE).getD i 0) := by
    intro i hi
    have := ldAt_of (σ := D.val P rd) (p := .n 69) (j := 0) (off := i) (mem_rec (D := D))
      (by rw [a69, pow_zero, mul_one]) (by have := recW_length (P := P) h; omega)
    rwa [Nat.zero_add, recW_getD h hi] at this
  have A3 : ∀ t < 4, D.LdAt P (D.val P rd) (.n 3) t ((D.inst.take 4).getD t 0) := by
    intro t ht
    have := ldAt_of (σ := D.val P rd) (p := .n 3) (j := 0) (off := t) (mem_rho (D := D))
      (by rw [val_3, pow_zero, mul_one]) (by rw [rho_length h]; omega)
    rwa [Nat.zero_add, rho_inst h ht] at this
  have A73 : ∀ off < 30, D.LdAt P (D.val P rd) (.n 73) off (D.eqInstW.getD off 0) := by
    intro off ho
    have := ldAt_of (σ := D.val P rd) (p := .n 73) (j := 0) (off := off) (mem_eqInst (D := D))
      (by rw [a73, pow_zero, mul_one]) (by rw [eqInstW_length h]; omega)
    rwa [Nat.zero_add] at this
  have A144 : ∀ off < 2, D.LdAt P (D.val P rd) (.n 144) off ((eqKernel D.q.1).getD off 0) := by
    intro off ho
    have := ldAt_of (σ := D.val P rd) (p := .n 144) (j := 0) (off := off) (mem_eqSeg (D := D))
      (by rw [a144, pow_zero, mul_one]) (by rw [eqSegW_length]; omega)
    rwa [Nat.zero_add] at this
  have A59 : D.LdAt P (D.val P rd) (.n 59) 0 (D.q.1.getD 0 0) := by
    have := ldAt_of (σ := D.val P rd) (p := .n 59) (j := D.τ) (off := 0) (mem_rho (D := D))
      (by rw [hd.v59, ptr_gen_pow]) (by rw [rho_length h]; omega)
    rwa [Nat.add_zero, rho_seg h] at this
  have L69 : ∀ i < 22, LoadHolds rd (D.val P rd (.n 69)) i ((D.cw0 P.rhoE P.wtsE).getD i 0) :=
    fun i hi ↦ ldAt_load hm (A69 i hi)
  have tk : ∀ t ≤ 4, (D.inst.take 4).take t = D.inst.take t := fun t ht ↦ by
    rw [List.take_take, Nat.min_eq_left ht]
  have L73 : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t, LoadHolds rd (D.val P rd (.n 73)) (2 ^ t - 2 + i)
      ((eqKernel ((D.inst.take 4).take t)).getD i 0) := by
    intro t h1 h2 i hi
    have h16 : 2 ^ t ≤ 16 := by
      calc 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) h2
        _ = 16 := by norm_num
    have := ldAt_load hm (A73 (2 ^ t - 2 + i) (by omega))
    rwa [eqInstW_getD h h1 h2 hi, ← tk t h2] at this
  -- the instance's equality table
  have E1 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.val P rd) (eqtreeT (.n 3) (.n 73) 0 74 4) next kret :=
    fun hn ↦ eqtree_complete (by norm_num) (fun s hs ↦ gS s (sub_eqI hs))
      (fun a ha ↦ not_store (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl ha)))))))
      (rs := D.inst.take 4) (by rw [List.length_take, inst_length h]; omega)
      (fun t ht ↦ by rw [Nat.zero_add]; exact ldAt_load hm (A3 t ht)) L73 hn
  -- its last level, copied into the record
  have e128 : ∀ i < 16, D.val P rd (.n (128 + i)) = (eqKernel (D.inst.take 4)).getD i 0 := by
    intro i hi
    have g : Good rd vkSt (D.orc P) (D.val P rd) (.load (.n (128 + i)) (.n 73) (14 + i)) :=
      gS (.atom (.load (.n (128 + i)) (.n 73) (14 + i))) (sub_copy (by
        simp only [copyWordsT, List.mem_flatten, List.mem_map, List.mem_range]
        exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩))
    have l := L73 4 (by norm_num) le_rfl i (by norm_num; omega)
    rw [tk 4 le_rfl, show 2 ^ 4 - 2 + i = 14 + i by norm_num] at l
    exact load_val g (not_store (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))))) l
  have hmu : ∀ i, (D.cw0 P.rhoE P.wtsE).getD (6 + i) 0 = (eqKernel (D.inst.take 4)).getD i 0 :=
    fun i ↦ cw0_mu
  -- the segment's equality table
  have E3 : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.val P rd) (eqtreeT (.n 59) (.n 144) 0 145 1) next kret :=
    fun hn ↦ eqtree_complete (by norm_num) (fun s hs ↦ gS s (sub_eqS hs))
      (fun a ha ↦ not_store (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inr ha)))))))
      (rs := D.q.1) q1_length
      (fun t ht ↦ by
        obtain rfl : t = 0 := by omega
        exact ldAt_load hm A59)
      (fun t h1 h2 i hi ↦ by
        obtain rfl : t = 1 := by omega
        rw [List.take_of_length_le (by rw [q1_length]), show 2 ^ 1 - 2 + i = i by norm_num]
        exact ldAt_load hm (A144 i (by simpa using hi))) hn
  have e148 : D.val P rd (.n 148) = (eqKernel D.q.1).getD 1 0 :=
    load_val (first_good (a := .load (.n 148) (.n 144) 1) (by simp [vkFirstT]) rfl)
      (not_store (by simp [firstReads])) (ldAt_load hm (A144 1 (by norm_num)))
  have e150 : D.val P rd (.n 150) = D.c0.value := by
    rw [a150, m149, e148, val_6, hd.v66]
    rfl
  -- the section holds
  have H : Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.val P rd) vkFirstT True (fun _ ↦ True) := by
    rw [vkFirstT]
    simp only [holdsList_append]
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
    refine ⟨trivial, c70, ?_, c71, m72, ?_, trivial, E1 ?_⟩
    · rw [c70]; exact L69 1 (by norm_num)
    · rw [m72, val_3, c71, word16, ptr_gen_pow]; exact L69 2 (by norm_num)
    rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
      refine ⟨?_, ?_⟩
      · have l := L73 4 (by norm_num) le_rfl i (by norm_num; omega)
        rwa [tk 4 le_rfl, show 2 ^ 4 - 2 + i = 14 + i by norm_num, ← e128 i hi] at l
      · rw [e128 i hi, ← hmu i]; exact L69 (6 + i) (by omega)
    refine ⟨?_, trivial, E3 ⟨?_, m149, a150, ?_, trivial⟩⟩
    · rw [val_4]; exact L69 3 (by norm_num)
    · rw [e148]; exact ldAt_load hm (A144 1 (by norm_num))
    · rw [e150]; exact L69 0 (by norm_num)
  have hA := ((holdsList_atoms (allAtoms_of_all first_shape.2.1) _ _).1 H).1
  refine ⟨fun a ha ↦ ?_, a69, a73, a144⟩
  have hc := List.all_eq_true.mp first_shape.1 _ ha
  cases a with
  | load d p off =>
    obtain ⟨v, hv⟩ : ∃ v, D.LdAt P (D.val P rd) p off v := by
      simp only [firstCat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ((((⟨rfl, ho⟩ | ⟨rfl, ho⟩) | ⟨rfl, ho⟩) | ⟨rfl, rfl⟩) | ⟨rfl, ho⟩)
      exacts [⟨_, A69 off ho⟩, ⟨_, A3 off ho⟩, ⟨_, A73 off ho⟩, ⟨_, A59⟩, ⟨_, A144 off ho⟩]
    exact ldGood_holds hm hv (hA _ ha)
  | _ => trivial

end VkData

end
end LeanVM.Guest.B1.VerifySub
