module

public import LeanVM.Ram.Price.Extractor.LinkAsmKit
public import LeanVM.Ram.Price.Extractor.AsmKeccak

/-!
# Compiled prices within the models: Keccak-f

The compiled Keccak-f (`keccakFDC`, `Ram/Extractor/CompiledKeccak.lean`) within its model
(`keccakFDM`, `AsmKeccak.lean`): a rotation, ρπ's source lane, θ, ρπ and χι each within a
numeral, a round within the model's round (**`keccakFD_price_le`**).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Extraction.AS.Direct LeanVM.Semantics

@[expose] public section

/-! ## Generic -/

/-- `Array.ofFn`'s list has its `n` entries. -/
theorem length_ofFnFrom {α : Type} {n : ℕ} (f : Fin n → α) :
    (LeanVM.Cost.Rewrite.ofFnFrom f 0).length = n := by
  rw [LeanVM.Cost.Rewrite.ofFnFrom_eq f n 0 (by omega)]
  simp

/-- An element's price with its closure's `k ≤ cap` captured values. -/
theorem add_capture_le {x c k : ℕ} (h : x ≤ c) (hk : k ≤ cap := by decide) :
    x + capture k ≤ c + capture cap := by
  unfold capture
  have := Nat.mul_le_mul_left (5 * A + 2) hk
  omega

/-! ## The steps -/

/-- A rotation by an amount below `2^64`. -/
theorem rot_price_le (x : UInt64) {n : ℕ} (hn : n < 2 ^ 64) :
    LeanVM.Semantics.Keccak.rot.c0.price x n ≤ 274 := by
  have := op_eq0_le_word hn
  have := op_le_word (o := .bitwiseAnd) hn (b := 18446744073709551615) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := 64) (b := n) (by decide) hn
  have := op_le_word (o := .bitwiseAnd) (a := 64 - n) (b := 18446744073709551615) (by omega)
    (by decide)
  rw [LeanVM.Semantics.Keccak.rot.c0.price_eq]
  split <;> kit_omega

/-- `keccakPiInv j`, `j < 25`. -/
theorem piInv_price_le {j : ℕ} (hj : j < 25) : keccakPiInv.c0.price j ≤ 201 := by
  have h64 {x : ℕ} (h : x < 25) : x < 2 ^ 64 := by omega
  have := op_le_word (o := .modulo) (h64 hj) (b := 5) (by decide)
  have := op_le_word (o := .divide) (h64 hj) (b := 5) (by decide)
  have := op_le_word (o := .multiply) (a := 3) (b := j / 5) (by decide) (by omega)
  have := op_le_word (o := .add) (a := j % 5) (b := 3 * (j / 5)) (by omega) (by omega)
  have := op_le_word (o := .modulo) (a := j % 5 + 3 * (j / 5)) (b := 5) (by omega) (by decide)
  have := op_le_word (o := .multiply) (a := 5) (b := j % 5) (by decide) (by omega)
  have := op_le_word (o := .add) (a := (j % 5 + 3 * (j / 5)) % 5) (b := 5 * (j % 5)) (by omega)
    (by omega)
  rw [keccakPiInv.c0.price_eq]
  kit_omega

theorem keccakPiInv_le (j : ℕ) : keccakPiInv j ≤ 24 := by
  unfold keccakPiInv
  omega

/-- θ's column sum `x`. -/
theorem thetaLam0_price_le (a : KeccakState) (x : Fin 5) : thetaD.c0.lam0.price a x ≤ 406 := by
  have h {k : ℕ} (hk : k < 2 ^ 64) := op_le_word (o := .add) (a := x.val) (b := k) (by omega) hk
  have := h (k := 5) (by decide)
  have := h (k := 10) (by decide)
  have := h (k := 15) (by decide)
  have := h (k := 20) (by decide)
  rw [thetaD.c0.lam0.price_eq]
  simp only [arrGet, fetch, put, A] at *
  kit_omega

/-- θ's lane `i`. -/
theorem thetaLam1_price_le (a : KeccakState) (c : Vector UInt64 5) (i : Fin 25) :
    thetaD.c0.lam1.price a c i ≤ 599 := by
  have hi := i.isLt
  have := op_le_word (o := .add) (a := i.val) (b := 4) (by omega) (by decide)
  have := op_le_word (o := .modulo) (a := i.val + 4) (b := 5) (by omega) (by decide)
  have := op_le_word (o := .add) (a := i.val) (b := 1) (by omega) (by decide)
  have := op_le_word (o := .modulo) (a := i.val + 1) (b := 5) (by omega) (by decide)
  have := rot_price_le (c.toArray.getD ((i.val + 1) % 5) 0) (n := 1) (by decide)
  rw [thetaD.c0.lam1.price_eq]
  simp only [arrGet, fetch, put, A] at *
  kit_omega

/-- θ. -/
theorem theta_price_le (a : KeccakState) : thetaD.c0.price a ≤ 31718 := by
  rw [thetaD.c0.price_eq, length_ofFnFrom, length_ofFnFrom]
  grw [ofFnFrom_zero_le _ _ (by decide) fun x ↦ add_capture_le (thetaLam0_price_le a x),
    ofFnFrom_zero_le _ _ (by decide) fun i ↦ add_capture_le (thetaLam1_price_le a _ i)]
  simp only [loop, arrOfList, closure, A]
  kit_omega

/-- ρπ's lane `j`, the rotations `rho` below `2^64`. -/
theorem rhoPiLam0_price_le {rho : List ℕ} (hr : ∀ x ∈ rho, x < 2 ^ 64) (t : KeccakState)
    (j : Fin 25) : rhoPiD.c0.lam0.price rho t j ≤ 11912 := by
  have hj := j.isLt
  have hp := keccakPiInv_le j
  have := piInv_price_le hj
  have hg := getD_le rho (i := keccakPiInv j) (by omega) 0
  have hn := nth_mono (show keccakPiInv j ≤ 24 from hp)
  have hrd : rho.getD (keccakPiInv j) 0 < 2 ^ 64 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : rho[keccakPiInv j]? with
    | none => simp
    | some v => exact hr v (List.mem_of_getElem? h)
  have := rot_price_le (Keccak.lane t (keccakPiInv j)) hrd
  rw [rhoPiD.c0.lam0.price_eq]
  simp only [nth_eq, arrGet, fetch, put, A] at *
  kit_omega

/-- ρπ. -/
theorem rhoPi_price_le {rho : List ℕ} (hr : ∀ x ∈ rho, x < 2 ^ 64) (t : KeccakState) :
    rhoPiD.c0.price rho t ≤ 309809 := by
  rw [rhoPiD.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le _ _ (by decide) fun j ↦ add_capture_le (rhoPiLam0_price_le hr t j)]
  simp only [loop, arrOfList, closure, A]
  kit_omega

/-- χι's lane `i`. -/
theorem chiIotaLam0_price_le (b : KeccakState) (rc : UInt64) (i : Fin 25) :
    chiIotaD.c0.lam0.price b rc i ≤ 507 := by
  have hi := i.isLt
  have h {o : LeanVM.Cost.PrimitiveOperation} {x y : ℕ} (hx : x < 64) (hy : y < 64)
      (ho : o ≠ .shiftLeft := by decide) : op o x y ≤ word :=
    op_le_word (by omega) (by omega) ho
  have := h (o := .modulo) (x := i.val) (y := 5) (by omega) (by omega)
  have := h (o := .truncatedSubtract) (x := i.val) (y := i.val % 5) (by omega) (by omega)
  have := h (o := .add) (x := i.val) (y := 1) (by omega) (by omega)
  have := h (o := .modulo) (x := i.val + 1) (y := 5) (by omega) (by omega)
  have := h (o := .add) (x := i.val - i.val % 5) (y := (i.val + 1) % 5) (by omega) (by omega)
  have := h (o := .add) (x := i.val) (y := 2) (by omega) (by omega)
  have := h (o := .modulo) (x := i.val + 2) (y := 5) (by omega) (by omega)
  have := h (o := .add) (x := i.val - i.val % 5) (y := (i.val + 2) % 5) (by omega) (by omega)
  have := h (o := .equal) (x := i.val) (y := 0) (by omega) (by omega)
  rw [chiIotaD.c0.lam0.price_eq]
  simp only [arrGet, fetch, put, A, ite_self] at *
  kit_omega

/-- χι. -/
theorem chiIota_price_le (b : KeccakState) (rc : UInt64) : chiIotaD.c0.price b rc ≤ 24684 := by
  rw [chiIotaD.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le _ _ (by decide) fun i ↦ add_capture_le (chiIotaLam0_price_le b rc i)]
  simp only [loop, arrOfList, closure, A]
  kit_omega

/-! ## Keccak-f -/

/-- **Keccak-f's rounds within the model**, the rotations `rho` below `2^64`. -/
theorem keccakFD_price_le' {rho : List ℕ} (hr : ∀ x ∈ rho, x < 2 ^ 64) :
    ∀ (rcs : List UInt64) (a : KeccakState), keccakFDC.price rho rcs a ≤ keccakFDM rcs.length
  | [], a => by
    rw [keccakFDC.price_eq, List.length_nil, keccakFDM]
    simp only [opt]
    kit_omega
  | rc :: rcs, a => by
    have ih := keccakFD_price_le' hr rcs (keccakRoundD rho a rc)
    have := theta_price_le a
    have := rhoPi_price_le hr (thetaD a)
    have := chiIota_price_le (rhoPiD rho (thetaD a)) rc
    have hm := keccak_eq.2.2.1
    rw [keccakFDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, keccakFDM, opt] at *
    kit_omega

/-- Keccak-f's rounds, `366469` each, the rotations `rho` below `2^64`. -/
theorem keccakFD_price_le_rounds {rho : List ℕ} (hr : ∀ x ∈ rho, x < 2 ^ 64) :
    ∀ (rcs : List UInt64) (a : KeccakState),
      keccakFDC.price rho rcs a ≤ rcs.length * 366469 + 54
  | [], a => by
    rw [keccakFDC.price_eq]
    simp only [List.length_nil]
    kit_omega
  | rc :: rcs, a => by
    have ih := keccakFD_price_le_rounds hr rcs (keccakRoundD rho a rc)
    have := theta_price_le a
    have := rhoPi_price_le hr (thetaD a)
    have := chiIota_price_le (rhoPiD rho (thetaD a)) rc
    rw [keccakFDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte] at *
    rw [Nat.succ_mul]
    kit_omega

/-- **Keccak-f within its model** (`keccakFM`, about `2^23.1`). -/
theorem keccakFD_price_le (a : KeccakState) :
    keccakFDC.price LeanVM.Parameters.keccakRho LeanVM.Parameters.keccakRC a ≤ keccakFM := by
  have := keccakFD_price_le' (rho := LeanVM.Parameters.keccakRho) (by decide)
    LeanVM.Parameters.keccakRC a
  rwa [show LeanVM.Parameters.keccakRC.length = 24 from rfl] at this

end

end LeanVM.Ram.Price.Ext
