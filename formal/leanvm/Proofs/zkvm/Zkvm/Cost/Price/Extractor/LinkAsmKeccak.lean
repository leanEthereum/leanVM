module

public import Zkvm.Cost.Price.Extractor.LinkKit
public import Zkvm.Cost.Extractor.CompiledEntry
public import Zkvm.Cost.Price.Extractor.AsmKeccak
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices within the models: Keccak-f

The compiled Keccak-f (`keccakFDC`, `Zkvm/Cost/Extractor/CompiledKeccak.lean`) within its model
(`keccakFDM`, `AsmKeccak.lean`): a rotation, θ, ρπ and χι each within a numeral, a round within
the model's round (**`keccakFD_price_le`**). The rotations are read from an array of entries below
`2^64` (`RotsBelow`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Extraction.AgreementSet.Direct LeanVM.Semantics Common

@[expose] public section

/-! ## Generic -/

/-- An element's price with its closure's `k ≤ cap` captured values. -/
theorem add_capture_le {x c k : ℕ} (h : x ≤ c) (hk : k ≤ cap := by decide) :
    x + capture k ≤ c + capture cap := by
  unfold capture
  have := Nat.mul_le_mul_left (5 * A + 2) hk
  omega

/-! ## The steps -/

/-- A rotation by an amount below `2^64`. -/
theorem rot_price_le (x : UInt64) {n : ℕ} (hn : n < 2 ^ 64) :
    Cost.Ram.Auto.Common.Keccak.rot.c0.price x n ≤ 274 := by
  have := op_eq0_le_word hn
  have := op_le_word (o := .bitwiseAnd) hn (b := 18446744073709551615) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := 64) (b := n) (by decide) hn
  have := op_le_word (o := .bitwiseAnd) (a := 64 - n) (b := 18446744073709551615) (by omega)
    (by decide)
  rw [Cost.Ram.Auto.Common.Keccak.rot.c0.price_eq]
  split <;> kit_omega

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
  simp only [loop, arrOfList, Cost.Ram.Price.closure, A]
  kit_omega

/-- The rotations: each entry of `rho` below `2^64`. -/
def RotsBelow (rho : Array ℕ) : Prop := ∀ j, rho.getD j 0 < 2 ^ 64

private theorem rhoTable_lt : ∀ j : Fin rhoTable.size, rhoTable[j] < 2 ^ 64 := by decide

theorem rotsBelow_rhoTable : RotsBelow rhoTable := by
  intro j
  unfold Array.getD
  split
  · exact rhoTable_lt ⟨j, by assumption⟩
  · decide

/-- ρπ's lane `j`: its source and rotation read, the source lane, the rotation. -/
theorem rhoPiLam0_price_le (pi : Array ℕ) {rho : Array ℕ} (hr : RotsBelow rho) (t : KeccakState)
    (j : Fin 25) : rhoPiD.c0.lam0.price pi rho t j ≤ 467 := by
  have := rot_price_le (Keccak.lane t (pi.getD j 0)) (hr j)
  rw [rhoPiD.c0.lam0.price_eq]
  simp only [arrGet, fetch, put, A] at *
  kit_omega

/-- ρπ. -/
theorem rhoPi_price_le (pi : Array ℕ) {rho : Array ℕ} (hr : RotsBelow rho) (t : KeccakState) :
    rhoPiD.c0.price pi rho t ≤ 23696 := by
  rw [rhoPiD.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le _ _ (by decide) fun j ↦ add_capture_le (rhoPiLam0_price_le pi hr t j)]
  simp only [loop, arrOfList, Cost.Ram.Price.closure, A]
  kit_omega

/-- χι's lane `i`. -/
theorem chiIotaLam0_price_le (b : KeccakState) (rc : UInt64) (i : Fin 25) :
    chiIotaD.c0.lam0.price b rc i ≤ 507 := by
  have hi := i.isLt
  have h {o : Cost.Ram.Lang.PrimitiveOperation} {x y : ℕ} (hx : x < 64) (hy : y < 64)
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
  simp only [loop, arrOfList, Cost.Ram.Price.closure, A]
  kit_omega

/-! ## The tables -/

/-- `piInv k`, `k < 25`. -/
theorem piInv_price_le {k : ℕ} (hk : k < 25) :
    Auto.LeanVM.Protocol.KeccakGkr.piInv.c0.price k ≤ 201 := by
  have := op_le_word (o := .divide) (a := k) (b := 5) (by omega) (by norm_num)
  have := op_le_word (o := .multiply) (a := 3) (b := k / 5) (by norm_num) (by omega)
  have := op_le_word (o := .modulo) (a := k) (b := 5) (by omega) (by norm_num)
  have := op_le_word (o := .add) (a := 3 * (k / 5)) (b := k % 5) (by omega) (by omega)
  have := op_le_word (o := .modulo) (a := 3 * (k / 5) + k % 5) (b := 5) (by omega) (by norm_num)
  have := op_le_word (o := .multiply) (a := 5) (b := k % 5) (by norm_num) (by omega)
  have := op_le_word (o := .add) (a := (3 * (k / 5) + k % 5) % 5) (b := 5 * (k % 5)) (by omega)
    (by omega)
  rw [Auto.LeanVM.Protocol.KeccakGkr.piInv.c0.price_eq]
  kit_omega

theorem piInv_lt : ∀ j : Fin 25, LeanVM.Protocol.KeccakGkr.piInv j < 25 := by decide

/-- `piTable`: `25` entries, each `piInv`. -/
theorem piTable_price_le : piTable.c0.price ≤ 18460 := by
  rw [piTable.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le _ _ (by decide) fun j ↦ add_capture_le (k := 0)
    (show piTable.c0.lam0.price j ≤ 259 by
      have := piInv_price_le j.isLt
      rw [piTable.c0.lam0.price_eq]
      kit_omega)]
  simp only [loop, arrOfList, Cost.Ram.Price.closure, A]
  kit_omega

/-- `rhoTable`: `25` entries, each a walk of `keccakRho` to `piInv`'s. -/
theorem rhoTable_price_le : rhoTable.c0.price ≤ 324760 := by
  rw [rhoTable.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le _ _ (by decide) fun j ↦ add_capture_le (k := 0)
    (show rhoTable.c0.lam0.price j ≤ 12511 by
      have := piInv_price_le j.isLt
      have := (getD_le Common.Parameters.keccakRho (i := LeanVM.Protocol.KeccakGkr.piInv j)
        (by have := piInv_lt j; omega) 0).trans (nth_mono (Nat.le_of_lt_succ (piInv_lt j)))
      have : call 0 = 21 := rfl
      rw [rhoTable.c0.lam0.price_eq, Cost.Ram.Auto.Common.Parameters.keccakRho.c0.price_eq]
      simp only [nth_eq] at *
      kit_omega)]
  simp only [loop, arrOfList, Cost.Ram.Price.closure, A]
  kit_omega

/-! ## Keccak-f -/

/-- **Keccak-f's rounds within the model**. -/
theorem keccakFD_price_le_of (pi : Array ℕ) {rho : Array ℕ} (hr : RotsBelow rho) :
    ∀ (rcs : List UInt64) (a : KeccakState), keccakFDC.price pi rho rcs a ≤ keccakFDM rcs.length
  | [], a => by
    rw [keccakFDC.price_eq, List.length_nil, keccakFDM]
    simp only [opt]
    kit_omega
  | rc :: rcs, a => by
    have ih := keccakFD_price_le_of pi hr rcs (keccakRoundD pi rho a rc)
    have := theta_price_le a
    have := rhoPi_price_le pi hr (thetaD a)
    have := chiIota_price_le (rhoPiD pi rho (thetaD a)) rc
    have hm := keccak_eq.2.2.1
    rw [keccakFDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, keccakFDM, opt] at *
    kit_omega

/-- Keccak-f's rounds, `80380` each. -/
theorem keccakFD_price_le_rounds (pi : Array ℕ) {rho : Array ℕ} (hr : RotsBelow rho) :
    ∀ (rcs : List UInt64) (a : KeccakState),
      keccakFDC.price pi rho rcs a ≤ rcs.length * 80380 + 54
  | [], a => by
    rw [keccakFDC.price_eq]
    simp only [List.length_nil]
    kit_omega
  | rc :: rcs, a => by
    have ih := keccakFD_price_le_rounds pi hr rcs (keccakRoundD pi rho a rc)
    have := theta_price_le a
    have := rhoPi_price_le pi hr (thetaD a)
    have := chiIota_price_le (rhoPiD pi rho (thetaD a)) rc
    have : call 4 = 69 := rfl
    rw [keccakFDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte] at *
    rw [Nat.succ_mul]
    kit_omega

/-- **Keccak-f within its model** (`keccakFM`, about `2^21.1`). -/
theorem keccakFD_price_le (a : KeccakState) :
    keccakFDC.price piTable rhoTable Common.Parameters.keccakRC a ≤ keccakFM :=
  keccakFD_price_le_of piTable rotsBelow_rhoTable Common.Parameters.keccakRC a

end

end LeanVM.Ram.Price.Ext
