module

public import LeanVM.Ram.Price.Decoder.LinkWhirRead

/-!
# The decoder's readers within their bounds: the statement

`main`'s statement (`decStmtR`, `Guest/DecodeR/Main.lean`) compiled, under `ReadOK`: a claim's
slot is four words read and packed (`xmssAtR_le`, `sphincsAtR_le`), `n` slots `n` times that
(`xmssRunR_le`, `sphincsRunR_le`), the DA digest two words (`daDigestR_le`), the deferred claim
`24` words (`deferOfCells_le`). **`decStmtR_le`**: at most `(nx + ns)·(4·cW + 14600) + 40·cW +
3·cL + 300000`, `nx`, `ns` the claims read (the `gLogR`s of `main`'s words `0` and `3`).
-/

namespace LeanVM.Ram.Price.Whir

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Machine (Op limbs)

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

theorem limbs_le_of_lt {x m : ℕ} (hm : 1 ≤ m) (h : x < 2 ^ (64 * m)) : limbs x ≤ m :=
  Glue.limbs_le hm h

theorem cellNat_lt (x : E) : Guest.B1.Sig.cellNat x < 2 ^ 128 := by
  have h0 := Guest.Value.kToNat_lt (x.limb 0)
  have h1 := Guest.Value.kToNat_lt (x.limb 1)
  unfold Guest.B1.Sig.cellNat
  have : 2 ^ 64 * Protocol.Verifier.kToNat (x.limb 1) ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- A word's number, two limbs: `150`. -/
theorem cellNat_le (x : E) : Auto.LeanVM.Guest.B1.Sig.cellNat.c0.price x ≤ 150 := by
  have h0 := Guest.Value.kToNat_lt (x.limb 0)
  have h1 := Guest.Value.kToNat_lt (x.limb 1)
  have hm : 2 ^ 64 * Protocol.Verifier.kToNat (x.limb 1) < 2 ^ 128 := by
    have : 2 ^ 64 * Protocol.Verifier.kToNat (x.limb 1) ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hs := cellNat_lt x
  unfold Guest.B1.Sig.cellNat at hs
  have l1 := limbs_le_of_lt (m := 2) (x := 1 <<< 64) (by omega) (by decide)
  have l2 := limbs_le_of_lt (m := 1) (x := 1) (by omega) (by decide)
  have l3 := limbs_le_of_lt (m := 1) (x := 64) (by omega) (by decide)
  have l4 := limbs_le_of_lt (m := 2) (x := 2 ^ 64) (by omega) (by decide)
  have l5 := limbs_le_of_lt (m := 1) (by omega) h1
  have l6 := limbs_le_of_lt (m := 1) (by omega) h0
  have l7 := limbs_le_of_lt (m := 2) (by omega) hm
  have l8 := limbs_le_of_lt (m := 2) (by omega) hs
  rw [Auto.LeanVM.Guest.B1.Sig.cellNat.c0.price_eq]
  simp only [Price.op, Price.opBody, Op.price, Op.eval]
  generalize Protocol.Verifier.kToNat (x.limb 0) = a at *
  generalize Protocol.Verifier.kToNat (x.limb 1) = b at *
  have := Nat.mul_le_mul l4 l5
  link_norm
  omega

/-- The packing of two words' numbers: `2^128 · b + a`. -/
theorem pack128_le {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .shiftLeft 1 128 + op .multiply (2 ^ 128) b + op .add a (2 ^ 128 * b) ≤ 120 := by
  have hm : 2 ^ 128 * b < 2 ^ 256 := by
    have : 2 ^ 128 * b ≤ 2 ^ 128 * (2 ^ 128 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have l1 := limbs_le_of_lt (m := 3) (x := 1 <<< 128) (by omega) (by decide)
  have l2 := limbs_le_of_lt (m := 1) (x := 1) (by omega) (by decide)
  have l3 := limbs_le_of_lt (m := 1) (x := 128) (by omega) (by decide)
  have l4 := limbs_le_of_lt (m := 3) (x := 2 ^ 128) (by omega) (by decide)
  have l5 := limbs_le_of_lt (m := 2) (by omega) hb
  have l6 := limbs_le_of_lt (m := 2) (by omega) ha
  have l7 := limbs_le_of_lt (m := 4) (by omega) hm
  have l8 := limbs_le_of_lt (m := 5) (x := a + 2 ^ 128 * b) (by omega) (by omega)
  have := Nat.mul_le_mul l4 l5
  simp only [Price.op, Price.opBody, Op.price, Op.eval]
  link_norm
  omega

theorem gLogR_lt (x : E) : gLogR d dl₀ x < 2 ^ 34 := by
  unfold gLogR
  split
  · split <;> omega
  · omega

variable (h : ReadOK d L dl₀ pdl₀ cW cL)
include h

/-- **A leanXMSS claim's slot**: four words, their numbers. -/
theorem xmssAtR_le (x : K) : Auto.LeanVM.Guest.DecodeR.xmssAtR.c0.price d L x ≤ 4 * cW + 14000 := by
  have h1 := wordsFromR_le h 4 x (by omega)
  have g0 := getD_le (wordsFromR d L x 4) (i := 0) (by omega) 0
  have g1 := getD_le (wordsFromR d L x 4) (i := 1) (by omega) 0
  have g2 := getD_le (wordsFromR d L x 4) (i := 2) (by omega) 0
  have g3 := getD_le (wordsFromR d L x 4) (i := 3) (by omega) 0
  have c0 := cellNat_le ((wordsFromR d L x 4).getD 0 0)
  have c1 := cellNat_le ((wordsFromR d L x 4).getD 1 0)
  have c2 := cellNat_le ((wordsFromR d L x 4).getD 2 0)
  have c3 := cellNat_le ((wordsFromR d L x 4).getD 3 0)
  have hp := pack128_le (cellNat_lt ((wordsFromR d L x 4).getD 2 0))
    (cellNat_lt ((wordsFromR d L x 4).getD 3 0))
  rw [Auto.LeanVM.Guest.DecodeR.xmssAtR.c0.price_eq]
  simp only [nth] at g0 g1 g2 g3
  link_norm
  link_omega

/-- **A leanSPHINCS claim's slot**: four words, their numbers. -/
theorem sphincsAtR_le (x : K) :
    Auto.LeanVM.Guest.DecodeR.sphincsAtR.c0.price d L x ≤ 4 * cW + 14000 := by
  have h1 := wordsFromR_le h 4 x (by omega)
  have g0 := getD_le (wordsFromR d L x 4) (i := 0) (by omega) 0
  have g1 := getD_le (wordsFromR d L x 4) (i := 1) (by omega) 0
  have g2 := getD_le (wordsFromR d L x 4) (i := 2) (by omega) 0
  have g3 := getD_le (wordsFromR d L x 4) (i := 3) (by omega) 0
  have c0 := cellNat_le ((wordsFromR d L x 4).getD 0 0)
  have c1 := cellNat_le ((wordsFromR d L x 4).getD 1 0)
  have c2 := cellNat_le ((wordsFromR d L x 4).getD 2 0)
  have c3 := cellNat_le ((wordsFromR d L x 4).getD 3 0)
  have hp := pack128_le (cellNat_lt ((wordsFromR d L x 4).getD 2 0))
    (cellNat_lt ((wordsFromR d L x 4).getD 3 0))
  rw [Auto.LeanVM.Guest.DecodeR.sphincsAtR.c0.price_eq]
  simp only [nth] at g0 g1 g2 g3
  link_norm
  link_omega

/-- **`n` leanXMSS slots**: `4·cW + 14600` a slot. -/
theorem xmssRunR_le (step : K) :
    ∀ (n : ℕ) (a : K), n < 2 ^ 64 →
      Auto.LeanVM.Guest.DecodeR.xmssRunR.c0.price d L step a n ≤ n * (4 * cW + 14600) + 100
  | 0, a, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.xmssRunR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, a, hn => by
    have ih := xmssRunR_le step n (a * step) (by omega)
    have hw := xmssAtR_le h a
    rw [Auto.LeanVM.Guest.DecodeR.xmssRunR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **`n` leanSPHINCS slots**: `4·cW + 14600` a slot. -/
theorem sphincsRunR_le (step : K) :
    ∀ (n : ℕ) (a : K), n < 2 ^ 64 →
      Auto.LeanVM.Guest.DecodeR.sphincsRunR.c0.price d L step a n ≤ n * (4 * cW + 14600) + 100
  | 0, a, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.sphincsRunR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, a, hn => by
    have ih := sphincsRunR_le step n (a * step) (by omega)
    have hw := sphincsAtR_le h a
    rw [Auto.LeanVM.Guest.DecodeR.sphincsRunR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **The DA digest of slot `k < 2^34`**: two words. -/
theorem daDigestR_le (p : E) {k : ℕ} (hk : k < 2 ^ 34) :
    Auto.LeanVM.Guest.DecodeR.daDigestR.c0.price d L p k ≤ 2 * cW + 52000 := by
  have h1 := powSq_le g (n := 2 * k) (k := 35) (by omega) (by omega)
  have h2 := powSq_le g (n := 2 * k + 1) (k := 35) (by omega) (by omega)
  have h3 := h.word (p.limb 0 * addressOfIndex (2 * k))
  have h4 := h.word (p.limb 0 * addressOfIndex (2 * k + 1))
  have h5 := digestOfCells_le (wordR d L (p.limb 0 * addressOfIndex (2 * k)))
    (wordR d L (p.limb 0 * addressOfIndex (2 * k + 1)))
  rw [Auto.LeanVM.Guest.DecodeR.daDigestR.c0.price_eq]
  bound_ops
  link_norm
  link_omega

omit h in
/-- The deferred claim off its cells. -/
theorem deferOfCells_le (cs : List E) :
    Auto.LeanVM.Guest.B1.Main.deferOfCells.c0.price cs ≤ 22000 := by
  have h1 := take_le Guest.B1.Main.bytecodeVars cs (by decide)
  have h2 := getD_le cs (i := Guest.B1.Main.bytecodeVars) (by decide) 0
  rw [Auto.LeanVM.Guest.B1.Main.deferOfCells.c0.price_eq]
  simp only [nth, Guest.B1.Main.bytecodeVars] at h1 h2 ⊢
  link_norm
  link_omega

/-- **The statement**: the leanXMSS and leanSPHINCS claims (`nx`, `ns` of them, the `gLogR`s of
`main`'s words `0` and `3`), the DA digest, the deferred claim. -/
theorem decStmtR_le {T : CellTabs} (hT : Small T.main) :
    decStmtRC.price T d L dl₀ pdl₀ ≤ (gLogR d dl₀ (mw T d L 0) + gLogR d dl₀ (mw T d L 3)) *
      (4 * cW + 14600) + 40 * cW + 3 * cL + 300000 := by
  have n0 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L 0)
  have n3 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L 3)
  have n405 := gLogR_lt (d := d) (dl₀ := dl₀) (mw T d L 405)
  have r1 := xmssRunR_le h (addressOfIndex 4) (gLogR d dl₀ (mw T d L 0))
    ((mw T d L 47).limb 0) (by omega)
  have r2 := sphincsRunR_le h (addressOfIndex 4) (gLogR d dl₀ (mw T d L 3))
    ((mw T d L 48).limb 0) (by omega)
  have r3 := daDigestR_le h (mw T d L 375) n405
  have r4 := wordsFromR_le h 24 ((mw T d L 416).limb 0) (by omega)
  have r5 := deferOfCells_le (wordsFromR d L ((mw T d L 416).limb 0) 24)
  have r6 := powSq_le g (n := 4) (k := 3) (by omega) (by omega)
  rw [decStmtRC.price_eq]
  bound_by [mw_le h hT, gLogR_le h]
  bound_ops
  generalize gLogR d dl₀ (mw T d L 0) = nx at *
  generalize gLogR d dl₀ (mw T d L 3) = ns at *
  rw [Nat.add_mul]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Whir
