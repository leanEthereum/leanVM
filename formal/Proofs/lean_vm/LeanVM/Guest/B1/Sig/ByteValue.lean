/-
  LeanVM.Guest.B1.Sig.ByteValue

  `byte_value(tabs, e)`: on a memory image's reader and main's window table, a byte hinted in the
  exponent reads as the word of its value.
-/

module

public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.Word
import LeanVM.Guest.CoreLemmas
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator

/-!
# A byte through the window table

`byte_value(tabs, e)` range checks `e` below `256` and reads `tabs[e]`, the word at
`tabs · e`. On a memory image's reader (`ImageReader`) the range check gives `e = g^v` with
`v < 256` (`range_sound`, `CoreLemmas.rangeCheck_iff`), and main's window table (`ByteBits`) holds
the word `v` there (`byteBits_read`): the byte the hash reads is the one the exponent spells
(`byte_value_sound`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- `g^255`, the bound of a range check below `256`. -/
def bound256W : E := word 9223372036854810629 0

/-- `g^255`, a range check's bound below `256`. -/
theorem bound256W_eq : bound256W = ofK (addressOfIndex 255) := by native_decide

/-- **A range check below `n ≤ 256`** on a memory image: `x` is `g` to its exponent, below `n`. Both
read words are powers `g^i`, `g^j` with `i, j < 2^32`, and `g^(n-1) = g^(i+j)` gives `i + j = n - 1`. -/
theorem range_sound {rd : Reader} (hr : ImageReader rd) {x y t1 t2 : E} {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ 256) (h1 : LoadHolds rd x 0 t1) (hk : ofK (addressOfIndex (n - 1)) = x * y)
    (h2 : LoadHolds rd y 0 t2) : logG x n < n ∧ x = ofK (addressOfIndex (logG x n)) := by
  obtain ⟨κ, -, h32, L, rfl⟩ := hr
  have h64 : κ < 64 := by omega
  have hp : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by native_decide) h32
  obtain ⟨hx, r1⟩ := h1
  obtain ⟨hy, r2⟩ := h2
  rw [addressOfIndex, pow_zero, mul_one] at r1 r2
  obtain ⟨i, hi, -⟩ := (read_some_iff h64 L _ _).mp r1
  obtain ⟨j, hj, -⟩ := (read_some_iff h64 L _ _).mp r2
  have ex : x = ofK (addressOfIndex i) := by rw [eq_ofK_limb hx, hi]
  have ey : y = ofK (addressOfIndex j) := by rw [eq_ofK_limb hy, hj]
  rw [ex, ey, ← ofK_mul, addressOfIndex, addressOfIndex, ← pow_add] at hk
  have hij := gpow_injOn (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective hk).symm
  have hlt : (i : ℕ) < n := by omega
  rw [ex, logG_eq hlt (by omega) rfl]
  exact ⟨hlt, rfl⟩

/-- **The window table's word at `g^e`** is `e`'s. -/
theorem byteBits_read {rd : Reader} {bb : E} (hb : ByteBits rd bb) {e : ℕ} (he : e < 256) {d : E}
    (h : LoadHolds rd (bb * ofK (addressOfIndex e)) 0 d) : d = word e 0 := by
  obtain ⟨hbk, hr⟩ := hb e he
  obtain ⟨-, hd⟩ := h
  have hl : (bb * ofK (addressOfIndex e)).limb 0 = bb.limb 0 * addressOfIndex e := by
    have hb0 := eq_ofK_limb hbk
    calc (bb * ofK (addressOfIndex e)).limb 0 = (ofK (bb.limb 0) * ofK (addressOfIndex e)).limb 0 := by
          rw [← hb0]
      _ = _ := by rw [← ofK_mul]; simp
  rw [hl, show addressOfIndex 0 = 1 from pow_zero g, mul_one] at hd
  exact Option.some.inj (hd.symm.trans hr)

/-- **`byte_value(bb, x)`**: its range check and its read give the word of `x`'s exponent, a byte. -/
theorem byte_value_sound {X : Type} {rd : Reader} {ρ : X → E} (hr : ImageReader rd)
    {x y t1 t2 d bb : Tm X} (hb : ByteBits rd (bb.eval ρ))
    (h1 : (Cmd.range x y t1 t2 (.const bound256W)).Sat rd ρ) (h2 : (Cmd.load d (.mul bb x) 0).Sat rd ρ) :
    logG (x.eval ρ) 256 < 256 ∧ d.eval ρ = word (logG (x.eval ρ) 256) 0 := by
  obtain ⟨a, b, c⟩ := h1
  simp only [Tm.eval, bound256W_eq] at b
  obtain ⟨hlt, hx⟩ := range_sound hr (n := 256) (by native_decide) le_rfl a b c
  refine ⟨hlt, byteBits_read hb hlt ?_⟩
  rw [← hx]
  exact h2

end
end LeanVM.Guest.B1.Sig
