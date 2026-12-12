/-
  LeanVM.Guest.B1.KeccakGkr.WinTab

  Addresses as words, and the grind's window tables' words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.RecIn
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.ExpTables
public import LeanVM.Guest.Value.Bits
public import LeanVM.Guest.Memory.LowDef
public import LeanVM.Guest.B1.Common.Basic

/-!
# Addresses and the window tables

`ptr b`: the word of the address of cell `b`; `winTabWords`: the words of the window tables, which
a memory holding them at `tbE` holds as `WinTabs` (`winTabs_of_memL`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The address word of `Parameters.addressOfIndex b`. -/
noncomputable abbrev ptr (b : ℕ) : E := ofK (Parameters.addressOfIndex b)

theorem ptr_mul_gen_limb (b j off : ℕ) : (ptr b * gen ^ j).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex (b + j + off) := by
  have e : ptr b * gen ^ j = ofK (Parameters.addressOfIndex (b + j)) := by
    rw [gen_pow_eq_ofK, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
        Parameters.addressOfIndex, pow_add]
  rw [e, Main.addr_ofK]

theorem ptr_add (b n : ℕ) : ptr (b + n) = ptr b * gen ^ n := by
  have e : ptr b * gen ^ n = ofK (Parameters.addressOfIndex (b + n)) := by
    rw [gen_pow_eq_ofK, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
      Parameters.addressOfIndex, pow_add]
  exact e.symm

theorem ptr_limb (b off : ℕ) : (ptr b).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex (b + off) := by
  simpa using ptr_mul_gen_limb b 0 off

/-- A load at `ptr b·g^j + off` inside an entry `(b, ws)` of a layout. -/
theorem inR_entry {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {j off : ℕ}
    (h : j + off < ws.length) : InR (RegionL L) (ptr b * gen ^ j) off :=
  ⟨b + j + off, ptr_mul_gen_limb b j off, ⟨(b, ws), hq, by simp; omega, by simp; omega⟩⟩

theorem memL_entry {rd : Reader} {L : Main.Layout} (h : MemL rd L) {b : ℕ} {ws : List E}
    (hq : (b, ws) ∈ L) : ReadsAt rd (ptr b) ws := h (b, ws) hq

/-- The window tables' words (`WinTabs`). -/
def winTabWords : List E := (List.range (2 ^ winTabBits)).map eOfNat

/-- **A memory holding the window tables' words at `tbE` holds the window tables there.** -/
theorem winTabs_of_memL {rd : Reader} {L : Main.Layout} {tbE : ℕ} (h : MemL rd L)
    (hq : (tbE, winTabWords) ∈ L) : WinTabs rd (ptr tbE) := by
  intro n hn
  have := memL_entry h hq n (by simp [winTabWords]; omega)
  simpa [winTabWords] using this

end
end LeanVM.Guest.B1.VerifySub
