/-
  Guest.Functions.KeccakGkr.WinTab

  Addresses as words, and the grind's window tables' words.
-/

module

public import Guest.Functions.KeccakGkr.RecIn
public import Guest.Memory.Uniform
public import Guest.ExpTables
public import Guest.Value.Bits
public import Guest.Memory.LowDef
public import Guest.Functions.Common.Basic

/-!
# Addresses and the window tables

`ptr b`: the word of the address of cell `b`; `winTabWords`: the words of the window tables, which
a memory holding them at `tbE` holds as `WinTabs` (`winTabs_of_memL`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Parameters

@[expose] public section

/-- The address word of `Common.Parameters.addressOfIndex b`. -/
noncomputable abbrev ptr (b : ℕ) : E := ofK (Common.Parameters.addressOfIndex b)

theorem ptr_mul_gen_limb (b j off : ℕ) : (ptr b * gen ^ j).limb 0 * Common.Parameters.addressOfIndex off = Common.Parameters.addressOfIndex (b + j + off) := by
  have e : ptr b * gen ^ j = ofK (Common.Parameters.addressOfIndex (b + j)) := by
    rw [gen_pow_eq_ofK, ← ofK_mul, Common.Parameters.addressOfIndex, Common.Parameters.addressOfIndex,
        Common.Parameters.addressOfIndex, pow_add]
  rw [e, Main.addr_ofK]

theorem ptr_add (b n : ℕ) : ptr (b + n) = ptr b * gen ^ n := by
  have e : ptr b * gen ^ n = ofK (Common.Parameters.addressOfIndex (b + n)) := by
    rw [gen_pow_eq_ofK, ← ofK_mul, Common.Parameters.addressOfIndex, Common.Parameters.addressOfIndex,
      Common.Parameters.addressOfIndex, pow_add]
  exact e.symm

theorem ptr_limb (b off : ℕ) : (ptr b).limb 0 * Common.Parameters.addressOfIndex off = Common.Parameters.addressOfIndex (b + off) := by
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
end LeanVM.Guest.Functions.VerifySub
