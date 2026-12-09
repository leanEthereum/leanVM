/-
  LeanVM.Guest.B1.Digest.AnyOwnKinds

  The walk by hinted indices' token values (`AnyKinds`), and its three frame loops' static shape.
-/

module

public import LeanVM.Guest.B1.Digest.AnyOwnLoop
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef

/-!
# The walk by hinted indices' kinds

`AnyKinds tk`: the token values of `child_claim_list_digest`'s walk by hinted indices, as bit sets (`tb`): none in
the digest and `list_split`; `child_claim_list_any`'s first frames' tokens; each loop's frame tokens; each last
claims' function's. The guest's kinds discharge it from its table of token bits.

`any_loop0_ok`, `any_loop1_ok`, `any_loop2_ok`: the loops' `AnyLoopOk`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- `child_claim_list_any`'s token values. -/
def anyBits : ℕ := 0x138 <<< 228 ||| (2 ^ 31 - 1) <<< 1738 ||| 1 <<< 1771

/-- The token values of `child_claim_list_any_loop0` and `child_claim_list_any_loop2`. -/
def anyLoopBits : ℕ := 0x27200000000000000000000000000000000000000000000000000

/-- `child_claim_list_any_loop1`'s token values. -/
def anyLoop1Bits : ℕ := 1 <<< 1513 ||| (2 ^ 31 - 1) <<< 1516 ||| 1 <<< 1549

/-- `child_claim_list_last__L{k}_L{f}`'s token values. -/
def anyLastBits (k f : ℕ) : ℕ :=
  (if f = 1 then
    [0x0, 0x0, 0x0, 0x0, 0x0, 0x1000000000000000, 0x800000000000000000, 0x400000000000000000000,
      0x200000000000000000000000, 0x300000000000000000000000000, 0x180000000000000000000000000000,
      0xc0000000000000000000000000000000, 0x60000000000000000000000000000000000,
      0x70000000000000000000000000000000000000, 0x38000000000000000000000000000000000000000,
      0x1c000000000000000000000000000000000000000000, 0xe000000000000000000000000000000000000000000000]
  else
    [0x20, 0x4000, 0x2000000, 0x1000000000, 0x800000000000, 0x2400000000000000, 0x1200000000000000000,
      0x900000000000000000000, 0x480000000000000000000000, 0x640000000000000000000000000,
      0x320000000000000000000000000000, 0x190000000000000000000000000000000, 0xc8000000000000000000000000000000000,
      0xe4000000000000000000000000000000000000, 0x72000000000000000000000000000000000000000,
      0x39000000000000000000000000000000000000000000, 0x1c800000000000000000000000000000000000000000000]).getD k 0

/-- **The walk by hinted indices' token values.** -/
def AnyKinds (tk : FnId → V → Bool) : Prop :=
  (∀ v, tk fn_idx% «child_claim_list_digest» v = false) ∧ (∀ v, tk fn_idx% «list_split» v = false) ∧
    (∀ v, tk fn_idx% «child_claim_list_any» v = tb anyBits v) ∧
    (∀ v, tk fn_idx% «child_claim_list_any_loop0» v = tb anyLoopBits v) ∧
    (∀ v, tk fn_idx% «child_claim_list_any_loop1» v = tb anyLoop1Bits v) ∧
    (∀ v, tk fn_idx% «child_claim_list_any_loop2» v = tb anyLoopBits v) ∧
    ∀ k < claimGroup, ∀ f < 2, ∀ v, tk (ccaLastIdx k f + 1) v = tb (anyLastBits k f) v

/-! ## The loops -/

theorem any_loop0_ok : AnyLoopOk fn_idx% «child_claim_list_any_loop0» (fn% «child_claim_list_any_loop0»)
    anyLoopBits (.n 9) (.n 201) (.n 209) (.n 212) (.n 211) (.n 210) (.n 214) (.n 213) claimGroup = true := by
  decide +kernel

theorem any_loop2_ok : AnyLoopOk fn_idx% «child_claim_list_any_loop2» (fn% «child_claim_list_any_loop2»)
    anyLoopBits (.n 9) (.n 201) (.n 209) (.n 212) (.n 211) (.n 210) (.n 214) (.n 213) claimGroup = true := by
  decide +kernel

theorem any_loop1_ok : AnyLoopOk fn_idx% «child_claim_list_any_loop1» (fn% «child_claim_list_any_loop1»)
    anyLoop1Bits (.n 9) (.n 1513) (.n 1549) (.n 1552) (.n 1551) (.n 1550) (.n 1554) (.n 1553) claimBig = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Digest
