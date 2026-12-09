/-
  LeanVM.Guest.B1.Digest.ClaimOwnKinds

  The declared claim list's token values (`ClKinds`), and its three frame loops' static shape.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwnLoop
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef

/-!
# The claim list's kinds

`ClKinds tk`: the token values of `claim_list_digest`'s functions, as bit sets (`tb`): none in the digest,
`list_split` and the tails; `claim_list_chain`'s first frames' tokens; each loop's frame tokens; each last
claims' function's. The guest's kinds discharge it from its table of token bits.

`cl_loop0_ok`, `cl_loop1_ok`, `cl_loop2_ok`: the loops' `LoopOk`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- `claim_list_chain`'s token values. -/
def clChainBits : ℕ := 0x13fffffff80000000000000000000000000000000000000000000000000000000000000000000009c0000000000000000000

/-- The token values of `claim_list_chain_loop0` and `claim_list_chain_loop2`. -/
def clLoopBits : ℕ := 0x139000000000000

/-- `claim_list_chain_loop1`'s token values. -/
def clLoop1Bits : ℕ := 0x27fffffff2000000000000000000000000000000000000000000000000000000000000000000000000

/-- `claim_list_last__L{k}_L{f}`'s token values. -/
def clLastBits (k f : ℕ) : ℕ :=
  (if f = 1 then
    [0x0, 0x0, 0x0, 0x0, 0x0, 0x4000, 0x10000, 0x40000, 0x100000, 0xc00000, 0x3000000, 0xc000000, 0x30000000,
      0x1c0000000, 0x700000000, 0x1c00000000, 0x7000000000]
  else
    [0x4, 0x10, 0x40, 0x100, 0x400, 0x9000, 0x24000, 0x90000, 0x240000, 0x1900000, 0x6400000, 0x19000000, 0x64000000,
      0x390000000, 0xe40000000, 0x3900000000, 0xe400000000]).getD k 0

/-- **The declared claim list's token values.** -/
def ClKinds (tk : FnId → V → Bool) : Prop :=
  (∀ v, tk fn_idx% «claim_list_digest» v = false) ∧ (∀ v, tk fn_idx% «list_split» v = false) ∧
    (∀ v, tk fn_idx% «claim_list_tail__L0» v = false) ∧ (∀ v, tk fn_idx% «claim_list_tail__L1» v = false) ∧
    (∀ v, tk fn_idx% «claim_list_chain» v = tb clChainBits v) ∧
    (∀ v, tk fn_idx% «claim_list_chain_loop0» v = tb clLoopBits v) ∧
    (∀ v, tk fn_idx% «claim_list_chain_loop1» v = tb clLoop1Bits v) ∧
    (∀ v, tk fn_idx% «claim_list_chain_loop2» v = tb clLoopBits v) ∧
    ∀ k < claimGroup, ∀ f < 2, ∀ v, tk (clLastIdx k f + 1) v = tb (clLastBits k f) v

/-! ## The loops -/

theorem cl_loop0_ok : LoopOk fn_idx% «claim_list_chain_loop0» (fn% «claim_list_chain_loop0») clLoopBits (.n 6)
    (.n 13) (.n 48) (.n 56) (.n 59) (.n 58) (.n 57) (.n 61) (.n 60) claimGroup = true := by
  decide +kernel

theorem cl_loop2_ok : LoopOk fn_idx% «claim_list_chain_loop2» (fn% «claim_list_chain_loop2») clLoopBits (.n 6)
    (.n 13) (.n 48) (.n 56) (.n 59) (.n 58) (.n 57) (.n 61) (.n 60) claimGroup = true := by
  decide +kernel

theorem cl_loop1_ok : LoopOk fn_idx% «claim_list_chain_loop1» (fn% «claim_list_chain_loop1») clLoop1Bits (.n 6)
    (.n 16) (.n 289) (.n 325) (.n 328) (.n 327) (.n 326) (.n 330) (.n 329) claimBig = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Digest
