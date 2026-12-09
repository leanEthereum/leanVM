/-
  LeanVM.Guest.B1.Digest.MonoOwnKinds

  The gap walk's token values (`MonoKinds`), and its three frame loops' static shape.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwnLoop
public import LeanVM.Guest.B1.Digest.MonoLoop
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef

/-!
# The gap walk's kinds

`MonoKinds tk`: the token values of `child_claim_list_mono`'s functions, as bit sets (`tb`): the walk's first frames'
tokens, each loop's frame tokens, each last claims' function's. The guest's kinds discharge it from its table of
token bits.

`mlo0_ok`, `mlo1_ok`, `mlo2_ok`: the loops' `MLoopOk`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- `child_claim_list_mono`'s token values. -/
def mcBits : ℕ := 0x9fffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013800000000000000000000000000000000000000

/-- The token values of `child_claim_list_mono_loop0` and `child_claim_list_mono_loop2`. -/
def mlGroupBits : ℕ := 0x272000000000000000000000000000000000

/-- `child_claim_list_mono_loop1`'s token values. -/
def mlBigBits : ℕ := 0x4fffffffe40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- `child_claim_list_mono_last__L{k}_L{f}`'s token values. -/
def mlastBits (k f : ℕ) : ℕ :=
  (if f = 1 then
    [0x0, 0x0, 0x0, 0x0, 0x0, 0x800000000000, 0x40000000000000, 0x2000000000000000, 0x100000000000000000,
      0x18000000000000000000, 0xc00000000000000000000, 0x60000000000000000000000, 0x3000000000000000000000000,
      0x380000000000000000000000000, 0x1c000000000000000000000000000, 0xe00000000000000000000000000000,
      0x70000000000000000000000000000000]
  else
    [0x40, 0x20000, 0x1000000, 0x80000000, 0x4000000000, 0x1200000000000, 0x90000000000000, 0x4800000000000000,
      0x240000000000000000, 0x32000000000000000000, 0x1900000000000000000000, 0xc8000000000000000000000,
      0x6400000000000000000000000, 0x720000000000000000000000000, 0x39000000000000000000000000000,
      0x1c80000000000000000000000000000, 0xe4000000000000000000000000000000]).getD k 0

/-- **The gap walk's token values.** -/
def MonoKinds (tk : FnId → V → Bool) : Prop :=
  (∀ v, tk fn_idx% «child_claim_list_mono» v = tb mcBits v) ∧
    (∀ v, tk fn_idx% «child_claim_list_mono_loop0» v = tb mlGroupBits v) ∧
    (∀ v, tk fn_idx% «child_claim_list_mono_loop1» v = tb mlBigBits v) ∧
    (∀ v, tk fn_idx% «child_claim_list_mono_loop2» v = tb mlGroupBits v) ∧
    ∀ k < claimGroup, ∀ f < 2, ∀ v, tk (ccmLastIdx k f + 1) v = tb (mlastBits k f) v

/-! ## The loops -/

theorem mlo0_ok : MLoopOk fn_idx% «child_claim_list_mono_loop0» Fn.«child_claim_list_mono_loop0».core mlGroupBits
    (.n 7) (.n 8) (.n 9) (.n 133) (.n 141) (.n 144) (.n 143) (.n 142) (.n 146) (.n 145) (.n 129) (.n 131) (.n 130)
    (.n 132) claimGroup 131072 17179869184 = true := by
  decide +kernel

theorem mlo2_ok : MLoopOk fn_idx% «child_claim_list_mono_loop2» Fn.«child_claim_list_mono_loop2».core mlGroupBits
    (.n 7) (.n 8) (.n 9) (.n 133) (.n 141) (.n 144) (.n 143) (.n 142) (.n 146) (.n 145) (.n 129) (.n 131) (.n 130)
    (.n 132) claimGroup 131072 17179869184 = true := by
  decide +kernel

theorem mlo1_ok : MLoopOk fn_idx% «child_claim_list_mono_loop1» Fn.«child_claim_list_mono_loop1».core mlBigBits
    (.n 7) (.n 8) (.n 9) (.n 966) (.n 1002) (.n 1005) (.n 1004) (.n 1003) (.n 1007) (.n 1006) (.n 962) (.n 964)
    (.n 963) (.n 965) claimBig 83200 4564516864 = true := by
  decide +kernel

theorem ml_not_free : fn_idx% «child_claim_list_mono» ∉ freeFns ∧ fn_idx% «child_claim_list_mono_loop0» ∉ freeFns ∧
    fn_idx% «child_claim_list_mono_loop1» ∉ freeFns ∧ fn_idx% «child_claim_list_mono_loop2» ∉ freeFns := by
  decide +kernel

end

end LeanVM.Guest.B1.Digest
