/-
  LeanVM.Guest.B1.Sig.XmssSegWinSpec

  What the path windows' completeness of leanXMSS's check in `main_loop2` establishes, as a
  statement (`LxWindowsC`): proved by `XmssSegPathC`, consumed by the check's completeness.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegPath
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.SeqComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# The path windows' completeness, stated

`LxWindowsC`: the path's four windows (`lxWindowsT 4 0` from base `b0` on the node `cur`) are
numbered below their end, which is past `b0`, and complete when the leaf index `L`'s shifts and
windows are loaded, the powers set and the padding run and `P` in place: on any valuation agreeing
below the end, the siblings the arms of `L`'s windows hint are `sibs` (`lxSibOf`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-- Window `w`'s hinted sibling `r` in its dispatch's arm `k`, the window from base `b0`. -/
noncomputable def lxSibOf (σ : Val) (w k b0 r : Nat) : E := lxSibF σ w (lxArmB w 0 k (b0 + 5)) r

/-- **What the path windows' completeness establishes.** -/
def LxWindowsC : Prop :=
  ∀ (C : CallRel) (rd : Reader) (cur : V) (b0 L : Nat), MemOK rd 256 → L < 2 ^ 32 → NBv b0 cur →
    (val% «main_loop2» "digest[0]") ≤ b0 →
    b0 ≤ (lxWindowsT 4 0 cur b0).2.1 ∧
    NumBelow (lxWindowsT 4 0 cur b0).2.1 (Stmt.valsList (lxWindowsT 4 0 cur b0).1) ∧
    ∀ σ : Val, PadOK σ sLxPad → (∀ v < 4, σ (sHis v) = eOfNat (L >>> (8 * v))) →
    (∀ w < 4, σ (sWin w) = ofK (addressOfIndex (lxWin L w))) → (∀ s < 13, σ (sPower s) = gen ^ s) →
    ∀ sibs : Nat → E,
    Completes C rd b0 (lxWindowsT 4 0 cur b0).2.1 (lxWindowsT 4 0 cur b0).1 σ
      (fun σ' => ∀ σ'', AgreeBelow (lxWindowsT 4 0 cur b0).2.1 σ' σ'' → ∀ w < 4, ∀ r < 8,
        lxSibOf σ'' w (lxWin L w) (lxWinIn w 0 cur b0).1 r = sibs (8 * w + r))

end
end LeanVM.Guest.B1.Sig
