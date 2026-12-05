/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Stubs

  **The abort stubs of `verify_bus_balance`** (wave B2): parts B41, B42 and the two stubs that open B40, labels
  3492 to 3503 and 3538 to 3600. Each stub sets a panic's arguments and calls `slice_index_fail`, `panic_fmt`,
  `panic_bounds_check` or `halt`, none of which returns; the stop goes to `Vx.hstop`, so each stub takes the reason
  the stop is allowed: `VerifyBusBalanceFail` for a panic, no `Room` for `halt` (3562). The part that jumps to a stub
  proves that reason.

  ## Main results

  * `stub3492`, `stub3497`, `stub3538`, `stub3544`, `stub3549`, `stub3556`, `stub3562`, `stub3564`, `stub3569`,
    `stub3574`, `stub3579`, `stub3585`, `stub3590`, `stub3595`: from the stub's label to the stop
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Common

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option hygiene false in
/-- The shared run of an abort stub: the static data from the frame, the stop to `V.hstop`. -/
macro "stub_tac" h:ident hfr:ident hs:term : tactic => `(tactic| (
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hst := V.static ($hfr).frame
  have hR : regs .x2 = top + 18446744073709550128#64 := ($hfr).sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [] with [hL] using [$h]
  all_goals subst hP
  intro fr st r' m' h2 hacc
  exact V.hstop fr st r' m' ⟨h2, $hs⟩ hacc))

/-- **Label 3492**: `slice_index_fail`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3492 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hSI : AbortsH env p L.sliceIndexFail.idx 0) (hfr : FrE env live0 R0 m0 regs m) (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 6984 regs m := by
  stub_tac hSI hfr (.inr hF)

/-- **Label 3497**: `panic_fmt`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3497 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPF : AbortsH env p L.panicFmt.idx 0) (hfr : FrE env live0 R0 m0 regs m) (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 6994 regs m := by
  stub_tac hPF hfr (.inr hF)

/-- **Label 3538**: `slice_index_fail`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3538 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hSI : AbortsH env p L.sliceIndexFail.idx 0) (hfr : FrE env live0 R0 m0 regs m) (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7076 regs m := by
  stub_tac hSI hfr (.inr hF)

/-- **Label 3544**: `slice_index_fail`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3544 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hSI : AbortsH env p L.sliceIndexFail.idx 0) (hfr : FrE env live0 R0 m0 regs m) (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7088 regs m := by
  stub_tac hSI hfr (.inr hF)

/-- **Label 3549**: `panic_fmt`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3549 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPF : AbortsH env p L.panicFmt.idx 0) (hfr : FrE env live0 R0 m0 regs m) (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7098 regs m := by
  stub_tac hPF hfr (.inr hF)

/-- **Label 3556**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3556 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7112 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3564**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3564 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7128 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3569**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3569 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7138 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3574**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3574 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7148 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3579**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3579 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7158 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3585**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3585 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7170 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3590**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3590 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7180 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3595**: `panic_bounds_check`, a panic the run reaches only where `VerifyBusBalanceFail` holds. -/
theorem stub3595 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hfr : FrE env live0 R0 m0 regs m)
    (hF : VerifyBusBalanceFail l bc t) :
    Run p i Q ret top rest m0 7190 regs m := by
  stub_tac hPB hfr (.inr hF)

/-- **Label 3562**: `halt`, after an inlined allocation found no `Room` for the contract's peak. -/
theorem stub3562 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hH : HaltH env p L.halt.idx) (hfr : FrE env live0 R0 m0 regs m) (hnr : ¬ Room env.alloc τ0 (vbbP l bc)) :
    Run p i Q ret top rest m0 7124 regs m := by
  stub_tac hH hfr (.inl hnr)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3492' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3492

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3497' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3497

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3538' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3538

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3544' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3544

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3549' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3549

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3556' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3556

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3562' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3562

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3564' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3564

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3569

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3574' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3574

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3579' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3579

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3585' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3585

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3590' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3590

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.stub3595' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.stub3595
