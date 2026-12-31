module

public import NativeRustcVm.Top.Phases
public import NativeVm.Model.Verify

/-!
# `verifyExecution` from each call of `verify_execution` on

The walk's rest after each phase (`walkCommit`, …, `walkRing`, `walkBytecode`), each the phase's step bound to the
next rest, so that `verifyExecution` is `readAnnouncedSizes` bound to `walkCommit` (`verifyExecution_eq`) and a
run of a bind is the step's run then the rest's (`run_bind_eq`).
-/

namespace NativeRustcVm.Top

open NativeVm.Model

public section

/-- The bus's bytecode claim, a pass over the program. -/
@[expose] def walkBytecode (program : Program) (bus : BusResultW) : VM Unit := do
  let value ← liftOpt (program.evaluate bus.bytecodePoint)
  require (value == bus.bytecodeValue)

/-- From ring switching on: it, then the stacked opening. -/
@[expose] def walkRing (program : Program) (bus : BusResultW) (L : LayoutW) (rate : Nat)
    (ood : StackClaimW) (cs : Array ColumnClaimW) (kp ks : Array EW) : VM Unit := do
  let (target, coefficients) ← ringSwitch ks
  verifyStackedOpening L.stackLog rate
    (#[ringSwitchClaim L target kp coefficients] ++ cs.filterMap (·.onStack L) ++ #[ood])
  walkBytecode program bus

/-- From `KECCAK`'s validity on. -/
@[expose] def walkKeccak (program : Program) (bus : BusResultW) (L : LayoutW) (rate : Nat)
    (ood : StackClaimW) (cs : Array ColumnClaimW) (ev : Array (Array EW × Array EW)) :
    VM Unit := do
  let (kp, ks) ← keccakPhase L ev
  walkRing program bus L rate ood cs kp ks

/-- From the table sumcheck on. -/
@[expose] def walkTables (program : Program) (L : LayoutW) (rate : Nat) (ood : StackClaimW)
    (bus : BusResultW) : VM Unit := do
  let ev ← tablePhase L bus
  walkKeccak program bus L rate ood (bus.claims ++ tableColumnClaims ev) ev

/-- From the bus on. -/
@[expose] def walkBus (program : Program) (P : Vector UInt64 4) (L : LayoutW) (rate : Nat)
    (ood : StackClaimW) : VM Unit := do
  let bus ← verifyBusBalance L P
  walkTables program L rate ood bus

/-- From the out-of-domain sample on. -/
@[expose] def walkOod (program : Program) (P : Vector UInt64 4) (L : LayoutW) (rate : Nat) :
    VM Unit := do
  let ood ← readOod L.stackLog
  walkBus program P L rate ood

/-- From the stack's commitment on. -/
@[expose] def walkCommit (program : Program) (P : Vector UInt64 4) (L : LayoutW) (rate : Nat) :
    VM Unit := do
  commitStack L.stackLog L.stackLanes rate
  walkOod program P L rate

theorem verifyExecution_eq (program : Program) (P : Vector UInt64 4) :
    verifyExecution program P =
      (readAnnouncedSizes program.len.toNat >>= fun p ↦ walkCommit program P p.1 p.2) := rfl

theorem run_bind_eq {α β : Type} (m : VM α) (f : α → VM β) (s : TState) :
    (m >>= f).run s = (m.run s).bind fun p ↦ (f p.1).run p.2 := by
  simp only [StateT.run_bind, Option.bind_eq_bind]

end

end NativeRustcVm.Top
