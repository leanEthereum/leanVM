module

public import NativeVm.Model.Bus
public import NativeRustcVmArm.Bus.GkrModel

/-!
# `verifyBusBalance` as `verify_bus_balance` runs it

- `fwRows`, `pushL`, `pullL`, `countL`: the framework sizes and the three sides' layouts.
- `resultOf`: the bus's result from the values the transcript gave.
- `tailRun`: the run from the memory's scalars on.
- `vbb_run`: `verifyBusBalance` step by step.
-/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeVm.Model
open LeanVM.Protocol.Verifier (memory0 memory1 memory2 memoryFinalCounters
  bytecodeFinalCounters)

@[expose] public section

/-- `[0, 1, log_memory, log_bytecode]`. -/
def fwRows (L : LayoutW) : Array Nat := #[0, 1, L.logMemory, L.logBytecode]

/-- The push side's layout. -/
abbrev pushL (L : LayoutW) : BusLayoutW := busLayout (fwRows L) L.push
/-- The pull side's layout. -/
abbrev pullL (L : LayoutW) : BusLayoutW := busLayout (fwRows L) L.pull
/-- The count side's layout. -/
abbrev countL (L : LayoutW) : BusLayoutW := busLayout #[] L.count

/-- The five framework column claims, in verifier order. -/
def claimsOf (L : LayoutW) (pt mem : Array EW) (mf bf : EW) : Array ColumnClaimW :=
  let ml := pt.extract 0 L.logMemory
  let bl := pt.extract 0 L.logBytecode
  let cs := Array.zipWith (fun column value ↦ (⟨column, ml, value⟩ : ColumnClaimW))
    #[memory0, memory1, memory2] mem
  (cs.push ⟨memoryFinalCounters, ml, mf⟩).push ⟨bytecodeFinalCounters, bl, bf⟩

/-- The empty forms. -/
def forms0 : Array (Array FormW) := tablesW.map fun _ ↦ #[#[], #[], #[]]

/-- The fingerprints at a side's state and counts: the public input's reads at the GKR point's first
coordinate, the memory's and the bytecode's indices at its prefixes. -/
def fpsOf (L : LayoutW) (pub : Vector UInt64 4) (w pt mem : Array EW) (value pc inputCount
    memoryCount bytecodeCount : EW) : Array EW :=
  fingerprints w (inputLimbs pub (pt.getD 0 0)) (pt.extract 0 1) mem (pt.extract 0 L.logMemory)
    (pt.extract 0 L.logBytecode) value pc inputCount memoryCount bytecodeCount

/-- The push side's forms and total. -/
def acc0 (L : LayoutW) (pub : Vector UInt64 4) (w : Array EW) (beta : EW) (pt tv mem : Array EW)
    (value : EW) : Array (Array FormW) × EW :=
  accumulateSide forms0 0 L.push (pushL L) (fpsOf L pub w pt mem value (gpow 0) (gpow 1) 1 1)
    w beta pt (tv.getD 0 0)

/-- The pull side's forms and total. -/
def acc1 (L : LayoutW) (pub : Vector UInt64 4) (w : Array EW) (beta : EW) (pt tv mem : Array EW)
    (mf bf value : EW) : Array (Array FormW) × EW :=
  accumulateSide (acc0 L pub w beta pt tv mem value).1 1 L.pull (pullL L)
    (fpsOf L pub w pt mem value (gpow (2 ^ L.logBytecode - 1)) 1 mf bf) w beta pt (tv.getD 1 0)

/-- The count side's forms and total. -/
def acc2 (L : LayoutW) (pub : Vector UInt64 4) (w : Array EW) (beta : EW) (pt tv mem : Array EW)
    (mf bf value : EW) : Array (Array FormW) × EW :=
  accumulateSide (acc1 L pub w beta pt tv mem mf bf value).1 2 L.count (countL L) #[] #[1] 0 pt
    (tv.getD 2 0)

/-- **The bus's result**: `sp` is the slot point, `value` the bytecode's claimed value. -/
def resultOf (L : LayoutW) (pub : Vector UInt64 4) (sp w : Array EW) (beta : EW)
    (pt tv mem : Array EW) (mf bf value : EW) : BusResultW :=
  ⟨claimsOf L pt mem mf bf, pt.extract 0 L.logBytecode ++ sp, value, pt,
    (acc2 L pub w beta pt tv mem mf bf value).1,
    #[(acc0 L pub w beta pt tv mem value).2, (acc1 L pub w beta pt tv mem mf bf value).2,
      (acc2 L pub w beta pt tv mem mf bf value).2]⟩

/-- **The run from the memory's scalars on.** -/
def tailRun (L : LayoutW) (pub : Vector UInt64 4) (sp w : Array EW) (beta : EW) (pt tv : Array EW) (s : TState) :
    Option (BusResultW × TState) :=
  ((readScalars 3).run s).bind fun y1 ↦ (readScalar.run y1.2).bind fun y2 ↦
    (readScalar.run y2.2).bind fun y3 ↦ (readScalar.run y3.2).bind fun y4 ↦
      some (resultOf L pub sp w beta pt tv y1.1 y2.1 y3.1 y4.1, y4.2)

/-- **`verifyBusBalance` step by step.** -/
theorem vbb_run (L : LayoutW) (pub : Vector UInt64 4) (s0 : TState) :
    (verifyBusBalance L pub).run s0 =
      ((sampleChallenges 4).run s0).bind fun ws ↦
        (sampleChallenge.run ws.2).bind fun beta ↦
          ((verifyGkrGrandProducts (pushL L).depth).run beta.2).bind fun gkr ↦
            if gkr.1.1 = 0 then none
            else tailRun L pub ws.1 (eqKernel ws.1) beta.1 gkr.1.2.1 gkr.1.2.2 gkr.2 := by
  simp only [verifyBusBalance, StateT.run_bind, pushL, fwRows,
    show LeanVM.Protocol.Verifier.busBits = 4 from rfl, Option.bind_eq_bind]
  refine congrArg ((sampleChallenges 4).run s0).bind ?_
  funext ws
  refine congrArg (sampleChallenge.run ws.2).bind ?_
  funext beta
  refine congrArg ((verifyGkrGrandProducts (pushL L).depth).run beta.2).bind ?_
  funext gkr
  have hre : (require (gkr.1.1 != 0)).run gkr.2 =
      if gkr.1.1 = 0 then none else some ((), gkr.2) := by
    by_cases h : gkr.1.1 = 0
    · simp [require, h]
      rfl
    · simp [require, h]
  rw [hre]
  split <;> rfl

end

end NativeRustcVmArm.Bus.VerifyBusBalance
