module

public import NativeVm.Model.Bus
public import NativeRustcVm.Sumcheck.Model

/-!
# `verifyBusBalance` as `verify_bus_balance` runs it

- `fwRows`, `pushL`, `pullL`, `countL`: the framework sizes and the three sides' layouts.
- `resultOf`: the bus's result from the values the transcript gave.
- `tailRun`: the run from the memory's scalars on.
- `vbb_run`: `verifyBusBalance` step by step.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeVm.Model NativeRustcVm.Sumcheck
open LeanVM.Protocol.Verifier (memory0 memory1 memory2 memoryFinalCounters
  bytecodeFinalCounters busBits)

@[expose] public section

/-- `[0, 1, log_memory, log_bytecode]`. -/
def fwRows (L : LayoutW) : Array Nat := #[0, 1, L.logMemory, L.logBytecode]

/-- The push side's layout. -/
abbrev pushL (L : LayoutW) : BusLayoutW := busLayout (fwRows L) L.push
/-- The pull side's layout. -/
abbrev pullL (L : LayoutW) : BusLayoutW := busLayout (fwRows L) L.pull
/-- The count side's layout. -/
abbrev countL (L : LayoutW) : BusLayoutW := busLayout #[] L.count

/-- The three memory limb claims followed by the two final-counter claims. -/
def claimsOf (L : LayoutW) (pt mem : Array EW) (mf bf : EW) : Array ColumnClaimW :=
  let low := pt.extract 0 L.logMemory
  let memory := Array.zipWith (fun column value ↦
    (⟨column, low, value⟩ : ColumnClaimW)) #[memory0, memory1, memory2] mem
  (memory.push ⟨memoryFinalCounters, low, mf⟩).push
    ⟨bytecodeFinalCounters, pt.extract 0 L.logBytecode, bf⟩

/-- The empty forms. -/
def forms0 : Array (Array FormW) := tablesW.map fun _ ↦ #[#[], #[], #[]]

/-- The fingerprints of one side: the public input reads at the point's first coordinate, the
index multilinears at its prefixes. -/
abbrev fpOf (L : LayoutW) (pub : Vector UInt64 4) (w pt mem : Array EW) (value pc inputCount mc bc : EW) :
    Array EW :=
  fingerprints w (inputLimbs pub (pt.getD 0 0)) (pt.extract 0 1) mem (pt.extract 0 L.logMemory)
    (pt.extract 0 L.logBytecode) value pc inputCount mc bc

/-- The push side's forms and total. -/
def acc0 (L : LayoutW) (pub : Vector UInt64 4) (w : Array EW) (beta : EW) (pt tv mem : Array EW) (value : EW) :
    Array (Array FormW) × EW :=
  accumulateSide forms0 0 L.push (pushL L)
    (fpOf L pub w pt mem value (gpow 0) (gpow 1) 1 1)
    w beta pt (tv.getD 0 0)

/-- The pull side's forms and total. -/
def acc1 (L : LayoutW) (pub : Vector UInt64 4) (w : Array EW) (beta : EW) (pt tv mem : Array EW) (mf bf value : EW) :
    Array (Array FormW) × EW :=
  accumulateSide (acc0 L pub w beta pt tv mem value).1 1 L.pull (pullL L)
    (fpOf L pub w pt mem value (gpow (2 ^ L.logBytecode - 1)) 1 mf bf)
    w beta pt (tv.getD 1 0)

/-- The count side's forms and total. -/
def acc2 (L : LayoutW) (pub : Vector UInt64 4) (w : Array EW) (beta : EW) (pt tv mem : Array EW) (mf bf value : EW) :
    Array (Array FormW) × EW :=
  accumulateSide (acc1 L pub w beta pt tv mem mf bf value).1 2 L.count (countL L) #[] #[1] 0 pt
    (tv.getD 2 0)

/-- **The bus's result.** -/
def resultOf (L : LayoutW) (pub : Vector UInt64 4) (w : Array EW) (beta : EW) (pt tv mem : Array EW) (mf bf value : EW)
    (bp : Array EW) : BusResultW :=
  ⟨claimsOf L pt mem mf bf, bp, value, pt, (acc2 L pub w beta pt tv mem mf bf value).1,
    #[(acc0 L pub w beta pt tv mem value).2, (acc1 L pub w beta pt tv mem mf bf value).2,
      (acc2 L pub w beta pt tv mem mf bf value).2]⟩

/-- **The run from the memory's scalars on**, the weights `w` from the slot point `sp`. -/
def tailRun (L : LayoutW) (pub : Vector UInt64 4) (w sp : Array EW) (beta : EW) (pt tv : Array EW) (s : TState) :
    Option (BusResultW × TState) :=
  ((readScalars 3).run s).bind fun y1 ↦ (readScalar.run y1.2).bind fun y2 ↦
    (readScalar.run y2.2).bind fun y3 ↦ (readScalar.run y3.2).bind fun y4 ↦
      some (resultOf L pub w beta pt tv y1.1 y2.1 y3.1 y4.1 (pt.extract 0 L.logBytecode ++ sp), y4.2)

/-- **`verifyBusBalance` step by step.** -/
theorem vbb_run (L : LayoutW) (pub : Vector UInt64 4) (s0 : TState) :
    (verifyBusBalance L pub).run s0 =
      ((sampleChallenges busBits).run s0).bind fun x1 ↦
        (sampleChallenge.run x1.2).bind fun x2 ↦
          ((verifyGkrGrandProducts (pushL L).depth).run x2.2).bind fun x3 ↦
            ((require (x3.1.1 != 0)).run x3.2).bind fun x4 ↦
              tailRun L pub (eqKernel x1.1) x1.1 x2.1 x3.1.2.1 x3.1.2.2 x4.2 := by
  simp only [verifyBusBalance, StateT.run_bind, Option.bind_eq_bind]
  rfl

/-- In a successful memory read, each of the three parsed limbs contributes one claim. -/
theorem claimsOf_limbs {L : LayoutW} {pt mem : Array EW} (h : mem.size = 3) (mf bf : EW) :
    claimsOf L pt mem mf bf =
      #[⟨memory0, pt.extract 0 L.logMemory, mem.getD 0 0⟩,
        ⟨memory1, pt.extract 0 L.logMemory, mem.getD 1 0⟩,
        ⟨memory2, pt.extract 0 L.logMemory, mem.getD 2 0⟩,
        ⟨memoryFinalCounters, pt.extract 0 L.logMemory, mf⟩,
        ⟨bytecodeFinalCounters, pt.extract 0 L.logBytecode, bf⟩] := by
  ext i hi₁ hi₂
  · simp [claimsOf, h]
  · have hi : i < 5 := by simpa using hi₂
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      simp [claimsOf, h, Array.getD, Array.getElem_push]

end

end NativeRustcVmX64.Bus.VerifyBusBalance
