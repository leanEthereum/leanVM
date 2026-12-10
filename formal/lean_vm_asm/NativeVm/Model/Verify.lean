module

public import NativeVm.Model.Whir
public import NativeVm.Model.Program

/-!
# The verifier

Models `verifyWith (m := Id) keccakF1600 bytecode publicInput proof`
(`Statement/Verifier/Lib.lean`) on the prepared program (`Program`, `prepare`): the seed
(`spongeSeedWith`, the IV the program's first four words), the walk (`verifyExecution
computedBytecodeValue`), and the end check (`runProof`: the proof's bytes all read).

**The walk**, phase by phase, each a module:

| phase | model | statement |
|---|---|---|
| 1 | `readAnnouncedSizes` (`Layout`) | `readAnnouncedSizes`, `buildLayout` |
| 2 | `commitStack`, `readOod` (`Stack`) | `commitStack`, `readOod` |
| 3 | `verifyBusBalance` (`Gkr`, `Bus`) | `verifyBusBalance` |
| 4 | `tablePhase`, `tableColumnClaims` (`Tables`) | `tablePhase`, `tableColumnClaims` |
| 5 | `publicInputPhase` (`PublicInput`) | `publicInputPhase` |
| 6 | `keccakPhase` (`KeccakGkr`) | `keccakPhase`, `verifyKeccak` |
| 7 | `ringSwitch`, `verifyStackedOpening` (`RingSwitch`, `Whir`) | `ringSwitch`, `verifyStackedOpening` |
| 8 | `Program.evaluate` (`Program`) | `computedBytecodeValue` |
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash

/-- `seed` (`spongeSeedWith`): Keccak-f of the IV, the public input, zeros. -/
def seed (iv publicInput : Vector UInt64 4) : KeccakState :=
  keccakF1600 (Vector.ofFn fun i ↦
    if h : i.val < 4 then iv[i.val] else if h' : i.val < 8 then publicInput[i.val - 4] else 0)

/-- **The walk** (`verifyExecution computedBytecodeValue`). -/
def verifyExecution (program : Program) (publicInput : Vector UInt64 4) : VM Unit := do
  -- 1] memory log-size, table row counts, and the WHIR rate
  let (layout, logInverseRate) ← readAnnouncedSizes program.len.toNat
  -- 2] the stack's commitment, and its out-of-domain sample
  commitStack layout.stackLog layout.stackLanes logInverseRate
  let ood ← readOod layout.stackLog
  -- 3] the bus
  let bus ← verifyBusBalance layout
  -- 4] the table sumcheck, and the tables' column claims
  let evaluations ← tablePhase layout bus
  let claims := bus.claims ++ tableColumnClaims evaluations
  -- 5] the public input
  let publicClaims ← publicInputPhase layout publicInput
  let claims := claims ++ publicClaims
  -- 6] KECCAK validity, by GKR over the rounds
  let (outputs, keccakPoint, keccakSlices) ← keccakPhase layout evaluations
  let claims := claims ++ outputs
  -- 7] ring switching, then one opening of the stack for every claim with a placement
  let (target, ringPoint, coefficients) ← ringSwitch keccakPoint keccakSlices
  verifyStackedOpening layout.stackLog logInverseRate
    (#[ringSwitchClaim layout target ringPoint coefficients] ++
      claims.filterMap (·.onStack layout) ++ #[ood])
  -- 8] the bus's bytecode claim, last: a pass over the program
  let value ← liftOpt (program.evaluate bus.bytecodePoint)
  require (value == bus.bytecodeValue)

/-- `verify`: the walk from the seed, accepting when it ends with the proof's bytes all read. -/
def verifyProgram (program : Program) (publicInput : Vector UInt64 4) (proof : List UInt8) : Bool :=
  let start : TState := ⟨⟨seed program.iv publicInput, #[], none⟩, proof, #[]⟩
  match verifyExecution program publicInput start with
  | some ((), s) => s.proof.isEmpty
  | none => false

/-- **The verifier** (`leanvm_verify`): the prepared program's words, which must hold its header,
the public input and the proof's bytes; `true` when the proof verifies. -/
def verify (words : List UInt64) (publicInput : Vector UInt64 4) (proof : List UInt8) : Bool :=
  match Program.new words.toArray with
  | some program => verifyProgram program publicInput proof
  | none => false

end NativeVm.Model
