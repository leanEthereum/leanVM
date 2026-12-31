import LeanVM.Core.Interp
import LeanVMTests.Programs.Basic
import LeanVMTests.Programs.Chain
import LeanVMTests.Programs.Vm

/-!
# The compiler's test programs, run

Every program of `LeanVMTests.Programs.Basic`, which the Rust prover proves and verifies on the
public input it declares, runs in the interpreter on its core IR with that public input and its
streams; changing the first public word makes every program that publishes one fail. So do the programs of
`LeanVMTests.Programs.Vm` that hash a message of 16-byte cells over several blocks, on the statement's Keccak-256 of it:
a cell across two blocks, half of it in each, is hashed whole.
-/

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Interp LeanVM.Dsl LeanVMTests.Programs

namespace LeanVMTests.Programs.Run

/-- `g^i ↦ i` below `2^14`, the interpreter's discrete logarithm. -/
def logs : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut x : K := 1
  for i in List.range (2 ^ 14) do
    m := m.insert (keyOf x) i
    x := x * g
  return m

/-- Run `t`'s `main` on the public input `pi` and its streams. -/
def runTest (t : TestProgram) (pi : List E) : Except String Unit := do
  let fns ← t.elab
  let cfg : Cfg := {
    program := fns.map (·.1.core),
    initMem := fun a => if a == gpowK 0 then pi[0]? else if a == gpowK 1 then pi[1]? else none,
    dlog := fun a => logs[keyOf a]?,
    streams := t.streams }
  -- `main` is function `1` (`Dsl.Program.assemble`).
  discard <| run cfg 1 []

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/- The number of test programs, of the fixture program's step counts and of the VM's programs, `keccak_steps` at each of its counts among them. -/
#guard Basic.all.length = 17 && Chain.all.length = 6 && Vm.all.length = 27

#guard Basic.all.all fun t => isOk (runTest t t.publicInput)

#guard Basic.all.all fun t =>
  !isOk (runTest t [t.publicInput[0]! + 1, t.publicInput[1]!])

/-- The program `name` runs on the Keccak-256 of the first `len` bytes of the cells `1, 2, …`, and on no other first
word. -/
def hashes (name : String) (len : Nat) : Bool :=
  let message := (List.range 20).flatMap fun i => UInt8.ofNat (i + 1) :: List.replicate 15 0
  let digest := LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256 (message.take len))
  let pi := [natWord (Basic.KeccakWords.le digest 0 16), natWord (Basic.KeccakWords.le digest 16 32)]
  match Vm.all.find? (·.name == name) with
  | some t => isOk (runTest t pi) && !isOk (runTest t [pi[0]! + 1, pi[1]!])
  | none => false

#guard hashes "keccak_two_blocks" 304 && hashes "keccak_state_heap" 304 && hashes "keccak_cells_run" 320 &&
  hashes "keccak_full_final_block" 135

end LeanVMTests.Programs.Run
