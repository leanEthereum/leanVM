module

public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The scalar `keccak_f`'s accesses

What `keccak_f` reads (`keccakFRd`: its frame with the return address, the state at RDI, the round
constants at `rcAt`) and writes (`keccakFWr`: its frame and the state), and its contract with each
step confined to them (`KeccakFSpecIn`, proved in `Scalar`). Kept apart from the proof, so that a
caller's proof names them without importing it.
-/

namespace ProverAsm.Keccak.X64.Scalar

open NativeRustcX64
open ProverAsm.Statement (stackOf)

@[expose] public section

/-- The round constants' address. -/
abbrev rcAt [Kraken.Labels] : BitVec 64 := (Kraken.label! Statement.Keccak.rcLabel).toBitVec

section
variable [Kraken.Labels]

/-- What a `keccak_f` with `n` bytes of stack reads: its frame with the return address, the state at
RDI and the round constants. -/
def keccakFRdAt (n : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (stackOf m0 n) (n + 8) q ∨ InRange (reg m0 .rdi) 200 q ∨ InRange rcAt 192 q

/-- **What `keccak_f` reads**: its frame with the return address, the state at RDI and the round
constants. -/
def keccakFRd (m0 : MachineData) : BitVec 64 → Prop := keccakFRdAt Statement.Keccak.keccakFStack m0

end

/-- What a `keccak_f` with `n` bytes of stack writes: its frame with the return address and the state
at RDI. -/
def keccakFWrAt (n : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (stackOf m0 n) (n + 8) q ∨ InRange (reg m0 .rdi) 200 q

/-- **What `keccak_f` writes**: its frame with the return address and the state at RDI. -/
def keccakFWr (m0 : MachineData) : BitVec 64 → Prop := keccakFWrAt Statement.Keccak.keccakFStack m0

/-- **`keccak_f`'s contract, its accesses confined**: `KeccakFSpec`, each step of the run reading
only `keccakFRd` and writing only `keccakFWr` of the entry state (`step1In`). -/
def KeccakFSpecIn [Host] : Prop :=
  ∀ m, Statement.Keccak.KeccakFPre m → Eventually (Runtime.step1In Host.exe (keccakFRd m) (keccakFWr m))
    (Runtime.RetOf Statement.Keccak.KeccakFPost m) ⟨m, Kraken.label! Statement.Keccak.keccakFSym⟩

end

end ProverAsm.Keccak.X64.Scalar
