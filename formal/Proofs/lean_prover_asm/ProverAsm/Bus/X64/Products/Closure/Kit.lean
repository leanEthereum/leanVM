module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.FieldLanes.X4

/-!
# The closures' shared kit

`lanes`: the meaning of the field library's vectors in memory that the closures' proofs discharge
their contracts with (`Contract.Bus.Callees.LaneReps`): an `F192x4` or an unreduced `Sum4` is three
`__m256i`, 96 bytes, register `k` at byte `32 k`, little-endian (`regBytes`), its lanes lane B's
`F192x4.get`, its value `Sum4.reduce` (`FieldLanes/X4.lean`).
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 LeanVM.Parameters ProverAsm.FieldLanes ProverAsm.Contract.Bus.Callees

@[expose] public section

/-- The 96 bytes of three 256-bit registers in memory: register `k` at byte `32 k`, little-endian. -/
def regBytes (r : Fin 3 → BitVec 256) : List UInt8 :=
  Int.toBytes 32 (r 0).toNat ++ Int.toBytes 32 (r 1).toNat ++ Int.toBytes 32 (r 2).toNat

/-- The field library's lanes: an `F192x4`'s bytes are its registers', its lanes `F192x4.get`; a
`Sum4`'s bytes its registers', its value `Sum4.reduce`. -/
def lanes : LaneReps where
  x4 bs v := ∃ x : F192x4, bs = regBytes x.regs ∧ ∀ i, x.get i = v i
  sum4 bs e := ∃ s : Sum4, bs = regBytes s.regs ∧ s.reduce = e

end

public section

theorem regBytes_length (r : Fin 3 → BitVec 256) : (regBytes r).length = 96 := by
  simp [regBytes, Int.toBytes_length]

end

end ProverAsm.Bus.X64.Products.Closure
