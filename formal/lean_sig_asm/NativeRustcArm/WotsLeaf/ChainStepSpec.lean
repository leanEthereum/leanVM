module

public import NativeRustcArm.WotsLeaf.ChainKeep

/-!
# One hash step of a chain: the statement

From the step's head `b6` (`CS`: chain `i`, position `j < 15`, value `v` at `F + 1512`) the inlined
hasher (`b6` to `b31`) leaves `th seed (adrs 0 i j) v` at `F + 1512`: the machine is at `b3` (`CT`)
when this step is the chain's last (`j = 14`), else at `b6` with position `j + 1`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The value one step leaves: `th` of the seed, the step's address and the value. -/
def stepVal (m0 : MachineData) (i j : Nat) (v : List UInt8) : List UInt8 :=
  Sphincs.th (bytesOf m0.dmem (seedA m0) 18)
    ((keyOfMem m0.dmem (keyA m0)).adrs 0 i.toUInt32 j.toUInt32) v

section
variable [Host]

/-- **A hash step**: `b6` to `b6` or `b3`. -/
def StepSpec : Prop :=
  ∀ (k : Nat) {m0 m : MachineData} {i j : Nat} {v : List UInt8}, Placed code k → Callees →
    WotsLeafPre m0 → i < 36 → CS m0 m i j v → j < 15 → v.length = 18 →
    Eventually (step1 Host.exe)
      (fun st ↦ (j + 1 = 15 ∧ st.pc = Host.addrOf (k + b3Offset) ∧ CT m0 st.data i (stepVal m0 i j v)) ∨
        (j + 1 ≠ 15 ∧ st.pc = Host.addrOf (k + b6Offset) ∧ CS m0 st.data i (j + 1) (stepVal m0 i j v)))
      ⟨m, Host.addrOf (k + b6Offset)⟩

end

end

end NativeRustcArm.WotsLeaf
