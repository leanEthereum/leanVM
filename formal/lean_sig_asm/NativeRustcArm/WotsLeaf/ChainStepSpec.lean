module

public import NativeRustcArm.WotsLeaf.ChainKeep

/-!
# One hash step of a chain: the statement

From the step's head `b8` (`CS`: chain `i`, position `j < 3`, value `v` at `F + 3128`) the inlined
hasher (`b8` to `b32`) leaves `th seed (adrs 0 i j) v` at `F + 3128`: the machine is at `b5` (`CT`)
when this was the chain's last step (`j = 2`), else at `b8` with position `j + 1`.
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

/-- **A hash step**: `b8` to `b8` or `b5`. -/
def StepSpec : Prop :=
  ∀ (k : Nat) {m0 m : MachineData} {i j : Nat} {v : List UInt8}, Placed code k → Callees →
    WotsLeafPre m0 → i < 72 → CS m0 m i j v → j < 3 → v.length = 18 →
    Eventually (step1 Host.exe)
      (fun st ↦ (j + 1 = 3 ∧ st.pc = Host.addrOf (k + b5Offset) ∧ CT m0 st.data i (stepVal m0 i j v)) ∨
        (j + 1 ≠ 3 ∧ st.pc = Host.addrOf (k + b8Offset) ∧ CS m0 st.data i (j + 1) (stepVal m0 i j v)))
      ⟨m, Host.addrOf (k + b8Offset)⟩

end

end

end NativeRustcArm.WotsLeaf
