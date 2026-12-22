module

public import NativeRustcArm.XmssVerify.Leaf.Calls
public import NativeRustcArm.XmssVerify.Compose

/-!
# The one-time leaf on AArch64

`b45` loads the leaf, the first 20 bytes of the hash at `6056`, byte by byte into `nodeRegs`, the
leaf index (the 8 bytes at `8`) into X20, and sets the fold's registers (`stage45`); with the calls of
`NativeRustcArm.XmssVerifyProof.Leaf`, from the chain ends at `b39` the machine reaches `b46` at
level 0 with the leaf `wotsLeafHash` (`leaf_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

namespace Leaf

variable {r : Run}

/-- The leaf: the first 20 bytes of the hash of `P | A | ends`. -/
theorem wotsLeafHash_eq (ends : List (List UInt8)) :
    wotsLeafHash r.pp r.e ends = (hashBytes (r.pp ++ leafAddr r ++ ends.flatten)).take 20 := by
  rw [wotsLeafHash, th, leafAddr]

variable [Host]

/-- **`b45`**: the leaf into `nodeRegs`, the leaf index into X20, the fold's registers. -/
theorem stage45 (hp : Placed code r.k) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At45 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b46Offset ∧
      r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data) ⟨m, r.pc b45Offset⟩ := by
  obtain ⟨hB, h19, h28, h21, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b45_in_code (List.cons_ne_nil _ _) run_b45 hwf (match_leaf28 hpre hB h28)
    fun st hm hpc ↦ ?_
  have hB1 := Base.of_match' hpre hB hm hwf rfl rfl rfl (by native_decide) (by native_decide)
  have hnode : BytesAt m.dmem (r.off 6056) (wotsLeafHash r.pp r.e ends) := by
    rw [wotsLeafHash_eq]
    exact BytesAt.off_zero (by simpa using BytesAt.slice hH 0 20)
  refine .done _ ⟨by rw [hpc, b45_next], by native_decide, hB1.1, hB1.2.1,
    regs_of_loads hm (o := 6056) (by native_decide) (length_th _ _ _) hnode, regIs_lit hm rfl, ?_,
    regIs_ptr hm rfl, regIs_lit hm rfl, regIs_reg hm rfl h19, regIs_ptr hm rfl,
    regIs_reg hm rfl h21, hB1.2.2.2.2, regIs_ptr hm rfl⟩
  exact (hm.regs .X20 _ rfl).trans (load_word32 hB.2.2.1)

end Leaf

/-- **The one-time leaf**: from the chain ends at `b39`, the machine reaches `b46` at level 0 with
the leaf, the hash of `P`, the leaf's address and the ends. -/
theorem leaf_spec [Host] : LeafSpec := by
  intro ends r hp hc hpre m h
  refine Eventually.bind (Leaf.stage39 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage40 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage41 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage42 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage43 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage44 hp hc hpre h) (at_pc fun m h ↦ ?_)
  exact Leaf.stage45 hp hpre h

end

end NativeRustcArm.XmssVerifyProof
