module

public import NativeRustcArm.XmssVerify.Leaf.Calls
public import NativeRustcArm.XmssVerify.Compose

/-!
# The one-time leaf on AArch64

`b47` loads the leaf, the first 18 bytes of the hash at `4624`, byte by byte into `nodeRegs`, the
leaf index into X27, and sets the fold's registers (`stage47`); with the calls of
`NativeRustcArm.XmssVerifyProof.Leaf`, from the chain ends at `b41` the machine reaches `b48` at
level 0 with the leaf `wotsLeafHash` (`leaf_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

namespace Leaf

variable {r : Run}

/-- The leaf: the first 18 bytes of the hash of `P | A | ends`. -/
theorem wotsLeafHash_eq (ends : List (List UInt8)) :
    wotsLeafHash r.pp r.e ends = (hashBytes (r.pp ++ leafAddr r ++ ends.flatten)).take 18 := by
  rw [wotsLeafHash, th, leafAddr]

variable [Host]

/-- **`b47`**: the leaf into `nodeRegs`, the leaf index into X27, the fold's registers. -/
theorem stage47 (hp : Placed code r.k) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At47 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b48Offset ∧
      r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data) ⟨m, r.pc b47Offset⟩ := by
  obtain ⟨hB, h19, h26, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b47_in_code (List.cons_ne_nil _ _) run_b47 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl rfl (by decide) (by decide)
  have hnode : BytesAt m.dmem (r.off 4624) (wotsLeafHash r.pp r.e ends) := by
    rw [wotsLeafHash_eq]
    exact BytesAt.off_zero (by simpa using BytesAt.slice hH 0 18)
  refine .done _ ⟨by rw [hpc, b47_next], by decide, hB1.1, hB1.2.1,
    regs_of_loads hm (o := 4624) (by decide) (length_th _ _ _) hnode, regIs_lit hm rfl, ?_,
    regIs_ptr hm rfl, regIs_reg hm rfl h19, regIs_lit hm rfl, regIs_ptr hm rfl,
    hB1.2.2.2.2.1, regIs_ptr hm rfl, regIs_reg hm rfl h26, hB1.2.2.2.2.2⟩
  exact (hm.regs .X27 _ rfl).trans (load_word hB.2.2.1)

end Leaf

/-- **The one-time leaf**: from the chain ends at `b41`, the machine reaches `b48` at level 0 with
the leaf, the hash of `P`, the leaf's address and the ends. -/
theorem leaf_spec [Host] : LeafSpec := by
  intro ends r hp hc hpre m h
  refine Eventually.bind (Leaf.stage41 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage42 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage43 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage44 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage45 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage46 hp hc hpre h) (at_pc fun m h ↦ ?_)
  exact Leaf.stage47 hp hpre h

end

end NativeRustcArm.XmssVerifyProof
