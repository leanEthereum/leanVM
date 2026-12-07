module

public import NativeRustcArm.XmssVerify.Leaf.Calls
public import NativeRustcArm.XmssVerify.Compose

/-!
# The one-time leaf on AArch64

`b54` loads the leaf, the first 16 bytes of the hash at `4144`, into X9 and X8 and sets the fold's
registers (`stage54`); with the calls of `NativeRustcArm.XmssVerifyProof.Leaf`, from the chain
ends at `b48` the machine reaches `b55` at level 0 with the leaf `wotsLeafHash` (`leaf_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

namespace Leaf

variable {r : Run}

/-- **A word loaded into a register**: its bytes, the 8 bytes of the frame it was loaded from. -/
theorem wordBytes_of_load [Labels] {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {y : XReg} {o : Nat} (h : S.reg y = some (.load 0 o 8))
    {bs : List UInt8} (hb : BytesAt m.dmem (r.off o) bs) (hl : bs.length = 8) :
    wordBytes (m'.regs.getXReg y) = bs := by
  rw [show m'.regs.getXReg y = UInt64.ofBitVec (m'.regs.getXReg y).toBitVec from rfl,
    hm.regs y _ h, Hasher.wordBytes_ofBitVec]
  exact bytes_load hb hl le_rfl

/-- The leaf: the first 16 bytes of the hash of `P | A | ends`. -/
theorem wotsLeafHash_eq (ends : List (List UInt8)) :
    wotsLeafHash r.pp r.e ends = (hashBytes (r.pp ++ leafAddr r ++ ends.flatten)).take 16 := by
  unfold wotsLeafHash th leafAddr
  rfl

variable [Host]

/-- **`b54`**: the leaf into X9 and X8, the fold's registers. -/
theorem stage54 (hp : Placed code r.k) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : At54 r ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b55Offset ∧
      r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data) ⟨m, r.pc b54Offset⟩ := by
  obtain ⟨hB, h24, hH⟩ := h
  have hwf := r.frame_wf hpre hB.1 (fun _ ↦ 0)
  refine blk r hp b54_in_code (List.cons_ne_nil _ _) run_b54 hwf (match_leaf hpre hB)
    fun st hm hpc ↦ ?_
  have hB1 := Base.of_match hpre hB hm hwf rfl rfl rfl (by decide) (by decide)
  set H := hashBytes (r.pp ++ leafAddr r ++ ends.flatten)
  have hl := length_hashBytes (r.pp ++ leafAddr r ++ ends.flatten)
  have h9 : wordBytes (st.data.regs.getXReg .X9) = H.take 8 :=
    wordBytes_of_load hm rfl (BytesAt.off_zero (by simpa using BytesAt.slice hH 0 8))
      (by rw [List.length_take, hl]; rfl)
  have h8 : wordBytes (st.data.regs.getXReg .X8) = (H.drop 8).take 8 :=
    wordBytes_of_load hm rfl (by have := BytesAt.slice hH 8 8; rwa [r.off_add] at this)
      (by rw [List.length_take, List.length_drop, hl]; rfl)
  refine .done _ ⟨by rw [hpc, b54_next], by decide, hB1.1, hB1.2.1, ?_, regIs_lit hm rfl,
    regIs_reg hm rfl h24, ?_, regIs_lit hm rfl, regIs_lit hm rfl, regIs_ptr hm rfl,
    regIs_ptr hm rfl, hB1.2.2.2⟩
  · rw [wotsLeafHash_eq, h9, h8, ← List.take_add]
  · exact (hm.regs .X25 _ rfl).trans (load_word hB.2.2.1)

end Leaf

/-- **The one-time leaf**: from the chain ends at `b48`, the machine reaches `b55` at level 0 with
the leaf, the hash of `P`, the leaf's address and the ends. -/
theorem leaf_spec [Host] : LeafSpec := by
  intro ends r hp hc hpre m h
  refine Eventually.bind (Leaf.stage48 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage49 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage50 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage51 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage52 hp hc hpre h) (at_pc fun m h ↦ ?_)
  refine Eventually.bind (Leaf.stage53 hp hc hpre h) (at_pc fun m h ↦ ?_)
  exact Leaf.stage54 hp hpre h

end

end NativeRustcArm.XmssVerifyProof
