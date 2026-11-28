/-
  Rv64mc.Table.XorBlockScratch

  `xor_block` saves `s0` at `sp + 8` of its 16-byte frame before it reads the block, so `Spec.Hash.XorBlock`'s
  contract, whose precondition lets the block overlap the 16 bytes below the stack pointer, is false at the image:
  `xorBlock_spec_false`, a concrete run the kernel evaluates (`Isa.lrunReturns`, `Contract.not_of_lrun`) from
  `stackTop`, with the block at `stackTop - 8` and the state at `stackTop + 0x100`, from `scrambled` memory, which
  returns with lane `0` other than `Model.xorBlockRust`'s; `xorBlock_spec_false'` is the literal negation at the
  image. `XorBlock.specR` (`Spec.Hash.XorBlockR`) asks the block `Owned` too.

  ## Main results

  * `xorBlock_spec_false`, `xorBlock_spec_false'`
-/

import Rv64mc.Table.CopyScratch
import Rv64mc.Spec.Hash.Keccak
import Rv64mc.Proof.Hash.XorBlockLanes
import Rv64mc.Gen.Link.Verifier.Hash

namespace Rv64mc.Table.XorBlockScratch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Spec.Hash Rv64mc.Table.CopyScratch

/-- The state's address: above the stack pointer, apart from the block. -/
def stateA : Word := stackTop + 0x100#64

/-- The block's address: over the slot where `xor_block` saves `s0`. -/
def blockA : Word := stackTop - 8#64

/-- The entry memory. -/
noncomputable abbrev m0 : MachineState := entryM scrambled

/-- The state's lanes at entry. -/
noncomputable def ws0 : List Word := List.ofFn (n := 25) fun k => m0.getMem (stateA + BitVec.ofNat 64 (8 * k.val))

/-- The block's bytes at entry. -/
noncomputable def bs0 : List (BitVec 8) := List.ofFn (n := 136) fun k => m0.getByte (blockA + BitVec.ofNat 64 k.val)

theorem pre0 : XorBlock.Pre env ws0 bs0 (entryRegs stateA blockA 0#64) m0 := by
  refine ⟨by rw [ws0, List.length_ofFn], ⟨by simp only [ws0, List.length_ofFn]; decide, fun k hk => ?_⟩,
    ⟨.inr (by decide), by decide⟩, by rw [bs0, List.length_ofFn],
    ⟨by simp only [bs0, List.length_ofFn]; decide, fun k hk => ?_⟩,
    fun b hb k hk => ?_⟩
  · show m0.getMem (stateA + _) = _
    simp only [ws0, List.getElem_ofFn]
  · show m0.getByte (blockA + _) = _
    simp only [bs0, List.getElem_ofFn]
  · simp only [entryRegs, reduceCtorEq, ↓reduceIte, InRange, rate] at hb ⊢
    intro he
    have h1 := congrArg BitVec.toNat he
    rw [toNat_alignToDword] at h1
    have e1 : (blockA).toNat = stackTop.toNat - 8 := by decide
    have e2 : (stateA + BitVec.ofNat 64 (8 * k)).toNat = stackTop.toNat + 0x100 + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : stateA.toNat = stackTop.toNat + 0x100 := by decide
      have h2 : stackTop.toNat < 2 ^ 40 := by decide
      rw [h1]; omega
    omega

set_option maxRecDepth 100000 in
/-- **`Spec.Hash.XorBlock`'s contract is false at the image**: from `stackTop`, with the block over `xor_block`'s
    saved `s0`, it returns with lane `0` other than `Model.xorBlockRust`'s. -/
theorem xorBlock_spec_false {need : Nat} (hn : stackLimit.toNat + need ≤ stackTop.toNat) :
    ¬ Holds env (liftProg Gen.fns) Gen.Idx.Verifier.Hash.XorBlock need (XorBlock.Pre env ws0 bs0)
      (XorBlock.Post ws0 bs0) XorBlock.Out := by
  have hrun : Isa.lrunReturns (I := rvIsa) (Gen.Verifier.Hash.XorBlock.tmpl Gen.Verifier.Hash.XorBlock.link).body
      0x1000#64 stackTop 2000 (some 0, entryRegs stateA blockA 0#64, m0)
      (fun _ m' => m'.getMem stateA != (Model.xorBlockRust ws0 bs0).getD 0 0) = true := by
    decide +kernel
  obtain ⟨r', m', hr, hb⟩ := Isa.lrunReturns_spec hrun
  refine Isa.Contract.not_of_lrun Gen.Verifier.Hash.XorBlock.tmpl_eq (entry_pre hn _ pre0) hr
    fun ⟨_, _, _, h⟩ => bne_iff_ne.1 hb ?_
  have := h.2 0 (by rw [Proof.Hash.XorBlockLanes.length_xorBlockRust, ws0, List.length_ofFn]; decide)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by rw [Proof.Hash.XorBlockLanes.length_xorBlockRust, ws0, List.length_ofFn]; decide), Option.getD_some]
  simpa [entryRegs] using this

/-- `Spec.Hash.XorBlock.spec` is false at the image. -/
theorem xorBlock_spec_false' :
    ¬ Spec.Hash.XorBlock.spec Rv64mc.env (liftProg Gen.fns) Gen.Idx.Verifier.Hash.XorBlock
      Gen.Needs.Verifier.Hash.XorBlock :=
  fun h => xorBlock_spec_false (by decide) (h _ _)

end Rv64mc.Table.XorBlockScratch

/-- info: 'Rv64mc.Table.XorBlockScratch.xorBlock_spec_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.XorBlockScratch.xorBlock_spec_false

/-- info: 'Rv64mc.Table.XorBlockScratch.xorBlock_spec_false'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.XorBlockScratch.xorBlock_spec_false'
