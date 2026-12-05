/-
  Rv64mcFaithful.ProofF.Walk.P9Row

  **The `KECCAK` row read off the evaluations** (labels 841 to 858): at `C8x`, the evaluations' count `6` at
  `sp + 0x38`, their buffer at `sp + 0x30` in a heap block, row `5`'s point and values as slices (their lengths and
  pointers at `+ 0xf8` to `+ 0x118` of the buffer), each in a block in use where nonempty.

  ## Main results

  * `evec9`, `row9`
-/

import Rv64mcFaithful.ProofF.Walk.P9Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A `Vec<E>` in blocks in use**: its length word, its elements as a slice at its pointer, and (nonempty) the
pointer at the start of a block in use in the heap holding them. -/
theorem evec9 {M : MachineState} {a : Word} {es : List (Word × Word)} {bs lv : List Hole}
    (h : EVecAtH M a es bs) (hlv : ∀ b ∈ bs, b ∈ lv ∧ InHeapB V.env b) :
    M.getMem (a + 16#64) = BitVec.ofNat 64 es.length ∧ EListAtH M (M.getMem (a + 8#64)) es ∧
      (es ≠ [] → ∃ b ∈ lv, InHeapB V.env b ∧ b.addr = (M.getMem (a + 8#64)).toNat ∧
        (M.getMem (a + 8#64)).toNat + 16 * es.length ≤ b.addr + b.size) := by
  refine ⟨?_, elist9 h, fun hne => ?_⟩
  · obtain ⟨-, -, -, -, -, -, hl, -⟩ := h
    exact hl
  · unfold EVecAtH PVecAtH at h
    exact vecBlk5 h (by decide) hne hlv

/-- **Row `5` of the evaluations at `C8x`**: the count `6`, the buffer's pointer `P` at `sp + 0x30` (8-aligned,
in the heap with `288` bytes), the values' length at `P + 0x118`, the point's length at `P + 0x100`, both as
slices at the pointers at `P + 0xf8` and `P + 0x110`, each in a block in use where nonempty. -/
theorem row9 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hC : V.on Cut.C8x lv r M v k) :
    ∃ pv, v.evs[Model.opKeccakRust]? = some pv ∧ M.getMem (V.sp + 56#64) = 6#64 ∧
      ((M.getMem (V.sp + 48#64)).toNat % 8 = 0 ∧ V.env.alloc.bottom ≤ (M.getMem (V.sp + 48#64)).toNat ∧
        (M.getMem (V.sp + 48#64)).toNat + 288 ≤ V.env.alloc.top) ∧
      M.getMem (M.getMem (V.sp + 48#64) + 280#64) = BitVec.ofNat 64 pv.2.length ∧
      M.getMem (M.getMem (V.sp + 48#64) + 256#64) = BitVec.ofNat 64 pv.1.length ∧
      EListAtH M (M.getMem (M.getMem (V.sp + 48#64) + 248#64)) (pv.1.map Model.limbs) ∧
      EListAtH M (M.getMem (M.getMem (V.sp + 48#64) + 272#64)) (pv.2.map Model.limbs) ∧
      (pv.1 ≠ [] → ∃ b ∈ lv, InHeapB V.env b ∧ b.addr = (M.getMem (M.getMem (V.sp + 48#64) + 248#64)).toNat ∧
        (M.getMem (M.getMem (V.sp + 48#64) + 248#64)).toNat + 16 * pv.1.length ≤ b.addr + b.size) ∧
      (pv.2 ≠ [] → ∃ b ∈ lv, InHeapB V.env b ∧ b.addr = (M.getMem (M.getMem (V.sp + 48#64) + 272#64)).toNat ∧
        (M.getMem (M.getMem (V.sp + 48#64) + 272#64)).toNat + 16 * pv.2.length ≤ b.addr + b.size) := by
  have hlen := hC.model.c.evsLen
  obtain ⟨⟨cap, P, buf, ebs, -, hpw, -, hle, -, hpl, hbuf, hel, hE, hbE⟩, e30, e38, -⟩ := hC.md.evs
  have ea : ∀ (x : Word) (a b : Nat), x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) :=
    fun x a b => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  simp only [hO.sl_eq, GenF.Layouts.Vec.ptr, ea] at hpw e30 e38
  have hP : M.getMem (V.sp + 48#64) = P := e30.trans hpw
  rw [hlen] at e38
  have hE5 := hE 5 (by omega) (by omega)
  obtain ⟨b1, b2, hv1, hv2, heb⟩ := hE5
  simp only [GenF.Layouts.VecEVecE.f0, GenF.Layouts.VecEVecE.f1, ea] at hv1 hv2
  -- the blocks of row `5` are the evaluations', held at the cut
  have hown : ∀ b ∈ k.bE, b ∈ lv ∧ InHeapB V.env b := fun b hb =>
    ⟨heapAt_mem8 hC.heap (by simp [Cut.Bk.toM, hb]), (hC.heap.fresh b (by simp [Cut.Bk.toM, hb])).2⟩
  have h5 : ∀ b ∈ ebs[5]'(by omega), b ∈ lv ∧ InHeapB V.env b := fun b hb =>
    hown b (by rw [hbE]; exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩))
  obtain ⟨l1, el1, k1⟩ := evec9 hv1 fun b hb => h5 b (by rw [heb]; exact List.mem_append_left _ hb)
  obtain ⟨l2, el2, k2⟩ := evec9 hv2 fun b hb => h5 b (by rw [heb]; exact List.mem_append_right _ hb)
  simp only [ea, List.length_map] at l1 el1 k1 l2 el2 k2
  -- the buffer's block
  have hcap : 6 ≤ cap := by omega
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bB, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.VecEVecE.byteSize] at h0; omega
  have hiB := (hown bB (by rw [hbE]; simp)).2
  unfold InHeapB at hiB
  have hal := le_alignSize (GenF.Layouts.VecEVecE.byteSize * cap)
  simp only [GenF.Layouts.VecEVecE.byteSize] at hal hbs
  simp only [GenF.Layouts.VecEVecE.byteSize] at hpl
  rw [hP]
  refine ⟨_, List.getElem?_eq_getElem (by simp only [Model.opKeccakRust]; omega), e38,
    ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact l2
  · exact l1
  · exact el1
  · exact el2
  · intro hne
    simp only [Model.opKeccakRust] at hne ⊢
    exact k1 (by simpa using hne)
  · intro hne
    simp only [Model.opKeccakRust] at hne ⊢
    exact k2 (by simpa using hne)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.evec9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.evec9

/-- info: 'Rv64mc.ProofF.Walk.row9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.row9

end Rv64mc.ProofF.Walk
