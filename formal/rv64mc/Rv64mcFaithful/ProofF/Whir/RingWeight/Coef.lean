/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Coef

  **The weight's coefficients**, read by the coefficient loop's heads (P0, P7) and the empty point's loop (PL):
  their buffer at `cp` lies in blocks in use the call does not own, so no write of the call reaches it, and it lies
  in the heap, 8-aligned.

  ## Main results

  * `coef_vec`, `coef_win`, `coef_val`
  * `passes_succ`, `pass_nil`, `limbs_add`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir

variable {X : Ctx} {need : Nat} {ret top : Word}

/-- The coefficients' `Vec` at the entry, owning blocks in use in the heap. -/
theorem coef_vec (hE : Entry X need ret top) : ∃ bc, EVecAtH X.m (X.regs .x10 + BitVec.ofNat 64
    GenF.Layouts.RingWeight.coefficients) (X.w.coefficients.map Model.limbs) bc ∧
    ∀ b ∈ bc, b ∈ X.live ∧ InHeapB X.env b := by
  obtain ⟨⟨-, -, ⟨bs, ⟨bp, bc, rfl, -, hc⟩, hb⟩, -⟩, -⟩ := entry_pre hE
  exact ⟨bc, hc, fun b h => hb b (List.mem_append_right _ h)⟩

/-- **The coefficients' bytes**: in the heap, 8-aligned, outside the call's write set. -/
theorem coef_win (hE : Entry X need ret top) (hn : 0 < X.nc) :
    X.env.alloc.bottom ≤ X.cp.toNat ∧ X.cp.toNat + 16 * X.nc ≤ X.env.alloc.top ∧ X.cp.toNat % 8 = 0 ∧
      ∀ a : Word, X.cp.toNat ≤ a.toNat → a.toNat < X.cp.toNat + 16 * X.nc → ¬ X.Wr a := by
  obtain ⟨bc, ⟨cap, ptr, buf, ebs, -, hptr, -, hlc, -, -, hB, -, -, rfl⟩, hb⟩ := coef_vec hE
  have hcp : X.cp = ptr := by
    rw [← hptr, Ctx.cp, BitVec.ofNat_add, BitVec.add_assoc]
  rw [hcp]
  simp only [List.length_map] at hlc
  unfold Ctx.nc at *
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  obtain ⟨hbl, ⟨hb1, hb2, hb3⟩⟩ := hb b (by simp)
  have hle := le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hle hs
  have hwf := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  refine ⟨by omega, by omega, by omega, fun a h1 h2 hw => ?_⟩
  rcases hw with ⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩
  · omega
  · exact hw
  · obtain ⟨-, -, hok3, -⟩ := hok
    omega
  · exact hw ⟨b, hbl, List.not_mem_nil, by unfold Hole.Mem Hole.stop; omega⟩

/-- **Coefficient `k`**, at `cp + 16 k`, kept since the entry. -/
theorem coef_val (hE : Entry X need ret top) {M : MachineState} (hf : FrameW X.Wr X.m M) {k : Nat}
    (hk : k < X.nc) :
    EAtH M (X.cp + BitVec.ofNat 64 (16 * k)) (Model.limbs (X.w.coefficients.getD k 0)) := by
  obtain ⟨hb, ht, -, hW⟩ := coef_win hE (by omega)
  have hly := X.env.layout
  have hsl := X.env.staticLo.isLt
  obtain ⟨bc, ⟨cap, ptr, buf, ebs, -, hptr, -, hlc, -, hlt, -, hel, he, -⟩, -⟩ := coef_vec hE
  have hcp : X.cp = ptr := by
    rw [← hptr, Ctx.cp, BitVec.ofNat_add, BitVec.add_assoc]
  simp only [List.length_map] at hlc hel
  unfold Ctx.nc at hk hW ht
  have e := (he k (by simpa using hk) (by omega)).1
  simp only [List.getElem_map, GenF.Layouts.E.byteSize] at e
  rw [← hcp] at e
  have hg : X.w.coefficients.getD k 0 = X.w.coefficients[k] := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hg]
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e ⊢
  have a0 : (X.cp + BitVec.ofNat 64 (16 * k)).toNat = X.cp.toNat + 16 * k := toNat_add_ofNat (by omega)
  have a00 : (X.cp + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = X.cp.toNat + 16 * k := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, a0]
  have a8 : (X.cp + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = X.cp.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), a0]
  exact ⟨(hf _ (hW _ (by omega) (by omega))).trans e.1, (hf _ (hW _ (by omega) (by omega))).trans e.2⟩

/-- **One more pass**: coefficient `k`'s. -/
theorem passes_succ (X : Ctx) {k : Nat} (hk : k < X.nc) :
    X.passes (k + 1) = Model.ringWeightPass X.x (X.passes k) (X.w.coefficients.getD k 0) := by
  unfold Ctx.passes
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- A pass over the empty point adds the coefficient. -/
theorem pass_nil (a : E × List E) (c : E) : Model.ringWeightPass [] a c = (a.1 + c, a.2) := by
  obtain ⟨t, vs⟩ := a
  cases vs <;> rfl

/-- A sum's limbs. -/
theorem limbs_add (a b : E) :
    Model.limbs (a + b) = ((Model.limbs a).1 ^^^ (Model.limbs b).1, (Model.limbs a).2 ^^^ (Model.limbs b).2) := by
  rw [← Model.eAdd_eq]; rfl

end Rv64mc.ProofF.Whir.RingWeight
