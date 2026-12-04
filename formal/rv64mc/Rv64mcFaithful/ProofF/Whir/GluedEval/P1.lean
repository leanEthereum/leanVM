/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.P1

  **`I1Goal`** (labels 190 to 317): the inner loop's head G5 to the cut I1.

  ## Main results

  * `g5_loads`, `i1_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word}

/-- **The coordinate's words at G5**: `what[j]` at its cursor, `x[j]`'s limbs below and at the point's, each
8-aligned and in a window. -/
theorem g5_loads (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k j : Nat} {bR bI bW : List Hole} {r : Reg → Word} {M : MachineState}
    (hI : IF X ml qs qw s k j bR bI bW r M) :
    let A := M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j)
    let B := X.regs .x12 + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * j)
    A.toNat % 8 = 0 ∧ 0x10000000 ≤ A.toNat ∧ A.toNat + 8 ≤ X.env.alloc.top ∧
      M.getMem A = (itOf s X.x qw qs k j).w ∧
      (B + 18446744073709551608#64).toNat = B.toNat - 8 ∧ B.toNat % 8 = 0 ∧ 8 ≤ B.toNat ∧
      inWindow (B + 18446744073709551608#64) 16 = true ∧
      ((B + 18446744073709551608#64).toNat + 16 ≤ X.env.stackLimit.toNat ∨ top.toNat ≤ B.toNat - 8) ∧
      M.getMem (B + 18446744073709551608#64) = (itOf s X.x qw qs k j).c0 ∧
      M.getMem B = (itOf s X.x qw qs k j).c1 := by
  intro A B
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hwf := hH.wf
  unfold WinFacts at hwf
  obtain ⟨⟨⟨hFr, hWt, hg, hml, hnew, hSl, hSub, h128, h8⟩, hMks⟩, hkq, hj, h68, h70, h78, hKW, h60, h88, hHp⟩ := hI
  obtain ⟨h, lv, hA, hlv, hown, hhi⟩ := hHp
  -- `what[j]`
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hw, hb, hlen, he, hbs⟩ := hKW
  have hjw : j < (whatK s qs k).length := by omega
  rw [List.length_map] at hle hlen
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · simp only [GenF.Layouts.K.byteSize] at h0; omega
  have hbm : b ∈ bW := by rw [hbs]; exact List.mem_append_left _ (List.mem_singleton_self b)
  have hbl := allocAt_block hA (hlv.symm.subset (List.mem_append_left _ (List.mem_append_right _ hbm)))
  have hal := le_alignSize (GenF.Layouts.K.byteSize * cap)
  have hpe : M.getMem (X.at_ 0x60) = ptr := by rw [h60, ← hp, at_add]; rfl
  have hAn : A.toNat = ptr.toNat + 8 * j := by
    simp only [A, hpe, GenF.Layouts.K.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat, h64]
    simp only [GenF.Layouts.K.byteSize] at hal hbsz; omega
  refine ⟨by rw [hAn]; omega, by rw [hAn]; omega, by
    rw [hAn]; simp only [GenF.Layouts.K.byteSize] at hal hbsz; omega, ?_, ?_⟩
  · have := (he j (by rw [List.length_map]; exact hjw) (by omega)).1
    simp only [A, hpe]
    rw [this, List.getElem_map]
    simp only [itOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw, Option.getD_some]
  -- `x[j]`
  obtain ⟨-, -, -, -, -, ⟨-, -, hne⟩, -, -, -⟩ := hH.pre
  obtain ⟨-, hX⟩ := hWt
  have hjx : j < X.x.length := by omega
  rcases hne with h0 | ⟨hx8, hxw, hxs⟩
  · rw [h0] at hjx; simp at hjx
  obtain ⟨hxl, hxe⟩ := hX
  have hxw' := inWindow_iff.1 hxw
  simp only [GenF.Layouts.E.byteSize, List.length_map] at hxw' hxs hxl
  rw [hH.x2] at hxs
  have hBn : B.toNat = (X.regs .x12).toNat + 8 + 16 * j := by
    simp only [B, GenF.Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  have hB8 : (B + 18446744073709551608#64).toNat = B.toNat - 8 := Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have ev := hxe j (by rw [List.length_map]; exact hjx)
  simp only [EAtH, List.getElem_map, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at ev
  have e0 : B + 18446744073709551608#64 = X.regs .x12 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq; rw [hB8, hBn]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  have e1 : B = X.regs .x12 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq; rw [hBn]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  have hxj : X.x.getD j 0 = X.x[j] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx, Option.getD_some]
  refine ⟨hB8, by rw [hBn]; omega, by omega, by rw [inWindow_iff, hB8, hBn]; omega,
    by rw [hB8, hBn]; omega, ?_, ?_⟩
  · rw [e0, ev.1]; simp only [itOf, hxj]
  · rw [e1, ev.2]; simp only [itOf, hxj]

set_option maxHeartbeats 600000 in -- one symbolic run over the stretch, closed with its term identities
set_option rv_sym.heap true in
theorem i1_proof : I1Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k j bR bI bW hH hk r M hG
  obtain ⟨hIF, hMk, h11, h12, h23, h26⟩ := hG
  obtain ⟨hA8, hAlo, hAhi, hwv, hB8, hB8', hBlo, hBw, hBs, hc0, hc1⟩ := g5_loads hH hIF
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hcode : M.code = X.m.code := hIF.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 : r .x2 = X.sp := hIF.1.1.1.1
  obtain ⟨-, -, -, -, -, -, q108, q100, q80, -⟩ := hIF.1.2
  have q100' : M.getMem (X.sp + 256#64) = 0x000000000000ff00#64 := q100
  have q108' : M.getMem (X.sp + 264#64) = 0x3333333333333333#64 := q108
  have q80' : M.getMem (X.sp + 128#64) = 0x0000000055555555#64 := q80
  clear q100 q108 q80
  have hp0 : (Model.limbs (prodJ s X.x qw qs k j)).1 = (itOf s X.x qw qs k j).p0 := rfl
  have hp1 : (Model.limbs (prodJ s X.x qw qs k j)).2 = (itOf s X.x qw qs k j).p1 := rfl
  rw [hp0] at h23
  rw [hp1] at h26
  generalize hAe : M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j) = A at *
  generalize hBe : X.regs .x12 + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * j) = B at *
  generalize ht : itOf s X.x qw qs k j = t at *
  obtain ⟨m8, m18, m19, m20, m21, m22, m25⟩ := hMk
  have hR := And.intro h2 (And.intro m8 (And.intro m18 (And.intro m19 (And.intro m20 (And.intro m21
    (And.intro m22 (And.intro m25 (And.intro h11 (And.intro h12 (And.intro h23 h26))))))))))
  unfold AtV at hk ⊢
  rv_introT hR
  rv_symTH hp stop [396]
  · have := inWindow_iff.1 hBw; rw [inWindow_iff, hB8]; rw [hB8] at this; omega
  · have := inWindow_iff.1 hBw; rw [inWindow_iff]; rw [hB8] at this; omega
  refine total_upd .x29 (v := t.w) (by rv_mem; exact hwv) ?_
  refine total_upd .x14 (v := t.c0) (by rv_mem; exact hc0) ?_
  refine total_upd .x5 (v := t.c1) (by rv_mem; exact hc1) ?_
  refine total_upd .x28 (v := t.k) (by rv_mem; rw [hwv]; rfl) ?_
  rv_symTH hp stop [412]
  refine total_upd .x13 (v := cls t.c0 0) (by rv_mem; rw [cls, classMask_0]) ?_
  refine total_upd .x30 (v := cls t.c0 1) (by rv_mem; rw [cls, classMask_1]) ?_
  refine total_upd .x12 (v := cls t.c0 2) (by rv_mem; rw [cls, classMask_2]) ?_
  refine total_upd .x1 (v := cls t.c0 3) (by rv_mem; rw [cls, classMask_3]) ?_
  refine total_upd .x16 (v := cls t.k 0) (by rv_mem; rw [cls, classMask_0]) ?_
  refine total_upd .x15 (v := cls t.k 1) (by rv_mem; rw [It.k, cls_k1]) ?_
  refine total_upd .x17 (v := cls t.k 2) (by rv_mem; rw [It.k, cls_k2]) ?_
  refine total_upd .x6 (v := cls t.k 3) (by rv_mem; rw [It.k, cls_k3]) ?_
  rv_symTH hp stop [548]
  refine total_upd .x15 (v := 0x5555555555555555#64) (by rv_mem; rw [q80']; rfl) ?_
  refine total_upd .x13 (v := sw2 t.c0) (by
    rv_mem; simp only [q100', q108']; simp only [sw2, sw4, swapBits, bswap]) ?_
  refine total_upd .x30 (v := sw2 t.c0 >>> 1) (by
    rv_mem; simp only [q100', q108']; simp only [sw2, sw4, swapBits, bswap]) ?_
  rv_symTH hp stop [636]
  subst ht
  refine hk _ _ ⟨ic_of_if hH hIF ?_ ?_ ?_ ?_ ?_, ?_⟩
  · repeat' (first | exact FrameW.refl _ _ | refine FrameW.setMem ?_ ?_)
    all_goals (unfold SW; rw [hH.sp_add_toNat (by norm_num)]; omega)
  · simp only [MachineState.code_setMem]
  · rv_mem; rfl
  · simp only [Ctx.at_]; rv_mem; exact hAe.symm
  · simp only [Ctx.at_]; rv_mem; exact hBe.symm
  dsimp only
  simp only [Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_mem
  · rfl
  · rfl
  · rfl
  · ac_rfl
  · exact rev_sw2 _
  · rfl
  · rfl
  · rfl
  · rfl
  · gz
  · simp only [q100', q108']; grev (itOf s X.x qw qs k j).k
  · gz
  · gz
  · gz
  · rfl
  · rfl
  · rfl

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.i1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.i1_proof

end Rv64mc.ProofF.Whir.GluedEval
