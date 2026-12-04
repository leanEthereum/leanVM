/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB5

  **`B5Goal`** (labels 1437 to 1447): `what`'s free (`deallocate` of its `8 cap` bytes, `used -= size`), from the cut
  G7 to the cut G8.

  ## Main results

  * `b5_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Free

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

set_option rv_sym.heap true in
theorem b5_proof : B5Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k bR bI bW hH hk8 r M hG
  obtain ⟨hQF, hMk, hkq, h68, h70, h78, hKW, h60, h13, h13n, h23, h26, hHp⟩ := hG
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hae : X.env.alloc = AllocEnv.image := hH.1 ▸ hH.2.1.hae
  have hD : DeallocSpecTC X.env p L.deallocate.idx n := hH.1 ▸ hH.2.1.hD
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have h2 : r .x2 = X.sp := hQF.1.1.1
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, -, -, hlt, hend, hbuf, heb, hel, rfl⟩ := hKW
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (hel j (by omega) hj).2
  rw [at_add] at hcap hptr
  have hcap' : M.getMem (X.at_ 0x140) = BitVec.ofNat 64 cap := hcap
  have hptr' : M.getMem (X.at_ 0x148) = ptr := hptr
  rcases hbuf with ⟨hc0, -⟩ | ⟨hc0, b, rfl, hba, hbs⟩
  · have e0 : cap = 0 := by simp only [GenF.Layouts.K.byteSize] at hc0; omega
    subst e0
    exact absurd (h13.trans hcap') h13n
  obtain ⟨h, lv, hA, hperm, hfr, hhi⟩ := hHp
  rw [hfl, List.append_nil] at hperm
  have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
  obtain ⟨l', hd', -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  obtain ⟨i1, -⟩ := imgFacts hae
  have e8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [i1]; rfl
  have hgD := hD.site hae hb rfl hd' e8
  have hfh := free_hi hA.1 hb hd'
  have s28 : M.getMem (X.sp + 40#64) = BitVec.ofNat 64 X.env.alloc.heap + 8#64 := hQF.2.2.2.2.2.2.2.2.2.2.1
  have s38 : M.getMem (X.sp + 56#64) = BitVec.ofNat 64 X.env.alloc.heap := hQF.1.2.2.2.2.2.1.2.2.2.1
  have s60 : M.getMem (X.sp + 96#64) = ptr := h60.trans hptr'
  have r13 : r .x13 = BitVec.ofNat 64 cap := h13.trans hcap'
  have hSt : X.env.Static M := hQF.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hQF.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsl : X.env.stackLimit.toNat ≤ top.toNat := by omega
  have e3 : (BitVec.ofNat 64 cap <<< 3).toNat = GenF.Layouts.K.byteSize * cap := by
    simp only [GenF.Layouts.K.byteSize] at hend ⊢
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
    omega
  obtain ⟨m8, m18, m19, m20, m21, m22, m25⟩ := hMk
  have hR := And.intro h2 (And.intro r13 (And.intro m8 (And.intro m18 (And.intro m19 (And.intro m20
    (And.intro m21 (And.intro m22 (And.intro m25 (And.intro h23 h26)))))))))
  unfold AtV at hk8 ⊢
  rv_introT hR
  rv_symTH hp stop [296] with [hL] using [hgD]
  · exact ⟨hA⟩
  · show alignSize (BitVec.ofNat 64 cap <<< 3).toNat = b.size
    rw [hbs, e3]
  all_goals have e38 : m1.getMem (X.sp + 56#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (hret1_14 _ (step_at hH (o := 0x38) (by decide))).trans s38
  all_goals rw [e38]
  · exact used_win hwin hsl
  · exact used_al
  · exact used_win hwin hsl
  · exact used_al
  · exact used_code hwin hsl (hret1_19.trans hcode)
  have hF := free_frame (w := m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) - r1 .x11) hret1_14
  have hpf := perm_free hperm
  refine hk8 _ _ ⟨qf_keep hH hQF hF (fun c hc => hpf.symm.subset hc) (fun c hc => allocAt_block hA
      (hperm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hc))))
      (MachineState.code_setMem.trans hret1_19) (Tactic.rf_get_x2 ..),
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩, hkq, (hF _ (step_at hH (by decide))).trans h68,
    (hF _ (step_at hH (by decide))).trans h70, (hF _ (step_at hH (by decide))).trans h78, Tactic.rf_get_x23 ..,
    Tactic.rf_get_x26 .., ⟨_, lv.erase b, hret1_18.get, hpf,
      fun c hc => hfr c (List.mem_append_left _ hc), hfh.trans hhi⟩⟩

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b5_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b5_proof

end Rv64mc.ProofF.Whir.GluedEval
