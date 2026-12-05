/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsPre

  **Part B34 of `verify_bus_balance`, after the call** (wave B2), labels 3016 to 3033 and 3153 to 3155: from `Ac`,
  `tables[owner]` (3018, a panic at 3579 past the tables), `point[..log_rows]` (3021, a panic at 3492 past the point),
  then the loop's head at 3034 or, with `log_rows = 0`, `Pw` through 3153.

  ## Main results

  * `Vx.as_pre`: the run from `Ac`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsCall
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsLow
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Stubs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

/-- The frame words labels 3016 to 3033 write. -/
def Wq (c : Nat) : Prop := 0x180 ≤ c ∧ c < 0x200

instance : DecidablePred Wq := fun _ => by unfold Wq; infer_instance

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

-- one executor run: the checks, the two panics, the skip and the loop's entry
set_option maxHeartbeats 80000 in
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 3016 to 3033 and 3153 to 3155**: from `Ac` to the loop's head at 3034 or to `Pw`; the panics at 3579 and
3492 stop. -/
theorem Vx.as_pre (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hSI : AbortsH env p L.sliceIndexFail.idx 0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} :
    ∀ j live regs m bfm bfb b fj pr, Ac env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb
      fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m', Lh env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0
        fp1 k fs ts S j b fj pr 0 → Run p i Q ret top rest m0 6068 regs' m') →
      (∀ live' regs' m', Pw env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1
        k fs ts S j b fj pr → Run p i Q ret top rest m0 6312 regs' m') →
      Run p i Q ret top rest m0 6032 regs m := by
  intro j live regs m bfm bfb b fj pr h hkL hkP hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hC := h.core
  have hR : regs .x2 = top + 18446744073709550128#64 := hC.fr.sp.trans V.sp_eq
  have hk3 := h.model.2.1
  obtain ⟨w24, w32, w40, b24, b32, b40, hwin⟩ := Vx.bb_word V hC.fr.frame hw hk3 h.block
  have hx8 : regs .x8 = blocksPtr R0 m0 (GenF.Layouts.Layout.push + 24 * k) +
      BitVec.ofNat 64 (GenF.Layouts.BusBlock.byteSize * j) := by
    rw [h.bptr, hC.loop.words.2.2.2.2.1]
  obtain ⟨cap0, -, -, -, h2e8, hle0, hcap0, -⟩ := evec_point hC.rest.kept.point.1
  have e2e8 : m.getMem (spOf R0 + 744#64) = BitVec.ofNat 64 B.mid.pt.length := by
    rw [← h2e8, BitVec.add_assoc]; rfl
  have htl : l.tables.length < 2 ^ 64 := by have := (B31.Vx.b31_tables V).2; omega
  have hne : ∀ c, c < 0x5d0 → regs .x8 + 32#64 ≠ spOf R0 + BitVec.ofNat 64 c := fun c hc he => by
    have e := congrArg BitVec.toNat he
    have hb := Vx.bb_low V hk3 h.block (c := 32) (by norm_num)
    rw [← hx8] at hb
    rw [V.frame_toNat hc] at e
    omega
  have hmod := h.model.1
  have hlens := chkd_lens hmod.1
  have hfn := shp_blocksTo (l := l) (pt := B.mid.pt) (k := k) (sw := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1)
    (sb := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (S := S) (bl := sideBlocks l k)
    (shp_sidesTo hmod.2.2.2).1 (j + 1)
  have sc := shp_caps hfn (shp_capsTo l k (j + 1))
  obtain ⟨τ, g, hA, -, -⟩ := hC.allocator
  have hbf : ∀ x ∈ bfb, x ∈ live := fun x hx =>
    hC.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hx))
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6068, 6312, 6984, 7158] with [hL] using []
  all_goals subst hP
  · rw [hx8]; exact (hwin 40 (by norm_num) (by norm_num)).1
  · rw [hx8]; exact (hwin 40 (by norm_num) (by norm_num)).2
  · simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub] at hc
    rw [hC.sd.tables.2, hx8, w40, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl,
      Nat.mod_eq_of_lt b40] at hc
    exact stub3579 V hPB ⟨(Tactic.rf_get_x2 ..).trans V.sp_eq.symm, hC.fr.frame, hC.fr.saved⟩
      (blk_fail h.model h.block (.inr (.inr (.inr (.inl hc))))) hcd
  · rw [hx8]; exact (hwin 24 (by norm_num) (by norm_num)).1
  · rw [hx8]; exact (hwin 24 (by norm_num) (by norm_num)).2
  · simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub] at hc
    rw [e2e8, hx8, w24, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt b24] at hc
    exact stub3492 V hSI ⟨(Tactic.rf_get_x2 ..).trans V.sp_eq.symm, hC.fr.frame, hC.fr.saved⟩
      (blk_fail h.model h.block (.inr (.inr (.inr (.inr (.inl hc)))))) hcd
  · rw [hx8]; exact (hwin 32 (by norm_num) (by norm_num)).1
  · rw [hx8]; exact (hwin 32 (by norm_num) (by norm_num)).2
  · simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at hc hc_1 ⊢
    rw [MachineState.getMem_setMem_ne (hne 400 (by decide)), MachineState.getMem_setMem_ne (hne 392 (by decide))]
    rw [hC.sd.tables.2, hx8, w40, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl,
      Nat.mod_eq_of_lt b40] at hc_1
    rw [hx8, w24] at hc
    have hlr : b.logRows = 0 := by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b24] at this
    rw [hx8, w24, w32, w40]
    have hf2 : FrameW (fun x => StackW env (spOf R0) (fun _ => False) x ∨ FSb R0 Wq x) m
        ((m.setMem (spOf R0 + 392#64) (regs .x25)).setMem (spOf R0 + 400#64) (regs .x23)) := by
      iterate 2 refine FrameW.setMem ?_ (.inr (Vx.blk_fsw V (by decide) (by decide)))
      exact FrameW.refl _ _
    have ag : Agr R0 live Wq m _ := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _)
      (hf2.mono fun x hx => hx.elim (fun h => .inl (h.elim .inl False.elim)) .inr)
    refine hkP _ _ _ (pw_mk (R := regs) (Vx.core_keep V hC (Nat.le_refl _) hf2 (fun c h => .inl h) hk3
      (by rw [hlens.1]) (by rw [hlens.2.1]) sc.1 sc.2 hC.fr.sp rfl rfl)
      ⟨h.block, h.blk.2, h.model, h.early, h.sides_ok, h.blocks_ok, h.blk_owner, h.blk_side, h.blk_coords,
        by omega, by omega⟩ ⟨?_, ?_, ?_, ⟨form_keep h.form.1 (ag.hk (c := 0x520) (by decide) (by decide))
          (ag.blk hbf), ?_⟩⟩ (Tactic.rf_get_x2 ..)
      ⟨(Tactic.rf_get_x26 ..).trans hC.sd.alloc.1, (Tactic.rf_get_x27 ..).trans hC.sd.alloc.2⟩ ?_ ?_ ?_)
      (by simp only [MachineState.code_setMem]; exact hcd)
    all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq, Tactic.rf_get_x21,
      Tactic.rf_get_x22, Tactic.rf_get_x13, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x11]
    · exact h.blk.1
    · exact h.part
    · exact h.sel
    · exact h.form.2
    · rw [hlr, lowTo_zero, Model.limbs_one]; rfl
    · refine ⟨trivial, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt b40]
      omega
    · exact ⟨trivial, trivial⟩
  · simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at hc hc_1 hc_2 ⊢
    rw [MachineState.getMem_setMem_ne (hne 400 (by decide)), MachineState.getMem_setMem_ne (hne 392 (by decide))]
    rw [hC.sd.tables.2, hx8, w40, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl,
      Nat.mod_eq_of_lt b40] at hc_1
    rw [e2e8, hx8, w24, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b24,
      Nat.mod_eq_of_lt (show B.mid.pt.length < 2 ^ 64 by omega)] at hc_2
    rw [hx8, w24] at hc
    have hlr : b.logRows ≠ 0 := fun h0 => hc (by rw [h0])
    rw [hx8, w24, w32, w40]
    have hf5 : FrameW (fun x => StackW env (spOf R0) (fun _ => False) x ∨ FSb R0 Wq x) m
        (((((m.setMem (spOf R0 + 392#64) (regs .x25)).setMem (spOf R0 + 400#64) (regs .x23)).setMem
          (spOf R0 + 384#64) (BitVec.ofNat 64 b.owner)).setMem (spOf R0 + 440#64) (BitVec.ofNat 64 b.logRows)).setMem
          (spOf R0 + 432#64) (BitVec.ofNat 64 b.rows)) := by
      iterate 5 refine FrameW.setMem ?_ (.inr (Vx.blk_fsw V (by decide) (by decide)))
      exact FrameW.refl _ _
    have ag : Agr R0 live Wq m _ := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _)
      (hf5.mono fun x hx => hx.elim (fun h => .inl (h.elim .inl False.elim)) .inr)
    refine hkL _ _ _ ⟨⟨regs, Vx.core_keep V hC (Nat.le_refl _) hf5 (fun c h => .inl h) hk3
      (by rw [hlens.1]) (by rw [hlens.2.1]) sc.1 sc.2 hC.fr.sp rfl rfl⟩,
      ⟨h.block, h.blk.2, h.model, h.early, h.sides_ok, h.blocks_ok, h.blk_owner, h.blk_side, h.blk_coords,
        by omega, by omega⟩, ⟨?_, ?_, ?_, ⟨form_keep h.form.1 (ag.hk (c := 0x520) (by decide) (by decide))
          (ag.blk hbf), ?_⟩⟩, ⟨?_, ?_, ?_⟩, Tactic.rf_get_x2 .., ⟨Tactic.rf_get_x19 .., by omega⟩, ?_, ?_, ?_⟩
      (by simp only [MachineState.code_setMem]; exact hcd)
    all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq, Tactic.rf_get_x21,
      Tactic.rf_get_x23, Tactic.rf_get_x18, Tactic.rf_get_x12, Tactic.rf_get_x11, Nat.mul_zero, BitVec.add_zero]
    · exact h.blk.1
    · exact h.part
    · exact h.sel
    · exact h.form.2
    · rw [lowTo_zero, Model.limbs_one]; rfl
    · exact ⟨trivial, trivial⟩

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Bf.Vx.as_pre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.as_pre

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
