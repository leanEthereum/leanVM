/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinNext

  **Part B24 of `verify_bus_balance`, its last run** (wave B2), labels 2185 to 2196 with 2206, 2207:
  from `N4`, `bytecode_final = next_scalar()` (`NextScalarC`): to `Fin` at 2208, or its `Err` copied into the slot
  and to `E66` at 2366.

  ## Main results

  * `Vx.memAt_eq`, `Vx.e66n_mk`: the `Err` exit
  * `q4b`: the run
  * `b24`: part B24, from `Mem` to `Fin`, `E66` or `E78`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinPush

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`memory` kept** where the frame's words and the blocks `bm`'s bytes are. -/
theorem memAt_eq {mem : List E} {bm : List Hole} {M M' : MachineState} (h : MemAt R0 M mem bm)
    (hfr : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < top.toNat → M'.getMem y = M.getMem y)
    (hb : ∀ e ∈ bm, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = M.getMem y) :
    MemAt R0 M' mem bm := by
  have hs := V.sp_toNat
  have f2f0 := V.frame_toNat (R0 := R0) (c := 0x2f0) (by decide)
  refine ⟨EVecAtH.move h.1 (fun o ho => ?_) (fun e he y k1 k2 => hb e he y k1 k2),
    (hfr _ (by rw [f2f0]; omega) (by rw [f2f0]; omega)).trans h.2⟩
  have ho' : o ≤ 16 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have := V.frame_toNat (R0 := R0) (c := 0x2f0 + o) (by omega)
  exact hfr _ (by omega) (by omega)

/-- **`E66` on `bytecode_final`'s `Err`** (labels 2192 to 2196, 2206, 2207): the slot's words copied into the
function's. -/
theorem e66n_mk {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState} {bm : List Hole} {mem : List E}
    {t1 t2 : Model.TState} {v : E} {regs1 regs' : Reg → Word} {M : MachineState}
    (hG : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M)
    (F : FrE env live0 R0 m0 regs1 M) (hM : MemAt R0 M mem bm)
    (H : HeapAt env live0 τ0 live M (own24 bL wb bp regsV ++ bm) (spentTo l bc 5))
    (hword : (M.getMem (spOf R0 + 0x3c8#64)).toNat < errVariants)
    (h0 : (Model.TM.nextScalars 2).run tm = some (mem, t1)) (h1 : Model.TM.nextScalar.run t1 = some (v, t2))
    (h2 : Model.TM.nextScalar.run t2 = none) (r2 : regs' .x2 = spOf R0)
    (r10 : regs' .x10 = (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
      (M.getMem (spOf R0 + 0x3c8#64))).setMem (R0 .x10 + 16#64) (M.getMem (spOf R0 + 0x3d0#64))).getMem
      (spOf R0 + 0x150#64))
    (r18 : regs' .x18 = regsV .x18) (r26 : regs' .x26 = regsV .x26) :
    E66 env l t live0 R0 m0 τ0 live regs' (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
      (M.getMem (spOf R0 + 0x3c8#64))).setMem (R0 .x10 + 16#64) (M.getMem (spOf R0 + 0x3d0#64))) bc bL wb w := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have f150 := V.frame_toNat (R0 := R0) (c := 0x150) (by decide)
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨h4, b4, f4⟩ := V.res_set (x := R0 .x10) (Nat.le_refl _)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
    18446744073709551615#64 H
  obtain ⟨h5, b5, f5⟩ := V.res_set (x := R0 .x10 + 8#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) (M.getMem (spOf R0 + 0x3c8#64)) h4
  obtain ⟨h6, b6, f6⟩ := V.res_set (x := R0 .x10 + 16#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) (M.getMem (spOf R0 + 0x3d0#64)) h5
  have F2 := V.frE_res (x := R0 .x10 + 16#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
    (M.getMem (spOf R0 + 0x3d0#64)) (V.frE_res (x := R0 .x10 + 8#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) (M.getMem (spOf R0 + 0x3c8#64))
    (V.frE_res (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
      18446744073709551615#64 F r2) r2) r2
  have hfr : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < top.toNat →
      (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
        (M.getMem (spOf R0 + 0x3c8#64))).setMem (R0 .x10 + 16#64) (M.getMem (spOf R0 + 0x3d0#64))).getMem y =
        M.getMem y := fun y k1 k2 => (f6 y k1 k2).trans ((f5 y k1 k2).trans (f4 y k1 k2))
  have hbd : ∀ e ∈ own24 bL wb bp regsV ++ bm, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64)
        (M.getMem (spOf R0 + 0x3c8#64))).setMem (R0 .x10 + 16#64) (M.getMem (spOf R0 + 0x3d0#64))).getMem y =
        M.getMem y := fun e he y k1 k2 => (b6 e he y k1 k2).trans ((b5 e he y k1 k2).trans (b4 e he y k1 k2))
  have hG2 := V.gh_eq hG (fun y k1 k2 => hfr y k1 (by omega)) fun e he => hbd e (List.mem_append_left _ he)
  have hM2 := V.memAt_eq hM hfr fun e he => hbd e (List.mem_append_right _ he)
  have hMm := hG.mem.model
  obtain ⟨hpl, -⟩ := mem_ptlen hMm
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  have hlb : l.logBytecode ≤ busDepth l := V.pre.2.2.2.2.2.2.2.1
  have n8 : R0 .x10 + 8#64 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have n0 : R0 .x10 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have n0' : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  refine V.e66_of hG2 F2 hM2 h6 ?_ ?_ ?_ r18 r26 (rest_n2 h0 h1 h2)
    fun hF => tail_n2 (vbb_tail hMm hF) (mem_ground0 hMm) (by omega) (by omega) h0 h1 h2
  · rw [MachineState.getMem_setMem_ne n0, MachineState.getMem_setMem_ne n0', MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]; exact hword
  · rw [r10, hfr _ (by rw [f150]; omega) (by rw [f150]; omega), show (0x150#64 : Word) = BitVec.ofNat 64 0x150 from rfl,
      hG.ks 0x150 (by decide)]
    exact hG.mem.hd.alloc.2

end Vx

set_option linter.unusedTactic false in
set_option maxHeartbeats 290000 in -- one executor run: the `next_scalar` call and its `Err` tail
/-- **Labels 2185 to 2196, 2206, 2207**: from `N4`, `bytecode_final = next_scalar()`; to `Fin` at 2208, or to
`E66` at 2366 on its `Err`. -/
theorem q4b (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hNS : NextScalarC env p L.nextScalar.idx nS) (hnS : 0x5d0 + nS ≤ need) {bL wb bp : List Hole}
    {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {bm : List Hole} {mem : List E} {t1 : Model.TState} {v : E} {t2 : Model.TState}
    (h : N4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem t1 v t2)
    (hk : ∀ regs' m' bf tf, Fin env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm
      ⟨w, b, ct, pt, tv, mem, v, bf⟩ tf → Run p i Q ret top rest m0 4416 regs' m')
    (hx : ∀ regs' m', E66 env l t live0 R0 m0 τ0 live regs' m' bc bL wb w → Run p i Q ret top rest m0 4732 regs' m') :
    Run p i Q ret top rest m0 4370 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hpre := V.pre.2.1.2.1
  have hg2 : Ground0 t2 := nextScalar_ground0 h.step
  have htp : TranscPre env (top + 18446744073709550128#64) (R0 .x12) t2 bs m :=
    ⟨h.transcript, hpre.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega),
      by rw [h.fr.proof]; exact hpre.2.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega), hpre.2.2.2⟩
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g3c0, a3c0⟩ := hdr_win V (c := 0x3c0) hnd hw (by decide) (by decide)
  obtain ⟨g3c8, a3c8⟩ := hdr_win V (c := 0x3c8) hnd hw (by decide) (by decide)
  obtain ⟨g3d0, a3d0⟩ := hdr_win V (c := 0x3d0) hnd hw (by decide) (by decide)
  obtain ⟨g150, a150⟩ := hdr_win V (c := 0x150) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g3c0 a3c0 g3c8 a3c8 g3d0 a3d0 g150 a150
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w16 := V.res_win (x := R0 .x10 + 16#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hal16 : (R0 .x10 + 16#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x11 = R0 .x12 ∧ regs .x25 = R0 .x10 :=
    ⟨h.fr.sp.trans V.sp_eq, h.x11, h.rg.x25.trans h.gh.mem.hd.res⟩
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  generalize hsr : R0 .x10 = sr at hR
  rv_introT hR
  rv_symTH hp stop [4416, 4732] with [hL, hnS] using [hNS t2 bs]
  all_goals subst hP hsr
  all_goals try first
    | with_reducible exact g3c0 | with_reducible exact a3c0 | with_reducible exact g3c8
    | with_reducible exact a3c8 | with_reducible exact g3d0 | with_reducible exact a3d0
    | with_reducible exact g150 | with_reducible exact a150 | with_reducible exact w0 | with_reducible exact w8
    | with_reducible exact w16 | with_reducible exact hal | with_reducible exact hal8 | with_reducible exact hal16
    | with_reducible exact (hw.after hret1_17).noCodeAt w0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt w8 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt w16 (by decide)
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static h.fr.frame
  · exact htp.1
  · exact htp.2.2.1
  · exact htp.2.2.2
  · have hr := hpre.2.2.1
    rw [hx2] at hr
    rw [h.fr.proof, e3c0]
    simp only [GenF.Layouts.ResultE.byteSize, GenF.Layouts.Proof.byteSize, ReadOk] at hr ⊢
    rw [f3c0]
    rcases hr with hr | ⟨-, hr | hr⟩ <;> omega
  · intro b hb
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hl0 _ (V.pre.2.1.1 b hb))
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
    refine Or.inl ?_
    rw [e, e3c0, f3c0]; omega
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.al; omega
  · intro fr st r' m' hS _
    exact absurd hS.2 (not_nextScalarFail hg2)
  all_goals
    have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    simp only [e3c0, e3c8, e3d0, e150] at hret1_14 hret1_16 hc ⊢
    have hf : FrameW (StackW env (spOf R0) fun a => ((spOf R0 + 0x3c0#64).toNat ≤ a.toNat ∧
        a.toNat < (spOf R0 + 0x3c0#64).toNat + GenF.Layouts.ResultE.byteSize) ∨
        ((R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize)) m m1 := by
      rw [← V.sp_eq] at hret1_14; exact hret1_14
    obtain ⟨G1, M1, H1⟩ := V.keep4 h.gh h.memory h.heap hf fun x hx => by
      rcases hx with h1 | (⟨h1, h2⟩ | h3)
      · exact .inl h1
      · rw [f3c0] at h1 h2; simp only [GenF.Layouts.ResultE.byteSize] at h2; exact .inr (.inl ⟨h1, by omega⟩)
      · exact .inr (.inr h3)
    have hf' : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) m m1 :=
      hf.mono fun x hx => by
        rcases hx with h1 | (⟨h1, h2⟩ | h3)
        · exact .inl h1
        · exact .inr (.inl (.inl ⟨h1, by simp only [GenF.Layouts.ResultE.byteSize,
            GenF.Layouts.ResultVecEE.byteSize] at h2 ⊢; omega⟩))
        · exact .inr (.inl (.inr h3))
    have F1 := V.frE_sc h.fr.toFrE hf' hl0 f3c0 (Nat.le_refl _) (regs' := regs) h.fr.sp
    rcases hns : StateT.run Model.TM.nextScalar t2 with _ | ⟨⟨bf, t3⟩⟩ <;> rw [hns] at hret1_16
  · have t0 : m1.getMem (spOf R0 + 960#64) = _ :=
      (congrArg (MachineState.getMem m1) (BitVec.add_zero _).symm).trans hret1_16.1.1
    rw [t0] at hc
    exact absurd hc (by decide)
  · obtain ⟨⟨-, r8, r16⟩, hT3, hpr⟩ := hret1_16
    simp only [Rv64mc.Layouts.E.c0, Rv64mc.Layouts.E.c1, Rv64mc.Layouts.ResultE.Ok.f0, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.add_zero] at r8 r16
    refine hk _ _ bf t3 (V.fin_mk G1 (V.fr_sc h.fr hf' hl0 f3c0 (Nat.le_refl _)
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) hpr) M1 H1 hT3 h.model h.step hns
      ⟨(Tactic.rf_get_x18 ..).trans h.rg.x18, (Tactic.rf_get_x19 ..).trans h.rg.x19,
        (Tactic.rf_get_x20 ..).trans h.rg.x20, (Tactic.rf_get_x21 ..).trans h.rg.x21,
        (Tactic.rf_get_x22 ..).trans h.rg.x22, (Tactic.rf_get_x24 ..).trans h.rg.x24,
        (Tactic.rf_get_x25 ..).trans h.gh.mem.hd.res.symm, (Tactic.rf_get_x26 ..).trans h.rg.x26,
        (Tactic.rf_get_x27 ..).trans h.rg.x27⟩ (by rw [Tactic.rf_get_x23, Tactic.rf_get_x8]; exact h.mv)
      (by rw [Tactic.rf_get_x12, Tactic.rf_get_x11, r8, r16])) (hret1_17.trans hcd)
  · obtain ⟨-, hword, -⟩ := hret1_16
    unfold ErrWordOk at hword
    simp only [BitVec.add_assoc] at hword
    exact hx _ _ (V.e66n_mk G1 F1 M1 H1 hword h.model h.step hns ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x10 ..) ((Tactic.rf_get_x18 ..).trans h.rg.x18) ((Tactic.rf_get_x26 ..).trans h.rg.x26))
      (by simp only [MachineState.code_setMem, hret1_17]; exact hcd)
  · have t0 : m1.getMem (spOf R0 + 960#64) = _ :=
      (congrArg (MachineState.getMem m1) (BitVec.add_zero _).symm).trans hret1_16.1.1
    exact absurd (t0.trans (by decide)) hc

/-- **Part B24** (labels 2121 to 2208, with the `Err` tails 2192 to 2207): from `Mem`, `next_scalars(2)`, then
`memory_final` and `bytecode_final` read by `next_scalar`; to `Fin` at 2208, or to `E66` (2366) or `E78` (2378) on an
`Err`. -/
theorem b24 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nN nD nS : Nat}
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hS : NextScalarC env p L.nextScalar.idx nS) (hnS : 0x5d0 + nS ≤ need) {bL wb bp : List Hole} {w : List E}
    {b ct : E} {pt tv : List E} {tm : Model.TState}
    (h : Mem env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm)
    (hk : ∀ live' regs' m' bm mem v bf tf, Fin env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm
      ⟨w, b, ct, pt, tv, mem, v, bf⟩ tf → Run p i Q ret top rest m0 4416 regs' m')
    (hx66 : ∀ live' regs' m', E66 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4732 regs' m')
    (hx78 : ∀ live' regs' m', E78 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4756 regs' m') :
    Run p i Q ret top rest m0 4242 regs m :=
  q1 V hNS hnN h (fun _ _ _ _ _ _ h1 => q2 V h1 (fun _ _ _ h2 => q3 V hD hnD h2 fun _ _ h3 => q4a V h3
    fun _ _ _ h4 => q4b V hS hnS h4 (fun _ _ _ _ h5 => hk _ _ _ _ _ _ _ _ h5) (hx66 _)) (hx66 _)) hx78

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b24
