/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrChEntry

  **The bytecode checks' `Err` exits of `verify_bus_balance`** (wave B2, part B28): the value's (3504 to 3510) and
  `Bytecode::evaluate`'s (2457 to 2460, then 3506 to 3510) from `KX`, the share's product's (2516 to 2532) from `K2`,
  each storing the `Err` into the slot, the last freeing the kernel, then the shared tail to `E62` at 2362.

  ## Main results

  * `Vx.ec_val`: from 3504
  * `Vx.ec_ev`: from 2457
  * `Vx.ec_sh`: from 2516
  * `Vx.b28_e62`: part B28 with its `Err` exits to `E62`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrChTail

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared.Contracts (eqKernelD eqKernelP EqKernelC DotC EMulC)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateC)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **Labels 3504 to 3510**: from `KX` (the value differs), the `Err` with `VerifierError` variant 13 in the slot,
then the shared tail to `E62` at 2362. -/
theorem ec_val {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} (h : KX env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC)
    (hk : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb B.mid.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 7008 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hwn : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hs := V.sp_toNat
  have G := h.g
  have e010 : top + 18446744073709550144#64 = spOf R0 + 0x10#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k010 : m.getMem (top + 18446744073709550144#64) = R0 .x10 := by
    rw [e010, G.agr.word (by decide : 0x10 < 0x5d0) (by unfold KW; omega)]; exact G.h.hd.res
  have hR : regs .x2 = top + 18446744073709550128#64 := G.fr.sp.trans V.sp_eq
  have h16 := V.al
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by omega
  have f010 : (top + 18446744073709550144#64).toNat = (spOf R0).toNat + 16 := by
    rw [e010, V.frame_toNat (by decide)]
  have n08 : R0 .x10 + 8#64 ≠ R0 .x10 := fun e => by have := congrArg BitVec.toNat e; omega
  have hsp : spentTo l bc 12 + eqKernelD 4 ≤ vbbP l bc := by
    have h14 := spentTo_le l bc (k := 14) (by decide)
    rw [spentTo_fourteen] at h14
    have e3 : eqKernelP 4 = eqKernelD 4 := by simp [eqKernelP]
    omega
  have G0 := kb_ek G (e := []) (by simp) hsp h.model h.x20
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
  rv_introT hR
  rv_symTH hp stop [7022] with [hL]
  all_goals subst hP
  all_goals rw [k010]
  all_goals try first
    | exact w0 | exact w8 | exact hwn.noCodeAt w8 (by decide)
    | exact (hwn.after (by simp only [MachineState.code_setMem])).noCodeAt w0 (by decide)
  refine V.ec_tail hDe hnDe (V.ek_res (V.ek_res G0 (x := R0 .x10 + 8#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) 13#64 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    (Tactic.rf_get_x20 ..)) (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
    _ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) rfl) ?_ hk ?_
  · simp only [SlotErr, ErrWordOk, GenF.Layouts.ResultBusResult.tagOffset, GenF.Layouts.ResultBusResult.Err.f0,
      GenF.Layouts.ResultBusResult.Err.tag, BitVec.add_zero, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne n08]
    decide
  · simp only [MachineState.code_setMem]; exact hcd

/-- **Labels 2457 to 2460, then 3506 to 3510**: from `KX` (`Bytecode::evaluate`'s `Err`, its word in `x11`), the
`Err` with that word in the slot, then the shared tail to `E62` at 2362. -/
theorem ec_ev {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} (h : KX env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC)
    (h11 : (regs .x11).toNat < errVariants)
    (hk : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb B.mid.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 4914 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hwn : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hs := V.sp_toNat
  have G := h.g
  have e010 : top + 18446744073709550144#64 = spOf R0 + 0x10#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k010 : m.getMem (top + 18446744073709550144#64) = R0 .x10 := by
    rw [e010, G.agr.word (by decide : 0x10 < 0x5d0) (by unfold KW; omega)]; exact G.h.hd.res
  have hR : regs .x2 = top + 18446744073709550128#64 := G.fr.sp.trans V.sp_eq
  have h16 := V.al
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by omega
  have f010 : (top + 18446744073709550144#64).toNat = (spOf R0).toNat + 16 := by
    rw [e010, V.frame_toNat (by decide)]
  have n08 : R0 .x10 + 8#64 ≠ R0 .x10 := fun e => by have := congrArg BitVec.toNat e; omega
  have hsp : spentTo l bc 12 + eqKernelD 4 ≤ vbbP l bc := by
    have h14 := spentTo_le l bc (k := 14) (by decide)
    rw [spentTo_fourteen] at h14
    have e3 : eqKernelP 4 = eqKernelD 4 := by simp [eqKernelP]
    omega
  have G0 := kb_ek G (e := []) (by simp) hsp h.model h.x20
  have w16 := V.res_win (x := R0 .x10 + 16#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal16 : (R0 .x10 + 16#64).toNat % 8 = 0 := by omega
  have n016 : R0 .x10 + 16#64 ≠ R0 .x10 := fun e => by have := congrArg BitVec.toNat e; omega
  have n816 : R0 .x10 + 8#64 ≠ R0 .x10 + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have nf8 : top + 18446744073709550144#64 ≠ R0 .x10 + 8#64 := fun e => by
    have := congrArg BitVec.toNat e
    have := V.res_off (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
    have hwt := V.win.top_le
    omega
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
  rv_introT hR
  rv_symTH hp stop [7022] with [hL]
  all_goals subst hP
  all_goals simp only [k010, MachineState.getMem_setMem_ne nf8]
  all_goals try first
    | exact w0 | exact w8 | exact w16 | exact hal | exact hal16 | exact hwn.noCodeAt w8 (by decide)
    | exact (hwn.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
    | exact (hwn.after (by simp only [MachineState.code_setMem])).noCodeAt w0 (by decide)
  refine V.ec_tail hDe hnDe (V.ek_res (V.ek_res (V.ek_res G0 (x := R0 .x10 + 8#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) _ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    (Tactic.rf_get_x20 ..)) (x := R0 .x10 + 16#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) _ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) rfl)
    (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
    _ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) rfl) ?_ hk ?_
  · simp only [SlotErr, ErrWordOk, GenF.Layouts.ResultBusResult.tagOffset, GenF.Layouts.ResultBusResult.Err.f0,
      GenF.Layouts.ResultBusResult.Err.tag, BitVec.add_zero, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne n08, MachineState.getMem_setMem_ne n816, true_and]
    exact h11
  · simp only [MachineState.code_setMem]; exact hcd

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2516 to 2532**: from `K2` (the share's product differs from the claim), the `Err` with `VerifierError`
variant 12 in the slot, the kernel freed (skipped at capacity `0`), then the shared tail to `E62` at 2362. -/
theorem ec_sh {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {kb : List Hole} {d : E}
    (h : K2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC kb d)
    (hcl : B.claim ≠ d * B.bv)
    (hk : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb B.mid.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 5032 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hwn : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hs := V.sp_toNat
  have h16 := V.al
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have K := h.k
  have G := K.g
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have n08 : R0 .x10 ≠ R0 .x10 + 8#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by omega
  have e010 : top + 18446744073709550144#64 = spOf R0 + 0x10#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k010 : m.getMem (top + 18446744073709550144#64) = R0 .x10 := by
    rw [e010, G.agr.word (by decide : 0x10 < 0x5d0) (by unfold KW; omega)]; exact G.h.hd.res
  have hsp : spentTo l bc 12 + eqKernelD 4 ≤ vbbP l bc := by
    have h14 := spentTo_le l bc (k := 14) (by decide)
    rw [spentTo_fourteen] at h14
    have e3 : eqKernelP 4 = eqKernelD 4 := by simp [eqKernelP]
    omega
  have hm : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t :=
    chk_err G.h.model G.h.pt_mem G.h.pt_bc G.h.mem_len (not_chkFail_share h.dot hcl)
    (by rw [when_on K.chk]; exact body_share h.dot hcl)
  have G0 := kb_ek G (e := kb) (List.Perm.refl _) hsp hm K.x20
  have G2 := V.ek_res (V.ek_res G0 (x := m.getMem (top + 18446744073709550144#64)) (by rw [k010])
    (by rw [k010]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) 18446744073709551615#64
    (regs' := regs) G.fr.sp rfl) (x := m.getMem (top + 18446744073709550144#64) + 8#64) (by rw [k010]; omega)
    (by rw [k010]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) 12#64 G.fr.sp rfl
  have hS2 : SlotErr R0 ((m.setMem (m.getMem (top + 18446744073709550144#64)) 18446744073709551615#64).setMem
      (m.getMem (top + 18446744073709550144#64) + 8#64) 12#64) := by
    simp only [SlotErr, ErrWordOk, GenF.Layouts.ResultBusResult.tagOffset, GenF.Layouts.ResultBusResult.Err.f0,
      GenF.Layouts.ResultBusResult.Err.tag, BitVec.add_zero, k010, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne n08]
    decide
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := G2.heap.budget
  obtain ⟨cK, pK, eK0, eK8, -, -, hc64, hkb, -⟩ := evec_point K.kern
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at eK8
  subst eK8
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 960#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x20 = 0xa0002008#64 ∧
      regs .x9 = m.getMem (spOf R0 + 968#64) := ⟨G.fr.sp.trans V.sp_eq, K.x20.trans hAW, h.x9⟩
  by_cases hz : cK = 0
  · subst hz
    have e0 : kb = [] := by rw [hkb]; simp [eBuf, vBuf]
    have G3 := G2.own (own' := bb ++ slB R0 mC) (by rw [e0]; exact List.Perm.refl _)
    have hz' : m.getMem (top + 18446744073709551088#64) = 0#64 := by rw [e3c0, eK0]
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [7022] with [hL, hz']
    all_goals subst hP
    · rw [k010]; exact w0
    · rw [k010]; exact hwn.noCodeAt w0 (by decide)
    · rw [k010]; exact w8
    · rw [k010]; exact (hwn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
    · exact V.ec_tail hDe hnDe (G3.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x20 ..).trans
        hR_2.symm)) hS2 hk (by simp only [MachineState.code_setMem]; exact hcd)
    · exact absurd hz' ‹_›
  · have eB : kb = [⟨(m.getMem (spOf R0 + 968#64)).toNat, alignSize (16 * cK)⟩] := by
      rw [hkb]; simp [eBuf, vBuf, hz]
    have G3 := G2.own (own' := ⟨(m.getMem (spOf R0 + 968#64)).toNat, alignSize (16 * cK)⟩ :: (bb ++ slB R0 mC))
      (by rw [eB]; exact List.Perm.refl _)
    have hb : (⟨(m.getMem (spOf R0 + 968#64)).toNat, alignSize (16 * cK)⟩ : Hole) ∈ live :=
      G3.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (m.getMem (spOf R0 + 960#64) <<< 4).toNat = 16 * cK := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * cK)
      dsimp only at c1 c2
      rw [eK0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]; omega
    have hz' : ¬ m.getMem (top + 18446744073709551088#64) = 0#64 := by
      rw [e3c0, eK0]; intro e; apply hz
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at this
      exact this
    have k150 : m.getMem (top + 18446744073709550464#64) = allocW env + 8#64 := by
      rw [e150, G.agr.word (by decide : 0x150 < 0x5d0) (by unfold KW; omega)]; exact G.h.hd.alloc.2
    have nf : ∀ y : Word, (R0 .x10).toNat ≤ y.toNat → y.toNat < (R0 .x10).toNat + 120 →
        top + 18446744073709550464#64 ≠ y := fun y h1 h2 e => by
      have := congrArg BitVec.toNat e
      rw [e150, V.frame_toNat (by decide)] at this
      have := V.res_off (x := y) h1 (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
      have hwt := V.win.top_le
      omega
    have k150' : ((m.setMem (m.getMem (top + 18446744073709550144#64)) 18446744073709551615#64).setMem
        (m.getMem (top + 18446744073709550144#64) + 8#64) 12#64).getMem (top + 18446744073709550464#64) =
        allocW env + 8#64 := by
      rw [MachineState.getMem_setMem_ne (by rw [k010]; exact nf _ (by omega) (by omega)),
        MachineState.getMem_setMem_ne (by rw [k010]; exact nf _ (by omega) (by omega)), k150]
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [7022] with [hL, hnDe, k150'] using [hgD]
    all_goals subst hP
    all_goals simp only [e3c0] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · rw [k010]; exact w0
    · rw [k010]; exact hwn.noCodeAt w0 (by decide)
    · rw [k010]; exact w8
    · rw [k010]; exact (hwn.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
    · exact absurd ‹_› hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static G3.fr.frame
    · exact AllocAtS.intro hA
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x13]; rw [hsh]
    · obtain ⟨G', hsl'⟩ := V.ek_free G3 hA hτg hτ hd hret1_14 (Nat.le_refl _) hAW.symm hret1_18
        ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x20 ..).trans hR_2.symm)
      exact V.ec_tail hDe hnDe G' (V.slotErr_keep hS2 hsl') hk
        (MachineState.code_setMem.trans (hret1_19.trans (by simp only [MachineState.code_setMem]; exact hcd)))

/-- **Part B28, labels 2415 to 2667, with its `Err` exits**: from `Bp`, to `Chkd` at 2668, or, where the checks
fail without a panic, to `E62` at 2362. -/
theorem b28_e62 {nK nD nM nDe nE : Nat} (hEK : EqKernelC env p L.eqKernel.idx nK) (hnK : 0x5d0 + nK ≤ need)
    (hD : DotC env p L.dot.idx nD) (hnD : 0x5d0 + nD ≤ need) (hM : EMulC env p L.mul.idx nM)
    (hnM : 0x5d0 + nM ≤ need) (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    (hEv : EvaluateC env p L.bytecode_Evaluate.idx nE) (hnE : 0x5d0 + nE ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bp env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb)
    (hk : ∀ live' regs' m', Chkd env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb →
      Run p i Q ret top rest m0 5336 regs' m')
    (he : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb B.mid.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 4830 regs m :=
  V.b28 hEK hnK hD hnD hM hnM hDe hnDe hEv hnE h hk (fun _ _ _ _ _ _ _ _ h2 hne => V.ec_sh hDe hnDe h2 hne he)
    (fun _ _ _ _ _ _ hx => V.ec_val hDe hnDe hx he) fun _ _ _ _ _ _ hx h11 => V.ec_ev hDe hnDe hx h11 he

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.ec_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.ec_val

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.ec_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.ec_ev

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.ec_sh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.ec_sh

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28_e62' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28_e62

end Rv64mc.ProofF.Bus.VerifyBusBalance
