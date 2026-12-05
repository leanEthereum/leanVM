/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartEval

  **Labels 2447 to 2452 of `verify_bus_balance`** (wave B2, part B28): from `K3`, `Bytecode::evaluate(bytecode,
  bytecode_point)` (`EvaluateC`) into the callees' slot at `sp + 0x3c0`, to `K4` at 2453; its stop is the function's
  (a Model panic, or no room: its peak is part 13).

  ## Main definitions

  * `K4`: `K3` with `evaluate`'s result at `sp + 0x3c0`

  ## Main results

  * `spentTo_fourteen`, `bpoint_length`: part 14 of `vbbParts` and `bytecode_point`'s length
  * `Vx.bc_at`: the bytecode the entry gave, in a memory keeping `Fr`'s frame
  * `Vx.b28_eval`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartFree
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartBc

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (eqKernelD eqKernelP)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateC EvaluateFail evaluateP)
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH)

/-- **Part 14 of `vbbParts`**: `Bytecode::evaluate`'s peak at `bytecode_point`'s length. -/
theorem spentTo_fourteen (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 14 = spentTo l bc 12 + eqKernelP 4 + evaluateP bc (l.logBytecode + 4) := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

/-- **`bytecode_point`'s length**: `log_bytecode` coordinates of the point and the slot's four. -/
theorem bpoint_length {l : Model.LayoutRust} {t : Model.TState} {B : Bcv} {tb : Model.TState}
    (h : (bvRun l).run t = some (B, tb)) (hpb : ¬ B.mid.pt.length < l.logBytecode) :
    (B.bpoint l).length = l.logBytecode + 4 := by
  obtain ⟨-, hsl, -, -⟩ := bv_lens h
  simp only [Bcv.bpoint, List.length_append, List.length_take, hsl]
  omega

/-- **`K4`, label 2453**: `K3`, `Bytecode::evaluate`'s result at `sp + 0x3c0` without its panic, an `Err`'s word a
`VerifierError` variant. -/
structure K4 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) (liveC : List Hole)
    (regsC : Reg → Word) (mC : MachineState) (d : E) : Prop where
  k : K3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC d
  eval : ¬ EvaluateFail bc (V.bpoint l)
  res : Spec.Transcript.ResultEAt m (spOf R0 + 0x3c0#64) (Model.evaluateRust bc (V.bpoint l))
  err : Model.evaluateRust bc (V.bpoint l) = none → ErrWordOk m (spOf R0 + 0x3c0#64 + 8#64)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The bytecode the entry gave** (`BytecodeAtH` at the layout's `bytecode` word), in a memory keeping `Fr`'s
frame: its header is kept and apart from the slot and the transcript, its blocks the entry's. -/
theorem bc_at {M : MachineState} (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M) :
    BytecodeAtH M (bcAddr m0 (R0 .x11)) bc bbs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbc, -, hrd, hk, hbb, -, -, ha1, ha2, hap⟩ := V.pre
  obtain ⟨g, hA, -⟩ := V.heap
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have := V.win.heapEnd_le
  have hend : (bcAddr m0 (R0 .x11)).toNat + 64 ≤ 0xc0000000 := by
    rcases hrd.2 with h' | ⟨b, hb, h1, h2⟩
    · exact h'.2
    · obtain ⟨-, c2, -⟩ := allocAt_block hA hb
      simp only [GenF.Layouts.Bytecode.byteSize] at h2
      omega
  refine bytecodeAtH_congr hbc hrd.1 (by omega) (fun y h1 h2 => h y (kept_vw hk ha1 ha2 h1 h2)) fun b hb => ?_
  obtain ⟨hbl, h8⟩ := hbb b hb
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  obtain ⟨hb1, hb2⟩ := hap b (List.mem_append_right _ hb)
  have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
  unfold Apart at hb1 hb2
  rw [e] at hb1 hb2
  refine ⟨h8, by omega, fun x h1 h2 => h x fun hv => ?_⟩
  rcases hv with ⟨h3, -⟩ | ⟨h3, h4⟩ | ⟨-, -, h3⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · omega
  · omega
  · exact h3 b hbl ⟨h1, h2⟩
  · omega
  · omega

/-- **Labels 2447 to 2452**: from `K3`, `Bytecode::evaluate(bytecode, bytecode_point)` into `sp + 0x3c0` (its stop is
the function's: a Model panic of the checks, or no room within part 13); to `K4` at 2453. -/
theorem b28_eval {nE : Nat} (hEv : EvaluateC env p L.bytecode_Evaluate.idx nE) (hnE : 0x5d0 + nE ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {d : E}
    (h : K3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC d)
    (hk : ∀ live' regs' m', K4 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC d →
      Run p i Q ret top rest m0 4906 regs' m') :
    Run p i Q ret top rest m0 4894 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hw : WindowsH env top m := V.win.after hcd
  have G := h.g
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := G.heap.budget
  have hR0 := kb_rest G fun b hb => hb
  have hbl := bpoint_length G.h.model G.h.pt_bc
  -- `bytecode_point`'s slice
  obtain ⟨cB, pB, -, eB8, eB16, hBle, -, hbb, hBE⟩ := evec_point hR0.bpoint.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at eB8 eB16
  subst eB8
  have hBB : BufLive live (m.getMem (spOf R0 + 856#64)) (B.bpoint l).length cB := by
    rcases Nat.eq_zero_or_pos cB with h0 | h0
    · exact .inl ⟨h0, by omega⟩
    have hc0 : cB ≠ 0 := by omega
    have hin : ∀ b ∈ eBuf (m.getMem (spOf R0 + 856#64)) cB, b ∈ live := fun b hb' =>
      G.heap.perm.symm.subset (List.mem_append_left _ (by
        simp only [bpOwn, List.mem_append]; exact .inr (hbb ▸ hb')))
    have hmem : (⟨(m.getMem (spOf R0 + 856#64)).toNat, alignSize (16 * cB)⟩ : Hole) ∈
        eBuf (m.getMem (spOf R0 + 856#64)) cB := by simp [eBuf, vBuf, hc0]
    exact .inr ⟨hin, hBle, (allocAt_block hA (hin _ hmem)).2.2⟩
  have hSB := V.buf_slice hA hBB hBE hw
  -- the bytecode
  have hla : regs .x21 = R0 .x11 := G.x21.trans G.h.hd.la
  have hbcw : m.getMem (R0 .x11 + 144#64) = bcAddr m0 (R0 .x11) := V.lay_word G.fr.frame (c := 144) (by decide)
  have gbc := V.lay_win (c := 144) (by decide) (by decide)
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 960#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e358 : top + 18446744073709550984#64 = spOf R0 + 856#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e360 : top + 18446744073709550992#64 = spOf R0 + 864#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlen, hrd, -, hbbs, -⟩ := V.pre
  have hx2 := V.x2
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => G.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hP14 : spentTo l bc 12 + eqKernelD 4 + evaluateP bc (B.bpoint l).length ≤ vbbP l bc := by
    have e1 := spentTo_fourteen l bc
    have e2 := spentTo_le l bc (k := 14) (by decide)
    have e3 : eqKernelP 4 = eqKernelD 4 := by simp [eqKernelP]
    rw [hbl]; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x21 = R0 .x11 := ⟨G.fr.sp.trans V.sp_eq, hla⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4906] with [hL, hnE] using [hEv bc bbs (B.bpoint l) live [] τ]
  all_goals subst hP
  all_goals simp only [e3c0, e358, e360, hbcw] at *
  · exact gbc.1
  · rw [hspc]; have := V.stk; omega
  · exact V.static G.fr.frame
  · refine .inl ⟨by rw [hspc, f3c0]; omega, by rw [f3c0]; simp only [GenF.Layouts.ResultE.byteSize]; omega⟩
  · rcases hrd.2 with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · rw [hx2] at h1
      exact .inl ⟨by rw [hspc]; omega, h2⟩
    · exact .inr ⟨b, hl0 b hb, h1, h2⟩
  · exact V.bc_at G.fr.frame
  · exact fun b hb => ⟨hl0 b (hbbs b hb).1, (hbbs b hb).2⟩
  · exact eB16
  · exact hSB.1.2.1.1
  · exact hSB.1.2.1.2
  · exact hSB.1.2.2
  · exact hSB.2
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' hS' hacc
    rcases hS'.2 with hr | hf
    · exact V.hstop fr st r' m' ⟨hS'.1, .inl (stop_room hr hτ hP14)⟩ hacc
    · exact V.hstop fr st r' m' ⟨hS'.1, .inr (chk_fail G.h.model G.h.pt_mem G.h.pt_bc G.h.mem_len
        ⟨h.chk, .inr ⟨d, h.dot, h.cl, hf⟩⟩)⟩ hacc
  · obtain ⟨g', lv', hA', hPR, rfl, hne, hres, herr⟩ := hret1_16
    have hf : FrameW (KS env lv' R0) m m1 := fun a ha =>
      hret1_14 a fun hw' => ha (V.ks_slot (by decide)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10]) hw')
    have hH := HeapAt.callP (new := []) G.heap ⟨g, hA, by simp, hτg⟩ hτ hA' hPR (by simp)
    rw [List.append_nil, Nat.add_zero] at hH
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hres herr
    exact hk lv' _ m1 ⟨⟨V.kb_run G hA (fun b hb => G.heap.perm.symm.subset (List.mem_append_left _ hb)) hl0 hf hH
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x21 ..).trans hR_2.symm) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..), h.chk, (Tactic.rf_get_x20 ..).trans h.x20,
      (Tactic.rf_get_x25 ..).trans h.x25, (Tactic.rf_get_x27 ..).trans h.x27, h.dot, h.cl⟩, hne, hres, herr⟩
      (by rw [hret1_17]; exact hcd)

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28_eval

end Rv64mc.ProofF.Bus.VerifyBusBalance
