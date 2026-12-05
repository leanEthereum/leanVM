/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartDot

  **Labels 2423 to 2435 of `verify_bus_balance`** (wave B2, part B28): from `K1`, `dot(kernel, weights)` (`DotC`)
  and its product with `bytecode_value` (`EMulC`), compared with the claim; to `K2` at 2436 where they agree, at 2516
  where they differ.

  ## Main definitions

  * `K2`: `K1` with the kernel's pointer in `x9` and `dot`'s value

  ## Main results

  * `Vx.k1_stack`: `K1` across a call that writes only its stack
  * `Vx.b28_dot`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartKer
import Rv64mcFaithful.ProofF.Shared.Contracts.Field

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (DotC EMulC eqKernelD)

/-- **`K2`, labels 2436 and 2516**: `K1`, the kernel's pointer in `x9`, `dot(kernel, weights)` the value `d`. -/
structure K2 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) (liveC : List Hole)
    (regsC : Reg → Word) (mC : MachineState) (kb : List Hole) (d : E) : Prop where
  k : K1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC kb
  x9 : regs .x9 = m.getMem (spOf R0 + 0x3c8#64)
  dot : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`K1` across a call that writes only its stack** below the function's `sp`, the registers `K1` names kept. -/
theorem k1_stack {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {kb : List Hole}
    (G : K1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC kb)
    {regs' : Reg → Word} {M' : MachineState} (hf : FrameW (StackW env (spOf R0) fun _ => False) m M')
    (r2 : regs' .x2 = spOf R0) (r18 : regs' .x18 = regs .x18) (r19 : regs' .x19 = regs .x19)
    (r20 : regs' .x20 = regs .x20) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22)
    (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25)
    (r27 : regs' .x27 = regs .x27) :
    K1 env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb B tb liveC regsC mC kb := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := G.g.heap.budget
  have hl : ∀ b ∈ bpOwn bL wb bp bm bk bb R0 mC ++ kb, b ∈ live :=
    fun b hb => G.g.heap.perm.symm.subset (List.mem_append_left _ hb)
  have hS : FrameW (StepW env live (spOf R0)) m M' := hf.mono fun x hx => hx.elim .inl False.elim
  have hA' : AllocAt env.alloc M' g live := allocAt_frameW (sp := env.stackLimit) hA hf fun x hx =>
    notStep_frame (Nat.le_refl _) (Nat.le_refl _) (hx.elim (fun h => h.1) False.elim)
  have hH : HeapAt env live0 τ0 live M' (bpOwn bL wb bp bm bk bb R0 mC ++ kb) (spentTo l bc 12 + eqKernelD 4) :=
    ⟨G.g.heap.perm, ⟨τ, g, hA', by simp, hτg⟩, ⟨τ, ⟨g, hA', by simp, hτg⟩, hτ⟩⟩
  refine ⟨V.kb_run G.g hA (fun b hb => hl b (List.mem_append_left _ hb))
    (fun b hb => G.g.heap.perm.symm.subset (List.mem_append_right _ hb)) (hS.mono fun x hx => .inl hx) hH r2 r21
    r22 r23 r24, evec_keep G.kern (fun o ho => hS _ (notStep_frame (by omega) (Nat.le_refl _) ?_))
    (fun b hb y h1 h2 => hS y (notStep_block hA (hl b (List.mem_append_right _ hb)) h1 h2)), G.chk,
    r20.trans G.x20, r18.trans G.x18, r19.trans G.x19, r25.trans G.x25, r27.trans G.x27⟩
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.mem_cons, List.not_mem_nil,
    or_false] at ho
  rw [BitVec.add_assoc]
  rcases ho with rfl | rfl | rfl
  · rw [show (960#64 : Word) + 0#64 = 960#64 from rfl, V.frame_toNat (c := 960) (by decide)]; omega
  · rw [show (960#64 : Word) + 8#64 = 968#64 from rfl, V.frame_toNat (c := 968) (by decide)]; omega
  · rw [show (960#64 : Word) + 16#64 = 976#64 from rfl, V.frame_toNat (c := 976) (by decide)]; omega

/-- **Labels 2423 to 2435**: from `K1`, `dot(kernel, weights)` (its stop is the function's: the Model's `dot` fails),
times `bytecode_value`; to `K2` at 2436 where the product is the claim, at 2516 where it is not. -/
theorem b28_dot {nD nM : Nat} (hD : DotC env p L.dot.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hM : EMulC env p L.mul.idx nM) (hnM : 0x5d0 + nM ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {kb : List Hole}
    (h : K1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC kb)
    (hk : ∀ regs' m' d, K2 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC kb d →
      B.claim = d * B.bv → Run p i Q ret top rest m0 4872 regs' m')
    (he : ∀ regs' m' d, K2 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC kb d →
      B.claim ≠ d * B.bv → Run p i Q ret top rest m0 5032 regs' m') :
    Run p i Q ret top rest m0 4846 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hw : WindowsH env top m := V.win.after hcd
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.g.heap.budget
  have hl : ∀ b ∈ bpOwn bL wb bp bm bk bb R0 mC ++ kb, b ∈ live :=
    fun b hb => h.g.heap.perm.symm.subset (List.mem_append_left _ hb)
  -- the kernel's slice
  obtain ⟨cK, pK, -, eK8, eK16, hKle, -, hkb, hKE⟩ := evec_point h.kern
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at eK8 eK16
  subst eK8
  have hBK : BufLive live (m.getMem (spOf R0 + 968#64)) (Model.eqKernelRust B.slot).length cK := by
    rcases Nat.eq_zero_or_pos cK with h0 | h0
    · exact .inl ⟨h0, by omega⟩
    have hc0 : cK ≠ 0 := by omega
    have hin : ∀ b ∈ eBuf (m.getMem (spOf R0 + 968#64)) cK, b ∈ live :=
      fun b hb => hl b (List.mem_append_right _ (hkb ▸ hb))
    have hmem : (⟨(m.getMem (spOf R0 + 968#64)).toNat, alignSize (16 * cK)⟩ : Hole) ∈
        eBuf (m.getMem (spOf R0 + 968#64)) cK := by simp [eBuf, vBuf, hc0]
    exact .inr ⟨hin, hKle, (allocAt_block hA (hin _ hmem)).2.2⟩
  have hSK := (V.buf_slice hA hBK hKE hw).1
  -- the weights' slice
  obtain ⟨⟨hWv, hW16, -⟩, -, -⟩ := (kb_rest h.g fun b hb => List.mem_append_left _ hb).kept
  obtain ⟨cW, pW, eW0, eW8, eW16, hWle, hWc, hwb, hWE⟩ := evec_point hWv
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at eW8 eW16
  subst eW8
  have hcW : cW = 16 := by
    have e := eW0.symm.trans hW16
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hBW : BufLive live (m.getMem (spOf R0 + 712#64)) B.mid.w.length cW := by
    have hin : ∀ b ∈ eBuf (m.getMem (spOf R0 + 712#64)) cW, b ∈ live := fun b hb =>
      hl b (List.mem_append_left _ (by
        simp only [bpOwn, clOwn, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (hwb ▸ hb)))))))))
    have hmem : (⟨(m.getMem (spOf R0 + 712#64)).toNat, alignSize (16 * cW)⟩ : Hole) ∈
        eBuf (m.getMem (spOf R0 + 712#64)) cW := by simp [eBuf, vBuf, hcW]
    exact .inr ⟨hin, hWle, (allocAt_block hA (hin _ hmem)).2.2⟩
  have hSW := (V.buf_slice hA hBW hWE hw).1
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 968#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 976#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2c8 : top + 18446744073709550840#64 = spOf R0 + 712#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2d0 : top + 18446744073709550848#64 = spOf R0 + 720#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hcl0 : (regs .x19, regs .x18) = Model.limbs B.claim := by rw [h.x19, h.x18]; exact h.g.h.sc_claim
  have hbv0 : (regs .x27, regs .x25) = Model.limbs B.bv := by rw [h.x27, h.x25]; exact h.g.h.bv
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4872, 5032] with [hL, hnD, hnM] using [hD (Model.eqKernelRust B.slot) B.mid.w, hM]
  all_goals subst hP
  all_goals simp only [e3c8, e3d0, e2c8, e2d0] at *
  · rw [hspc]; have := V.stk; omega
  · exact V.static h.g.fr.frame
  · exact eK16
  · exact hSK.2.1.1
  · exact hSK.2.1.2
  · exact hSK.2.2
  · exact eW16
  · exact hSW.2.1.1
  · exact hSW.2.1.2
  · exact hSW.2.2
  · intro fr st r' m' hS' hacc
    exact V.hstop fr st r' m' ⟨hS'.1, .inr (chk_fail h.g.h.model h.g.h.pt_mem h.g.h.pt_bc h.g.h.mem_len
      ⟨h.chk, .inl hS'.2⟩)⟩ hacc
  · rw [hspc]; have := V.stk; omega
  all_goals
    obtain ⟨d, hd, hd1, hd2⟩ := hret1_16
    have hmul : Model.eMul (r1 .x10, r1 .x11) (regs .x27, regs .x25) = Model.limbs (d * B.bv) := by
      rw [show (r1 .x10, r1 .x11) = Model.limbs d from Prod.ext hd1 hd2, hbv0, Model.eMul_eq]
    have f1 : FrameW (StackW env (spOf R0) fun _ => False) m m1 := by rw [V.sp_eq]; exact hret1_14
    have f2 : FrameW (StackW env (spOf R0) fun _ => False) m1 m2 := by rw [V.sp_eq]; exact hret2_14
    have f12 := f1.trans f2 fun _ h' => h'
    have hx9 : m2.getMem (spOf R0 + 968#64) = m.getMem (spOf R0 + 968#64) := f12 _ fun hw' => by
      rcases hw' with ⟨-, h2⟩ | h2
      · rw [V.frame_toNat (c := 968) (by decide)] at h2; omega
      · exact h2
    have hcd2 : m2.code = m0.code := by rw [hret2_18, hret1_17]; exact hcd
    first
      | refine he _ m2 d ⟨V.k1_stack h f12 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x18 ..)
          (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
          (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..),
          (Tactic.rf_get_x9 ..).trans hx9.symm, hd⟩ (fun hq => ?_) hcd2
        rw [hq, ← hmul] at hcl0
        obtain ⟨e1, e2⟩ := Prod.mk.inj hcl0
        first | exact absurd e1 ‹_› | exact absurd e2 ‹_›
      | refine hk _ m2 d ⟨V.k1_stack h f12 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x18 ..)
          (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
          (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..),
          (Tactic.rf_get_x9 ..).trans hx9.symm, hd⟩ ?_ hcd2
        have e : Model.limbs B.claim = Model.limbs (d * B.bv) := by
          rw [← hcl0, ← hmul]; exact Prod.ext hc_1 hc
        rw [← Model.ofLimbsW_limbs B.claim, e, Model.ofLimbsW_limbs]

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28_dot

end Rv64mc.ProofF.Bus.VerifyBusBalance
