/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartKer

  **Labels 2417 to 2422 of `verify_bus_balance`** (wave B2, part B28): checked, from `Bp`, `eq_kernel(slot_point)`
  (`EqKernelC`) into the callees' slot at `sp + 0x3c0`, to `K1` at 2423.

  ## Main definitions

  * `K1`: the state at label 2423

  ## Main results

  * `spentTo_thirteen`: part 13 of `vbbParts`
  * `Vx.ks_slot`: a slot callee's writes as `KS`'s
  * `Vx.b28_ker`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartSkip

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EqKernelC eqKernelP eqKernelD)

/-- **Part 13 of `vbbParts`**: `eq_kernel`'s peak. -/
theorem spentTo_thirteen (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 13 = spentTo l bc 12 + eqKernelP 4 := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil]
  omega

/-- **`K1`, label 2423**: checked, `eq_kernel(slot_point)` at `sp + 0x3c0` (owning `kb`), `ALLOC` in `x20`, the
claim's and `bytecode_value`'s limbs as at the entry. -/
structure K1 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) (liveC : List Hole)
    (regsC : Reg → Word) (mC : MachineState) (kb : List Hole) : Prop where
  g : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC
    (bpOwn bL wb bp bm bk bb R0 mC) (bpOwn bL wb bp bm bk bb R0 mC ++ kb) (spentTo l bc 12 + eqKernelD 4)
  kern : EVecAtH m (spOf R0 + 0x3c0#64) ((Model.eqKernelRust V.slot).map Model.limbs) kb
  chk : tb.checked = true
  x20 : regs .x20 = allocW env
  x18 : regs .x18 = regsC .x18
  x19 : regs .x19 = regsC .x19
  x25 : regs .x25 = regsC .x25
  x27 : regs .x27 = regsC .x27

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **A callee's writes with its slot at `sp + 0x3c0`** (at most 24 bytes) as `KS`'s. -/
theorem ks_slot {lv : List Hole} {n : Nat} (hn : n ≤ 24) {r : Reg → Word} {M : MachineState} {x : Word}
    (h2 : r .x2 = top + 18446744073709550128#64) (h10 : r .x10 = spOf R0 + 960#64)
    (h : HeapW env lv [] (SlotOut n) r M x) : KS env lv R0 x := by
  unfold HeapW at h
  rw [h2, ← V.sp_eq] at h
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · unfold SlotOut at h
    rw [h10, V.frame_toNat (by decide)] at h
    exact .inr ⟨h.1, by omega⟩
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **Labels 2417 to 2422**: checked, from `Bp`, `eq_kernel(slot_point)` into `sp + 0x3c0` (its stop without room is
the function's: its peak is part 13); to `K1` at 2423. -/
theorem b28_ker {nK : Nat} (hEK : EqKernelC env p L.eqKernel.idx nK) (hnK : 0x5d0 + nK ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bp env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb) (hT : tb.checked = true)
    (hk : ∀ live' regs' m' kb, K1 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb live regs m kb →
      Run p i Q ret top rest m0 4846 regs' m') :
    Run p i Q ret top rest m0 4834 regs m := by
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
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  obtain ⟨-, hsl, -, -⟩ := bv_lens h.model
  obtain ⟨hs0, hsB, hsE⟩ := h.slot_point
  have hS := V.buf_slice hA (hsl ▸ hsB) hsE hw
  have hst4 := buf_top hA (hsl ▸ hsB)
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have eb8 : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = 4#64 := ⟨h.fr.sp.trans V.sp_eq, h.slot_len⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4846] with [hL, hnK] using [hEK B.slot live [] τ]
  all_goals subst hP
  all_goals simp only [e3c0, eb8] at *
  · rw [hspc]; have := V.stk; omega
  · exact V.static h.fr.frame
  · refine .inl ⟨by rw [hspc, f3c0]; omega, by rw [f3c0]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩
  · rw [hsl]
  · exact hS.1.2.1.1
  · exact hS.1.2.1.2
  · exact hS.1.2.2
  · exact hS.2
  · refine .inr (.inr ?_)
    rcases hst4 with h0 | h0
    · omega
    · rw [f3c0]; simp only [GenF.Layouts.E.byteSize, hsl]; omega
  · omega
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' hS' hacc
    exact V.hstop fr st r' m' ⟨hS'.1, .inl (stop_room hS'.2 hτ (by
      rw [hsl, ← spentTo_thirteen]; exact spentTo_le l bc (by decide)))⟩ hacc
  · obtain ⟨g', lv', hA', hPR, ⟨⟨kb, hfb, hev⟩, -⟩⟩ := hret1_16
    rw [hsl] at hPR
    have hf : FrameW (KS env live R0) m m1 := fun a ha =>
      hret1_14 a fun hw' => ha (V.ks_slot (by decide)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10]) hw')
    have hH := HeapAt.callP h.heap ⟨g, hA, by simp, hτg⟩ hτ hA' hPR hfb.1
    refine hk lv' _ m1 kb ⟨V.kb_run (kb_init h) hA (Bp.own h) hl0 hf hH ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..), ?_, hT,
      (Tactic.rf_get_x20 ..).trans h.hd.alloc.1, Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x25 ..,
      Tactic.rf_get_x27 ..⟩ (by rw [hret1_17]; exact hcd)
    simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] using hev

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28_ker

end Rv64mc.ProofF.Bus.VerifyBusBalance
