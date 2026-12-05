/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartFree

  **Labels 2436 to 2446 of `verify_bus_balance`** (wave B2, part B28): from `K2` where the product is the claim, the
  kernel freed (one inlined `deallocate`, skipped at capacity `0`), to `K3` at 2447.

  ## Main definitions

  * `K3`: checked, the kernel freed, `dot`'s value `d` with the claim `d * bytecode_value`

  ## Main results

  * `Vx.kb_free`: `Kb` after freeing one block it owns
  * `Vx.b28_free`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartDot

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (eqKernelD)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

/-- **`K3`, label 2447**: checked, the kernel freed (`Kb` over `Bp`'s blocks), `ALLOC` in `x20`, `bytecode_value`'s
limbs as at the entry, `dot`'s value `d` with the claim `d * bytecode_value`. -/
structure K3 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState) (liveC : List Hole)
    (regsC : Reg → Word) (mC : MachineState) (d : E) : Prop where
  g : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC
    (bpOwn bL wb bp bm bk bb R0 mC) (bpOwn bL wb bp bm bk bb R0 mC) (spentTo l bc 12 + eqKernelD 4)
  chk : tb.checked = true
  x20 : regs .x20 = allocW env
  x25 : regs .x25 = regsC .x25
  x27 : regs .x27 = regsC .x27
  dot : Model.dotRust (Model.eqKernelRust V.slot) V.mid.w = some d
  cl : V.claim = d * V.bv

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Kb` after freeing the block `B`** it owns past `Bp`'s (the call's step over `live.erase B`, the allocator's
`used` stored), at registers keeping `x2`, `x21` to `x24`. -/
theorem kb_free {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {spent : Nat} {b : Hole}
    (G : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC
      (bpOwn bL wb bp bm bk bb R0 mC) (bpOwn bL wb bp bm bk bb R0 mC ++ [b]) spent)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + spent) {l' : HoleList} (hdl : g.list.deallocate b.addr b.size = some l') {M' : MachineState}
    (hf : FrameW (StepW env (live.erase b) (spOf R0)) m M')
    (hA' : AllocAt env.alloc M' ⟨l', g.used - b.size⟩ (live.erase b)) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22)
    (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24) :
    Kb env l t bs live0 R0 m0 τ0 (live.erase b) regs' M' bc bL wb bp bm bk bb B tb liveC regsC mC
      (bpOwn bL wb bp bm bk bb R0 mC) (bpOwn bL wb bp bm bk bb R0 mC) spent := by
  have hp := G.heap.perm
  have hb : b ∈ live := hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hp2 : (live.erase b).Perm (bpOwn bL wb bp bm bk bb R0 mC ++ live0) := by
    have hp1 : live.Perm (b :: (bpOwn bL wb bp bm bk bb R0 mC ++ live0)) :=
      hp.trans (List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)
    have := hp1.erase b; simpa using this
  have hH : HeapAt env live0 τ0 (live.erase b) M' (bpOwn bL wb bp bm bk bb R0 mC) spent :=
    ⟨hp2, ⟨τ, ⟨l', g.used - b.size⟩, hA', by simp, (free_hi hA.1 hb hdl).trans hτg⟩,
      ⟨τ, ⟨⟨l', g.used - b.size⟩, hA', by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩⟩
  exact V.kb_run G hA' (fun c hc => hp2.symm.subset (List.mem_append_left _ hc))
    (fun c hc => hp2.symm.subset (List.mem_append_right _ hc)) (hf.mono fun x hx => .inl hx) hH r2 r21 r22 r23 r24

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2436 to 2446**: from `K2` where the product is the claim, the kernel freed (skipped at capacity `0`),
to `K3` at 2447. -/
theorem b28_free {nDe : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {kb : List Hole} {d : E}
    (h : K2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC kb d)
    (hcl : B.claim = d * B.bv)
    (hk : ∀ live' regs' m', K3 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC d →
      Run p i Q ret top rest m0 4894 regs' m') :
    Run p i Q ret top rest m0 4872 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have G := h.k
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := G.g.heap.budget
  obtain ⟨cK, pK, eK0, eK8, -, -, hc64, hkb, -⟩ := evec_point G.kern
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at eK8
  subst eK8
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 960#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have k150 : m.getMem (top + 18446744073709550464#64) = allocW env + 8#64 := by
    rw [e150, G.g.agr.word (by decide : 0x150 < 0x5d0) (by unfold KW; omega)]; exact G.g.h.hd.alloc.2
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x20 = 0xa0002008#64 ∧
      regs .x9 = m.getMem (spOf R0 + 968#64) := ⟨G.g.fr.sp.trans V.sp_eq, G.x20.trans hAW, h.x9⟩
  have hfin : ∀ {live' : List Hole} {regs' : Reg → Word} {m' : MachineState},
      Kb env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC
        (bpOwn bL wb bp bm bk bb R0 mC) (bpOwn bL wb bp bm bk bb R0 mC) (spentTo l bc 12 + eqKernelD 4) →
      regs' .x20 = regs .x20 → regs' .x25 = regs .x25 → regs' .x27 = regs .x27 →
      K3 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb B tb liveC regsC mC d :=
    fun K r20 r25 r27 => ⟨K, G.chk, r20.trans G.x20, r25.trans G.x25, r27.trans G.x27, h.dot, hcl⟩
  by_cases hz : cK = 0
  · subst hz
    have e0 : kb = [] := by rw [hkb]; simp [eBuf, vBuf]
    have Gg := G.g
    rw [e0, List.append_nil] at Gg
    have hz' : m.getMem (top + 18446744073709551088#64) = 0#64 := by rw [e3c0, eK0]
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [4894] with [hL, hz']
    all_goals subst hP
    · exact hk _ _ _ (hfin (Gg.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)) ((Tactic.rf_get_x20 ..).trans hR_2.symm)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)) hcd
    · exact absurd hz' (by assumption)
  · have eB : kb = [⟨(m.getMem (spOf R0 + 968#64)).toNat, alignSize (16 * cK)⟩] := by
      rw [hkb]; simp [eBuf, vBuf, hz]
    have Gg := G.g
    rw [eB] at Gg
    have hb : (⟨(m.getMem (spOf R0 + 968#64)).toNat, alignSize (16 * cK)⟩ : Hole) ∈ live :=
      Gg.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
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
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [4894] with [hL, hnDe, k150] using [hgD]
    all_goals subst hP
    all_goals simp only [e3c0] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    · exact absurd (by assumption) hz'
    · have hstk := V.stk
      rw [toNat_neg (k := 1488) rfl (by omega)]; omega
    · exact V.static Gg.fr.frame
    · exact AllocAtS.intro hA
    · rw [hsh]
    · have hf2 := (show FrameW _ _ m1 from hret1_14).setMem
        (v := MachineState.getMem m1 2684362760#64 - r1 .x11) (a := 2684362760#64)
        (StepW.static (by rw [i1]; rfl) (by rw [i1, (imgFacts hae).2.1]; decide))
      exact hk _ _ _ (hfin (V.kb_free Gg hA hτg hτ hd hf2 hret1_18.get ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
        (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..))
        ((Tactic.rf_get_x20 ..).trans hR_2.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..))
        (MachineState.code_setMem.trans (hret1_19.trans hcd))

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b28_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.b28_free

end Rv64mc.ProofF.Bus.VerifyBusBalance
