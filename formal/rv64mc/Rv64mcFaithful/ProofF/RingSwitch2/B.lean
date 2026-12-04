/-
  Rv64mcFaithful.ProofF.RingSwitch2.B

  **Part B of `ring_switch`** (labels 23 to 36 and 2459 to 2478, `Defs.lean`'s map): `grind_check` returned `Err`;
  the error and the niche `-1` into the slot, the point's buffer freed when its capacity is nonzero (`deallocate` at
  2460, through `DeallocSpecTC.site`, then `used` lowered), the epilogue and the return, with `RingSwitchPost`'s
  `none`.

  ## Main results

  * `keep_slot`, `errWordOk_of`, `fr_of_slots`
  * `b_epi`: the epilogue, shared with part O
  * `b_free`, `partB`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Parts

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (AllocAtS)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- The facts a frame slot's reads use: the slot's offset in the frame, apart from the result's slot and the
allocator's static. -/
theorem slot_facts {X : Ctx} {need : Nat} (hX : X.Ok need) {o : Nat} (ho1 : 0x228 ≤ o) (ho2 : o < 0x290) :
    (X.sp + BitVec.ofNat 64 o).toNat = X.top.toNat - 656 + o ∧ X.sp.toNat = X.top.toNat - 656 ∧
      X.env.stackLimit.toNat + 928 ≤ X.top.toNat - 656 ∧
      X.env.alloc.heap + X.env.alloc.statSize ≤ X.env.stackLimit.toNat ∧ X.env.alloc.heap = 0xa0002008 ∧
      X.top.toNat ≤ 0xc0000000 := by
  have hfa := hX.facts
  unfold WinFacts at hfa
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hX.alloc]; rfl
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    simp only [Ctx.sp]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, hspn, by omega, hfa.2.1, hheap, hfa.2.2.2.2.2.2.2.1⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hspn]

/-- **A frame slot through the slot's stores and a free**: the epilogue's loads. -/
theorem keep_slot' {X : Ctx} {need : Nat} (hX : X.Ok need) {M M2 m1 : MachineState} {lv : List Hole} {o : Nat}
    (hFS : FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 64) M M2)
    (hsw : 0x20000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0x78000000 ∨
      X.top.toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0xc0000000)
    (h14 : FrameW (StepW X.env lv X.sp) M2 m1) (ho1 : 0x228 ≤ o) (ho2 : o < 0x290) :
    m1.getMem (X.sp + BitVec.ofNat 64 o) = M.getMem (X.sp + BitVec.ofNat 64 o) := by
  obtain ⟨e, hspn, h1, h2, h3, -⟩ := slot_facts hX ho1 ho2
  have q2 : ¬ StepW X.env lv X.sp (X.sp + BitVec.ofNat 64 o) := not_stepW_hi (by omega) (by omega)
  have q3 : ¬ ((X.regs .x10).toNat ≤ (X.sp + BitVec.ofNat 64 o).toNat ∧
      (X.sp + BitVec.ofNat 64 o).toNat < (X.regs .x10).toNat + 64) := by omega
  exact (h14 _ q2).trans (hFS _ q3)

/-- **A frame slot through the slot's stores, a free and the `used` store** (at `A`, the allocator's static). -/
theorem keep_slot {X : Ctx} {need : Nat} (hX : X.Ok need) {M M2 m1 : MachineState} {lv : List Hole} {A v : Word}
    {o : Nat} (hFS : FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 64) M M2)
    (hsw : 0x20000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0x78000000 ∨
      X.top.toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0xc0000000)
    (h14 : FrameW (StepW X.env lv X.sp) M2 m1) (hA : A.toNat = 0xa0002008) (ho1 : 0x228 ≤ o) (ho2 : o < 0x290) :
    (m1.setMem A v).getMem (X.sp + BitVec.ofNat 64 o) = M.getMem (X.sp + BitVec.ofNat 64 o) := by
  obtain ⟨e, -, h1, h2, h3, -⟩ := slot_facts hX ho1 ho2
  have hne : (X.sp + BitVec.ofNat 64 o).toNat ≠ A.toNat := by rw [e, hA]; omega
  exact (MachineState.getMem_setMem_ne fun h => hne (congrArg BitVec.toNat h)).trans
    (keep_slot' hX hFS hsw h14 ho1 ho2)

/-- **The slot's error word names a `VerifierError` variant** where the word stored there does (`RingSwitchPost`'s
`none`: the word stored at label 28 is `grind_check`'s, which `GrindAt` bounds). -/
theorem errWordOk_of {m : MachineState} {a w : Word} (h : m.getMem a = w) (hw : w.toNat < errVariants) :
    ErrWordOk m (a + BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.Err.f0) := by
  show (m.getMem (a + 0#64)).toNat < errVariants
  rw [BitVec.add_zero, h]; exact hw

/-- **The frame at the epilogue** from the slots kept, the write set, the static and the code. -/
theorem fr_of_slots {X : Ctx} {r R : Reg → Word} {M m : MachineState} (hF : Fr X r M)
    (hk : ∀ o, 0x228 ≤ o → o < 0x290 → m.getMem (X.sp + BitVec.ofNat 64 o) = M.getMem (X.sp + BitVec.ofNat 64 o))
    (h2 : R .x2 = X.sp) (hw : FrameW X.Wr X.m m) (hs : X.env.Static m) (hc : m.code = X.m.code) : Fr X R m := by
  obtain ⟨hP, hsp, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -, -, -⟩ := hF
  exact ⟨hP, hsp, h2, (hk _ (by decide) (by decide)).trans s1, (hk _ (by decide) (by decide)).trans s2,
    (hk _ (by decide) (by decide)).trans s3, (hk _ (by decide) (by decide)).trans s4,
    (hk _ (by decide) (by decide)).trans s5, (hk _ (by decide) (by decide)).trans s6,
    (hk _ (by decide) (by decide)).trans s7, (hk _ (by decide) (by decide)).trans s8,
    (hk _ (by decide) (by decide)).trans s9, (hk _ (by decide) (by decide)).trans s10,
    (hk _ (by decide) (by decide)).trans s11, (hk _ (by decide) (by decide)).trans s12,
    (hk _ (by decide) (by decide)).trans s13, hw, hs, hc⟩

set_option rv_sym.heap true in
/-- **The epilogue** (labels 2464 to 2478): the saved registers reloaded, the return with the contract's post. -/
theorem b_epi {X : Ctx} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} {need : Nat} (hp : p[i]? = some (tmpl L)) (hX : X.Ok need)
    (hRet : Ret X p Q rest) {R : Reg → Word} {m : MachineState} (hF : Fr X R m)
    (hpost : ∀ r' : Reg → Word, HeapPost X.env.alloc X.live X.bp X.τ ringSwitchD
      (RingSwitchPost X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ X.regs X.m r' m) m) :
    At X p i Q rest 4928 R m := by
  obtain ⟨-, -, h2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFM, hstM, hcM⟩ := hF
  have hR : R .x2 = X.sp := h2
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    simp only [Ctx.sp]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hWM : WindowsH X.env X.top m := hW.after hcM
  unfold At
  rv_introT hR
  rv_symTH hp stop []
  refine hRet _ _ ⟨⟨?_, hFM, hstM, hpost _⟩, hcM⟩
  simp only [AbiRegs, Tactic.rf]
  exact ⟨by simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero], s2, s3, s4, s5, s6, s7, s8,
    s9, s10, s11, s12, s13⟩

set_option rv_sym.heap true in
/-- **Part B's free** (labels 2459 to 2478, from the call's set-up at 2459): `deallocate` of the point's buffer,
`used` lowered, the epilogue, the return. -/
theorem b_free {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hRet : Ret X p Q rest) {r : Reg → Word} {M : MachineState} (hG : GrindAt X r M)
    (hne : r .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag) (hc : ¬ M.getMem (X.regs .x11) = 0#64)
    {R : Reg → Word}
    (hR : R .x2 = X.sp ∧ R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧
      R .x10 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧ R .x11 = M.getMem (X.regs .x11 + 8#64) ∧ R .x12 = 8#64 ∧
      R .x13 = M.getMem (X.regs .x11) <<< 4) :
    At X p i Q rest 4918 R
      ((M.setMem (X.regs .x10) (r .x10)).setMem (X.regs .x10 + 16#64) 18446744073709551615#64) := by
  obtain ⟨hF, hI, hA, hH, hm⟩ := hG
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hd1 := hLk.1
  have hsp := hF.2.1
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    simp only [Ctx.sp]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hcM : M.code = X.m.code := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hF; exact h
  have hP := hF.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hae := hX.alloc
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  obtain ⟨-, -, -, ⟨-, -, -, -, hds, hs8, -⟩, -, h8, hrh, -⟩ := id hP
  rw [hsp] at hds hrh
  simp only [GenF.Layouts.ResultERingWeight.byteSize, GenF.Layouts.Vec.byteSize] at hds hrh
  have hhw : 0x10000000 ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 24 ≤ 0x78000000 ∨
      0xa0000000 ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 24 ≤ 0xc0000000 := by
    rcases hrh with h | ⟨h, -⟩
    · omega
    · rw [inWindow_iff, BitVec.toNat_ofNat] at h; omega
  have hsw : 0x20000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0x78000000 ∨
      X.top.toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0xc0000000 := by
    unfold DstOk at hds; rw [hab, hat] at hds; omega
  have hds' : OffFree X.env X.live (X.regs .x10) 64 := hP.2.2.2.1.2.2.2.2.2.2.1
  clear hP hds hrh
  obtain ⟨cap, hcap, hcl, hpl, -, h1⟩ := evec_buf hI.1
  have hc0 : cap ≠ 0 := fun h => hc (by rw [hcap, h])
  have hbp := h1 hc0
  have hbl : (⟨(M.getMem (X.regs .x11 + 8#64)).toNat, alignSize (16 * cap)⟩ : Hole) ∈ X.live :=
    hF.1.2.2.1 _ (by rw [hbp]; exact List.mem_singleton_self _)
  have hFS : FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 64) M
      ((M.setMem (X.regs .x10) (r .x10)).setMem (X.regs .x10 + 16#64) 18446744073709551615#64) := by
    rv_frameTH
  obtain ⟨g, hAg, hhi⟩ := Hp.keep hX hH (fun b hb => hb) hds' hFS fun a h => .inr h
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hAg.1.2.2.1 hbl
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hA9 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hLk.1
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = 0xa0002008 := by rw [hA9]; rfl
  have hgD := hD.site hae hbl rfl hd' (A := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (by rw [eA, hheap])
  have hAS := AllocAtS.intro hAg
  have hsh : (M.getMem (X.regs .x11) <<< 4).toNat = 16 * cap := by
    rw [BitVec.toNat_shiftLeft, hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.shiftLeft_eq]; omega
  have hlay := X.env.layout
  have hss : ∀ a : Word, (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 64 →
      a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat := fun a ha => by omega
  have hstS : X.env.Static
      ((M.setMem (X.regs .x10) (r .x10)).setMem (X.regs .x10 + 16#64) 18446744073709551615#64) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstM, -⟩ := hF
    refine EnvH.static_setMem (EnvH.static_setMem hstM (hss _ ⟨le_refl _, by omega⟩)) (hss _ ⟨?_, ?_⟩) <;>
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hgn : (Model.TM.grindCheck 13).run X.t = none := by
    rcases hgg : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩
    · rfl
    · rw [hgg] at hm; exact absurd hm.1 hne
  have hm' := hm
  rw [hgn] at hm'
  unfold At
  rv_introT hR
  rv_symTH hp stop [4928] with [hL] using [hgD]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hsh]
  · obtain ⟨hP', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFM, -, -⟩ := id hF
    have hbb : (⟨(M.getMem (X.regs .x11 + 8#64)).toNat, alignSize (16 * cap)⟩ : Hole) ∈ X.bp := by
      rw [hbp]; exact List.mem_singleton_self _
    have hfa := hX.facts
    unfold WinFacts at hfa
    have hspX : X.sp.toNat ≤ X.top.toNat := by omega
    have hfw : FrameW X.Wr X.m
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
          (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) - r1 .x11)) := by
      refine FrameW.setMem (((hFM.trans hFS fun a ha => HeapW.out (.inl ha)).trans hret1_14 fun a ha =>
        ha.heapW (fun c hc hcn => (List.mem_erase_of_ne fun e => hcn (by rw [e]; exact hbb)).2 hc)
          (by rw [hsp]; exact hspX)))
        (.inr (.inr (.inl ⟨?_, ?_⟩))) <;> rw [eA] <;> omega
    have hsS : X.env.Static
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
          (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) - r1 .x11)) := by
      refine EnvH.static_setMem hret1_15 ?_
      obtain ⟨-, -, -, -, ho⟩ := X.env.alloc_ok
      rw [eA]; omega
    refine b_epi hp hX hRet (fr_of_slots hF (fun o h1 h2 => keep_slot hX hFS hsw hret1_14 eA h1 h2) rfl hfw hsS
      (by simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcM)) fun r' => ?_
    · refine ⟨_, _, hret1_18.get, ⟨fun c hc hcn => (List.mem_erase_of_ne fun e => hcn (by rw [e]; exact hbb)).2 hc,
        fun c hc hcl => absurd (List.mem_of_mem_erase hc) hcl⟩, ?_⟩
      unfold RingSwitchPost
      rw [ringSwitch_none hgn]
      have hnd := canon_nodup hAg.1.2.2.1
      have hin := InHeapB.of_canon hAg hbl
      have e16 : (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.tagOffset).toNat =
          (X.regs .x10).toNat + 16 := by
        simp only [GenF.Layouts.ResultERingWeight.tagOffset]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      refine ⟨?_, errWordOk_of ?_ hm'.2.1, by rw [hbp, List.diff_cons, List.diff_nil], fun c hc => ?_, hm'.2.2⟩
      · have e16 : (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.tagOffset).toNat =
            (X.regs .x10).toNat + 16 := by
          simp only [GenF.Layouts.ResultERingWeight.tagOffset]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [MachineState.getMem_setMem_ne fun h => by
            have := congrArg BitVec.toNat h; rw [e16, eA] at this; omega,
          hret1_14 _ (slot_not_stepW hX hP' hsp hbb hin hspX (by omega) (by omega))]
        simp only [GenF.Layouts.ResultERingWeight.tagOffset, MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne fun h => by
            have := congrArg BitVec.toNat h; rw [eA] at this; omega,
          hret1_14 _ (slot_not_stepW hX hP' hsp hbb hin hspX (le_refl _) (by omega)),
          MachineState.getMem_setMem_ne fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega,
          MachineState.getMem_setMem_eq]
      · rw [hbp, List.mem_singleton] at hc
        subst hc
        exact hnd.not_mem_erase


set_option rv_sym.heap true in
-- One executor run over both arms of the capacity test, with the error word's and the niche's stores.
set_option maxHeartbeats 330000 in
/-- **Part B**: from `GrindAt` at label 23 with `grind_check`'s `Err`, to the return with `RingSwitchC`'s post. -/
theorem partB {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hD : Alloc.Deallocate.DeallocSpecTC X.env p L.deallocate.idx
      GenF.Needs.LinkedListAllocator.Hole.HoleList.Deallocate)
    (hRet : Ret X p Q rest) {r : Reg → Word} {M : MachineState} (hG : GrindAt X r M)
    (hne : r .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag) :
    At X p i Q rest 46 r M := by
  obtain ⟨hF, hI, hA, hH, hm⟩ := hG
  have hR : r .x2 = X.sp ∧ r .x18 = X.regs .x10 ∧ r .x20 = X.regs .x11 := ⟨hF.2.2.1, hA.1, hA.2.1⟩
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hd1 := hLk.1
  have hsp := hF.2.1
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    simp only [Ctx.sp]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hne' : ¬ r .x10 = 18446744073709551615#64 := hne
  have hcM : M.code = X.m.code := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hF; exact h
  have hP := hF.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hae := hX.alloc
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have hat : X.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  obtain ⟨-, -, -, ⟨-, -, -, -, hds, hs8, -⟩, -, h8, hrh, -⟩ := id hP
  rw [hsp] at hds hrh
  simp only [GenF.Layouts.ResultERingWeight.byteSize, GenF.Layouts.Vec.byteSize] at hds hrh
  have hhw : 0x10000000 ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 24 ≤ 0x78000000 ∨
      0xa0000000 ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 24 ≤ 0xc0000000 := by
    rcases hrh with h | ⟨h, -⟩
    · omega
    · rw [inWindow_iff, BitVec.toNat_ofNat] at h; omega
  have hsw : 0x20000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0x78000000 ∨
      X.top.toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 64 ≤ 0xc0000000 := by
    unfold DstOk at hds; rw [hab, hat] at hds; omega
  have hds' : OffFree X.env X.live (X.regs .x10) 64 := hP.2.2.2.1.2.2.2.2.2.2.1
  clear hP hds hrh
  unfold At
  rv_introT hR
  rv_symTH hp stop [4918] with [hL, hne']
  · exact absurd hc hne'
  · exact b_free hp hL hLk hX hD hRet ⟨hF, hI, hA, hH, hm⟩ hne hc ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hF.2.2.2.1
  · -- no buffer: the slot, the epilogue, the return
    obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFM, hstM, -⟩ := hF
    obtain ⟨cap, hcap, hcl, -, h0, -⟩ := evec_buf hI.1
    have hc0 : cap = 0 := by
      rw [hcap] at hc
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
    have hbp := h0 hc0
    have hFS : FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 64) M
        ((M.setMem (X.regs .x10) (r .x10)).setMem (X.regs .x10 + 16#64) 18446744073709551615#64) := by
      rv_frameTH
    have hlay := X.env.layout
    have hss : ∀ a : Word, (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 64 →
        a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat := fun a ha => by omega
    have hgn : (Model.TM.grindCheck 13).run X.t = none := by
      rcases hgg : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩
      · rfl
      · rw [hgg] at hm; exact absurd hm.1 hne
    have hm' := hm
    rw [hgn] at hm'
    refine hRet _ _ ⟨⟨?_, hFM.trans hFS fun a ha => HeapW.out (.inl ha), ?_, ?_⟩, ?_⟩
    · simp only [AbiRegs, Tactic.rf]
      exact ⟨by simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero], s2, s3, s4, s5, s6, s7, s8,
        s9, s10, s11, s12, s13⟩
    · refine EnvH.static_setMem (EnvH.static_setMem hstM (hss _ ⟨le_refl _, by omega⟩)) (hss _ ⟨?_, ?_⟩) <;>
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    · obtain ⟨g, hAg, hhi⟩ := Hp.keep hX hH (fun b hb => hb) hds' hFS fun a h => .inr h
      refine ⟨g, X.live, hAg, PostRel.refl _ _ _ _, ?_⟩
      unfold RingSwitchPost
      rw [ringSwitch_none hgn]
      refine ⟨?_, errWordOk_of ?_ hm'.2.1, by rw [hbp]; simp, by rw [hbp]; simp, hm'.2.2⟩
      · simp only [MachineState.getMem_setMem_eq, GenF.Layouts.ResultERingWeight.tagOffset]
      · rw [MachineState.getMem_setMem_ne fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega,
          MachineState.getMem_setMem_eq]
    · simp only [MachineState.code_setMem]; exact hcM

end Rv64mc.ProofF.RingSwitch2
