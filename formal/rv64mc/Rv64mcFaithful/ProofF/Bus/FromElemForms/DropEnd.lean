/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.DropEnd

  **`from_elem::<Vec<Form>>` for `n = 0`, the end** (wave B2), labels 217 to the return: the element's buffer freed
  where its capacity is not zero, then the empty result `{0, 8, 0}` at `a0`, the restores, and the contract's
  postcondition by `hs_post` (nothing returned, every block of the element freed).

  ## Main results

  * `hs_above`, `d217`, `dfin`, `drop`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Drop

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Auto (keepA_out allocAt_frame allocFacts)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

section DropEnd

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
  {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
  {fs : List Form} {be : List Hole}

/-- **The heap's state is kept by writes at or above the stack top.** -/
theorem hs_above {own : List Hole} {m0 M M' : MachineState} {rem fin : List Hole} {top : Word}
    (hw : WindowsH env top m0) (hlim : env.stackLimit.toNat ≤ top.toNat) (hH : HS env live own m0 M rem fin)
    (hk : ∀ a : Word, a.toNat < top.toNat → M'.getMem a = M.getMem a) : HS env live own m0 M' rem fin := by
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := hH
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  refine ⟨h, lv, allocAt_frame hat (W := fun a => top.toNat ≤ a.toNat) (fun a ha => hk a (by omega))
    fun a ha => keepA_out hat.1 ⟨by omega, by omega⟩, hn, hin, hd, hlo, fun c hc a ha => ?_⟩
  have hb := allocAt_block hat hc
  simp only [Hole.Mem, Hole.stop] at ha
  rw [hk a (by omega)]
  exact hkp c hc a (by simp only [Hole.Mem, Hole.stop]; omega)

set_option maxHeartbeats 25000 in -- one executor run over labels 217 to 256 and its free
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 217 to 256**: the element's buffer freed where its capacity is not zero. -/
theorem d217 (F : Fx env p i L need Q ret top rest regs m live τ fs be) {cap0 : Nat} {ptr0 : Word}
    {buf : List Hole} {ebs : List (List Hole)} (hE : Ex m (regs .x11) fs be cap0 ptr0 buf ebs) {R : Reg → Word}
    {M : MachineState} (hC : D217 env top ret regs m live be ptr0 buf R M)
    (hk : ∀ R M, D256 env top ret regs m live be R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 512, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 434, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨nD, hDe, hnD⟩ := F.hDe
  have hstk := F.stk
  obtain ⟨-, -, -, -, -, h11a, h11b, h11c, -⟩ := F.pre
  rw [hx2] at h11a
  obtain ⟨hst, h18, hHS⟩ := hC
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env F.win
  have hA2 : L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo = 0xa0002008#64 := hL.d_ALLOCATOR_2.trans F.hD.2.2
  have r0 : True → M.getMem (regs .x11) = BitVec.ofNat 64 cap0 := fun _ => by
    rw [hst.2.2.1 _ fun hw => ?_, hE.c0]
    rcases hw with h | h | h | h
    · omega
    · exact h
    · omega
    · omega
  have hpw := hE.pw
  have hR := And.intro hst.1 h18
  rv_introT hR
  rv_symTH hp stop [512] with [hL, hA2] using [free_contract F.hae hDe h lv ⟨ptr0.toNat, alignSize (24 * cap0)⟩]
  all_goals
    have r0 := r0 trivial
  · have hsl := F.win.stackLimit_ge
    rw [inWindow_iff]; omega
  -- no buffer
  · rw [r0] at hc
    have hcz : cap0 = 0 := by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have hb : buf = [] := by
      rcases hE.bf with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    rw [hb] at hHS
    exact hk _ _ ⟨⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩, hst.2⟩, Tactic.rf_get_x9 ..,
      Tactic.rf_get_x18 .., hHS⟩
  · exact hst.2.2.2.1
  all_goals
    rw [r0] at hc
    have hcz : cap0 ≠ 0 := fun h => hc (by rw [h])
    have hb : buf = [⟨ptr0.toNat, alignSize (24 * cap0)⟩] := by
      rcases hE.bf with ⟨h, -⟩ | ⟨-, ⟨ba, bs⟩, hb, h1, h2⟩
      · omega
      · simp only at h1 h2; rw [hb, h1, h2]
    rw [hb] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h24 : alignSize (M.getMem (regs .x11) <<< 4 + M.getMem (regs .x11) <<< 3).toNat = alignSize (24 * cap0) := by
      rw [r0]
      congr 1
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
  · exact freePre_intro hat hbl (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [hA2]; rfl) rfl rfl
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h24)
  · exact (F.win.callee (by rw [toNat_neg (k := 240) rfl (by omega)]; omega)).after hst.2.2.2.2
  · rw [hA2]
    exact (F.win.after (by rw [‹m1.code = M.code›, hst.2.2.2.2])).noCodeAt (by decide) (by decide)
  · rw [hA2]
    obtain ⟨hSt, hHS'⟩ := dsite F hst hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [hA2]; rfl) rfl
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h24)
    exact hk _ _ ⟨hSt _ ((Tactic.rf_get_x2 ..).trans hst.1.1.symm) ((Tactic.rf_get_x25 ..).trans hst.1.2.1.symm)
      ((Tactic.rf_get_x26 ..).trans hst.1.2.2.symm), Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., hHS'⟩

set_option maxHeartbeats 175000 in -- one executor run over the result's header and the restores, then the post
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 256 to the return**: the empty result `{0, 8, 0}` at `a0`, the restores; the contract's
postcondition. -/
theorem dfin (F : Fx env p i L need Q ret top rest regs m live τ fs be) (hlive : live.Nodup)
    (hn : (regs .x12).toNat = 0) {R : Reg → Word} {M : MachineState} (hC : D256 env top ret regs m live be R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 512, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hx2 := F.x2
  have hlim := F.lim
  have hK := F.hk
  obtain ⟨-, -, h10a, h10b, h10c, -⟩ := F.pre
  rw [hx2] at h10a
  obtain ⟨hst, h9, h18, hHS⟩ := hC
  have hsv := mem0_read (m := m) (top := top) (ret := ret) (regs := regs) (by omega)
  have sv : ∀ (c : Word) (d : Nat), c.toNat + d = 2 ^ 64 → 8 ≤ d → d ≤ 104 →
      M.getMem (top + c) = (mem0 m top ret regs).getMem (top + c) := fun c d hc h1 h2 =>
    hst.2.1 _ (by rw [toNat_neg hc (by omega)]; omega) (by rw [toNat_neg hc (by omega)]; omega)
  have s1 := (sv _ 8 rfl (by omega) (by omega)).trans hsv.1
  have s8 := (sv _ 16 rfl (by omega) (by omega)).trans hsv.2.1
  have s9 := (sv _ 24 rfl (by omega) (by omega)).trans hsv.2.2.1
  have s18 := (sv _ 32 rfl (by omega) (by omega)).trans hsv.2.2.2.1
  have s19 := (sv _ 40 rfl (by omega) (by omega)).trans hsv.2.2.2.2.1
  have s20 := (sv _ 48 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.1
  have s21 := (sv _ 56 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.1
  have s22 := (sv _ 64 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.1
  have s23 := (sv _ 72 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.1
  have s24 := (sv _ 80 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.1
  have s25 := (sv _ 88 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.2.1
  have s26 := (sv _ 96 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.2.2.1
  have s27 := (sv _ 104 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.2.2.2
  have eA8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have eA16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  have hWS : WindowsH env top M := F.win.after hst.2.2.2.2
  have hR := And.intro hst.1 (And.intro h9 h18)
  rv_introT hR
  rv_symTH hp with []
  all_goals
    have hlay := env.layout
    obtain ⟨f1, f2, f3, f4⟩ := allocFacts env F.win
    have hW : FrameW (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) M
        (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64) 0#64) :=
      (((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  -- the frame
  · intro a ha
    have hO : ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) := fun h =>
      ha (by unfold HeapW MayWriteH; exact .inr (.inl h))
    rw [hW a hO]
    refine hst.2.2.1 a fun hw => ha ?_
    unfold Wr at hw
    unfold HeapW
    rw [hx2]
    rcases hw with h | h | h | h
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  -- the static data
  · exact EnvH.static_frameW hst.2.2.2.1 hW fun a ⟨h1, h2⟩ => by omega
  -- the heap and the result
  · have hHS' := hs_above F.win (by omega) hHS fun a ha => hW a fun ⟨h1, h2⟩ => by omega
    obtain ⟨h', live', hat', hrel, hsp, -⟩ := hs_post (τ := τ) hlive hHS'
    have hP0 : fromElemFormsP (regs .x12).toNat fs.length = 0 := by simp [fromElemFormsP, hn]
    have h12 : regs .x12 = 0#64 := BitVec.eq_of_toNat_eq hn
    have w0 : (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64)
        0#64).getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64 := by
      rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = regs .x10 from BitVec.add_zero _,
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA8]; omega)), MachineState.getMem_setMem_eq]
    rw [hP0]
    refine ⟨h', live', hat', hrel, [], ⟨by rw [hsp]; exact List.Perm.refl _, by simp⟩, ?_, fun _ => rfl,
      fun h => absurd hn h, w0.trans h12.symm, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    rw [hn, List.replicate_zero]
    refine ⟨0, 8#64, [], [], w0, ?_, ?_, le_refl _, by decide, by simp, .inl ⟨rfl, rfl⟩, rfl,
      fun k h => absurd h (by simp), rfl⟩
    · show MachineState.getMem _ (regs .x10 + 8#64) = _
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA16, eA8]; omega)), MachineState.getMem_setMem_eq]
    · show MachineState.getMem _ (regs .x10 + 16#64) = _
      rw [MachineState.getMem_setMem_eq]; rfl
  -- the code
  · simp only [MachineState.code_setMem]; exact hst.2.2.2.2

/-- **Labels 166 to the return**, composed. -/
theorem drop (F : Fx env p i L need Q ret top rest regs m live τ fs be) {g : LHeap}
    (hA : AllocAt env.alloc m g live) (hst : env.Static m) {R : Reg → Word} {M : MachineState}
    (hC : C166 top ret regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hfa, -⟩ := F.pre
  obtain ⟨cap0, ptr0, buf, ebs, hE⟩ := Ex.of hfa
  have h217 : ∀ R M, D217 env top ret regs m live be ptr0 buf R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 434, ret, top⟩ :: rest, R, M⟩ := fun R M h =>
    d217 F hE h fun R M h' => dfin F (canon_nodup hA.1.2.2.1) hC.2.1 h'
  exact d166 F hA hst hE hC (dloop F hE h217 0) h217

end DropEnd

end Rv64mc.ProofF.Bus.FromElemForms
