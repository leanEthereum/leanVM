/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group

  **The drop of the sorted pairs** after `group_by_word`'s grouping loop (labels 562 to 576): `deallocate` of the
  final copy `N` (`16 m` bytes, `HoleList::deallocate` by `Alloc.Deallocate.DeallocSpecTC`), `used` lowered. The
  heap's post is exact: the model's `deallocate N (16 m)`, the blocks in use going from `N :: E` to `E`. The store of
  label 573 into the function's frame (`sp + 32`) widens the frame.

  ## Main definitions

  * `PfIn`, `PfOut`

  ## Main results

  * `pfree_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Collect

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB (add_ofNat)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **The pairs' drop's entry** (label 562): the final copy `N` of `m` pairs in `s7`, its size in `s2`, the
allocator in memory with `N :: E` in use. -/
def PfIn (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (m : Nat) (N : Word) (h : LHeap)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x23 = N ∧ R .x18 = BitVec.ofNat 64 m <<< 4 ∧
    AllocAt env.alloc M h (⟨N.toNat, 16 * m⟩ :: E) ∧ 0 < m ∧ 16 * m < 2 ^ 32 ∧
    FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **After the drop** (label 577): the model's `deallocate`, the allocator in memory with `E` in use. -/
def PfOut (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (m : Nat) (N : Word) (h : LHeap)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧
    ∃ l', h.list.deallocate N.toNat (16 * m) = some l' ∧ AllocAt env.alloc M ⟨l', h.used - 16 * m⟩ E ∧
    FrameW (fun a => Wr env sp E a ∨ a = sp + 32#64) M0 M ∧ env.Static M ∧ M.code = M0.code

set_option rv_sym.heap true in
/-- **The pairs' drop** (labels 562 to 576). -/
theorem pfree_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0) {E : List Hole} {m : Nat} {N : Word} {h : LHeap}
    (hx : ∀ R M, PfOut env sp M0 E m N h R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1154, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PfIn env sp M0 E m N h R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1124, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨h2, h9, h23, h18, hA, hm, hm32, hF0, hSt, hcode⟩ := id hI
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal16 := F.al
  have htop := F.top
  have I := img_of F.hae
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have hok := env.alloc_ok
  have hheap := I.heap
  have hstat := I.stat
  have hok' : env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap :=
    hok.2.2.2.2
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  simp only [List.map_cons, List.sum_cons] at hused
  have hbN := hcan.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hbN
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) h.list.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have hHO := holesOk_of_canon hcan
  have hsz : (BitVec.ofNat 64 m <<< 4).toNat = 16 * m := shl4_toNat (by omega)
  have halS : alignSize (16 * m) = 16 * m := alignSize_eq ⟨2 * m, by omega⟩ (by simp only [minSize]; omega)
  have hl := (List.pairwise_append.1 hcan.disj).2.1
  have hXmem : (⟨N.toNat, 16 * m⟩ : Hole) ∈ (⟨N.toNat, 16 * m⟩ :: E : List Hole) := List.mem_cons_self ..
  obtain ⟨l', hd4, hc4, hb4, ht4⟩ := deallocate_canon _ _ _ hcan hXmem
  rw [List.erase_cons_head] at hc4
  rw [hbot] at hb4
  rw [htp] at ht4
  have hd4' : h.list.deallocate N.toNat (alignSize (BitVec.ofNat 64 m <<< 4).toNat) = some l' := by
    rw [hsz, halS]; exact hd4
  have hPne := hcan.addr_ne (List.mem_append_right _ hXmem)
  have hPc : N.toNat = h.list.bottom ∨ h.list.bottom + 16 ≤ N.toNat := by
    have hb8 := hcan.align.1
    have hbx' := hbN
    dsimp only at hb8 hbx' hPne
    omega
  have e32 : (sp + 32#64).toNat = sp.toNat + 32 := toNat_add_ofNat (by omega)
  have hd := F.hdea h.list
  rv_introT hI
  rv_symT hp stop [1154] with [hL] using [hd]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | (show N.toNat + alignSize (BitVec.ofNat 64 m <<< 4).toNat ≤ h.list.top; rw [hsz, halS]; omega)
    | (show ∀ g ∈ h.list.holes, Disj g ⟨N.toNat, alignSize (BitVec.ofNat 64 m <<< 4).toNat⟩
       rw [hsz, halS]; exact fun g hg => hcan.hole_live hg hXmem)
    | (intro fr st r' m' hs' _
       exfalso
       have h3 : h.list.deallocate N.toNat (alignSize (BitVec.ofNat 64 m <<< 4).toNat) = none := hs'.2
       rw [hd4'] at h3; exact absurd h3 (by simp))
    | exact hw.after (by simp only [*])
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [MachineState.code_setMem, *])).noCodeAt (hw.stackObj (by omega) (by omega))
        (by omega)
    | exact (hw.after (by simp only [MachineState.code_setMem, *])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | (show memNat M ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 16) = h.list.bottom
       rw [e8, show env.alloc.heap + 8 + 16 = env.alloc.heap + env.alloc.bottomOff by rw [I.bo]]; rw [hbo, hbot])
    | (show memNat M ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 24) = h.list.top
       rw [e8, show env.alloc.heap + 8 + 24 = env.alloc.heap + env.alloc.topOff by rw [I.tpo]]; rw [hto, htp])
    | (show (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat % 8 = 0; omega)
    | (show N.toNat % 8 = 0; exact Nat.mod_eq_zero_of_dvd hbN.2.1)
    | omega
  -- the continuation: the pairs freed, `used` lowered
  simp only [hd4'] at hret1_16
  obtain ⟨hH4, -, hx11⟩ := hret1_16
  rw [hsz, halS] at hx11
  have hkD : ∀ a : Word, ¬ ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      a.toNat = env.alloc.heap + 16 ∨ (∃ g ∈ h.list.holes, g.Mem a.toNat) ∨
      (⟨N.toNat, 16 * m⟩ : Hole).Mem a.toNat ∨ ∃ g ∈ l'.holes, g.Mem a.toNat) →
      m1.getMem a = M.getMem a := by
    intro a ha
    refine hret1_14 a fun hw' => ha ?_
    rcases deallocW_sub rfl rfl e8 (by omega) hw' with h3 | h3 | h3 | h3 | ⟨l'', hl', h3⟩
    · exact .inl h3
    · exact .inr (.inl h3)
    · exact .inr (.inr (.inl h3))
    · have h4 : (⟨N.toNat, alignSize (BitVec.ofNat 64 m <<< 4).toNat⟩ : Hole).Mem a.toNat := h3
      rw [hsz, halS] at h4
      exact .inr (.inr (.inr (.inl h4)))
    · have : h.list.deallocate N.toNat (alignSize (BitVec.ofNat 64 m <<< 4).toNat) = some l'' := hl'
      rw [hd4'] at this
      cases this
      exact .inr (.inr (.inr (.inr h3)))
  -- the memory after the frame store, before `used`'s
  have hM1 : ∀ x, x < 2 ^ 64 → x ≠ sp.toNat + 32 →
      memNat (m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64))) x = memNat m1 x := fun x hx hne =>
    memNat_setMem_ne hx (by rw [e32]; exact hne)
  have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat (m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64))) (env.alloc.heap + o) =
        memNat M (env.alloc.heap + o) := by
    intro o ho
    rw [I.fs, I.bo, I.tpo, I.po] at ho
    have ho' : o = 8 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by simpa using ho
    rw [hM1 _ (by omega) (by omega)]
    unfold memNat
    rw [hkD _ ?_]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩)
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    · simp only [Hole.Mem, Hole.stop] at h3; omega
    · have := hc4.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
  have hHA4 : HolesAt (memNat (m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64)))) env.alloc.sizeOff env.alloc.nextOff
      (env.alloc.heap + env.alloc.firstNextOff) l'.holes := by
    rw [I.so, I.no, I.fn]; rw [e8] at hH4
    refine holesAt_congr hH4 (hM1 _ (by omega) (by omega)) fun g hg => ?_
    have := hc4.hole g hg
    simp only [Hole.stop, minSize] at this
    exact ⟨hM1 _ (by omega) (by omega), hM1 _ (by omega) (by omega)⟩
  have hu0 : (m1.getMem (BitVec.ofNat 64 env.alloc.heap)).toNat = h.used := by
    have hk : ¬ ((env.stackLimit.toNat ≤ (BitVec.ofNat 64 env.alloc.heap).toNat ∧
        (BitVec.ofNat 64 env.alloc.heap).toNat < sp.toNat) ∨
        (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap + 16 ∨
        (∃ g ∈ h.list.holes, g.Mem (BitVec.ofNat 64 env.alloc.heap).toNat) ∨
        (⟨N.toNat, 16 * m⟩ : Hole).Mem (BitVec.ofNat 64 env.alloc.heap).toNat ∨
        ∃ g ∈ l'.holes, g.Mem (BitVec.ofNat 64 env.alloc.heap).toNat) := by
      rw [eH]
      rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩)
      · omega
      · omega
      · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
      · simp only [Hole.Mem, Hole.stop] at h3; omega
      · have := hc4.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    rw [hkD _ hk, ← memNat_word eH]
    have := huo
    rw [I.uo, Nat.add_zero] at this
    exact this
  have hv : (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11).toNat =
      h.used - (⟨N.toNat, 16 * m⟩ : Hole).size := by
    rw [BitVec.toNat_sub, hu0, hx11]; simp only; omega
  obtain ⟨hA4, -⟩ := dealloc_step (M1 := m1.setMem (sp + 32#64) (m1.getMem (sp + 128#64)))
    (own := [⟨N.toNat, 16 * m⟩]) (τ := 0) hA (List.mem_singleton_self _)
    (fun b hb => by rw [List.mem_singleton.1 hb]; exact hXmem)
    (by show h.list.deallocate N.toNat (alignSize (16 * m)) = some l'; rw [halS]; exact hd4)
    hHA4 hkeep I.uo eH hv
  rw [List.erase_cons_head] at hA4
  refine hx _ _ ?_
  refine ⟨rfl, rfl, l', hd4, hA4, ?_, ?_, ?_⟩
  · refine FrameW.setMem (FrameW.setMem (FrameW.trans (hF0.mono fun a h => Or.inl h) hret1_14
      fun a hw' => ?_) (Or.inr rfl)) (Or.inl (Or.inr (Or.inr (Or.inl ⟨by rw [eH], by rw [eH]; omega⟩))))
    refine Or.inl ?_
    rcases deallocW_sub rfl rfl e8 (by omega) hw' with h3 | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨l'', hl', g, hg, hgm⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      exact (hcan.hole_live hg (List.mem_cons_of_mem _ hb)).not_mem ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
    · have h4 : (⟨N.toNat, alignSize (BitVec.ofNat 64 m <<< 4).toNat⟩ : Hole).Mem a.toNat := h3
      rw [hsz, halS] at h4
      simp only [Hole.Mem, Hole.stop] at h4
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      have hd' := (List.pairwise_cons.1 hl).1 b hb
      simp only [Disj, Hole.stop, Hole.Mem] at hd' hbm; omega
    · have : h.list.deallocate N.toNat (alignSize (BitVec.ofNat 64 m <<< 4).toNat) = some l'' := hl'
      rw [hd4'] at this
      cases this
      have := hc4.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      exact (hc4.hole_live hg hb).not_mem ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
  · exact EnvH.static_setMem (EnvH.static_setMem_stack hret1_15 (by omega)) (by rw [eH]; omega)
  · simp only [MachineState.code_setMem, hret1_17, hcode]

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.pfree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.pfree_ok
