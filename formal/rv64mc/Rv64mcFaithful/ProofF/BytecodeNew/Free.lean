/-
  Rv64mcFaithful.ProofF.BytecodeNew.Free

  **A pass's frees** in `Bytecode::new`'s sort loop: `counting_sort` drops `starts` (labels 478 to 486, `free_ok`),
  then the caller's assignment `pairs = ...` drops the old copy `x` (labels 488 to 497, `free2_ok`), each by
  `HoleList::deallocate` (`Alloc.Deallocate.DeallocSpecTC`, the corrected contract) and the inlined `used -= size`,
  back to the loop's head (label 394). The heap's posts are exact: the model's `deallocate` of `starts` (the third
  step of `Heap.countingSortT`), then
  `deallocate x.addr x.size` (`Heap.countingSortT_sortLoop`), the blocks in use going from `N :: starts :: x :: E` to
  `N :: E`. `deallocate`'s stop is ruled out: freeing a block in use never fails on the model (`deallocate_canon`).

  ## Main definitions

  * `Fr1`, `Bk`

  ## Main results

  * `deallocW_sub`, `free_ok`, `free2_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Copy

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.ProofF.Alloc.Hyps (DeallocPre DeallocPost DeallocW DeallocStop)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- After `starts` is freed (label 488): `used` lowered, the blocks in use `N :: x :: E`. -/
def Fr1 (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (ps : List (Word × BitVec 16)) (j c : Nat)
    (P N : Word) (h1 : LHeap) (l₃ : HoleList) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x18 = BitVec.ofNat 64 ps.length <<< 4 ∧ R .x19 = 2056#64 ∧ R .x21 = BitVec.ofNat 64 ps.length ∧
    R .x26 = BitVec.ofNat 64 j + 1#64 ∧ R .x27 = BitVec.ofNat 64 c ∧ R .x22 = P ∧ R .x23 = N ∧
    AllocAt env.alloc M ⟨l₃, h1.used + 16 * ps.length - 2056⟩
      (⟨N.toNat, 16 * ps.length⟩ :: ⟨P.toNat, alignSize (16 * c)⟩ :: E) ∧
    ArrayAt 16 PairAt M N (Model.countingSortRust ps 256 (Model.byteKey j)) ∧
    FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **`deallocate`'s write set at a drop site**: its stack, `first.next`, the holes before and after, the block. -/
theorem deallocW_sub {env : EnvH} {l : HoleList} {regs : Reg → Word} {m : MachineState} {sp a : Word}
    (h2 : regs .x2 = sp) (h10 : regs .x10 = BitVec.ofNat 64 env.alloc.heap + 8#64)
    (e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8) (hh : env.alloc.heap + 16 < 2 ^ 64)
    (hw : DeallocW env l regs m a) :
    (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨ a.toNat = env.alloc.heap + 16 ∨
      (∃ g ∈ l.holes, g.Mem a.toNat) ∨ (Rv64mc.ProofF.Alloc.Hyps.freed regs).Mem a.toNat ∨
      ∃ l', l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = some l' ∧ ∃ g ∈ l'.holes, g.Mem a.toNat := by
  have t8 : (8 : BitVec 64).toNat = 8 := rfl
  rcases hw with e | e | e | e | e
  · rw [h2] at e; exact .inl e
  · rw [e, h10]; right; left; rw [BitVec.toNat_add, e8, t8]; omega
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr e)))

set_option rv_sym.heap true in
/-- **`counting_sort`'s drop of `starts`** (labels 478 to 487), from the placement loop's exit to label 488. -/
theorem free_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 Me : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {ps : List (Word × BitVec 16)} {j c : Nat} {h1 : LHeap} {P S N : Word} {R0 : Reg → Word}
    (hR0 : RegsP env sp ps j c R0) (hH : CpOut env sp M0 E ps c P S N h1 Me)
    (hm : 0 < ps.length) (hmc : ps.length ≤ c) (hc32 : 16 * c < 2 ^ 32)
    (hx : ∀ l₂ l₃ R M, h1.list.allocate (16 * ps.length) 8 = some (N.toNat, 16 * ps.length, l₂) →
      l₂.deallocate S.toNat 2056 = some l₃ → Fr1 env sp M0 E ps j c P N h1 l₃ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PlcOut env P S N ps j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨r2, r9, r8, r18, r19, r21, r26, r27⟩ := hR0
  unfold PlcOut at hI
  rw [r2, r9, r8, r18, r19, r21, r26, r27] at hI
  obtain ⟨h2, h8, h9, h18, h19, h21, h26, h27, h22, h23, h24, hArr, hFW, hSt, hcode⟩ := id hI
  obtain ⟨l₂, hal, hAe, -, hF0, hSte, hcodee⟩ := hH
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
  have hcan0 := hAe.1.2.2.1
  have hbN := hcan0.block _ (List.mem_cons_self ..)
  have hbS := hcan0.block _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hbx := hcan0.block _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Hole.stop] at hbN hbS hbx
  have hbot0 : l₂.bottom = env.alloc.bottom := hAe.1.1
  have htp0 : l₂.top = env.alloc.top := hAe.1.2.1
  -- the allocator at `M`: the placement wrote `starts` and the new copy only
  have hA : AllocAt env.alloc M ⟨l₂, h1.used + 16 * ps.length⟩
      (⟨N.toNat, 16 * ps.length⟩ :: ⟨S.toNat, 2056⟩ :: ⟨P.toNat, alignSize (16 * c)⟩ :: E) := by
    refine allocAt_keep' hAe hFW fun a ha => ⟨fun h1' => ?_, fun g hg hgm => ?_⟩
    · unfold Wn blkW at ha; rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · unfold Wn blkW at ha; rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (hcan0.hole_live hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))).not_mem hgm
          (by simp only [Hole.Mem, Hole.stop]; omega)
      · exact (hcan0.hole_live hg (List.mem_cons_self ..)).not_mem hgm (by simp only [Hole.Mem, Hole.stop]; omega)
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  simp only [List.map_cons, List.sum_cons] at hused
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) l₂.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have hHO := holesOk_of_canon hcan
  have hal2 : alignSize (2056#64).toNat = 2056 := by decide
  have t2056 : (2056#64).toNat = 2056 := rfl
  have hc0 : BitVec.ofNat 64 c ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)] at this
    have : c = 0 := this
    omega
  have hSmem : (⟨S.toNat, 2056⟩ : Hole) ∈ (⟨N.toNat, 16 * ps.length⟩ :: ⟨S.toNat, 2056⟩ ::
      ⟨P.toNat, alignSize (16 * c)⟩ :: E : List Hole) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hNS0 : (⟨N.toNat, 16 * ps.length⟩ : Hole) ≠ ⟨S.toNat, 2056⟩ := fun e => by
    have hd' := (List.pairwise_cons.1 (List.pairwise_append.1 hcan0.disj).2.1).1 _ (List.mem_cons_self ..)
    rw [e] at hd'; simp only [Disj, Hole.stop] at hd'; omega
  obtain ⟨l₃', hd3', hc3, hb3, ht3⟩ := deallocate_canon _ _ _ hcan0 hSmem
  obtain ⟨l₃, hd3, -, -⟩ := Rv64mc.ProofF.Alloc.Hyps.dealloc_allocAt (m' := M) (τ := 0) hA.1 hSmem (fun c h => h)
    (s₀ := 2056) (by show alignSize 2056 = 2056; decide)
  have hl3 : l₃' = l₃ := by
    have : l₂.deallocate S.toNat 2056 = some l₃ := by rw [← hd3]; rfl
    exact Option.some.inj (hd3'.symm.trans this)
  rw [hl3] at hc3 hb3 ht3
  rw [List.erase_cons_tail (by simpa using hNS0), List.erase_cons_head] at hc3
  rw [hbot0] at hb3
  rw [htp0] at ht3
  have hSne := hcan0.addr_ne (List.mem_append_right _ hSmem)
  have hSc : S.toNat = l₂.bottom ∨ l₂.bottom + 16 ≤ S.toNat := by
    have := hcan0.align.1; have := hbS.2.1; simp only at hSne; omega
  have hd := F.hdea l₂
  rv_introT hI
  rv_symT hp stop [788, 976] with [hL] using [hd]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | (rw [e8, show env.alloc.heap + 8 + 16 = env.alloc.heap + env.alloc.bottomOff by rw [I.bo]]; rw [hbo, hbot])
    | (rw [e8, show env.alloc.heap + 8 + 24 = env.alloc.heap + env.alloc.topOff by rw [I.tpo]]; rw [hto, htp])
    | (show S.toNat + alignSize (2056#64).toNat ≤ l₂.top; rw [hal2]; omega)
    | (show ∀ g ∈ l₂.holes, Disj g ⟨S.toNat, alignSize (2056#64).toNat⟩
       rw [hal2]; exact fun g hg => hcan.hole_live hg hSmem)
    | (intro fr st r' m' hs' _
       exfalso
       have h3 : l₂.deallocate S.toNat (alignSize 2056) = none := hs'.2
       rw [hd3] at h3; exact absurd h3 (by simp))
    | exact hw.after (by simp only [*])
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [*])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | (exfalso; exact hc0 (by assumption))
    | omega
  -- the continuation: `starts` freed, `used` lowered
  rw [show alignSize 2056 = 2056 by decide] at hd3
  simp only [hal2, hd3] at hret1_16
  obtain ⟨hH3, -, hx11⟩ := hret1_16
  have hkD : ∀ a : Word, ¬ ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      a.toNat = env.alloc.heap + 16 ∨ (∃ g ∈ l₂.holes, g.Mem a.toNat) ∨
      (⟨S.toNat, 2056⟩ : Hole).Mem a.toNat ∨ ∃ g ∈ l₃.holes, g.Mem a.toNat) → m1.getMem a = M.getMem a := by
    intro a ha
    refine hret1_14 a fun hw' => ha ?_
    rcases deallocW_sub rfl rfl e8 (by omega) hw' with h3 | h3 | h3 | h3 | ⟨l', hl', h3⟩
    · exact .inl h3
    · exact .inr (.inl h3)
    · exact .inr (.inr (.inl h3))
    · have h4 : (⟨S.toNat, alignSize (2056#64).toNat⟩ : Hole).Mem a.toNat := h3
      rw [hal2] at h4
      exact .inr (.inr (.inr (.inl h4)))
    · have : l₂.deallocate S.toNat (alignSize (2056#64).toNat) = some l' := hl'
      rw [hal2, hd3] at this
      cases this
      exact .inr (.inr (.inr (.inr h3)))
  have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := by
    intro o ho
    rw [I.fs, I.bo, I.tpo, I.po] at ho
    have ho' : o = 8 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by simpa using ho
    unfold memNat
    rw [hkD _ ?_]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩)
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    · simp only [Hole.Mem, Hole.stop] at h3; omega
    · have := hc3.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
  have hHA3 : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
      l₃.holes := by
    rw [I.so, I.no, I.fn]; rw [e8] at hH3; exact hH3
  have hu0 : (m1.getMem (BitVec.ofNat 64 env.alloc.heap)).toNat = h1.used + 16 * ps.length := by
    have hk : ¬ ((env.stackLimit.toNat ≤ (BitVec.ofNat 64 env.alloc.heap).toNat ∧
        (BitVec.ofNat 64 env.alloc.heap).toNat < sp.toNat) ∨
        (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap + 16 ∨
        (∃ g ∈ l₂.holes, g.Mem (BitVec.ofNat 64 env.alloc.heap).toNat) ∨
        (⟨S.toNat, 2056⟩ : Hole).Mem (BitVec.ofNat 64 env.alloc.heap).toNat ∨
        ∃ g ∈ l₃.holes, g.Mem (BitVec.ofNat 64 env.alloc.heap).toNat) := by
      rw [eH]
      rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩)
      · omega
      · omega
      · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
      · simp only [Hole.Mem, Hole.stop] at h3; omega
      · have := hc3.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    rw [hkD _ hk, ← memNat_word eH]
    have := huo
    rw [I.uo, Nat.add_zero] at this
    exact this
  have hv : (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11).toNat =
      (h1.used + 16 * ps.length) - (⟨S.toNat, 2056⟩ : Hole).size := by
    rw [BitVec.toNat_sub, hu0, hx11]; simp only; omega
  obtain ⟨hA3, -⟩ := dealloc_step (own := [⟨S.toNat, 2056⟩]) (τ := 0) hA (List.mem_singleton_self _)
    (fun b hb => by rw [List.mem_singleton.1 hb]; exact hSmem) (by rw [show alignSize 2056 = 2056 by decide]; exact hd3)
    hHA3 hkeep I.uo eH hv
  rw [List.erase_cons_tail (by simpa using hNS0), List.erase_cons_head] at hA3
  -- the new copy is kept by the free
  have hkN : ∀ z : Word, N.toNat ≤ z.toNat → z.toNat < N.toNat + 16 * ps.length →
      (m1.setMem (BitVec.ofNat 64 env.alloc.heap) (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)).getMem z =
        M.getMem z := by
    intro z h3 h4
    have hzN : (⟨N.toNat, 16 * ps.length⟩ : Hole).Mem z.toNat := ⟨h3, by simp only [Hole.stop]; omega⟩
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eH]; omega)), hkD z ?_]
    rintro (⟨h5, -⟩ | h5 | ⟨g, hg, hgm⟩ | h5 | ⟨g, hg, hgm⟩)
    · omega
    · omega
    · exact (hcan.hole_live hg (List.mem_cons_self ..)).not_mem hgm hzN
    · have hd' := (List.pairwise_cons.1 (List.pairwise_append.1 hcan0.disj).2.1).1 _ (List.mem_cons_self ..)
      simp only [Disj, Hole.stop, Hole.Mem] at hd' h5 hzN; omega
    · exact (hc3.hole_live hg (List.mem_cons_self ..)).not_mem hgm hzN
  refine hx l₂ l₃ _ _ hal hd3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have e : h1.used + 16 * ps.length - (⟨S.toNat, 2056⟩ : Hole).size = h1.used + 16 * ps.length - 2056 := rfl
    rw [e] at hA3; exact hA3
  · have hlen : (Model.countingSortRust ps 256 (Model.byteKey j)).length = ps.length :=
      (Model.countingSortRust_perm _ _ _ fun x _ => Model.byteKey_lt j x).length_eq
    exact arrayAt_keep (Nat.mod_eq_zero_of_dvd hbN.2.1) (by rw [hlen]; omega) hArr
      fun z h3 h4 => hkN z h3 (by rw [hlen] at h4; exact h4)
  · refine FrameW.setMem (FrameW.trans (FrameW.trans hF0 hFW fun a hw' => ?_) hret1_14
      fun a hw' => ?_) (Or.inr (Or.inr (Or.inl ⟨by rw [eH], by rw [eH]; omega⟩)))
    · have hl := (List.pairwise_append.1 hcan0.disj).2.1
      unfold Wn blkW at hw'
      rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        have hd' := (List.pairwise_cons.1 (List.pairwise_cons.1 hl).2).1 b (List.mem_cons_of_mem _ hb)
        simp only [Disj, Hole.stop, Hole.Mem] at hd' hbm; omega
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        have hd' := (List.pairwise_cons.1 hl).1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
        simp only [Disj, Hole.stop, Hole.Mem] at hd' hbm; omega
    · rcases deallocW_sub rfl rfl e8 (by omega) hw' with h3 | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨l', hl', g, hg, hgm⟩
      · exact Or.inl h3
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have := hcan.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hcan.hole_live hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))).not_mem
          ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
      · have h4 : (⟨S.toNat, alignSize (2056#64).toNat⟩ : Hole).Mem a.toNat := h3
        rw [hal2] at h4
        simp only [Hole.Mem, Hole.stop] at h4
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        have hl := (List.pairwise_append.1 hcan0.disj).2.1
        have hd' := (List.pairwise_cons.1 (List.pairwise_cons.1 hl).2).1 b (List.mem_cons_of_mem _ hb)
        simp only [Disj, Hole.stop, Hole.Mem] at hd' hbm; omega
      · have : l₂.deallocate S.toNat (alignSize (2056#64).toNat) = some l' := hl'
        rw [hal2, hd3] at this
        cases this
        have := hc3.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hc3.hole_live hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))).not_mem
          ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
  · exact EnvH.static_setMem hret1_15 (by rw [eH]; omega)
  · simp only [MachineState.code_setMem, hret1_17, hcode, hcodee]

/-- After the old copy is freed (label 394): `used` lowered again, the blocks in use `N :: E`. -/
def Bk (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (ps : List (Word × BitVec 16)) (j c : Nat)
    (N : Word) (h1 : LHeap) (l₄ : HoleList) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x18 = BitVec.ofNat 64 ps.length <<< 4 ∧ R .x19 = 2056#64 ∧ R .x21 = BitVec.ofNat 64 ps.length ∧
    R .x26 = BitVec.ofNat 64 j + 1#64 ∧ R .x23 = N ∧
    AllocAt env.alloc M ⟨l₄, h1.used + 16 * ps.length - 2056 - alignSize (16 * c)⟩
      (⟨N.toNat, 16 * ps.length⟩ :: E) ∧
    ArrayAt 16 PairAt M N (Model.countingSortRust ps 256 (Model.byteKey j)) ∧
    FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

set_option rv_sym.heap true in
/-- **The caller's drop of the old copy** (labels 488 to 497), from label 488 to the loop's head (label 394):
`deallocate` of `x`, `used` lowered, the model's `deallocate x.addr x.size`. -/
theorem free2_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {ps : List (Word × BitVec 16)} {j c : Nat} {h1 : LHeap} {P N : Word} {l₃ : HoleList}
    (hm : 0 < ps.length) (hmc : ps.length ≤ c) (hc32 : 16 * c < 2 ^ 32)
    (hx : ∀ l₄ R M, l₃.deallocate P.toNat (alignSize (16 * c)) = some l₄ → Bk env sp M0 E ps j c N h1 l₄ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 788, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Fr1 env sp M0 E ps j c P N h1 l₃ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 976, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨h2, h9, h8, h18, h19, h21, h26, h27, h22, h23, hA, hArr, hF0, hSt, hcode⟩ := id hI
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
  have hbx := hcan.block _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hbN hbx
  have hxa : 16 * c ≤ alignSize (16 * c) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hxa' : alignSize (16 * c) ≤ 16 * c + 16 := by unfold alignSize alignUp minSize; omega
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) l₃.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have hHO := holesOk_of_canon hcan
  have hsz : (BitVec.ofNat 64 c <<< 4).toNat = 16 * c := shl4_toNat (by omega)
  have hl := (List.pairwise_append.1 hcan.disj).2.1
  have hXmem : (⟨P.toNat, alignSize (16 * c)⟩ : Hole) ∈ (⟨N.toNat, 16 * ps.length⟩ ::
      ⟨P.toNat, alignSize (16 * c)⟩ :: E : List Hole) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hNX : Disj ⟨N.toNat, 16 * ps.length⟩ ⟨P.toNat, alignSize (16 * c)⟩ :=
    (List.pairwise_cons.1 hl).1 _ (List.mem_cons_self ..)
  have hNX0 : (⟨N.toNat, 16 * ps.length⟩ : Hole) ≠ ⟨P.toNat, alignSize (16 * c)⟩ := fun e => by
    have hd' := hNX; rw [e] at hd'; simp only [Disj, Hole.stop] at hd'; omega
  obtain ⟨l₄, hd4, hc4, hb4, ht4⟩ := deallocate_canon _ _ _ hcan hXmem
  rw [List.erase_cons_tail (by simpa using hNX0), List.erase_cons_head] at hc4
  rw [hbot] at hb4
  rw [htp] at ht4
  have hd4' : l₃.deallocate P.toNat (alignSize (BitVec.ofNat 64 c <<< 4).toNat) = some l₄ := by
    rw [hsz]; exact hd4
  have hPne := hcan.addr_ne (List.mem_append_right _ hXmem)
  have hPc : P.toNat = l₃.bottom ∨ l₃.bottom + 16 ≤ P.toNat := by
    have hb8 := hcan.align.1
    have hbx' := hbx
    dsimp only at hb8 hbx' hPne
    omega
  have hd := F.hdea l₃
  rv_introT hI
  rv_symT hp stop [788] with [hL] using [hd]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | (show P.toNat + alignSize (BitVec.ofNat 64 c <<< 4).toNat ≤ l₃.top; rw [hsz]; omega)
    | (show ∀ g ∈ l₃.holes, Disj g ⟨P.toNat, alignSize (BitVec.ofNat 64 c <<< 4).toNat⟩
       rw [hsz]; exact fun g hg => hcan.hole_live hg hXmem)
    | (intro fr st r' m' hs' _
       exfalso
       have h3 : l₃.deallocate P.toNat (alignSize (BitVec.ofNat 64 c <<< 4).toNat) = none := hs'.2
       rw [hd4'] at h3; exact absurd h3 (by simp))
    | exact hw.after (by simp only [*])
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [*])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | (show memNat M ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 16) = l₃.bottom
       rw [e8, show env.alloc.heap + 8 + 16 = env.alloc.heap + env.alloc.bottomOff by rw [I.bo]]; rw [hbo, hbot])
    | (show memNat M ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 24) = l₃.top
       rw [e8, show env.alloc.heap + 8 + 24 = env.alloc.heap + env.alloc.topOff by rw [I.tpo]]; rw [hto, htp])
    | (show (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat % 8 = 0; omega)
    | (show P.toNat % 8 = 0; exact Nat.mod_eq_zero_of_dvd hbx.2.1)
    | omega
  -- the continuation: the old copy freed, `used` lowered
  simp only [hd4'] at hret1_16
  obtain ⟨hH4, -, hx11⟩ := hret1_16
  rw [hsz] at hx11
  have hkD : ∀ a : Word, ¬ ((env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      a.toNat = env.alloc.heap + 16 ∨ (∃ g ∈ l₃.holes, g.Mem a.toNat) ∨
      (⟨P.toNat, alignSize (16 * c)⟩ : Hole).Mem a.toNat ∨ ∃ g ∈ l₄.holes, g.Mem a.toNat) →
      m1.getMem a = M.getMem a := by
    intro a ha
    refine hret1_14 a fun hw' => ha ?_
    rcases deallocW_sub rfl rfl e8 (by omega) hw' with h3 | h3 | h3 | h3 | ⟨l', hl', h3⟩
    · exact .inl h3
    · exact .inr (.inl h3)
    · exact .inr (.inr (.inl h3))
    · have h4 : (⟨P.toNat, alignSize (BitVec.ofNat 64 c <<< 4).toNat⟩ : Hole).Mem a.toNat := h3
      rw [hsz] at h4
      exact .inr (.inr (.inr (.inl h4)))
    · have : l₃.deallocate P.toNat (alignSize (BitVec.ofNat 64 c <<< 4).toNat) = some l' := hl'
      rw [hd4'] at this
      cases this
      exact .inr (.inr (.inr (.inr h3)))
  have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := by
    intro o ho
    rw [I.fs, I.bo, I.tpo, I.po] at ho
    have ho' : o = 8 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by simpa using ho
    unfold memNat
    rw [hkD _ ?_]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨g, hg, hgm⟩)
    · omega
    · omega
    · have := hcan.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
    · simp only [Hole.Mem, Hole.stop] at h3; omega
    · have := hc4.hole g hg; simp only [Hole.Mem, Hole.stop] at hgm this; omega
  have hHA4 : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
      l₄.holes := by
    rw [I.so, I.no, I.fn]; rw [e8] at hH4; exact hH4
  have hu0 : (m1.getMem (BitVec.ofNat 64 env.alloc.heap)).toNat = h1.used + 16 * ps.length - 2056 := by
    have hk : ¬ ((env.stackLimit.toNat ≤ (BitVec.ofNat 64 env.alloc.heap).toNat ∧
        (BitVec.ofNat 64 env.alloc.heap).toNat < sp.toNat) ∨
        (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap + 16 ∨
        (∃ g ∈ l₃.holes, g.Mem (BitVec.ofNat 64 env.alloc.heap).toNat) ∨
        (⟨P.toNat, alignSize (16 * c)⟩ : Hole).Mem (BitVec.ofNat 64 env.alloc.heap).toNat ∨
        ∃ g ∈ l₄.holes, g.Mem (BitVec.ofNat 64 env.alloc.heap).toNat) := by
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
      (h1.used + 16 * ps.length - 2056) - (⟨P.toNat, alignSize (16 * c)⟩ : Hole).size := by
    rw [BitVec.toNat_sub, hu0, hx11]; simp only; omega
  obtain ⟨hA4, -⟩ := dealloc_step (own := [⟨P.toNat, alignSize (16 * c)⟩]) (τ := 0) hA (List.mem_singleton_self _)
    (fun b hb => by rw [List.mem_singleton.1 hb]; exact hXmem)
    (by show l₃.deallocate P.toNat (alignSize (alignSize (16 * c))) = some l₄
        rw [alignSize_eq hbx.2.2.1 hbx.1]; exact hd4)
    hHA4 hkeep I.uo eH hv
  rw [List.erase_cons_tail (by simpa using hNX0), List.erase_cons_head] at hA4
  have hkN : ∀ z : Word, N.toNat ≤ z.toNat → z.toNat < N.toNat + 16 * ps.length →
      (m1.setMem (BitVec.ofNat 64 env.alloc.heap) (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)).getMem z =
        M.getMem z := by
    intro z h3 h4
    have hzN : (⟨N.toNat, 16 * ps.length⟩ : Hole).Mem z.toNat := ⟨h3, by simp only [Hole.stop]; omega⟩
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eH]; omega)), hkD z ?_]
    rintro (⟨h5, -⟩ | h5 | ⟨g, hg, hgm⟩ | h5 | ⟨g, hg, hgm⟩)
    · omega
    · omega
    · exact (hcan.hole_live hg (List.mem_cons_self ..)).not_mem hgm hzN
    · exact hNX.not_mem hzN h5
    · exact (hc4.hole_live hg (List.mem_cons_self ..)).not_mem hgm hzN
  refine hx l₄ _ _ hd4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA4, ?_, ?_, ?_, ?_⟩
  · have hlen : (Model.countingSortRust ps 256 (Model.byteKey j)).length = ps.length :=
      (Model.countingSortRust_perm _ _ _ fun x _ => Model.byteKey_lt j x).length_eq
    exact arrayAt_keep (Nat.mod_eq_zero_of_dvd hbN.2.1) (by rw [hlen]; omega) hArr
      fun z h3 h4 => hkN z h3 (by rw [hlen] at h4; exact h4)
  · refine FrameW.setMem (FrameW.trans hF0 hret1_14 fun a hw' => ?_)
      (Or.inr (Or.inr (Or.inl ⟨by rw [eH], by rw [eH]; omega⟩)))
    rcases deallocW_sub rfl rfl e8 (by omega) hw' with h3 | h3 | ⟨g, hg, hgm⟩ | h3 | ⟨l', hl', g, hg, hgm⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      exact (hcan.hole_live hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))).not_mem
        ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
    · have h4 : (⟨P.toNat, alignSize (BitVec.ofNat 64 c <<< 4).toNat⟩ : Hole).Mem a.toNat := h3
      rw [hsz] at h4
      simp only [Hole.Mem, Hole.stop] at h4
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      have hd' := (List.pairwise_cons.1 (List.pairwise_cons.1 hl).2).1 b hb
      simp only [Disj, Hole.stop, Hole.Mem] at hd' hbm; omega
    · have : l₃.deallocate P.toNat (alignSize (BitVec.ofNat 64 c <<< 4).toNat) = some l' := hl'
      rw [hd4'] at this
      cases this
      have := hc4.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      exact (hc4.hole_live hg (List.mem_cons_of_mem _ hb)).not_mem ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
  · exact EnvH.static_setMem hret1_15 (by rw [eH]; omega)
  · simp only [MachineState.code_setMem, hret1_17, hcode]

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.free_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.free_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.free2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.free2_ok
