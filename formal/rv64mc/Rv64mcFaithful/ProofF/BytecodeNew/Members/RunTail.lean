/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunTail

  The end of `block_members` in `Bytecode::new` (labels 730 to 758 and 773 to 801, regions R15's end and R16): `sorted`
  freed (`unfree_run`, label 735), then with a group `order` freed (778), `members`' elements dropped (every
  `Vec<u16>` already taken, capacity 0, so the loop 787 to 790 frees nothing and the free at 796 never runs) and
  `members`' buffer freed (754); with no group nothing (slot `0x20` is `0`). Each free is `deallocate`
  (`Alloc.Deallocate.DeallocSpecTC`, `ProofF.Heap.dealloc_site`: the model's `deallocate`, never stopping on a block in
  use) and `used` lowered. All reach label 759.

  ## Main results

  * `deallocPre_simple`, `sfree_run`, `tail_zero`, `ofree_run`, `elem_ok`, `mfree_run`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunMap

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- `deallocate(&ALLOCATOR.holes, ptr, 8, size)`'s arguments. -/
def dregs (heap : Nat) (ptr size : Word) (r : Reg) : Word :=
  if r = .x10 then BitVec.ofNat 64 heap + 8#64 else if r = .x11 then ptr else if r = .x12 then 8#64 else size

/-- **`deallocate`'s corrected precondition** at a free of block `b` in use, for the arguments `dregs`. -/
theorem deallocPre_simple {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} {b : Hole} {ptr size : Word}
    (hae : env.alloc = AllocEnv.image) (hA : AllocAt env.alloc M g lv) (hb : b ∈ lv) (hptr : ptr.toNat = b.addr)
    (hs : alignSize size.toNat = b.size) :
    Rv64mc.ProofF.Alloc.Deallocate.DeallocPreC env g.list (dregs env.alloc.heap ptr size) M := by
  have I := img_of hae
  refine Rv64mc.ProofF.Alloc.Deallocate.deallocPreC_of_allocAt hae hA hb ?_ hptr hs ⟨1, rfl⟩
  show (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = _
  rw [I.heap]; rfl

set_option rv_sym.heap true in
/-- **`sorted` freed** (labels 730 to 742): the model's `deallocate`, to label 743 with the result's pointer
reloaded from slot `0x50`. -/
theorem sfree_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {d : Nat} {D : Word} (hd : d ≤ 16384)
    (hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x26 = D ∧ R .x27 = BitVec.ofNat 64 (8 * d))
    (hA : AllocAt env.alloc M g lv) (hb : (⟨D.toNat, alignSize (8 * d)⟩ : Hole) ∈ lv) (hSt : env.Static M)
    (hc : M.code = M0.code)
    (hk : ∀ l' R' M', g.list.deallocate D.toNat (alignSize (8 * d)) = some l' →
      (R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x18 = R .x18 ∧ R' .x19 = R .x19 ∧
        R' .x20 = R .x20 ∧ R' .x21 = R .x21 ∧ R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x24 = R .x24 ∧
        R' .x25 = R .x25 ∧ R' .x26 = R .x26 ∧ R' .x27 = M'.getMem (sp + 80#64)) →
      AllocAt env.alloc M' ⟨l', g.used - alignSize (8 * d)⟩ (lv.erase ⟨D.toNat, alignSize (8 * d)⟩) →
      FrameW (StepW env (lv.erase ⟨D.toNat, alignSize (8 * d)⟩) sp) M M' → env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1486, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1460, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok' := env.alloc_ok.2.2.2.2
  have hdea := F.hdea g.list
  have hR' := hR
  obtain ⟨r2, r9, r8, r26, r27⟩ := hR'
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hsz : (BitVec.ofNat 64 (8 * d)).toNat = 8 * d := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩, p15⟩ :=
    deallocPre_simple (ptr := D) (size := BitVec.ofNat 64 (8 * d)) F.hae hA hb rfl (by rw [hsz])
  rv_introT hR
  rv_symTH hp stop [1486] with [hL] using [hdea]
  all_goals try first
    | exact p6.1 | exact p6.2 | exact p13 | exact p14
  · intro fr st r' m' hs _
    exact (deallocStop_false hA hb (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hs).elim
  obtain ⟨l2, hd2, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image F.hae) hA hb
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact e8)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hret1_14 hret1_16 eH rfl
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
  dsimp only at hd2 hA4
  have e80 : (sp + 80#64).toNat = sp.toNat + 80 := toNat_add_ofNat (by omega)
  refine hk l2 _ _ hd2 ⟨rfl, r8.symm, r9.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r26.symm, ?_⟩ hA4 hF4
    (EnvH.static_setMem hret1_15 (by rw [eH]; omega)) (by rw [MachineState.code_setMem, hret1_17])
  exact (MachineState.getMem_setMem_ne fun h => by
    have := congrArg BitVec.toNat h; rw [e80, eH] at this; omega).symm

set_option rv_sym.heap true in
/-- **No group** (labels 743 to 746): the flag set, to label 747 with the length and the next chunk's start
reloaded. -/
theorem tail_zero {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp : Word} {M0 : MachineState}
    (hw : WindowsH env sp M0) (hal : sp.toNat % 16 = 0) (htop : sp.toNat + 0xc8 ≤ 0xc0000000)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) {R : Reg → Word} {M : MachineState} (r2 : R .x2 = sp)
    (h58 : ¬ M.getMem (sp + 88#64) = 0#64)
    (hk : ∀ R', R' .x2 = sp → R' .x8 = R .x8 → R' .x9 = R .x9 → R' .x19 = R .x19 → R' .x20 = R .x20 →
      R' .x24 = R .x24 → R' .x25 = R .x25 → R' .x27 = R .x27 → R' .x12 = M.getMem (sp + 40#64) →
      R' .x26 = M.getMem (sp + 48#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1494, ret, top⟩ :: rest, R', M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1486, ret, top⟩ :: rest, R, M⟩ := by
  rv_introT r2
  rv_symTH hp stop [1494, 1546] with [_hL]
  · exact absurd (by assumption) h58
  · refine hk _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

set_option rv_sym.heap true in
/-- **`members`' buffer freed** (labels 747 to 758): with capacity `0` nothing, else the model's `deallocate` of
`32 cm` bytes at `q`; to label 759. -/
theorem mfree_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {cm : Nat} {q : Word} (hcm : cm ≤ 65536)
    (hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x20 = q)
    (h20 : M.getMem (sp + 32#64) = BitVec.ofNat 64 cm) (hA : AllocAt env.alloc M g lv) (hSt : env.Static M)
    (hc : M.code = M0.code)
    (hk0 : cm = 0 → ∀ R', R' .x2 = sp → R' .x8 = R .x8 → R' .x9 = R .x9 → R' .x19 = R .x19 →
      R' .x24 = R .x24 → R' .x25 = R .x25 → R' .x26 = R .x26 → R' .x27 = R .x27 → R' .x12 = R .x12 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1518, ret, top⟩ :: rest, R', M⟩)
    (hk1 : 0 < cm → (⟨q.toNat, alignSize (32 * cm)⟩ : Hole) ∈ lv → ∀ l' R' M',
      g.list.deallocate q.toNat (alignSize (32 * cm)) = some l' →
      (R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x19 = R .x19 ∧ R' .x24 = R .x24 ∧
        R' .x25 = R .x25 ∧ R' .x26 = R .x26 ∧ R' .x27 = R .x27 ∧ R' .x12 = M'.getMem (sp + 40#64)) →
      AllocAt env.alloc M' ⟨l', g.used - alignSize (32 * cm)⟩ (lv.erase ⟨q.toNat, alignSize (32 * cm)⟩) →
      FrameW (StepW env (lv.erase ⟨q.toNat, alignSize (32 * cm)⟩) sp) M M' → env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1518, ret, top⟩ :: rest, R', M'⟩)
    (hmem : 0 < cm → (⟨q.toNat, alignSize (32 * cm)⟩ : Hole) ∈ lv) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1494, ret, top⟩ :: rest, R, M⟩ := by
  rcases Nat.eq_zero_or_pos cm with h0 | hpos
  · have hp := F.hp
    have hL := F.hL
    have hal := F.al
    have htop := F.top
    have hsl := hw.stackLimit_ge
    have hstk := F.stk
    obtain ⟨r2, -⟩ := hR
    rv_introT r2
    rv_symTH hp stop [1518] with [hL]
    · refine hk0 h0 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
    · exfalso; rw [h20, h0] at *; contradiction
  have hb := hmem hpos
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok' := env.alloc_ok.2.2.2.2
  have hdea := F.hdea g.list
  have hR' := hR
  obtain ⟨r2, r9, r8, r20⟩ := hR'
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hsz : (M.getMem (sp + 32#64) <<< 5).toNat = 32 * cm := by
    rw [h20, shl5_ofNat (by omega), BitVec.toNat_ofNat]; omega
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩, p15⟩ :=
    deallocPre_simple (ptr := q) (size := M.getMem (sp + 32#64) <<< 5) F.hae hA hb rfl (by rw [hsz])
  have hne := ofNat_ne_zero hpos (by omega)
  rv_introT hR
  rv_symTH hp stop [1518] with [hL] using [hdea]
  all_goals try first
    | exact p6.1 | exact p6.2 | exact p13 | exact p14
    | (exfalso; rw [h20] at *; exact hne (by assumption))
  · intro fr st r' m' hs _
    exact (deallocStop_false hA hb (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hs).elim
  obtain ⟨l2, hd2, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image F.hae) hA hb
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact e8)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hret1_14 hret1_16 eH rfl
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
  dsimp only at hd2 hA4
  have e40 : (sp + 40#64).toNat = sp.toNat + 40 := toNat_add_ofNat (by omega)
  refine hk1 hpos hb l2 _ _ hd2 ⟨rfl, r8.symm, r9.symm, rfl, rfl, rfl, rfl, rfl, ?_⟩ hA4 hF4
    (EnvH.static_setMem hret1_15 (by rw [eH]; omega)) (by rw [MachineState.code_setMem, hret1_17])
  exact (MachineState.getMem_setMem_ne fun h => by
    have := congrArg BitVec.toNat h; rw [e40, eH] at this; omega).symm

set_option rv_sym.heap true in
/-- **`order` freed** (labels 743 to 746, 773 to 786, a group at least): the model's `deallocate` of `8 d` bytes at
`O`, the element loop set up (`s2 = q + 16`, `s5 = q + 16 + 32 d`), to its head (label 789). -/
theorem ofree_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {d : Nat} {O q : Word} (hd : d ≤ 16384)
    (hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x23 = O ∧ R .x22 = BitVec.ofNat 64 (8 * d) ∧ R .x20 = q ∧ R .x21 = BitVec.ofNat 64 d)
    (h58 : M.getMem (sp + 88#64) = 0#64) (hA : AllocAt env.alloc M g lv)
    (hb : (⟨O.toNat, alignSize (8 * d)⟩ : Hole) ∈ lv) (hSt : env.Static M) (hc : M.code = M0.code)
    (hk : ∀ l' R' M', g.list.deallocate O.toNat (alignSize (8 * d)) = some l' →
      (R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x19 = R .x19 ∧ R' .x20 = q ∧ R' .x24 = R .x24 ∧
        R' .x25 = R .x25 ∧ R' .x27 = R .x27 ∧ R' .x18 = q + 16#64 ∧
        R' .x21 = q + 16#64 + BitVec.ofNat 64 (32 * d) ∧ R' .x12 = M'.getMem (sp + 40#64) ∧
        R' .x26 = M.getMem (sp + 48#64)) →
      AllocAt env.alloc M' ⟨l', g.used - alignSize (8 * d)⟩ (lv.erase ⟨O.toNat, alignSize (8 * d)⟩) →
      FrameW (StepW env (lv.erase ⟨O.toNat, alignSize (8 * d)⟩) sp) M M' → env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1578, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1486, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok' := env.alloc_ok.2.2.2.2
  have hdea := F.hdea g.list
  have hR' := hR
  obtain ⟨r2, r9, r8, r23, r22, r20, r21⟩ := hR'
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hsz : (BitVec.ofNat 64 (8 * d)).toNat = 8 * d := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩, p15⟩ :=
    deallocPre_simple (ptr := O) (size := BitVec.ofNat 64 (8 * d)) F.hae hA hb rfl (by rw [hsz])
  rv_introT hR
  rv_symTH hp stop [1578] with [hL] using [hdea]
  all_goals try first
    | exact p6.1 | exact p6.2 | exact p13 | exact p14
    | (exfalso; exact (by assumption : ¬ M.getMem (sp + 88#64) = 0#64) h58)
  · intro fr st r' m' hs _
    exact (deallocStop_false hA hb (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hs).elim
  obtain ⟨l2, hd2, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image F.hae) hA hb
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact e8)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hret1_14 hret1_16 eH rfl
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
  dsimp only at hd2 hA4
  have e40 : (sp + 40#64).toNat = sp.toNat + 40 := toNat_add_ofNat (by omega)
  refine hk l2 _ _ hd2 ⟨rfl, r8.symm, r9.symm, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩ hA4 hF4
    (EnvH.static_setMem hret1_15 (by rw [eH]; omega)) (by rw [MachineState.code_setMem, hret1_17])
  · show q + 16#64 + BitVec.ofNat 64 d <<< 5 = _
    rw [shl5_ofNat (by omega)]
  · exact (MachineState.getMem_setMem_ne fun h => by
      have := congrArg BitVec.toNat h; rw [e40, eH] at this; omega).symm

/-- **The element loop's head** (label 789), `k + 1` of the `d` members left, `g` dropped. -/
def ElemI (q : Word) (d : Nat) (R0 : Reg → Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x12 = R0 .x12 ∧ R .x19 = R0 .x19 ∧ R .x20 = R0 .x20 ∧
    R .x21 = R0 .x21 ∧ R .x24 = R0 .x24 ∧ R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ R .x27 = R0 .x27 ∧
    ∃ g, g + k + 1 = d ∧ (R .x18).toNat = q.toNat + 16 + 32 * g ∧ M = M

set_option rv_sym.heap true in
/-- **The elements' drop** (labels 787 to 790): every member's capacity `0` (taken), nothing freed, to label 747. -/
theorem elem_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {q : Word} {d : Nat}
    {R0 : Reg → Word} {M : MachineState} (hd : d ≤ 16384) (hq : InHeap env q.toNat (32 * d))
    (r21 : R0 .x21 = q + 16#64 + BitVec.ofNat 64 (32 * d))
    (hcap : ∀ g, g < d → M.getMem (q + BitVec.ofNat 64 (32 * g) + 8#64) = 0#64)
    {tw : Word} (hw : WindowsH env tw M)
    (hx : ∀ R, R .x2 = R0 .x2 → R .x8 = R0 .x8 → R .x9 = R0 .x9 → R .x12 = R0 .x12 → R .x19 = R0 .x19 →
      R .x20 = R0 .x20 → R .x24 = R0 .x24 → R .x25 = R0 .x25 → R .x26 = R0 .x26 → R .x27 = R0 .x27 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1494, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R, ElemI q d R0 k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1578, ret, top⟩ :: rest, R, M⟩ := by
  intro k R hI
  refine Total.loop (I := rvIsa) (fun k R M' => M' = M ∧ ElemI q d R0 k R M) (fun k R M' hI' ih => ?_) k R M
    ⟨rfl, hI⟩
  obtain ⟨hMM, k2, k8, k9, k12, k19, k20, k21, k24, k25, k26, k27, g, hg, r18, -⟩ := hI'
  subst hMM
  have hlay := env.layout
  have hle := hw.heapEnd_le
  obtain ⟨hqb, hqt, hq8⟩ := hq
  have hgd : g < d := by omega
  have eN : (R .x18 + 18446744073709551608#64).toNat = q.toNat + 32 * g + 8 := by
    rw [Rv64mc.Proof.Runtime.CloneT.toNat_add_neg (k := 8) rfl (by omega), r18]; omega
  have eC : R .x18 + 18446744073709551608#64 = q + BitVec.ofNat 64 (32 * g) + 8#64 :=
    BitVec.eq_of_toNat_eq (by rw [eN, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
      toNat_add_ofNat (by omega)])
  have hc0 : M'.getMem (R .x18 + 18446744073709551608#64) = 0#64 := by rw [eC]; exact hcap g hgd
  have e32 : (R .x18 + 32#64).toNat = q.toNat + 16 + 32 * (g + 1) := by
    rw [toNat_add_ofNat (by omega), r18]; omega
  have e21 : (R0 .x21).toNat = q.toNat + 16 + 32 * d := by
    rw [r21, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  clear eN eC
  have k2' := k2
  rv_introT k2
  rv_symTH hp stop [1494, 1574, 1578] with [_hL]
  · rv_symTH hp stop [1494, 1578] with [_hL]
    · exact hx _ rfl k8 k9 k12 k19 k20 k24 k25 k26 k27
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e32, k21, e21]; omega))
      exact ih (k - 1) _ _ (by omega) ⟨rfl, rfl, k8, k9, k12, k19, k20, k21, k24, k25, k26, k27, g + 1,
        by omega, e32, rfl⟩
  · exact absurd hc0 (by assumption)

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.sfree_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.sfree_run

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.tail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.tail_zero

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.mfree_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.mfree_run

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.ofree_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.ofree_run

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.elem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.elem_ok
