/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunDrop

  The end of the second `counting_sort` and the result's allocation in `Bytecode::new`'s `block_members` (labels 687
  to 709, regions R14 and R15's start): `starts` freed (`deallocate`, `Alloc.Deallocate.DeallocSpecTC`, `used`
  lowered; `ProofF.Heap.dealloc_site`, the model's `deallocate`), the `32 d ≤ isize::MAX` check (never failing:
  `d ≤ 2^14`), then with no group the empty result (pointer 8) to label 743 (`drop_zero`), else `__rust_alloc(32 d, 8)`
  (`Hyps.RustAllocSpecT`, exact) and the map loop's set-up, to its head (label 710, `drop_some`).

  ## Main results

  * `drop_run`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunPlace

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT RustAllocPost RustAllocStop)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

theorem shl5_ofNat {d : Nat} (_h : 32 * d < 2 ^ 64) : BitVec.ofNat 64 d <<< 5 = BitVec.ofNat 64 (32 * d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **`starts` freed, then the result's buffer** (labels 687 to 709): the model's `deallocate` of `starts`; no group:
to label 743 with the empty result; else `__rust_alloc(32 d, 8)` (the stop only where `galloc` fails), to the map
loop's head (label 710). -/
theorem drop_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {d n : Nat} {S : Word}
    (hd : d ≤ 16384) (hn : n ≤ 16384)
    (hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x27 = S ∧ R .x24 = BitVec.ofNat 64 (8 * (n + 2)) ∧ R .x25 = BitVec.ofNat 64 d)
    (h48 : M.getMem (sp + 72#64) = 0x7ffffffffffffff8#64)
    (hA : AllocAt env.alloc M g (⟨S.toNat, alignSize (8 * (n + 2))⟩ :: lv)) (hSt : env.Static M)
    (hc : M.code = M0.code)
    (hstop : ∀ l', 0 < d → g.list.deallocate S.toNat (alignSize (8 * (n + 2))) = some l' →
      galloc ⟨l', g.used - alignSize (8 * (n + 2))⟩ (32 * d) 8 = none → ∀ fr st r' m', r' .x10 = 2 →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hz : ∀ l' R' M', d = 0 → g.list.deallocate S.toNat (alignSize (8 * (n + 2))) = some l' →
      (R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧
        R' .x21 = R .x21 ∧ R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x25 = R .x25 ∧ R' .x26 = R .x26 ∧
        R' .x18 = 2#64 ∧ R' .x24 = 0#64 ∧ R' .x27 = 8#64) →
      AllocAt env.alloc M' ⟨l', g.used - alignSize (8 * (n + 2))⟩ lv → FrameW (StepW env lv sp) M M' →
      env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1486, ret, top⟩ :: rest, R', M'⟩)
    (hnz : ∀ l' (Rs : Word) g'' R' M', 0 < d → g.list.deallocate S.toNat (alignSize (8 * (n + 2))) = some l' →
      galloc ⟨l', g.used - alignSize (8 * (n + 2))⟩ (32 * d) 8 = some (Rs.toNat, g'') →
      (R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧
        R' .x21 = R .x21 ∧ R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x25 = R .x25 ∧ R' .x26 = R .x26 ∧
        R' .x18 = 2#64 ∧ R' .x24 = 0#64 ∧ R' .x27 = BitVec.ofNat 64 (8 * d) ∧ R' .x11 = Rs + 8#64 ∧
        R' .x12 = BitVec.ofNat 64 (8 * d) ∧ R' .x13 = R .x26) →
      M'.getMem (sp + 80#64) = Rs →
      AllocAt env.alloc M' g'' (⟨Rs.toNat, alignSize (32 * d)⟩ :: lv) →
      (⟨Rs.toNat, alignSize (32 * d)⟩ : Hole) ∉ lv → env.alloc.bottom ≤ Rs.toNat →
      Rs.toNat + alignSize (32 * d) ≤ env.alloc.top → Rs.toNat % 8 = 0 →
      FrameW (fun a => a.toNat = sp.toNat + 80 ∨ StepW env lv sp a) M M' → env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1420, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hdea := F.hdea g.list
  have hR' := hR
  obtain ⟨r2, r9, r8, r27, r24, r25⟩ := hR'
  have I := img_of F.hae
  have hheap := I.heap
  have hstat := I.stat
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hsz : (BitVec.ofNat 64 (8 * (n + 2))).toNat = 8 * (n + 2) := by rw [BitVec.toNat_ofNat]; omega
  have hcan := hA.1.2.2.1
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hcan (List.mem_cons_self ..)
  have hg := hra F.hae ⟨l', g.used - alignSize (8 * (n + 2))⟩ lv
  have hP := Rv64mc.ProofF.Alloc.Deallocate.deallocPreC_of_allocAt (regs := updReg (Tactic.rf (R .x0) L.s23.hi sp
    (R .x3) (R .x4) (R .x5) (R .x6)
    (R .x7) (BitVec.ofNat 64 env.alloc.heap + 8#64) (BitVec.ofNat 64 env.alloc.heap)
    (BitVec.ofNat 64 env.alloc.heap + 8#64) S (8#64) (BitVec.ofNat 64 (8 * (n + 2))) (R .x14) (R .x15) (R .x16)
    (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (BitVec.ofNat 64 (8 * (n + 2)))
    (BitVec.ofNat 64 d) (R .x26) S (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 2772#64))
    F.hae hA (List.mem_cons_self ..) (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact e8)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) ⟨1, rfl⟩
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩, p15⟩ := hP
  have e72 : (sp + 72#64).toNat = sp.toNat + 72 := toNat_add_ofNat (by omega)
  have e80 : (sp + 80#64).toNat = sp.toNat + 80 := toNat_add_ofNat (by omega)
  have hok' := env.alloc_ok.2.2.2.2
  rv_introT hR
  rv_symTH hp stop [1420, 1486] with [hL] using [hdea, hg]
  all_goals try first
    | exact p6.1 | exact p6.2 | exact p14
  · intro fr st r' m' hs _
    exact (deallocStop_false hA (List.mem_cons_self ..)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hs).elim
  all_goals
    obtain ⟨l2, hd2, hx11, -, hA4, hF4⟩ := dealloc_site (offs_of_image F.hae) hA (List.mem_cons_self ..)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact e8)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsz]) hret1_14 hret1_16 eH rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    dsimp only at hd2
    rw [hd'] at hd2
    cases hd2
    rw [List.erase_cons_head] at hA4 hF4
  all_goals try first
    | exact hA4.1.1 | exact hA4.1.2.1 | exact hA4.1.2.2.1 | exact hA4.1.2.2.2 | exact hA4.2.1 | exact hA4.2.2.1
    | exact hA4.2.2.2.1 | exact hA4.2.2.2.2.1 | exact hA4.2.2.2.2.2.1 | exact hA4.2.2.2.2.2.2
    | (rw [shl5_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
  · -- `capacity_overflow`, never: `32 d` is far below the bound
    exfalso
    have h1 := hF4 (sp + 72#64) fun hw' => stepW_not hw' (by omega) (by omega)
    rw [MachineState.getMem_setMem_ne (fun h => by have := congrArg BitVec.toNat h; rw [e72, eH] at this; omega)]
      at h1
    rw [h1, h48, shl5_ofNat (by omega), ofNat_lt (by omega) (by omega)] at hc
    omega
  · -- no group
    have hd0 : d = 0 := by
      have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 d = 0#64)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    exact hz l' _ _ hd0 hd' ⟨rfl, r8.symm, r9.symm, rfl, rfl, rfl, rfl, rfl, r25.symm, rfl,
      rfl, rfl, rfl⟩ hA4 hF4 (EnvH.static_setMem (by assumption) (by rw [eH]; omega))
      (by rw [MachineState.code_setMem]; assumption)
  · intro fr st r' m' hs hacc
    have hn := hs.2
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hn
    rw [shl5_ofNat (by omega)] at hn
    simp only [BitVec.toNat_ofNat] at hn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    refine hstop l' ?_ hd' hn fr st r' m' hs.1 hacc
    rcases Nat.eq_zero_or_pos d with h | h
    · exact absurd (by rw [h]) (by assumption : ¬ BitVec.ofNat 64 d = 0#64)
    · exact h
  -- the result's buffer
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact absurd (by rw [h]) (by assumption : ¬ BitVec.ofNat 64 d = 0#64)
    · exact h
  rw [shl5_ofNat (by omega)] at hret3_16
  simp only [BitVec.toNat_ofNat] at hret3_16
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hret3_16
  rcases hga : galloc ⟨l', g.used - alignSize (8 * (n + 2))⟩ (32 * d) 8 with _ | ⟨Rn, g''⟩
  · rw [hga] at hret3_16; exact hret3_16.elim
  obtain ⟨hq, hA5, hfr, hRb, hRt, hR8⟩ := rust_post hA4 ⟨1, rfl⟩ hga hret3_16
  have hF5 : FrameW (StepW env lv sp) _ m3 := fun a ha => hret3_14 a fun hw' => ha (by
    simpa only [HeapW, StepW, updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] using hw')
  have hA6 := allocAt_keep' hA5 ((FrameW.refl (· = sp + 80#64) m3).setMem (v := r3 .x10) rfl) fun a ha => by
    subst ha
    refine ⟨by rw [e80]; omega, fun c hc hm => ?_⟩
    have := hA5.1.2.2.1.hole c hc
    rw [hA5.1.2.1] at this
    simp only [Hole.Mem, Hole.stop] at hm this; rw [e80] at hm; omega
  rw [← hq] at hga hA6 hfr hRb hRt hR8
  refine hnz l' (r3 .x10) g'' _ _ hd0 hd' hga ⟨rfl, r8.symm, r9.symm, rfl, rfl, rfl, rfl, rfl, r25.symm, rfl,
    rfl, rfl, by simp only [Tactic.rf]; rw [shl3_ofNat (by omega)], rfl,
    by simp only [Tactic.rf]; rw [shl3_ofNat (by omega)], rfl⟩ MachineState.getMem_setMem_eq hA6 hfr hRb hRt hR8
    ?_ (EnvH.static_setMem_stack (by assumption) (by omega))
    (by rw [MachineState.code_setMem, hret3_17, MachineState.code_setMem]; assumption)
  exact ((hF4.mono fun a ha => .inr ha).trans hF5 fun a ha => .inr ha).setMem (.inl e80)

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.drop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.drop_run
