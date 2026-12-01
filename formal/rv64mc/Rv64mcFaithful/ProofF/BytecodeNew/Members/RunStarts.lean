/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunStarts

  The second `counting_sort`'s `starts` in `Bytecode::new`'s `block_members` (labels 603 to 625, region R13), over
  abstract values: `8 (n + 2)` bytes (`n` the block's length) allocated by the inlined `GlobalAlloc::alloc`
  (`allocate_first_fit`, `halt` on `Err`, `used` raised; `ProofF.Heap.alloc_site`, exact: the run stops only where
  `galloc` fails) and zeroed (`memset`), to the count loop's head (label 626) or, with the `d = 0` flag set, to the
  prefix sums (label 641).

  ## Main definitions

  * `StOut`

  ## Main results

  * `starts_run`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.Defs
import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunOrder

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB (StartsAt starts_zero)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **After `starts`** (labels 626 and 641): `starts` at `S` (in `s11`; its size in `s8`, `n + 2` in `s9`), zero,
in use besides `lv`; `a1`, `a2` the order's size and pointer; the memory since `M` written only in the result slots
and inside `StepW` of `lv`. -/
def StOut (env : EnvH) (sp : Word) (lv : List Hole) (n : Nat) (R0 : Reg → Word) (M0 : MachineState) (S : Word)
    (g' : LHeap) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x27 = S ∧ R .x24 = BitVec.ofNat 64 (8 * (n + 2)) ∧ R .x25 = BitVec.ofNat 64 (n + 2) ∧ R .x11 = R0 .x22 ∧
    R .x12 = R0 .x23 ∧ R .x2 = sp ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧
    R .x20 = R0 .x20 ∧ R .x21 = R0 .x21 ∧ R .x22 = R0 .x22 ∧ R .x23 = R0 .x23 ∧ R .x26 = R0 .x26 ∧
    AllocAt env.alloc M g' (⟨S.toNat, alignSize (8 * (n + 2))⟩ :: lv) ∧
    (⟨S.toNat, alignSize (8 * (n + 2))⟩ : Hole) ∉ lv ∧ env.alloc.bottom ≤ S.toNat ∧
    S.toNat + alignSize (8 * (n + 2)) ≤ env.alloc.top ∧ S.toNat % 8 = 0 ∧ StartsAt (n + 1) M S (fun _ => 0) ∧
    FrameW (fun a => (sp.toNat + 0xb0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨ StepW env lv sp a) M0 M ∧
    env.Static M ∧ M.code = M0.code

theorem le_alignSize (x : Nat) : x ≤ alignSize x := by
  unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))

theorem size_eq {n : Nat} (_hn : n ≤ 16384) :
    (BitVec.ofNat 64 n + 2#64) <<< 3 = BitVec.ofNat 64 (8 * (n + 2)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- **`starts` allocated and zeroed** (labels 603 to 625); the run halts only where `galloc` fails. -/
theorem starts_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0) {R : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} {n : Nat} (hn : n ≤ 16384)
    (hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x18 = BitVec.ofNat 64 n)
    (hA : AllocAt env.alloc M g lv) (hSt : env.Static M) (hc : M.code = M0.code)
    (hstop : galloc g (8 * (n + 2)) 8 = none → ∀ fr st r' m', r' .x10 = 2 →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk1 : ∀ S g' R' M', galloc g (8 * (n + 2)) 8 = some (S.toNat, g') → StOut env sp lv n R M S g' R' M' →
      R .x26 = 0#64 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1252, ret, top⟩ :: rest, R', M'⟩)
    (hk2 : ∀ S g' R' M', galloc g (8 * (n + 2)) 8 = some (S.toNat, g') → StOut env sp lv n R M S g' R' M' →
      ¬ R .x26 = 0#64 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1282, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1206, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨r2, r9, r8, r18⟩ := hR
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hstk := F.stk
  have I := img_of F.hae
  have hstat := I.stat
  have hheap := I.heap
  have hsl := hw.stackLimit_ge
  have hle := hw.heapEnd_le
  have hge := hw.heap_ge
  have hlay := env.layout
  have hss := env.stat_le_stack
  have ha := F.haff g.list.holes
  have hs := F.hset
  have hhalt := F.hhalt
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  have e8 : (R .x8).toNat = env.alloc.heap + 8 := by rw [r8, I.heap]; rfl
  have e9 : (R .x9).toNat = env.alloc.heap := by rw [r9, I.heap]; rfl
  have hsz : ((R .x18 + 2#64) <<< 3).toNat = 8 * (n + 2) := by
    rw [r18, size_eq hn, BitVec.toNat_ofNat]; omega
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have e200 : (sp + 200#64).toNat = sp.toNat + 200 := toNat_add_ofNat (by omega)
  have hHA : HolesAt (memNat M) 0 8 ((R .x8).toNat + 8) g.list.holes := by
    have := hA.2.2.2.2.2.2
    rw [I.so, I.no, I.fn] at this
    rw [e8]; exact this
  rv_introT r2
  rv_symTH hp stop [1252, 1282] with [hL] using [ha, hs, hhalt]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | (rw [hsz]; omega)
    | (rw [e8]; omega)
  -- the halt, where the allocation fails
  · intro fr st r' m' h2 hacc
    have hn' := alloc_site_err (s8 := sp + 184#64) (regs := updReg (Tactic.rf (R .x0) L.s19.hi sp (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (sp + 176#64) (R .x8) (8#64) ((R .x18 + 2#64) <<< 3) (R .x14) (R .x15)
      (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) ((R .x18 + 2#64) <<< 3) (R .x18 + 2#64)
      (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 2444#64)) (M := M) (r' := r1) ⟨1, rfl⟩
      hret1_16
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; omega) hc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hn'
    rw [hsz] at hn'
    exact hstop hn' fr st r' m' h2 hacc
  all_goals
    obtain ⟨S, g', hga, hS, hA1, hfr, -, ⟨hSb, hSt1, hS8⟩, -⟩ := alloc_site (sp := sp + 200#64) (r' := r1)
      (offs_of_image F.hae) hA le_rfl (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; omega)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; omega)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; omega)
      ⟨1, rfl⟩ hret1_14 hret1_16 (s8 := sp + 184#64)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; omega) (by assumption) e9
      (s := sp + 192#64) (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; omega) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hga hS hA1 hfr hSt1
    rw [hsz] at hga hA1 hfr hSt1
  all_goals try first
    | (rw [hS]; omega)
    | (rw [hS, hsz]; have := le_alignSize (8 * (n + 2)); omega)
  all_goals
    have t8 : (8#64 : Word).toNat = 8 := rfl
    rw [t8, ← hS] at hga
    rw [← hS] at hfr hSb hSt1 hS8 hA1
    have hla := le_alignSize (8 * (n + 2))
    have hblk : ∀ a : Word, blkW (m1.getMem (sp + 176#64)).toNat ((R .x18 + 2#64) <<< 3).toNat a →
        (⟨(m1.getMem (sp + 176#64)).toNat, alignSize (8 * (n + 2))⟩ : Hole).Mem a.toNat := fun a ha => by
      unfold blkW at ha; rw [hsz] at ha; simp only [Hole.Mem, Hole.stop]; omega
    have hin := fun a ha => in_blk (sp := sp) (E := lv) hA1 (List.mem_cons_self ..) hfr
      (fun b hb => List.mem_cons_of_mem _ hb) (by omega) (hblk a ha)
    have hA3 := allocAt_keep' hA1 hret3_14 fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ha
      · refine ⟨by omega, fun c hc hm => ?_⟩
        have := hA1.1.2.2.1.hole c hc
        rw [hA1.1.2.1] at this
        simp only [Hole.Mem, Hole.stop] at hm this; omega
      · obtain ⟨-, -, h3, h4, -⟩ := hin a ha
        exact ⟨h3, h4⟩
    have hF3 : FrameW (fun a => (sp.toNat + 0xb0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨ StepW env lv sp a) M m3 := by
      refine FrameW.trans (FrameW.setMem (FrameW.mono hret1_14 fun a ha => ?_) (.inr (StepW.static (by omega)
        (by omega)))) hret3_14 fun a ha => ?_
      · rcases affW_sub (sp := sp) (heap := env.alloc.heap) rfl
          (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact r8) e176 (by omega) (by omega)
          ha with h | h | ⟨c, hc, hm⟩
        · exact .inl ⟨by omega, by omega⟩
        · exact .inr (StepW.static (by omega) (by omega))
        · have := hole_free hA.1 hc hm
          exact .inr (StepW.free this.1 this.2.1 this.2.2)
      · rcases ha with ⟨h1, h2⟩ | ha
        · exact .inr (StepW.stack h1 h2)
        · obtain ⟨-, -, -, -, h5⟩ := hin a ha
          have hm := hblk a ha
          simp only [Hole.Mem, Hole.stop] at hm
          exact .inr (StepW.free (by omega) (by omega) fun b hb => h5 b (List.mem_cons_of_mem _ hb)
            fun e => hfr (e ▸ hb))
    have hst3 : StartsAt (n + 1) m3 (m1.getMem (sp + 176#64)) (fun _ => 0) :=
      starts_zero hS8 (by omega) fun k hk => by rw [hret3_16 k (by rw [hsz]; omega)]; rfl
    first
      | refine hk1 _ _ _ _ hga ?_ (by assumption)
      | refine hk2 _ _ _ _ hga ?_ (by assumption)
    exact ⟨rfl, by simp only [Tactic.rf]; rw [r18, size_eq hn],
      by simp only [Tactic.rf]; rw [r18]; exact (BitVec.ofNat_add n 2).symm,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA3, hfr, hSb, hSt1, hS8, hst3, hF3, hret3_15,
        by rw [hret3_17, MachineState.code_setMem, hret1_17]⟩

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.starts_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.starts_run
