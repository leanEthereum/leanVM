/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunSorted

  `sorted = order.to_vec()` in the second `counting_sort` of `Bytecode::new`'s `block_members` (labels 652 to 667):
  the `d = 0` flag saved in slot `0x58`; with no group, `sorted` is the empty `Vec` (pointer 8) and the run goes to
  `starts`' drop (label 687, `srt_zero`); else `__rust_alloc(8 d, 8)` (`Hyps.RustAllocSpecT`, exact: the stop only
  where `galloc` fails) and `memcpy` of the order's `8 d` bytes, to the placing loop's head (label 668, `srt_some`).

  ## Main results

  * `srt_zero`, `srt_some`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunPrefix

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT RustAllocPost RustAllocStop)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

set_option rv_sym.heap true in
/-- **No group** (labels 652 to 656): the flag saved, `s9 = 0`, `s10 = 8`, to `starts`' drop (label 687). -/
theorem srt_zero {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp : Word} {M0 : MachineState}
    (hw : WindowsH env sp M0) (hal : sp.toNat % 16 = 0) (htop : sp.toNat + 0xc8 ≤ 0xc0000000)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) {R : Reg → Word} {M : MachineState} (r2 : R .x2 = sp)
    (hz : ¬ R .x26 = 0#64) (hc : M.code = M0.code)
    (hk : ∀ R', R' .x2 = sp → R' .x8 = R .x8 → R' .x9 = R .x9 → R' .x18 = R .x18 → R' .x19 = R .x19 →
      R' .x20 = R .x20 → R' .x21 = R .x21 → R' .x22 = R .x22 → R' .x23 = R .x23 → R' .x24 = R .x24 →
      R' .x27 = R .x27 → R' .x25 = 0#64 → R' .x26 = 8#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R', M.setMem (sp + 88#64) (R .x26)⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1304, ret, top⟩ :: rest, R, M⟩ := by
  have e88 : (sp + 88#64).toNat = sp.toNat + 88 := toNat_add_ofNat (by omega)
  rv_introT r2
  rv_symTH hp stop [1374] with [_hL]
  · exact absurd (by assumption) hz
  · exact hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option rv_sym.heap true in
/-- **`sorted` allocated and copied** (labels 652 to 667, a group at least): `__rust_alloc(8 d, 8)`, `memcpy` of the
order, to the placing loop's head (label 668); the call stops only where `galloc` fails. -/
theorem srt_some {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {d : Nat} {O : Word} (hd0 : 0 < d)
    (hd : d ≤ 16384) (r2 : R .x2 = sp) (r22 : R .x22 = BitVec.ofNat 64 (8 * d)) (r23 : R .x23 = O)
    (hz : R .x26 = 0#64) (hA : AllocAt env.alloc M g lv) (hO : (⟨O.toNat, alignSize (8 * d)⟩ : Hole) ∈ lv)
    (hSt : env.Static M) (hc : M.code = M0.code)
    (hstop : galloc g (8 * d) 8 = none → ∀ fr st r' m', r' .x10 = 2 →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ (D : Word) g' R' M', galloc g (8 * d) 8 = some (D.toNat, g') →
      (R' .x26 = D ∧ R' .x12 = R .x22 ∧ R' .x13 = O ∧ R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧
        R' .x18 = R .x18 ∧ R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧ R' .x21 = R .x21 ∧ R' .x22 = R .x22 ∧
        R' .x23 = R .x23 ∧ R' .x24 = R .x24 ∧ R' .x25 = R .x25 ∧ R' .x27 = R .x27) →
      AllocAt env.alloc M' g' (⟨D.toNat, alignSize (8 * d)⟩ :: lv) → (⟨D.toNat, alignSize (8 * d)⟩ : Hole) ∉ lv →
      env.alloc.bottom ≤ D.toNat → D.toNat + alignSize (8 * d) ≤ env.alloc.top → D.toNat % 8 = 0 →
      (∀ t, t < d → M'.getMem (D + BitVec.ofNat 64 (8 * t)) = M.getMem (O + BitVec.ofNat 64 (8 * t))) →
      FrameW (fun a => a.toNat = sp.toNat + 88 ∨ StepW env lv sp a) M M' → M'.getMem (sp + 88#64) = R .x26 →
      env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1336, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1304, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have t8 : (8#64 : Word).toNat = 8 := rfl
  have hsz : (R .x22).toNat = 8 * d := by rw [r22, BitVec.toNat_ofNat]; omega
  have hg := hra F.hae g lv
  have hcp := F.hcpy
  have hOb := hA.1.2.2.1.block _ hO
  rw [hA.1.1, hA.1.2.1] at hOb
  simp only [Hole.stop] at hOb
  have hla := Shared.le_alignSize (8 * d)
  have hO8 : O.toNat % 8 = 0 := Nat.mod_eq_zero_of_dvd hOb.2.1
  have e88 : (sp + 88#64).toNat = sp.toNat + 88 := toNat_add_ofNat (by omega)
  have hss := env.stat_le_stack
  have hA' : AllocAt env.alloc (M.setMem (sp + 88#64) (R .x26)) g lv :=
    allocAt_keep' hA ((FrameW.refl (· = sp + 88#64) M).setMem rfl) fun a ha => by
      subst ha
      refine ⟨by rw [e88]; omega, fun c hc hm => ?_⟩
      have := hA.1.2.2.1.hole c hc
      rw [hA.1.2.1] at this
      simp only [Hole.Mem, Hole.stop] at hm this; rw [e88] at hm; omega
  rv_introT r2
  rv_symTH hp stop [1336] with [hL] using [hg, hcp]
  all_goals try first
    | exact hA'.1.2.2.1
    | exact hA'.2.2.2.2.2.2
    | exact ⟨1, rfl⟩
    | exact absurd hz (by assumption)
  · intro fr st r' m' hs hacc
    have hn := hs.2
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hn
    rw [hsz, t8] at hn
    exact hstop hn fr st r' m' hs.1 hacc
  all_goals
    rw [hsz, t8] at hret1_16
    rcases hga : galloc g (8 * d) 8 with _ | ⟨Dn, g'⟩
    · rw [hga] at hret1_16; exact hret1_16.elim
    obtain ⟨hq, hA2, hfr, hDb, hDt, hD8⟩ := rust_post hA' ⟨1, rfl⟩ hga hret1_16
    have hdj := live_disj (List.pairwise_append.1 hA2.1.2.2.1.disj).2.1 (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ hO) (fun e => hfr (e ▸ hO))
    simp only [Disj, Hole.stop] at hdj
  all_goals try (rw [hq, hsz]; omega)
  all_goals try (rw [hq]; omega)
  all_goals try (rw [hq, hsz, r23]; omega)
  -- the continuation
  have hF1 : FrameW (StepW env lv sp) (M.setMem (sp + 88#64) (R .x26)) m1 := fun a ha => hret1_14 a fun hw' =>
    ha (by simpa only [HeapW, StepW, updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] using hw')
  have hblk : ∀ a : Word, blkW (r1 .x10).toNat (R .x22).toNat a →
      (⟨(r1 .x10).toNat, alignSize (8 * d)⟩ : Hole).Mem a.toNat := fun a ha => by
    unfold blkW at ha; rw [hsz] at ha; simp only [Hole.Mem, Hole.stop]; omega
  have hin := fun a ha => in_blk (sp := sp) (E := lv) (hq ▸ hA2) (List.mem_cons_self ..) (hq ▸ hfr)
    (fun b hb => List.mem_cons_of_mem _ hb) (by omega) (hblk a ha)
  have hA3 := allocAt_keep' (hq ▸ hA2) hret2_14 fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ha
    · refine ⟨by omega, fun c hc hm => ?_⟩
      have := hA2.1.2.2.1.hole c hc
      rw [hA2.1.2.1] at this
      simp only [Hole.Mem, Hole.stop] at hm this; omega
    · obtain ⟨-, -, h3, h4, -⟩ := hin a ha
      exact ⟨h3, h4⟩
  have hOk : ∀ t, t < d → m1.getMem (O + BitVec.ofNat 64 (8 * t)) = M.getMem (O + BitVec.ofNat 64 (8 * t)) :=
    fun t ht => by
      have e : (O + BitVec.ofNat 64 (8 * t)).toNat = O.toNat + 8 * t := toNat_add_ofNat (by omega)
      rw [(step_frame hA' hF1 (by omega)).1 _ hO _ (by rw [e]; simp only [Hole.Mem, Hole.stop]; omega),
        MachineState.getMem_setMem_ne (fun h => by have := congrArg BitVec.toNat h; rw [e, e88] at this; omega)]
  have hwd : ∀ t, t < d → m2.getMem (r1 .x10 + BitVec.ofNat 64 (8 * t)) = M.getMem (O + BitVec.ofNat 64 (8 * t)) :=
    fun t ht => by
      rw [← hOk t ht, ← r23]
      refine Rv64mc.Proof.Bytecode.CountingSortPairsB.dword_of_bytes
        (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [r23, toNat_add_ofNat (by omega)]; omega)
        fun b hb => ?_
      rw [BitVec.add_assoc, BitVec.add_assoc, Rv64mc.Proof.Bytecode.StartsB.add_ofNat]
      exact hret2_16 _ (by rw [hsz]; omega)
  refine hk (r1 .x10) g' _ m2 (by rw [hq]; exact hga) ⟨rfl, rfl, r23, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩ hA3 (hq ▸ hfr) (by omega) (by omega) (by omega) hwd ?_ ?_ hret2_15
    (by rw [hret2_17, hret1_17, MachineState.code_setMem])
  rotate_left
  · rw [hret2_14 _ fun hw' => by
      rcases hw' with ⟨-, h2⟩ | ha
      · omega
      · have hm := hblk _ ha; simp only [Hole.Mem, Hole.stop] at hm; omega,
      hF1 _ fun hw' => stepW_not hw' (by omega) (by omega)]
    exact MachineState.getMem_setMem_eq
  refine FrameW.trans (FrameW.trans ((FrameW.refl _ M).setMem (Or.inl e88)) hF1 fun a ha => .inr ha) hret2_14
    fun a ha => ?_
  rcases ha with ⟨h1, h2⟩ | ha
  · exact .inr (StepW.stack h1 h2)
  · obtain ⟨-, -, -, -, h5⟩ := hin a ha
    have hm := hblk a ha
    simp only [Hole.Mem, Hole.stop] at hm
    exact .inr (StepW.free (by omega) (by omega) fun b hb => h5 b (List.mem_cons_of_mem _ hb)
      fun e => hfr (by rw [← hq, ← e]; exact hb))

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.srt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.srt_zero

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.srt_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.srt_some
