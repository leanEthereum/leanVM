/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunStarts

  The second `counting_sort`'s `starts` in `Bytecode::new`'s `block_members` (labels 603 to 625, region R13), over
  abstract values: `8 (n + 2)` bytes (`n` the block's length) allocated by the inlined `GlobalAlloc::alloc`
  (`allocate_first_fit` through its site contract `AffSpecT.site`, `halt` on `Err`, `used` raised; exact: the run
  stops only where `galloc` fails) and zeroed (`memset`), to the count loop's head (label 626) or, with the `d = 0`
  flag set, to the prefix sums (label 641).

  ## Main definitions

  * `StOut`

  ## Main results

  * `starts_run`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.Defs
import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunOrder
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB (StartsAt starts_zero)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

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
  have e9 : (R .x9).toNat = env.alloc.heap := by rw [r9, I.heap]; rfl
  have ha := F.haff.site F.hae (g := g) (lv := lv) le_rfl e9
  have hs := F.hset
  have hhalt := F.hhalt
  have hA' := AllocAtS.intro hA
  have e8 : (R .x8).toNat = env.alloc.heap + 8 := by rw [r8, I.heap]; rfl
  have hsz : ((R .x18 + 2#64) <<< 3).toNat = 8 * (n + 2) := by
    rw [r18, size_eq hn, BitVec.toNat_ofNat]; omega
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have e200 : (sp + 200#64).toNat = sp.toNat + 200 := toNat_add_ofNat (by omega)
  have s8 : (sp + 176#64 + 8).toNat = sp.toNat + 184 := by rw [BitVec.toNat_add, e176]; simp; omega
  have s16 : (sp + 176#64 + 16).toNat = sp.toNat + 192 := by rw [BitVec.toNat_add, e176]; simp; omega
  have hla := le_alignSize (8 * (n + 2))
  rv_introT r2
  rv_symTH hp stop [1252, 1282] with [hL] using [ha, hs, hhalt]
  · exact fun fr st r' m' h2 =>
      hstop (by rw [← hsz]; exact AffErr.of_eq hret1_16 (by rw [e184, e176]) hc) fr st r' m' h2
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (by rw [e184, e176]) (by assumption)
    rw [hsz] at hN
    have hq := hN.ptr (sp + 176#64) rfl
    have hD := hN.done (sp + 192#64) (by rw [e192, e176])
  · rw [hq]; exact hD.lo
  · rw [hq, hsz]; have := hD.hi; omega
  · rw [hq]; exact hD.al8
  all_goals
    rw [← hq] at hD
    have hblk : ∀ a : Word, blkW (m1.getMem (sp + 176#64)).toNat ((R .x18 + 2#64) <<< 3).toNat a →
        (⟨(m1.getMem (sp + 176#64)).toNat, alignSize (8 * (n + 2))⟩ : Hole).Mem a.toNat := fun a ha => by
      unfold blkW at ha; rw [hsz] at ha; simp only [Hole.Mem, Hole.stop]; omega
    have hA3 := allocAt_frame hD.mem hret3_14 fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ha
      · exact keepA_out hD.mem.1 (by omega)
      · exact hD.keepA (hblk a ha)
    have hF3 : FrameW (fun a => (sp.toNat + 0xb0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨ StepW env lv sp a) M m3 := by
      refine FrameW.trans (FrameW.setMem (FrameW.mono hret1_14 fun a ha => ?_) (.inr (StepW.static (by omega)
        (by omega)))) hret3_14 fun a ha => ?_
      · rcases ha with h | h | h | h
        · exact .inr h
        · subst h; exact .inl ⟨by omega, by omega⟩
        · subst h; exact .inl ⟨by omega, by omega⟩
        · subst h; exact .inl ⟨by omega, by omega⟩
      · rcases ha with ⟨h1, h2⟩ | ha
        · exact .inr (StepW.stack h1 h2)
        · exact .inr (hD.stepW (hblk a ha))
    have hst3 : StartsAt (n + 1) m3 (m1.getMem (sp + 176#64)) (fun _ => 0) :=
      starts_zero hD.al8 (by have := hD.hi; omega) fun k hk => by rw [hret3_16 k (by rw [hsz]; omega)]; rfl
    first
      | refine hk1 _ _ _ _ hD.eq ?_ (by assumption)
      | refine hk2 _ _ _ _ hD.eq ?_ (by assumption)
    exact ⟨rfl, by simp only [Tactic.rf]; rw [r18, size_eq hn],
      by simp only [Tactic.rf]; rw [r18]; exact (BitVec.ofNat_add n 2).symm,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA3, hD.fresh, hD.lo, hD.hi, hD.al8, hst3, hF3,
        hret3_15, by rw [hret3_17, MachineState.code_setMem, hret1_17]⟩

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.starts_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.starts_run
