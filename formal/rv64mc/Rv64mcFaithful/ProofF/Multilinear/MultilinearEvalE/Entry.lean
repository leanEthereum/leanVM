/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Entry

  **`multilinear_eval::<E>`'s entry** (labels 0 to 104, 959 to 961, the stub 1001), `EntryGoal`: the prologue, the
  size check (the `Err` result, to the epilogue), the copy's allocation (`halt` without `Room`), the copy, and the
  prologue's words; to the first pass, or to the result's read for an empty point.

  ## Main results

  * `chk`, `err_ret`, `seg1`, `step`, `seg3`, `entry`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Common

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH MultilinearEvalEPre multilinearEvalEP)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPost AffW)
open Rv64mc.ProofF.Heap

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
  {nN nM need : Nat} {ret : Word}

/-! ## The size check -/

theorem amt {k : Nat} (hk : k < 64) : (BitVec.ofNat 64 k &&& 63#64).toNat = k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl4 (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- **The size check** (labels 17 to 24) fails exactly where the sizes are not `n < 64`, `t = 2^n`. -/
theorem chk {n t : Nat} (hn : n < 2 ^ 64) (ht : t < 2 ^ 60) :
    (BinOp.ult.eval (BitVec.ofNat 64 n) 64#64 &&&
      BinOp.ult.eval (BitVec.ofNat 64 t ^^^ 1#64 <<< (BitVec.ofNat 64 n &&& 63#64).toNat) 1#64 = 0#64) ↔
      ¬ (n < 64 ∧ t = 2 ^ n) := by
  have e : ∀ x : Word, BinOp.ult.eval x 1#64 = if x = 0#64 then 1#64 else 0#64 := fun x => by
    simp only [BinOp.eval, BitVec.ult_eq_decide]
    by_cases h : x = 0#64
    · simp [h]
    · have : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simp [h']))
      simp [h]; omega
  simp only [e, BitVec.xor_eq_zero_iff]
  by_cases h64 : n < 64
  · have e1 : BinOp.ult.eval (BitVec.ofNat 64 n) 64#64 = 1#64 := by
      simp only [BinOp.eval, BitVec.ult_eq_decide, BitVec.toNat_ofNat]; simp; omega
    have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h64
    have e2 : 1#64 <<< (BitVec.ofNat 64 n &&& 63#64).toNat = BitVec.ofNat 64 (2 ^ n) := by
      apply BitVec.eq_of_toNat_eq
      rw [amt h64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.one_mod, Nat.one_mul]
    rw [e1, e2]
    by_cases h : t = 2 ^ n
    · simp [h, h64]
    · have : BitVec.ofNat 64 t ≠ BitVec.ofNat 64 (2 ^ n) := fun h' => h (by
        have := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)] at this
        exact this)
      simp [this, h]
  · have e1 : BinOp.ult.eval (BitVec.ofNat 64 n) 64#64 = 0#64 := by
      simp only [BinOp.eval, BitVec.ult_eq_decide, BitVec.toNat_ofNat]; simp; omega
    rw [e1]; simp [h64]

/-! ## The allocation -/

/-- The thirteen saves. -/
def sv (X : Ctx) : MachineState :=
  ((((((((((((X.m.setMem (X.top + 0xfffffffffffffff8#64) (X.regs .x1)).setMem
    (X.top + 0xfffffffffffffff0#64) (X.regs .x8)).setMem (X.top + 0xffffffffffffffe8#64) (X.regs .x9)).setMem
    (X.top + 0xffffffffffffffe0#64) (X.regs .x18)).setMem (X.top + 0xffffffffffffffd8#64) (X.regs .x19)).setMem
    (X.top + 0xffffffffffffffd0#64) (X.regs .x20)).setMem (X.top + 0xffffffffffffffc8#64) (X.regs .x21)).setMem
    (X.top + 0xffffffffffffffc0#64) (X.regs .x22)).setMem (X.top + 0xffffffffffffffb8#64) (X.regs .x23)).setMem
    (X.top + 0xffffffffffffffb0#64) (X.regs .x24)).setMem (X.top + 0xffffffffffffffa8#64) (X.regs .x25)).setMem
    (X.top + 0xffffffffffffffa0#64) (X.regs .x26)).setMem (X.top + 0xffffffffffffff98#64) (X.regs .x27)

/-- `allocate_first_fit`'s arguments: the result at `sp + 0x1e0`, the holes, the alignment and the size. -/
def affR (X : Ctx) (a : Word) : Reg → Word
  | .x10 => X.top + 0xffffffffffffff80#64
  | .x11 => a + 8#64
  | .x12 => 8#64
  | .x13 => X.regs .x12 <<< 4
  | _ => 0

/-- **The saves read back** at the frame's top. -/
theorem fr_of {X : Ctx} {r : Reg → Word} {M : MachineState} (htop : 0x260 ≤ X.top.toNat) (h2 : r .x2 = X.sp)
    (hk : ∀ o, 0x1f8 ≤ o → o < 0x260 → M.getMem (X.at_ o) = (sv X).getMem (X.at_ o))
    (hF : FrameW X.Wr X.m M) (hS : X.env.Static M) (hc : M.code = X.m.code) : Fr X r M := by
  have hs := sp_toNat (X := X) htop
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF, hS, hc⟩ <;>
    (rw [hk _ (by norm_num) (by norm_num)]
     simp only [sv, Ctx.at_, Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd]
     rv_mem
     rfl)

/-- **What the entry keeps from label 46 on**: the frame, the slices, the sizes, the copy's block in use; the
allocator's static, the slot, the copy, its byte size, the point, its length and the table's in `s0`, `s1`, `a1`,
`s2`, `s4`, `s6`, `s8`; the hole list at `0x30`. -/
def Cm (X : Ctx) (bO : Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ Sz X ∧ Ob X bO ∧ Hp X M (bO :: X.live) X.D ∧
    r .x8 = 0xa0002008#64 ∧ r .x9 = X.regs .x10 ∧ r .x11 = pw bO ∧ r .x18 = BitVec.ofNat 64 (16 * X.t) ∧
    r .x20 = X.regs .x13 ∧ r .x22 = X.regs .x14 ∧ r .x24 = X.regs .x12 ∧ M.getMem (X.at_ 0x30) = 0xa0002010#64

/-- **The copy's loop** (label 46) before element `j`: the cursors, the end, the first `j` elements copied. -/
def Lp (X : Ctx) (bO : Hole) (j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Cm X bO r M ∧ j < X.t ∧ r .x23 = X.regs .x11 + BitVec.ofNat 64 (16 * j + 8) ∧
    r .x10 = pw bO + BitVec.ofNat 64 (16 * j + 8) ∧ r .x14 = pw bO + BitVec.ofNat 64 (16 * X.t + 8) ∧
    EListAtH M (pw bO) ((X.mle.take j).map Model.limbs)

/-- **The entry's sizes**: the lengths in `a2`, `a4`, below `2^60`; a table of `2^n` entries fits a window. -/
theorem Entry.sizes {X : Ctx} (hE : Entry X need ret) :
    X.regs .x12 = BitVec.ofNat 64 X.t ∧ X.regs .x14 = BitVec.ofNat 64 X.n ∧ X.t < 2 ^ 60 ∧ X.n < 2 ^ 60 ∧
      (Sz X → 16 * X.t ≤ 0xc0000000) := by
  obtain ⟨-, ⟨h12, ⟨hb1, -⟩, hw1⟩, -, ⟨h14, ⟨hb2, -⟩, -⟩, -⟩ := hE.pre
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb1 hb2
  refine ⟨h12, h14, by unfold Ctx.t; omega, by unfold Ctx.n; omega, fun hS => ?_⟩
  rcases hw1 with h | ⟨-, h, -⟩
  · have := hS.2; unfold Ctx.t at this; rw [h] at this
    exact absurd this (Nat.two_pow_pos _).ne
  · have := inWindow_iff.1 h; simp only [GenF.Layouts.E.byteSize] at this; unfold Ctx.t; omega

/-- **The slot is apart from the frame**: at or above the entry's `sp`, or in the heap. -/
theorem Entry.slot_apart {X : Ctx} (hE : Entry X need ret) :
    X.top.toNat ≤ (X.regs .x10).toNat ∨ (X.regs .x10).toNat + 24 ≤ X.env.alloc.top := by
  obtain ⟨g, hA, -, -⟩ := hE.heap
  obtain ⟨⟨-, -, hs2⟩, -⟩ := hE.pre
  rw [hE.x2] at hs2
  simp only [GenF.Layouts.ResultE.byteSize] at hs2
  rcases hs2 with ⟨e1, -⟩ | ⟨b, hb, -, e1, e3⟩
  · exact .inl e1
  · obtain ⟨b1, b2, -⟩ := allocAt_block hA hb
    simp only [Hole.stop] at e3
    exact .inr (by omega)

/-- **The `Err` result** (labels 959 to 961): tag `1` and the word `0` at the slot, the entry's blocks in use. -/
theorem err_ret {X : Ctx} {r : Reg → Word} (he : X.env = env) (F : Fx env p i L nN nM X.top X.m)
    (hE : Entry X need ret) (hS : ¬ Sz X) (h2 : r .x2 = X.sp) :
    RetAt X r (((sv X).setMem (X.regs .x10) 1#64).setMem (X.regs .x10 + 8#64) 0#64) := by
  obtain ⟨g, hA, -, -⟩ := hE.heap
  have hPre := hE.pre
  have hx2 := hE.x2
  have hSt : X.env.Static X.m := hE.1.2.2.1
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hs := sp_toNat (X := X) htop
  have hsS := hE.slot_apart
  obtain ⟨-, -, hs24, hsy⟩ := slot_at hE hA (fun b hb => hb)
  have es8 : (X.regs .x10 + 8#64).toNat = (X.regs .x10).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hnone : Model.multilinearEvalRust X.mle X.pt = none := by
    unfold Model.multilinearEvalRust
    split_ifs with h
    · exact absurd h hS
    · rfl
  let W : Word → Prop := fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨
    ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24)
  have hF : FrameW W X.m (((sv X).setMem (X.regs .x10) 1#64).setMem (X.regs .x10 + 8#64) 0#64) := by
    refine FrameW.setMem (FrameW.setMem ?_ (.inr ⟨le_refl _, by omega⟩)) (.inr ⟨by omega, by omega⟩)
    refine FrameW.mono (W := fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ?_ fun a h => .inl h
    unfold sv; rv_frameTH
  have hW : ∀ a, W a → X.Wr a := fun a h =>
    h.elim (fun h => HeapW.stack h.1 (by rw [hx2]; exact h.2)) fun h => HeapW.out h
  have hFW := hF.mono hW
  refine ⟨fr_of htop h2 (fun o h1 h3 => ?_) hFW ?_ (by simp only [MachineState.code_setMem, sv]),
    In.keep hE ⟨hPre.2.1, hPre.2.2.2.1⟩ hF hW, ?_, fun _ => ?_, g, allocAt_keep' hA hF fun a h => ?_⟩
  · have eo : (X.at_ o).toNat = X.top.toNat - 0x260 + o := fr_toNat htop (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · exact EnvH.static_frameW hSt hF fun a h => by rcases h with h | h <;> omega
  · rw [hnone]
    show MachineState.getMem _ _ = BitVec.ofNat 64 1
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · show (MachineState.getMem _ (X.regs .x10 + 8#64)).toNat < _
    rw [MachineState.getMem_setMem_eq]
    decide
  · rcases h with h | h
    · exact ⟨by omega, fun g0 hg hm => by have := (hole_free hA.1 hg hm).2.1; omega⟩
    · rcases hsy a h.1 h.2 with h' | ⟨b1, b2, b, hb, hbm⟩
      · exact ⟨by omega, fun g0 hg hm => by have := (hole_free hA.1 hg hm).2.1; omega⟩
      · exact ⟨by omega, fun g0 hg hm => (hole_free hA.1 hg hm).2.2 b hb hbm⟩

/-- The memory at the call of `allocate_first_fit`: the saves and `A + 8` at `sp + 0x30`. -/
def cm0 (X : Ctx) (a : Word) : MachineState := (sv X).setMem (X.top + 0xfffffffffffffdd0#64) (a + 8#64)

-- The prologue, the size check's two outcomes and the allocation's in one symbolic run.
set_option maxHeartbeats 530000 in
set_option rv_sym.heap true in
/-- **Labels 0 to 45**: the prologue, the size check (to the epilogue with `Err`), the allocation, `used` raised; to
the copy's loop. -/
theorem seg1 (X : Ctx) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (kR : ∀ r M, RetAt X r M → AtO p i Q ret X.top rest 1960 r M)
    (kL : ∀ bO r M, Lp X bO 0 r M → AtO p i Q ret X.top rest 92 r M) :
    AtO p i Q ret X.top rest 0 X.regs X.m := by
  obtain ⟨g, hA, -, hτ⟩ := hE.heap
  have hPre := hE.pre
  have hx2 := hE.x2
  have hp := F.hp
  have hL := F.hL
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  have hO := offs_of_image hae
  have hDA := F.hDA
  obtain ⟨i1, -, i3, i4, -, i6, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = X.env.alloc.heap := by rw [hDA, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = X.env.alloc.heap + 8 := by
    rw [hDA, i1]; rfl
  obtain ⟨h12, h14, ht60, hn60, hwt⟩ := hE.sizes
  have hchk := chk (n := X.n) (t := X.t) (by omega) ht60
  rw [← h12, ← h14] at hchk
  have hs := sp_toNat (X := X) htop
  have hsS := hE.slot_apart
  obtain ⟨-, hsw, hs24, -⟩ := slot_at hE hA (fun b hb => hb)
  have hsw' := inWindow_iff.1 hsw
  have es8 : (X.regs .x10 + 8#64).toNat = (X.regs .x10).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e80 : (X.top + 0xffffffffffffff80#64).toNat = X.top.toNat - 128 := toNat_neg rfl (by omega)
  have e88 : (X.top + 0xffffffffffffff88#64).toNat = X.top.toNat - 120 := toNat_neg rfl (by omega)
  have e90 : (X.top + 0xffffffffffffff90#64).toNat = X.top.toNat - 112 := toNat_neg rfl (by omega)
  have e98 : (X.top + 0xffffffffffffff98#64).toNat = X.top.toNat - 104 := toNat_neg rfl (by omega)
  have e30 : (X.top + 0xfffffffffffffdd0#64).toNat = X.top.toNat - 560 := toNat_neg rfl (by omega)
  have g1 : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) X.m
      (cm0 X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) := by unfold cm0 sv; rv_frameTH
  have hM1 : AllocAt X.env.alloc (cm0 X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) g X.live :=
    allocAt_keep hA g1 fun a h => ⟨by omega, by omega⟩
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  unfold AtO at kR kL ⊢
  have hR := hx2
  rv_introT hR
  rv_symTH hp stop [92, 1960] with [hL] using [he ▸ F.hA g.list.holes, he ▸ F.hH]
  · exact kR _ _ (err_ret he F hE (hchk.1 hc) rfl)
  · exact EnvH.static_frameW (m' := cm0 X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) hE.1.2.2.1 g1
      fun a h => .inr (by omega)
  · have := hM1.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8]; exact this
  · exact hHO.1
  · exact hHO.2
  · exact ⟨1, rfl⟩
  · have hS : Sz X := by by_contra h; exact hc (hchk.2 h)
    have := hwt hS
    rw [h12, shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * X.t < 2 ^ 64 by omega)]
    norm_num
    omega
  -- `halt`: the allocation failed
  · intro fr st r' m' h10 hacc
    have hS : Sz X := by by_contra h; exact hc_1 (hchk.2 h)
    have := hwt hS
    have hpost : AffPost g.list.holes (affR X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) X.m r1 m1 := hret1_16
    have hgn := alloc_site_err (s8 := X.top + 0xffffffffffffff88#64) ⟨1, rfl⟩ hpost
      (by show _ = (X.top + 0xffffffffffffff80#64).toNat + 8; omega) hc
    have hnr := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hgn
    refine hst fr st r' m' ⟨h10, fun hR => hnr ?_⟩ hacc
    show Room _ _ (alignSize (X.regs .x12 <<< 4).toNat)
    rw [h12, shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * X.t < 2 ^ 64 by omega)]
    unfold multilinearEvalEP at hR
    split_ifs at hR with hc' <;>
      first | exact absurd hS hc' | (unfold Room at hR ⊢; simp only [Ctx.t, GenF.Layouts.E.byteSize] at hR ⊢; omega)
  · have hS : Sz X := by by_contra h; exact hc_1 (hchk.2 h)
    have h16 := hwt hS
    have hpost : AffPost g.list.holes (affR X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo))
        (cm0 X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) r1 m1 := hret1_16
    have hfr : FrameW (AffW g.list.holes (affR X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo))
        (cm0 X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo))) (cm0 X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)) m1 := hret1_14
    obtain ⟨q, g', -, hq, hAt, hnl, hhi', ⟨hb0, hb1, hb2⟩, hstp⟩ :=
      alloc_site (sp := X.top + 0xffffffffffffff98#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (s := X.top + 0xffffffffffffff90#64) hO hM1 hτ
        (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; exact eA8)
        (by show _ ≤ (X.top + 0xffffffffffffff80#64).toNat; omega)
        (by show (X.top + 0xffffffffffffff80#64).toNat + 24 ≤ _; omega) ⟨1, rfl⟩ hfr hpost
        (by show _ = (X.top + 0xffffffffffffff80#64).toNat + 8; omega) hc eA
        (by show _ = (X.top + 0xffffffffffffff80#64).toNat + 16; omega) rfl
    have hD : alignSize (affR X (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) .x13).toNat = X.D := by
      show alignSize (X.regs .x12 <<< 4).toNat = alignSize (GenF.Layouts.E.byteSize * X.t)
      rw [h12, shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * X.t < 2 ^ 64 by omega)]
    rw [hD] at hAt hnl hhi' hb1
    have hq' : (m1.getMem (X.top + 0xffffffffffffff80#64)).toNat = q := hq
    have hx20 : m1.getMem (X.top + 0xffffffffffffff80#64) = pw ⟨q, X.D⟩ := by
      refine BitVec.eq_of_toNat_eq ?_
      rw [hq']; show q = (BitVec.ofNat 64 q).toNat; rw [BitVec.toNat_ofNat]; omega
    have hsW : ∀ a : Word, X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat → X.Wr a :=
      fun a h => HeapW.stack h.1 (by rw [hx2]; exact h.2)
    have hFW := (g1.mono hsW).trans hstp fun a h => StepW.heapW h (fun b hb _ => hb) (by rw [hx2, e98]; omega)
    have hk : ∀ o, 0x1f8 ≤ o → o < 0x260 → (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (X.top + 0xffffffffffffff90#64))).getMem
          (X.at_ o) = (sv X).getMem (X.at_ o) := fun o h1 h3 => by
      have eo : (X.at_ o).toNat = X.top.toNat - 0x260 + o := fr_toNat htop (by omega)
      rw [hstp _ fun hw => ?_]
      · unfold cm0; rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      · rcases hw with h | h | h | h
        · rw [e98] at h; omega
        · exact h
        · omega
        · omega
    have e30' : (X.at_ 0x30).toNat = X.top.toNat - 0x260 + 0x30 := fr_toNat htop (by norm_num)
    have hw30 : (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (X.top + 0xffffffffffffff90#64))).getMem
          (X.at_ 0x30) = 0xa0002010#64 := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hfr _ ?_]
      · rw [show X.at_ 0x30 = X.top + 0xfffffffffffffdd0#64 by
          simp only [Ctx.at_, Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd]]
        unfold cm0; rw [MachineState.getMem_setMem_eq, hDA]; rfl
      · simp only [AffW, affR]
        rintro (hw | hw | hw | hw | ⟨g0, hg0, hm⟩)
        · have := congrArg BitVec.toNat hw; rw [e30', e80] at this; omega
        · have := congrArg BitVec.toNat hw; rw [e30', BitVec.toNat_add, e80] at this; simp at this; omega
        · have := congrArg BitVec.toNat hw; rw [e30', BitVec.toNat_add, e80] at this; simp at this; omega
        · have := congrArg BitVec.toNat hw; rw [e30', BitVec.toNat_add, eA8] at this; simp at this; omega
        · have := (hole_free hA.1 hg0 hm).2.1; rw [e30'] at this; omega
    have hb16 := le_alignSize (GenF.Layouts.E.byteSize * X.t)
    refine kL ⟨q, X.D⟩ _ _ ⟨⟨fr_of htop rfl hk hFW (by rv_staticTH)
      (by simp only [MachineState.code_setMem, hret1_17]), In.keep hE ⟨hPre.2.1, hPre.2.2.2.1⟩ hFW fun a h => h,
      hS, ⟨rfl, hnl, le_trans (hAt.1.2.2.1.stop_le_hi List.mem_cons_self) hhi', hb2, hb0,
        by show q + _ ≤ _; unfold Ctx.D at hb1; omega⟩, ⟨g', hAt, hhi'⟩, hDA, rfl, hx20, by rw [h12, shl4]; rfl,
      rfl, rfl,
      rfl, hw30⟩, ?_, rfl, by rw [hx20]; rfl, ?_, ?_⟩
    · have := hS.2; rw [this]; exact Nat.two_pow_pos _
    · rw [hx20, h12, shl4, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm 8]
      rfl
    · refine ⟨?_, fun k hk => by simp at hk⟩
      simp only [List.take_zero, List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
      unfold pw; rw [BitVec.toNat_ofNat]; omega

/-! ## The copy -/

/-- **A byte of the copy's block** is in the entry's write set: in the heap, in no block in use at the entry. -/
theorem blk_wr {X : Ctx} {bO : Hole} {M : MachineState} {h : LHeap} (hA : AllocAt X.env.alloc M h (bO :: X.live))
    (hnl : bO ∉ X.live) {a : Word} (h1 : bO.addr ≤ a.toNat) (h2 : a.toNat < bO.addr + bO.size) : X.Wr a := by
  have hbl := allocAt_block hA List.mem_cons_self
  refine HeapW.free (by omega) (by omega) fun b hb hbm => hnl ?_
  have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    (List.mem_append_right _ List.mem_cons_self) hbm (by simp only [Hole.Mem, Hole.stop]; omega)
  exact this ▸ hb

/-- **The allocator kept** by writes inside a block in use. -/
theorem blk_keep {X : Ctx} {b : Hole} {lv : List Hole} {M M' : MachineState} {h : LHeap} {W : Word → Prop}
    (hwin : WindowsH X.env X.top X.m) (hA : AllocAt X.env.alloc M h lv) (hb : b ∈ lv) (hf : FrameW W M M')
    (hW : ∀ a, W a → b.addr ≤ a.toNat ∧ a.toNat < b.addr + b.size) : AllocAt X.env.alloc M' h lv := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hbl := allocAt_block hA hb
  refine allocAt_keep' hA hf fun a ha => ⟨by have := hW a ha; omega, fun g hg hm => ?_⟩
  have := hW a ha
  exact (hole_free hA.1 hg hm).2.2 b hb (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **One element pushed** onto a list of `E`s by its two words' stores. -/
theorem elist_push {M : MachineState} {P w1 w2 : Word} {xs : List (Word × Word)} {e : Word × Word}
    (h : EListAtH M P xs) (hb : P.toNat + 16 * (xs.length + 1) < 2 ^ 64)
    (hw1 : w1.toNat = P.toNat + 16 * xs.length) (hw2 : w2.toNat = P.toNat + 16 * xs.length + 8) :
    EListAtH ((M.setMem w1 e.1).setMem w2 e.2) P (xs ++ [e]) := by
  have ta : ∀ k c, k ≤ xs.length → c < 16 →
      (P + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c).toNat = P.toNat + 16 * k + c := fun k c hk hc => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by simp only [List.length_append, List.length_singleton, GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  show MachineState.getMem _ (P + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0) = _ ∧
    MachineState.getMem _ (P + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) = _
  have t0 := ta k 0 (by omega) (by omega)
  have t8 := ta k 8 (by omega) (by omega)
  rcases Nat.lt_or_ge k xs.length with hk' | hk'
  · rw [List.getElem_append_left hk']
    obtain ⟨e0, e1⟩ := h.2 k hk'
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact ⟨e0, e1⟩
  · have hk2 : k = xs.length := by omega
    subst hk2
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      show P + BitVec.ofNat 64 (16 * xs.length) + BitVec.ofNat 64 0 = w1 from BitVec.eq_of_toNat_eq (by omega),
      show P + BitVec.ofNat 64 (16 * xs.length) + BitVec.ofNat 64 8 = w2 from BitVec.eq_of_toNat_eq (by omega),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩

/-- A cursor `a + k`, as a number. -/
theorem toNat_cur8 {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

/-- A cursor `a + k - 8`, as a number. -/
theorem toNat_cur {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) (h8 : 8 ≤ k) :
    (a + BitVec.ofNat 64 k + 18446744073709551608#64).toNat = a.toNat + (k - 8) + 8 - 8 := by
  rw [BitVec.toNat_add, toNat_cur8 h, BitVec.toNat_ofNat]
  omega

/-- **After the copy** (label 53): every element copied. -/
def Cd (X : Ctx) (bO : Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Cm X bO r M ∧ EListAtH M (pw bO) (X.mle.map Model.limbs)

set_option rv_sym.heap true in
/-- **One element copied** (labels 46 to 52): back to the loop's head, or on to label 53 after the last. -/
theorem step (X : Ctx) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (bO : Hole) (j : Nat) (r : Reg → Word)
    (M : MachineState) (hLp : Lp X bO j r M)
    (kB : ∀ r M, Lp X bO (j + 1) r M → AtO p i Q ret X.top rest 92 r M)
    (kN : ∀ r M, Cd X bO r M → AtO p i Q ret X.top rest 106 r M) : AtO p i Q ret X.top rest 92 r M := by
  obtain ⟨⟨hFr, hIn, hSz, hOb, hHp, h8, h9, h11, h18, h20, h22, h24, h30⟩, hj, h23, h10, h14, hel⟩ := hLp
  have hp := F.hp
  have hL := F.hL
  have h2 := hFr.1
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  obtain ⟨g, hA, hhi⟩ := hHp
  obtain ⟨hsz, hnl, hstop, hal8, hbot, htopb⟩ := hOb
  have hbl := allocAt_block hA List.mem_cons_self
  obtain ⟨-, ⟨hb1, -⟩, hw1⟩ := hIn.1
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb1 htopb
  have hm : (X.regs .x11).toNat % 8 = 0 ∧ inWindow (X.regs .x11) (16 * X.t) = true := by
    rcases hw1 with h | ⟨h1, h2, -⟩
    · simp [Ctx.t, h] at hj
    · exact ⟨h1, h2⟩
  have hmw := inWindow_iff.1 hm.2
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have hD := le_alignSize (GenF.Layouts.E.byteSize * X.t)
  simp only [Ctx.D, GenF.Layouts.E.byteSize] at hsz hD
  have hjm : j < X.mle.length := hj
  have hb1' : (X.regs .x11).toNat + (16 * j + 8) < 2 ^ 64 := by omega
  have hb2' : (pw bO).toNat + (16 * j + 8) < 2 ^ 64 := by unfold Ctx.t at htopb; omega
  have ea1 := toNat_cur hb1' (by omega)
  have ea2 := toNat_cur8 hb1'
  have eb1 := toNat_cur hb2' (by omega)
  have eb2 := toNat_cur8 hb2'
  rw [hpw] at eb1 eb2
  simp only [Nat.add_sub_cancel] at ea1 eb1
  have hbw : 268435456 ≤ bO.addr ∧ bO.addr + 16 * X.t ≤ 2013265920 := by unfold Ctx.t at *; omega
  -- the two stores, and what they keep
  let W : Word → Prop := fun a => bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + bO.size
  have hf : FrameW W M ((M.setMem (pw bO + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (M.getMem (X.regs .x11 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))).setMem
      (pw bO + BitVec.ofNat 64 (16 * j + 8)) (M.getMem (X.regs .x11 + BitVec.ofNat 64 (16 * j + 8)))) :=
    FrameW.setMem (FrameW.setMem (FrameW.refl _ _) (by show _ ∧ _; unfold Ctx.t at *; omega))
      (by show _ ∧ _; unfold Ctx.t at *; omega)
  have hW : ∀ a, W a → X.Wr a := fun a ha => blk_wr hA hnl ha.1 ha.2
  have hFr' : ∀ r' : Reg → Word, r' .x2 = X.sp → Fr X r' _ := fun r' h2' =>
    Fr.keep hFr hf hW (fun o h1 h3 => hf _ fun hw => by
      have := fr_toNat (X := X) htop (o := o) (by omega); simp only [W, Ctx.at_] at hw; omega) h2'
      (EnvH.static_frameW hSt hf fun a ha => by simp only [W] at ha; omega)
      (by simp only [MachineState.code_setMem]; exact hcode)
  have hIn' := In.keep hE hIn hf hW
  have hA' := blk_keep hwin hA List.mem_cons_self hf fun a ha => ha
  have h30' : MachineState.getMem _ (X.at_ 0x30) = _ := (hf _ fun hw => by
    have := fr_toNat (X := X) htop (o := 0x30) (by omega); simp only [W, Ctx.at_] at hw; omega).trans h30
  have hjt : j < X.mle.length := hj
  have hv : Model.limbs X.mle[j] = (M.getMem (X.regs .x11 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64),
      M.getMem (X.regs .x11 + BitVec.ofNat 64 (16 * j + 8))) := by
    obtain ⟨e0, e1⟩ := hIn.1.2.1.2 j (by rw [List.length_map]; exact hjt)
    rw [List.getElem_map] at e0 e1
    have a0 : X.regs .x11 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 =
        X.regs .x11 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 := by
      apply BitVec.eq_of_toNat_eq
      rw [ea1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0]
      unfold Ctx.t at *; omega
    have a8 : X.regs .x11 + BitVec.ofNat 64 (16 * j + 8) =
        X.regs .x11 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 := by
      apply BitVec.eq_of_toNat_eq
      rw [ea2]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c1]
      unfold Ctx.t at *; omega
    rw [a0, a8]
    exact Prod.ext e0.symm e1.symm
  have hlen : ((X.mle.take j).map Model.limbs).length = j := by
    rw [List.length_map, List.length_take]; omega
  have hel' : EListAtH ((M.setMem (pw bO + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64)
      (M.getMem (X.regs .x11 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64))).setMem
      (pw bO + BitVec.ofNat 64 (16 * j + 8)) (M.getMem (X.regs .x11 + BitVec.ofNat 64 (16 * j + 8))))
      (pw bO) ((X.mle.take (j + 1)).map Model.limbs) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hjt, Option.toList_some, List.map_append, List.map_singleton, hv]
    exact elist_push hel (by rw [hlen, hpw]; unfold Ctx.t at *; omega) (by rw [hlen, hpw]; exact eb1)
      (by rw [hlen, hpw]; exact eb2)
  unfold AtO at kB kN ⊢
  have hR := And.intro h2 (And.intro h10 (And.intro h14 h23))
  rv_introT hR
  rv_symTH hp stop [92, 106] with [hL]
  · rw [inWindow_iff, eb1]; omega
  · rw [eb1]; omega
  · exact (WindowsH.after hwin hcode).noCodeAt (by rw [inWindow_iff, eb1]; omega) (by decide)
  · rw [inWindow_iff, eb2]; omega
  · rw [eb2]; omega
  · exact (WindowsH.after hwin (by simp only [MachineState.code_setMem]; exact hcode)).noCodeAt
      (by rw [inWindow_iff, eb2]; omega) (by decide)
  · have hj1 : j + 1 < X.t := by
      by_contra hn
      apply hc
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw]; unfold Ctx.t at *; omega
    refine kB _ _ ⟨⟨hFr' _ rfl, hIn', hSz, ⟨hsz, hnl, hstop, hal8, hbot, htopb⟩, ⟨g, hA', hhi⟩, h8, h9, h11,
      h18, h20, h22, h24, h30'⟩, hj1, ?_, ?_, rfl, hel'⟩
    · show X.regs .x11 + BitVec.ofNat 64 (16 * j + 8) + 16#64 =
        X.regs .x11 + BitVec.ofNat 64 (16 * (j + 1) + 8)
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 * j + 8 + 16 = 16 * (j + 1) + 8 by omega]
    · show pw bO + BitVec.ofNat 64 (16 * j + 8) + 16#64 = pw bO + BitVec.ofNat 64 (16 * (j + 1) + 8)
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 * j + 8 + 16 = 16 * (j + 1) + 8 by omega]
  · have hj1 : j + 1 = X.mle.length := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hc
      have := congrArg BitVec.toNat hc
      rw [toNat_cur8 (by rw [hpw]; unfold Ctx.t at *; omega),
        toNat_cur8 (by rw [hpw]; unfold Ctx.t at *; omega)] at this
      unfold Ctx.t at this; omega
    rw [hj1, List.take_length] at hel'
    exact kN _ _ ⟨⟨hFr' _ rfl, hIn', hSz, ⟨hsz, hnl, hstop, hal8, hbot, htopb⟩, ⟨g, hA', hhi⟩, h8, h9, h11,
      h18, h20, h22, h24, h30'⟩, hel'⟩

/-- **The first pass's head** from the copy and the prologue's words written below `sp + 0x1d8`. -/
theorem hd_of {X : Ctx} {bO : Hole} {r r' : Reg → Word} {M M' : MachineState} (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (hC : Cm X bO r M)
    (hel : EListAtH M (pw bO) (X.mle.map Model.limbs))
    (hf : FrameW (fun a => X.sp.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1d8) M M') (h2 : r' .x2 = X.sp)
    (hn : 0 < X.n) (hfix : Fix X bO M') (h20 : r' .x20 = X.regs .x13) (h24 : r' .x24 = X.regs .x12)
    (hcd : M'.code = M.code) : HdAt X bO 0 r' M' := by
  obtain ⟨hFr, hIn, hSz, hOb, ⟨g, hA, hhi⟩, -⟩ := hC
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hs := sp_toNat (X := X) htop
  have hx2 := hE.x2
  have htopb := hOb.2.2.2.2.2
  have hW : ∀ a, (X.sp.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1d8) → X.Wr a := fun a h =>
    HeapW.stack (by omega) (by rw [hx2]; omega)
  have h12 := hE.sizes.1
  refine ⟨Fr.keep hFr hf hW (fun o h1 h3 => hf _ fun hw => ?_) h2
    (EnvH.static_frameW hSt hf fun a h => .inr (by omega)) (hcd.trans hcode), In.keep hE hIn hf hW, hSz, hfix, hOb, hn,
    by rw [h20, Nat.mul_zero]; exact (BitVec.add_zero _).symm,
    by rw [h24, h12, hSz.2, Nat.sub_zero], ?_, g, allocAt_keep' hA hf fun a h => ⟨by omega,
      fun g0 hg hm => by have := (hole_free hA.1 hg hm).2.1; omega⟩, hhi⟩
  · have : (X.at_ o).toNat = X.top.toNat - 0x260 + o := fr_toNat htop (by omega)
    omega
  · have hc0 : curAt X.mle X.pt 0 = X.mle := by simp [curAt]
    rw [hc0]
    refine elist_frame hel hf fun a h1 h3 h => ?_
    have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
    simp only [List.length_map, GenF.Layouts.E.byteSize] at h3 htopb
    unfold Ctx.t at htopb
    omega

set_option rv_sym.heap true in
/-- **Labels 53 to 104**: for an empty point to the result's read (`FnAt`), else the prologue's words, to the first
pass's head (`HdAt`, `k = 0`). -/
theorem seg3 (X : Ctx) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) (he : X.env = env)
    (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) (bO : Hole) (r : Reg → Word) (M : MachineState)
    (hC : Cd X bO r M) (kH : ∀ bO r M, HdAt X bO 0 r M → AtO p i Q ret X.top rest 222 r M)
    (kF : ∀ r M, FnAt X r M → AtO p i Q ret X.top rest 1934 r M) : AtO p i Q ret X.top rest 106 r M := by
  obtain ⟨⟨hFr, hIn, hSz, hOb, ⟨g, hA, hhi⟩, h8, h9, h11, h18, h20, h22, h24, h30⟩, hel⟩ := hC
  obtain ⟨h12, h14, ht60, hn60, -⟩ := hE.sizes
  have hal := F.al
  have hs := sp_toNat (X := X) (top_ge F)
  have hp := F.hp
  have hL := F.hL
  have h2 := hFr.1
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hdat := F.hdat
  rw [← he] at hdat
  unfold AtO at kH kF ⊢
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h11 (And.intro h18 (And.intro h20
    (And.intro h22 h24))))))
  rv_introT hR
  rv_symTH hp stop [222, 1934] with [hL]
  -- `n = 0`: the result's read
  · have hn0 : X.n = 0 := by
      rw [h14] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hc0 : curAt X.mle X.pt X.n = X.mle := by rw [hn0]; simp [curAt]
    refine kF _ _ ⟨⟨rfl, hFr.2⟩, hIn, hSz, bO, hOb, ⟨g, hA⟩, rfl, rfl, rfl, rfl, h30,
      by rw [hc0]; exact hel⟩
  · rw [hL.d_c8_d07a1b83]; exact hwin.data hdat
  · rw [hL.d_c8_d07a1b83]; exact (hwin.data_ok _ hdat).2
  -- `n ≠ 0`: the first pass's head
  · have hn0 : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h | h
      · exfalso; apply hc; rw [h14, h]
      · exact h
    refine kH bO _ _ (hd_of he F hE ⟨hFr, hIn, hSz, hOb, ⟨g, hA, hhi⟩, h8, h9, h11, h18, h20, h22, h24, h30⟩ hel
      ?_ rfl hn0 ?_ rfl rfl ?_)
    · rv_frameTH
    · have hd8 := hL.d_c8_d07a1b83
      simp only [Fix, Ctx.at_, BitVec.add_zero]
      simp only [Ctx.at_] at h30
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (rv_mem; try rfl)
      · exact h30
      · rw [h14, shl4]
      · rw [hd8]
        refine X.env.static_data _ (EnvH.static_frameW hSt
          (W := fun a => X.sp.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1d8) ?_ fun a h => .inr (by omega)) _ hdat
        rv_frameTH
    · simp only [MachineState.code_setMem]

/-- **The entry** (labels 0 to 104, 959 to 961, the stub 1001). -/
theorem entry : EntryGoal env p i L nN nM need := by
  intro X Q ret rest he F hE hst kH kF kR
  refine seg1 X Q ret rest he F hE hst kR fun bO r M h0 => ?_
  have key : ∀ d j r M, X.t - j = d → Lp X bO j r M → AtO p i Q ret X.top rest 92 r M := by
    intro d
    induction d with
    | zero => intro j r M hd hLp; exact absurd hLp.2.1 (by omega)
    | succ d ih =>
      intro j r M hd hLp
      exact step X Q ret rest he F hE bO j r M hLp (fun r' M' h => ih (j + 1) r' M' (by omega) h)
        fun r' M' h => seg3 X Q ret rest he F hE bO r' M' h kH kF
  exact key _ 0 r M rfl h0

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.entry

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
