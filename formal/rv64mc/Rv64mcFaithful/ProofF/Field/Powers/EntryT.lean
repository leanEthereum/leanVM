/-
  Rv64mcFaithful.ProofF.Field.Powers.EntryT

  **The allocation** (labels 31 to 64): the inlined `GlobalAlloc::alloc` of `16 count` bytes (`allocate_first_fit` by
  `AffSpecT`, `halt` on `Err`, `used` raised: `alloc_site`, `alloc_site_err`), the header `(count, P, 0)` at
  `sp + 0x20`, the loop's registers, to label 123 with nothing pushed (`I123` at `0`). The run stops only where the
  allocation fails, so without room for `powersP count` (`galloc_none_not_room`).

  ## Main definitions

  * `affA`

  ## Main results

  * `entryT`
-/

import Rv64mcFaithful.ProofF.Field.Powers.Cut

namespace Rv64mc.ProofF.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eOne eMul)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.ProofF.Shared.Contracts (ClmulC powersP)
open Rv64mc.GenF.Verifier.Field.Powers (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- `allocate_first_fit`'s arguments at the call: the result at `sp + 0x20`, the holes, the alignment and the size. -/
def affA (top a c : Word) : Reg → Word
  | .x10 => top + 0xffffffffffffff80#64
  | .x11 => a + 8#64
  | .x12 => 8#64
  | .x13 => c <<< 4
  | _ => 0

set_option rv_sym.heap true in
-- one executor run: 34 instructions, 2 calls, the allocation site and label 123's state
set_option maxHeartbeats 500000 in
/-- **The allocation** (labels 31 to 64): `allocate_first_fit` (`halt` where it fails, the stop without room), `used`
raised, the header, to label 123. -/
theorem entryT (F : Fx env p i L needC top m0) {regs : Reg → Word} {τ : Nat} (h2r : regs .x2 = top) {g : LHeap}
    (hA : AllocAt env.alloc m0 g live) (hτ : g.list.hi ≤ τ) (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (powersP (regs .x13).toNat) regs m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h123 : ∀ P R M, I123 env top live τ regs m0 P 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (hn0 : 0 < (regs .x13).toNat) (hn : (regs .x13).toNat < 2 ^ 59)
    (h2 : R .x2 = top + 0xffffffffffffff60#64) (h13 : R .x13 = regs .x13 <<< 4) (h19 : R .x19 = regs .x13) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, pre1 m0 top regs⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hF := F.hF g.list.holes
  have hH := F.hH
  have hO := offs_of_image F.hae
  have hA8 := F.hA
  have hae := F.hae
  have hWp : WindowsH env top (pre1 m0 top regs) := hW.after (by simp [pre1, pro])
  have hStp : env.Static (pre1 m0 top regs) := by
    unfold pre1 pro
    rv_staticTH
  have hR := And.intro h2 (And.intro h13 h19)
  rv_introT hR
  obtain ⟨i1, -, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  have hM1 : AllocAt env.alloc (pre1 m0 top regs) g live :=
    allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
      (by unfold pre1 pro; rv_frameTH) fun a h => ⟨by omega, by omega⟩
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  have h16 := Shared.shl4 (n := regs .x13) (by omega)
  have hP := powersP_pos hn0
  have e80 : (top + 0xffffffffffffff80#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e88 : (top + 0xffffffffffffff88#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e90 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have e98 : (top + 0xffffffffffffff98#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  have e68 : (top + 0xffffffffffffff68#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e70 : (top + 0xffffffffffffff70#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e78 : (top + 0xffffffffffffff78#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  rv_symTH hp stop [246, 260] with [hL] using [hF, hH]
  · have := hM1.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8]; exact this
  · exact hHO.1
  · exact hHO.2
  · exact ⟨1, rfl⟩
  · have hpost : AffPost g.list.holes (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (regs .x13))
        (pre1 m0 top regs) r1 m1 := by
      unfold AffPost affA; exact hret1_16
    have hn := alloc_site_err (s8 := top + 0xffffffffffffff88#64) ⟨1, rfl⟩ hpost
      (by show _ = (top + 0xffffffffffffff80#64).toNat + 8; omega) hc
    have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn
    rw [hP]
    simpa only [affA, h16] using this
  · have hpost : AffPost g.list.holes (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (regs .x13))
        (pre1 m0 top regs) r1 m1 := by
      unfold AffPost affA; exact hret1_16
    have hfr : FrameW (AffW g.list.holes (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (regs .x13))
        (pre1 m0 top regs)) (pre1 m0 top regs) m1 := hret1_14
    obtain ⟨q, g', hg, hq, hAt, hnl, hhi', ⟨hb0, hb1, hb2⟩, hst⟩ :=
      alloc_site (sp := top + 0xffffffffffffff98#64)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 0xffffffffffffff90#64) hO hM1 hτ
      (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; exact eA8)
      (by show _ ≤ (top + 0xffffffffffffff80#64).toNat; omega)
      (by show (top + 0xffffffffffffff80#64).toNat + 24 ≤ _; omega) ⟨1, rfl⟩ hfr hpost
      (by show _ = (top + 0xffffffffffffff80#64).toNat + 8; omega) hc_1 eA
      (by show _ = (top + 0xffffffffffffff80#64).toNat + 16; omega) rfl
    have hA16 : alignSize (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (regs .x13) .x13).toNat =
        alignSize (16 * (regs .x13).toNat) := by simp only [affA, h16]
    rw [hA16] at hAt hnl hhi' hb1
    have hq' : (m1.getMem (top + 0xffffffffffffff80#64)).toNat = q := hq
    have hqv : m1.getMem (top + 0xffffffffffffff80#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hq', BitVec.toNat_ofNat]; omega)
    have kA : ∀ a : Word, top.toNat - 160 ≤ a.toNat →
        (a.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ a.toNat) →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffff90#64))).getMem a = (pre1 m0 top regs).getMem a := fun a h1 h2 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
      refine hfr a fun hw => ?_
      simp only [AffW, affA] at hw
      rcases hw with hw | hw | hw | hw | ⟨g0, hg0, hm⟩
      · have := congrArg BitVec.toNat hw; rw [e80] at this; omega
      · have := congrArg BitVec.toNat hw; rw [BitVec.toNat_add, e80] at this; simp at this; omega
      · have := congrArg BitVec.toNat hw; rw [BitVec.toNat_add, e80] at this; simp at this; omega
      · have := congrArg BitVec.toNat hw; rw [BitVec.toNat_add, eA8] at this; simp at this; omega
      · have := (hole_free hA.1 hg0 hm).2.1; omega
    have hlow : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 104 < k → k ≤ 160 →
        ∀ (M : MachineState) (v a : Word),
        top.toNat - 104 ≤ a.toNat → (M.setMem (top + c) v).getMem a = M.getMem a :=
      fun c k hc hk hk' M v a ha => getMem_setMem_below hc hk (by omega) ha
    have p136 : (pre1 m0 top regs).getMem (top + 0xffffffffffffff78#64) = regs .x12 := by
      unfold pre1; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
    have p144 : (pre1 m0 top regs).getMem (top + 0xffffffffffffff70#64) = regs .x11 := by
      unfold pre1; simp only [MachineState.getMem_setMem_eq]
    have p152 : (pre1 m0 top regs).getMem (top + 0xffffffffffffff68#64) = regs .x10 := by
      unfold pre1; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
    have k136 : m1.getMem (top + 0xffffffffffffff78#64) = regs .x12 := by
      have := kA (top + 0xffffffffffffff78#64) (by omega) (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA, e78]; omega))] at this
      rw [this, p136]
    have k144 : m1.getMem (top + 0xffffffffffffff70#64) = regs .x11 := by
      have := kA (top + 0xffffffffffffff70#64) (by omega) (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA, e70]; omega))] at this
      rw [this, p144]
    refine h123 q _ _ ⟨hn0, ⟨hb0, hb1, hb2, hnl⟩, hn, ⟨rfl, rfl, rfl, hqv, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, g', ?_, hhi'⟩, rfl, rfl, rfl, rfl, by rw [Tactic.rf_get_x20, k136, k144],
      by simp only [MachineState.getMem_setMem_eq], fun j hj => absurd hj (by simp [pst])⟩
    · rw [BitVec.le_def, e98] at ha
      rw [hlow _ 112 rfl (by omega) (by omega) _ _ _ ha, hlow _ 120 rfl (by omega) (by omega) _ _ _ ha,
        hlow _ 128 rfl (by omega) (by omega) _ _ _ ha, kA a (by omega) (by omega)]
      unfold pre1
      rw [hlow _ 144 rfl (by omega) (by omega) _ _ _ ha, hlow _ 136 rfl (by omega) (by omega) _ _ _ ha,
        hlow _ 152 rfl (by omega) (by omega) _ _ _ ha]
    · simp (disch := decide) only [gsn]
      rw [kA _ (by omega) (by omega), p152]
    · simp (disch := decide) only [gsn]
      rw [kA _ (by omega) (by omega), p144]
    · simp (disch := decide) only [gsn]
      rw [kA _ (by omega) (by omega), p136]
    · simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]; exact hqv
    · have f1 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (pre1 m0 top regs) := by
        unfold pre1 pro; rv_frameTH
      have f4 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat)
          (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
            m1.getMem (top + 0xffffffffffffff90#64)))
          ((((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
            m1.getMem (top + 0xffffffffffffff90#64))).setMem (top + 0xffffffffffffff80#64) (regs .x13)).setMem
            (top + 0xffffffffffffff88#64) (m1.getMem (top + 0xffffffffffffff80#64))).setMem
            (top + 0xffffffffffffff90#64) 0#64) := by rv_frameTH
      have hst' : ∀ a, env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat →
          HeapW env live [] (fun _ _ _ => False) regs m0 a := fun a h => HeapW.stack h.1 (by rw [h2r]; exact h.2)
      exact FrameW.trans (FrameW.trans (f1.mono hst') hst fun a h =>
        StepW.heapW h (fun b hb _ => hb) (by rw [h2r, e98]; omega)) f4 hst'
    · rv_staticTH
    · simp only [MachineState.code_setMem, hret1_17, pre1, pro]
    · exact allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hAt (by rv_frameTH)
        fun a h => ⟨by omega, by omega⟩
  · exact absurd (by rw [hc]; rfl) (Nat.pos_iff_ne_zero.mp hn0)

end Rv64mc.ProofF.Field.Powers
