/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.EntryT

  **The table path's entry** (labels 18 to 47): the slot saved, the inlined `GlobalAlloc::alloc` of the `16 * 1408`
  bytes (`allocate_first_fit` by `AffSpecT`, `halt` on `Err`, `used` raised: `alloc_site`, `alloc_site_err`), the block
  zeroed (`memset`, `MemsetH`), the constant locals, to label 48 (`I48`, limb 0, the tables empty: `TabAt.zero`). The
  run stops only where the allocation fails, so without room for `scalerP` (`galloc_none_not_room`).

  ## Main definitions

  * `affA`

  ## Main results

  * `entryT`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- `allocate_first_fit`'s arguments at the call: the result at `sp + 0x50`, the holes, the alignment and the
size. -/
def affA (top a : Word) : Reg → Word
  | .x10 => top + 0xffffffffffffff80#64
  | .x11 => a + 8#64
  | .x12 => 8#64
  | .x13 => 22528#64
  | _ => 0

set_option rv_sym.heap true in
set_option maxHeartbeats 500000 in -- one executor run: 30 instructions, 3 calls, the allocation and label 48's state
/-- **The table path's entry** (labels 18 to 47): `allocate_first_fit` for the tables (`halt` where it fails, the stop
without room), `used` raised, `memset`, the constant locals, to label 48 with limb 0 next. -/
theorem entryT (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {re : LeanVM.Parameters.E}
    (h2r : regs .x2 = top) (hpre : ScalerNewPre re live [] τ regs m0) {g : LHeap}
    (hA : AllocAt env.alloc m0 g live) (hτ : g.list.hi ≤ τ) (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (scalerP regs m0) regs m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h48 : ∀ P R M, I48 env top live τ regs m0 P (Model.limbs re) 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩)
    (hu : 256 ≤ (regs .x13).toNat) (R : Reg → Word) (h2 : R .x2 = top + 0xffffffffffffff30#64)
    (h19 : R .x19 = (Model.limbs re).1) (h18 : R .x18 = (Model.limbs re).2) (h10 : R .x10 = regs .x10) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, R, pro m0 top regs⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hF := F.hF g.list.holes
  have hM := F.hM
  have hH := F.hH
  have hO := offs_of_image F.hae
  have hA8 := F.hA
  obtain ⟨-, h11, h12, hal, hlo, hhi⟩ := hpre
  rw [h2r] at hlo
  simp only [GenF.Layouts.Scaler.byteSize] at hhi
  have hae := F.hae
  have hWp : WindowsH env top (pro m0 top regs) := hW.after (by simp [pro])
  have hStp : env.Static (pro m0 top regs) := by
    unfold pro
    rv_staticTH
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  obtain ⟨i1, -, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  have hM1 : AllocAt env.alloc ((pro m0 top regs).setMem (top + 0xffffffffffffff30#64) (R .x10)) g live :=
    allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
      (by unfold pro; rv_frameTH) fun a h => ⟨by omega, by omega⟩
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  rv_symTH hp stop [96] with [hL] using [hF, hM, hH]
  · have := hM1.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8]; exact this
  · exact hHO.1
  · exact hHO.2
  · exact ⟨1, rfl⟩
  · have hpost : AffPost g.list.holes (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo))
        ((pro m0 top regs).setMem (top + 0xffffffffffffff30#64) (R .x10)) r1 m1 := by
      unfold AffPost affA; exact hret1_16
    have hn := alloc_site_err (s8 := top + 0xffffffffffffff88#64) ⟨1, rfl⟩ hpost
      (by show _ = (top + 0xffffffffffffff80#64).toNat + 8; rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega) hc
    have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn
    unfold scalerP; simp only [hu, ↓reduceIte]; exact this
  all_goals
    have hpost : AffPost g.list.holes (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo))
        ((pro m0 top regs).setMem (top + 0xffffffffffffff30#64) (R .x10)) r1 m1 := by
      unfold AffPost affA; exact hret1_16
    have hfr : FrameW (AffW g.list.holes (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo))
        ((pro m0 top regs).setMem (top + 0xffffffffffffff30#64) (R .x10))) _ m1 := hret1_14
    have e80 : (top + 0xffffffffffffff80#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    have e88 : (top + 0xffffffffffffff88#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
    have e90 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
    have e98 : (top + 0xffffffffffffff98#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
    obtain ⟨q, g', hg, hq, hAt, hnl, hhi', ⟨hb0, hb1, hb2⟩, hst⟩ :=
      alloc_site (sp := top + 0xffffffffffffff98#64)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 0xffffffffffffff90#64) hO hM1 hτ
      (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; exact eA8)
      (by show _ ≤ (top + 0xffffffffffffff80#64).toNat; omega)
      (by show (top + 0xffffffffffffff80#64).toNat + 24 ≤ _; omega) ⟨1, rfl⟩ hfr hpost
      (by show _ = (top + 0xffffffffffffff80#64).toNat + 8; omega) hc eA
      (by show _ = (top + 0xffffffffffffff80#64).toNat + 16; omega) rfl
    have hq' : (m1.getMem (top + 0xffffffffffffff80#64)).toNat = q := hq
    have h22 : alignSize (affA top (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) .x13).toNat = 22528 := by
      show alignSize 22528 = 22528; rfl
    rw [h22] at hAt hnl hhi' hb1
  · rw [hq']; exact hb0
  · rw [hq']; exact hb1
  · rw [hq']; omega
  · -- label 48, limb 0
    have hqlt : q + 22528 ≤ env.alloc.top := hb1
    have hqv : m1.getMem (top + 0xffffffffffffff80#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hq', BitVec.toNat_ofNat]; omega)
    have f3 : FrameW (fun a => StackW env (top + 0xffffffffffffff30#64) (BytecodeNew.blkW q 22528) a)
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffff90#64))) m3 := by
      have := hret3_14; rw [hq'] at this; exact this
    have e30 : (top + 0xffffffffffffff30#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
    have e38 : (top + 0xffffffffffffff38#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
    have e40 : (top + 0xffffffffffffff40#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
    have e48 : (top + 0xffffffffffffff48#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
    have hz := TabAt.zero (M := m3) (Model.limbs re) hq' hb2 (fun k hk => by
      rw [hret3_16 k hk]; rfl)
    have kA : ∀ a : Word, top.toNat - 208 ≤ a.toNat →
        (a.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ a.toNat) →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffff90#64))).getMem a =
          ((pro m0 top regs).setMem (top + 0xffffffffffffff30#64) (R .x10)).getMem a := fun a h1 h2 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
      refine hfr a fun hw => ?_
      simp only [AffW, affA] at hw
      rcases hw with hw | hw | hw | hw | ⟨g0, hg0, hm⟩
      · have := congrArg BitVec.toNat hw; rw [e80] at this; omega
      · have := congrArg BitVec.toNat hw; rw [BitVec.toNat_add, e80] at this; simp at this; omega
      · have := congrArg BitVec.toNat hw; rw [BitVec.toNat_add, e80] at this; simp at this; omega
      · have := congrArg BitVec.toNat hw; rw [BitVec.toNat_add, eA8] at this; simp at this; omega
      · have := (hole_free hA.1 hg0 hm).2.1; omega
    have k3 : ∀ a : Word, top.toNat - 208 ≤ a.toNat → m3.getMem a =
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 0xffffffffffffff90#64))).getMem a := fun a h1 => f3 a fun hw => by
      rcases hw with hw | hw
      · rw [e30] at hw; omega
      · unfold BytecodeNew.blkW at hw; omega
    refine h48 q _ _ ⟨by omega, ⟨hb0, hb1, hb2, hnl⟩, ⟨rfl, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g', ?_,
      hhi'⟩, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · rw [BitVec.le_def, e98] at ha
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e38]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e40]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e48]; omega)), k3 a (by omega),
        kA a (by omega) (by omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e30]; omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e38, e30]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e40, e30]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e48, e30]; omega)), k3 _ (by omega),
        kA _ (by omega) (by omega), MachineState.getMem_setMem_eq, h10]
    · simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]; exact hqv
    · simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
    · simp only [MachineState.getMem_setMem_eq]
    · have f1 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0
          ((pro m0 top regs).setMem (top + 0xffffffffffffff30#64) (R .x10)) := by unfold pro; rv_frameTH
      have f4 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m3
          (((m3.setMem (top + 0xffffffffffffff48#64) (m1.getMem (top + 0xffffffffffffff80#64))).setMem
            (top + 0xffffffffffffff40#64) 22528#64).setMem (top + 0xffffffffffffff38#64) 11264#64) := by rv_frameTH
      have hst' : ∀ a, env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat →
          HeapW env live [] ScalerNewOut regs m0 a := fun a h => HeapW.stack h.1 (by rw [h2r]; exact h.2)
      refine FrameW.trans (FrameW.trans (FrameW.trans (f1.mono hst') hst fun a h =>
        StepW.heapW h (fun b hb _ => hb) (by rw [h2r, e98]; omega)) f3 fun a h => ?_) f4 hst'
      rcases h with h | h
      · exact hst' a ⟨h.1, by rw [e30] at h; omega⟩
      · unfold BytecodeNew.blkW at h
        exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega,
          blk_not_prot ⟨hb0, hb1, hb2, hnl⟩ ⟨g', hAt, hhi'⟩ h.1 h.2⟩))
    · rv_staticTH
    · simp only [MachineState.code_setMem, hret3_17, hret1_17, pro]
    · refine allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat)
        (allocAt_keep' hAt f3 fun a h => ?_) (by rv_frameTH) fun a h => ⟨by omega, by omega⟩
      rcases h with h | h
      · exact ⟨by omega, fun h' hh hm => by have := hole_free hAt.1 hh hm; omega⟩
      · unfold BytecodeNew.blkW at h
        exact ⟨by omega, blk_not_hole hAt h.1 h.2⟩
    · rw [Tactic.rf_get_x15, BitVec.toNat_add, hq']; simp; omega
    · refine hz.frame (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) (by rv_frameTH)
        fun a h => .inr (by omega)

end Rv64mc.ProofF.Multilinear.ScalerNew
