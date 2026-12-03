/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.EntryT

  **The allocation** (labels 11 to 37, and 121 to 123): the inlined `GlobalAlloc::alloc` of `8 n` bytes
  (`allocate_first_fit` through its site contract `AffSpecT.site`, `halt` on `Err`, `used` raised), the block zeroed
  (`memset`), the first size read; for one size to the outer loop's head (label 39, `I39` at the largest size), for
  more to the maximum's loop (label 126, `I126` at one size read). The run stops only where the allocation fails, so
  without room for `stackOffsetsP n` (`galloc_none_not_room`).

  ## Main results

  * `entryT`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)
open Rv64mc.ProofF.Shared.Contracts (stackOffsetsP)
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF stIn init big)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The allocation** (labels 11 to 37, 121 to 123). -/
theorem entryT (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word}
    (h2r : regs .x2 = top) (hAr : Ar env live regs m0 ws) {g : LHeap} (hA : AllocAt env.alloc m0 g live)
    (hτ : g.list.hi ≤ τ) (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (stackOffsetsP ws.length) regs m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h126 : ∀ P R M, I126 env top live τ regs m0 ws P 1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 252, ret, top⟩ :: rest, R, M⟩)
    (h39 : ∀ P R M, I39 env top live τ regs m0 ws P (big ws) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (hn0 : 0 < ws.length) (h2 : R .x2 = top + 0xffffffffffffffb0#64) (h8 : R .x8 = regs .x12)
    (h9 : R .x9 = regs .x10) (h11 : R .x11 = regs .x11) (h12 : R .x12 = regs .x12) (hsv : Sv regs R) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 22, ret, top⟩ :: rest, R, pro m0 top regs⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hA8 := F.hA
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.1
  obtain ⟨i1, -, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := live) hτ eA
  have hM := F.hM
  have hH := F.hH
  have hM1 : AllocAt env.alloc (pro m0 top regs) g live :=
    allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
      (by unfold pro; rv_frameTH) fun a h => ⟨by omega, by omega⟩
  have hA' := AllocAtS.intro hM1
  have hn := hAr.small
  have hlen := hAr.len
  have hsh : (BitVec.ofNat 64 ws.length <<< 3 : Word) = BitVec.ofNat 64 (8 * ws.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : ws.length < 2 ^ 64)]; omega
  have hsz : (BitVec.ofNat 64 ws.length <<< 3 : Word).toNat = 8 * ws.length := by
    rw [hsh, BitVec.toNat_ofNat]; omega
  have hWp : WindowsH env top (pro m0 top regs) := hW.after (by simp [pro])
  have hStp : env.Static (pro m0 top regs) := by
    unfold pro
    rv_staticTH
  have e80 : (top + 0xffffffffffffffb0#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e88 : (top + 0xffffffffffffffb8#64).toNat = (top + 0xffffffffffffffb0#64).toNat + 8 := by
    rw [toNat_neg (k := 72) rfl (by omega), e80]; omega
  have e90 : (top + 0xffffffffffffffc0#64).toNat = (top + 0xffffffffffffffb0#64).toNat + 16 := by
    rw [toNat_neg (k := 64) rfl (by omega), e80]; omega
  have hw0 := hAr.win 0 hn0
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at hw0
  obtain ⟨hw0, ha0⟩ := hw0
  have hP := stackOffsetsP_pos hn0
  have hla := le_alignSize (8 * ws.length)
  have hx12 := hAr.x12
  rw [hlen] at h8 h12
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h11 h12)))
  rv_introT hR
  rv_symTH hp stop [252, 78] with [hL] using [ha, hM, hH]
  · rw [hsz]; simp; omega
  · rw [hP]
    have hn := AffErr.of_eq hret1_16 e88 hc
    rw [hsz] at hn
    exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e88 (by assumption)
    rw [hsz] at hN
    have hq := hN.ptr (top + 0xffffffffffffffb0#64) rfl
    have hD := hN.done (top + 0xffffffffffffffc0#64) e90
  any_goals first
    | (rw [hq]; exact hD.lo)
    | (rw [hq, hsz]; have := hD.hi; omega)
    | (show (m1.getMem (top + 0xffffffffffffffb0#64)).toNat % 8 = 0; rw [hq]; exact hD.al8)
    | exact hw0
  all_goals
    have hq64 : q < 2 ^ 64 := by have := hD.hi; omega
    have hqb : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hq64
    have hP18 : m1.getMem (top + 0xffffffffffffffb0#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hq, hqb])
    rw [hP18, hsz] at hret3_14 hret3_16
    have hblk : ∀ a, BytecodeNew.blkW (BitVec.ofNat 64 q).toNat (8 * ws.length) a →
        (⟨q, alignSize (8 * ws.length)⟩ : Hole).Mem a.toNat := fun a ha => by
      unfold BytecodeNew.blkW at ha; rw [hqb] at ha; simp only [Hole.Mem, Hole.stop]; omega
    have hA3 := allocAt_frame hD.mem hret3_14 fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ha
      · exact keepA_out hD.mem.1 (by omega)
      · exact hD.keepA (hblk a ha)
    have hF3 : FrameW (StepW env live top) m0 m3 := by
      have f1 : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (pro m0 top regs) := by
        unfold pro; rv_frameTH
      have g1 : FrameW (fun a => StepW env live (top + 0xffffffffffffffb0#64) a ∨ a = top + 0xffffffffffffffb0#64 ∨
          a = top + 0xffffffffffffffb0#64 + 8 ∨ a = top + 0xffffffffffffffb0#64 + 16) (pro m0 top regs) m1 := hret1_14
      have f1' : FrameW (StepW env live top) m0 (pro m0 top regs) := f1.mono fun a h => StepW.stack h.1 h.2
      have f2 : FrameW (StepW env live top) m0 m1 := by
        refine FrameW.trans f1' g1 fun a ha => ?_
        rcases ha with h | h | h | h
        · rcases h with h | h | h | h
          · exact StepW.stack h.1 (by omega)
          · exact h.elim
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · subst h; exact StepW.stack (by rw [e80]; omega) (by rw [e80]; omega)
        all_goals
          subst h
          exact StepW.stack (by rw [BitVec.toNat_add, e80]; simp; omega) (by rw [BitVec.toNat_add, e80]; simp; omega)
      have f3 : FrameW (StepW env live top) m0
          (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
            m1.getMem (top + 0xffffffffffffffc0#64))) :=
        f2.setMem (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (StepW.static (by rw [eA]) (by rw [eA]; omega))
      have g3 : FrameW (StackW env (top + 0xffffffffffffffb0#64) (BytecodeNew.blkW (BitVec.ofNat 64 q).toNat
          (8 * ws.length))) _ m3 := hret3_14
      exact FrameW.trans f3 g3 fun a ha => by
        rcases ha with ⟨h1, h2⟩ | h
        · exact StepW.stack h1 (by omega)
        · exact hD.stepW (hblk a h)
    have hkeep : ∀ a, top + 0xffffffffffffffc8#64 ≤ a → m3.getMem a = (pro m0 top regs).getMem a := fun a ha => by
      rw [BitVec.le_def, toNat_neg (k := 56) rfl (by omega)] at ha
      rw [hret3_14 a fun h => ?_, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega)),
        hret1_14 a fun h => ?_]
      · rcases h with h | h | h | h
        · rcases h with h | h | h | h
          · omega
          · exact h
          · omega
          · omega
        · subst h; rw [e80] at ha; omega
        all_goals
          subst h
          rw [BitVec.toNat_add, e80] at ha; simp at ha; omega
      · rcases h with ⟨h1, h2⟩ | h
        · omega
        · unfold BytecodeNew.blkW at h; rw [hqb] at h; have := hD.hi; omega
    have hS : ∀ R' : Reg → Word, R' .x2 = top + 0xffffffffffffffb0#64 → R' .x8 = BitVec.ofNat 64 ws.length →
        R' .x9 = regs .x10 → R' .x19 = regs .x11 → R' .x20 = BitVec.ofNat 64 ws.length <<< 3 →
        R' .x18 = BitVec.ofNat 64 q → Sv regs R' → St env top live τ regs m0 q R' m3 :=
      fun R' r2 r8 r9 r19 r20 r18 rsv => ⟨r2, by rw [r8, hlen], r9, r19, by rw [r20, hx12, hsh], r18, rsv, hkeep,
        hF3.mono fun a h => by unfold HeapW; rw [h2r]; exact h, hret3_15,
        by rw [hret3_17, MachineState.code_setMem, hret1_17]; simp [pro], g', by rw [hx12]; exact hA3,
        by rw [hx12]; exact hD.top⟩
    have hBk : Bk env live q (alignSize (8 * ws.length)) := ⟨hD.lo, hD.hi, hD.al8, hD.fresh⟩
    have hZ : WordsAt m3 (BitVec.ofNat 64 q) (init ws).1 :=
      Proof.Multilinear.StackOffsetsW.wordsAt_zero (by rw [hqb]; exact hD.al8)
        (by rw [hqb]; have := hD.hi; omega)
        fun k hk => by rw [hret3_16 k (by omega)]; rfl
    have h0 : m3.getMem (regs .x11) = ws[0] := by
      have := hAr.sz 0 hn0
      rw [hF3 _ fun hx => hAr.kept _ le_rfl (by omega) (by rw [h2r]; exact hx)]
      rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  · have h1 : 1 < ws.length := by
      have : ws.length ≠ 1 := fun h => hc (by rw [h])
      omega
    refine h126 q _ _ ⟨le_rfl, h1, hBk, hS _ rfl rfl rfl rfl rfl hP18 hsv, rfl, by simp only [Tactic.rf]; rw [hsh], rfl,
      ?_, hZ⟩
    simp only [Tactic.rf]
    rw [h0, Proof.Multilinear.StackOffsetsW.max_one ws hn0]
  · have h1 : ws.length = 1 := by
      have := congrArg BitVec.toNat hc; simp at this; omega
    rv_symTH hp stop [78] with [hL]
    refine h39 q _ _ ⟨hn0, hBk, hS _ rfl rfl rfl rfl rfl hP18 hsv, ?_, rfl, le_rfl, ?_, ?_⟩
    · simp only [Tactic.rf]
      rw [h0, Proof.Multilinear.StackOffsetsW.big_one ws h1]
      exact BitVec.eq_of_toNat_eq (by simp)
    · rw [Proof.Multilinear.StackOffsetsW.stF_top]; exact hZ
    · rw [Proof.Multilinear.StackOffsetsW.stF_top]; rfl

end Rv64mc.ProofF.Multilinear.StackOffsets
