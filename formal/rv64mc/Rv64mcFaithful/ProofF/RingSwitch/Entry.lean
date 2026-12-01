/-
  Rv64mcFaithful.ProofF.RingSwitch.Entry

  `ring_switch`'s first part: the prologue (thirteen saved registers), `grind_check(13)` (label 22) and the branch on
  its result, to `Ok` (label 37, index 74) or `Err` (label 27, index 54), each continuation entered with the
  registers `Regs37` and memory `Kept` since the entry, the heap as at the entry.

  ## Main definitions

  * `Regs37`

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Help

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- The registers after the prologue and `grind_check`: the frame's `sp`, the arguments in `s2` to `s7`, the
allocator's address in `s1`, the callee-saved registers the prologue keeps. -/
def Regs37 (L : Link) (top : Word) (regs R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709550960#64 ∧ R .x8 = regs .x8 ∧ R .x9 = L.d_ALLOCATOR.addr ∧
    R .x18 = regs .x10 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x11 ∧ R .x21 = regs .x13 ∧ R .x22 = regs .x14 ∧
    R .x23 = regs .x12 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

-- measured 376k (`#count_heartbeats`, `Elab.async false`): one executor run, the prologue and `grind_check`
set_option maxHeartbeats 560000 in
set_option rv_sym.heap true in
/-- **The prologue and `grind_check`**, to the `Ok` and `Err` continuations. -/
theorem entry (env : EnvH) (Tr : Word → MachineState → Prop) (hTL : TrLocal env Tr) (p : Lprog (Op Reg) Reg)
    (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needG : Nat} (hnG : 656 + needG ≤ need)
    (hgc : GrindH env Tr p L.grindCheck.idx needG) {live own : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hpre : HoldsTH.pre env need (fun regs m => RsPre env Tr own regs m ∧ HeapPre env.alloc live own τ m) ret top
      regs m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hok : ∀ R M, Regs37 L top regs R ∧ Kept env Tr live own ret top regs m M ∧ HeapPre env.alloc live own τ M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, Regs37 L top regs R ∧ R .x11 = 18446744073709551615#64 ∧
      Kept env Tr live own ret top regs m M ∧ HeapPre env.alloc live own τ M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  subst hra hsp
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  have hlim : env.stackLimit.toNat + 656 ≤ (regs .x2).toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨h14, h15, -⟩, hTr, -⟩ := id hP
  simp only [trSize] at h15
  have hTA : env.stackLimit.toNat ≤ (regs .x14).toNat := by omega
  have hly := env.layout
  rv_symT hp stop [74, 54] with [hL, hlim] using [hgc]
  all_goals try rs_nocode hW
  · rv_staticH <;> exact .inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · refine tr_keep (W := StackW env (regs .x2) (fun _ => False)) hTL hTr ?_ fun a ha => ?_
    · rv_frameW <;> exact .inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
    · rcases ha with ha | ha
      · exact ⟨.inl (by omega), above_input (.inl ha.1)⟩
      · exact ha.elim
  · refine (hW.callee ?_).after (by simp only [MachineState.code_setMem])
    show (regs .x2 + 18446744073709550960#64).toNat ≤ (regs .x2).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  all_goals
    have hF : FrameW (StackW env (regs .x2) (TrOut (regs .x14))) m m1 := by
      rv_frameW
      all_goals first
        | exact .inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
            by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
        | (intro a ha; rcases ha with ha | ha
           · exact .inl ⟨ha.1, by rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ha; omega⟩
           · exact .inr ha)
    have hK : Kept env Tr live own (regs .x1) (regs .x2) regs m m1 := by
      refine ⟨saved_frame ?_ hret1_14 fun c hc hw => ?_, hF.mono fun a => stackW_heapW rfl, hret1_15,
        by rw [hret1_17]; simp only [MachineState.code_setMem], hret1_16⟩
      · simp (disch := decide) only [Rv64mc.Proof.Runtime.SavedT.Saved, getMem_setMem_off,
          MachineState.getMem_setMem_eq, and_true]
      · have := slot_toNat (top := regs .x2) (by omega) hc
        rcases hw with hw | hw
        · have e : (regs .x2 + 18446744073709550960#64).toNat = (regs .x2).toNat - 656 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [e] at hw; omega
        · unfold TrOut at hw; omega
    have hH1 : HeapPre env.alloc live own τ m1 := by
      obtain ⟨h, hA, ho, hτ⟩ := hH
      exact ⟨h, allocAt_keep hA hF fun a ha => stackW_apart hTA ha, ho, hτ⟩
  · exact hok _ _ ⟨⟨rfl, rfl, hL.d_ALLOCATOR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK, hH1⟩
  · exact herr _ _ ⟨⟨rfl, rfl, hL.d_ALLOCATOR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hK, hH1⟩

end Rv64mc.ProofF.RingSwitch

/-- info: 'Rv64mc.ProofF.RingSwitch.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.entry
