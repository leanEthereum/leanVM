/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClFrom

  **Part B25 of `verify_bus_balance`, its second run** (wave B2), labels 2229 to 2232: from `Tm1`, the two claims
  at `sp + 0x3c0` moved into a new `Vec` at `sp + 0x308` by `Vec::from([_; 2])` (its buffer the seventh part of
  `spentTo`); to `Tm2` at 2233. `from` stops only without room.

  ## Main definitions

  * `Tm2`: the state at label 2233

  ## Main results

  * `spentTo_seven`: `spentTo`'s seventh part is `from`'s buffer
  * `b25b`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTry
import Rv64mcFaithful.ProofF.Bus.ClaimsFrom.Defs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.ClaimsFrom (ClaimsFromC ClaimsFromOut)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Tm2`, label 2233**: `Tm1` with the two claims moved into the `Vec` at `sp + 0x308` (capacity `2`, its buffer
`bf`, new). -/
structure Tm2 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) (liveV : List Hole)
    (regsV : Reg → Word) (mV : MachineState) (b0 b1 : List Hole) (bf : Hole) : Prop where
  gf : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms25 R0 regsV mV) m
  fr : Fr env live0 R0 m0 regs m
  x8 : regs .x8 = BitVec.ofNat 64 l.logMemory
  x9 : regs .x9 = regsV .x8
  x18 : regs .x18 = mV.getMem (spOf R0 + 0x2e0#64)
  rk : regs .x21 = regsV .x21 ∧ regs .x22 = regsV .x22 ∧ regs .x23 = regsV .x23 ∧ regs .x25 = regsV .x25 ∧
    regs .x26 = regsV .x26 ∧ regs .x27 = regsV .x27
  cap : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 2#64
  claims : ColumnClaimsAtH m (spOf R0 + 0x308#64)
    [⟨0, M.pt.take l.logMemory, M.mem.getD 0 0⟩, ⟨1, M.pt.take l.logMemory, M.mem.getD 1 0⟩] (bf :: (b0 ++ b1))
  heap : HeapAt env live0 τ0 live m (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf]) (spentTo l bc 7)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  mem_len : 1 < M.mem.length

/-- `spentTo`'s seventh part: `from`'s buffer of two claims. -/
theorem spentTo_seven (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 7 = spentTo l bc 6 + alignSize 96 := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil, GenF.Layouts.ColumnClaim.byteSize,
    Nat.reduceMul]
  omega

set_option maxRecDepth 4000 in
/-- **Labels 2229 to 2232**: `Vec::from([_; 2])` of the claims at `sp + 0x3c0` into `sp + 0x308`; to `Tm2` at
2233. -/
theorem b25b (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nF : Nat}
    (hF : ClaimsFromC env p L.«from».idx nF) (hnF : 0x5d0 + nF ≤ need)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole}
    (h : Tm1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1)
    (hk : ∀ live' regs' m' bf,
      Tm2 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf →
      Run p i Q ret top rest m0 4466 regs' m') :
    Run p i Q ret top rest m0 4458 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have e308 : top + 18446744073709550904#64 = spOf R0 + 0x308#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have t308 := V.frame_toNat (R0 := R0) (c := 0x308) (by decide)
  have t3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hown : ∀ b ∈ finOwn bL wb bp bm R0 regsV mV, b ∈ live := fun b hb =>
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  have hb01 : ∀ b ∈ b0 ++ b1, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_left _
    (List.mem_append_right _ (by simp only [List.mem_append] at hb ⊢; exact hb.symm)))
  obtain ⟨c0a, c0b, c0c, c0d, c0e⟩ := h.c0
  obtain ⟨c1a, c1b, c1c, c1d, c1e⟩ := h.c1
  have hB : spentTo l bc 6 + alignSize 96 ≤ vbbP l bc := by
    rw [← spentTo_seven]; exact spentTo_le l bc (by decide)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4466] with [hL, hnF]
    using [hF ⟨0, M.pt.take l.logMemory, M.mem.getD 0 0⟩ ⟨1, M.pt.take l.logMemory, M.mem.getD 1 0⟩
      b0 b1 live [] τ]
  all_goals subst hP
  all_goals simp only [e308, e3c0] at *
  all_goals try first
    | exact V.static h.fr.frame
    | (rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega)
    | with_reducible assumption
    | (simp only [EVecAtH, PVecAtH, VecAtH] at c0a; with_reducible exact c0a)
    | (simp only [EVecAtH, PVecAtH, VecAtH] at c1a; with_reducible exact c1a)
    | exact ⟨g, hA, by simp, hτg⟩
    | (intro fr st r' m' hs hacc
       exact V.hstop fr st r' m' ⟨hs.1, .inl (stop_room hs.2 hτ hB)⟩ hacc)
  obtain ⟨g', lv', hA', hPR, bf, hlv, -, hcap, hcl⟩ := hret1_16
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hcap hcl
  have hf : FrameW (fun x => StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x308 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x320)) m m1 :=
    fun a ha => hret1_14 a fun hx => ha (by
      rcases heapW_split hx with h1 | h1
      · left; simpa only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, ← V.sp_eq] using h1
      · right
        simp only [ClaimsFromOut, updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, t308] at h1
        omega)
  have hH := HeapAt.call h.heap ⟨g, hA, by simp, hτg⟩ hτ hA' hPR (new := [bf]) hlv
  rw [← spentTo_seven] at hH
  have G2 := Vx.gf_keep h.gf hf fun x hx => by
    rcases hx with h1 | ⟨h1, h2⟩
    · refine ⟨?_, fun e he ⟨k1, k2⟩ => notStep_block hA (hown e he) k1 k2 h1⟩
      by_contra hc
      exact notStep_frame (by omega) (Nat.le_refl _) (by omega) h1
    · refine ⟨.inr (by omega), fun e he ⟨k1, k2⟩ => ?_⟩
      obtain ⟨-, c2, -⟩ := allocAt_block hA (hown e he)
      omega
  have F1 : ∀ x, (StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x308 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x320)) →
      StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) ∨
        x = R0 .x12 := fun x hx => by
    rcases hx with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr (.inl ⟨by omega, by omega⟩)
  have T2 := V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => by
    rcases hx with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨by omega, by omega⟩) hl0 (Nat.le_refl _)
  exact hk lv' _ _ bf ⟨G2, V.fr_keep h.fr hf F1 hl0 (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm),
    (Tactic.rf_get_x8 ..).trans h.x8, (Tactic.rf_get_x9 ..).trans h.x9,
    (Tactic.rf_get_x18 ..).trans h.x18, ⟨(Tactic.rf_get_x21 ..).trans h.rk.1, (Tactic.rf_get_x22 ..).trans h.rk.2.1,
      (Tactic.rf_get_x23 ..).trans h.rk.2.2.1, (Tactic.rf_get_x25 ..).trans h.rk.2.2.2.1,
      (Tactic.rf_get_x26 ..).trans h.rk.2.2.2.2.1, (Tactic.rf_get_x27 ..).trans h.rk.2.2.2.2.2⟩, hcap, hcl, hH, T2,
    h.mem_len⟩ (hret1_17.trans hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25b
