/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Spread

  **The plain pass's spread** (labels 161 to 332), `SpreadGoal`: from `PlAt` the straight line zeroes the index at
  `0x1d8`, writes the 24 pieces of `r = point[k]` (`Pieces`) from the masks among the prologue's words, the length
  and `2 · half` at `0x120`, `0x128`, and loads the cursors `pw bO + 16`, `pw bO + 8`, reaching the plain loop's head
  `InAt` with `i = 0`. The executor is stopped after each of the three bit reversals (of `limb₁`, `limb₂`, and their
  sum) and the value named by `reverse_net`. Every store lands in the scratch (`Scr`), so `Pass` and the allocator are
  kept; `stepAt mle pt k 0` is `curAt mle pt k` by definition.

  ## Main results

  * `Scr`, `Pass.keepS`, `spread`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Keep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)

variable {X : Ctx} {bO : Hole}

/-- **The spread's scratch**: the pieces' words `sp + 0x60 .. sp + 0x130` and the index at `sp + 0x1d8`. -/
def Scr (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x60 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x130) ∨
    (X.sp.toNat + 0x1d8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1e0)

/-- **`Pass` kept** by stores into the scratch, with `sp` in the new registers. -/
theorem Pass.keepS {need : Nat} {ret : Word} (hE : Entry X need ret) (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) {k : Nat} {xs : List E} {r r' : Reg → Word}
    {M M' : MachineState} (hP : Pass X bO k xs r M) (hF : FrameW (Scr X) M M') (hc : M'.code = X.m.code)
    (hst : X.env.Static M') (h2 : r' .x2 = X.sp) (hxs : xs.length ≤ X.t) : Pass X bO k xs r' M' := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have htop : 0x260 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsw : ∀ a, Scr X a → X.Wr a := fun a h => by
    unfold Ctx.Wr HeapW MayWriteH
    rw [hE.x2]
    unfold Scr at h
    exact .inl ⟨by omega, by omega⟩
  obtain ⟨hFr, hIn, hSz, hFix, hOb, hk, h40, h48, h58, hel⟩ := hP
  have kA : ∀ o, (o < 0x60 ∨ (0x130 ≤ o ∧ o < 0x1d8) ∨ 0x1e0 ≤ o) → o < 0x260 →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho ho' => hF _ fun h => by unfold Scr at h; rw [at_toNat htop ho'] at h; omega
  have ht64 : X.env.alloc.top < 2 ^ 64 := by omega
  refine ⟨Fr.keep hFr hF hsw (fun o h1 h3 => kA o (by omega) h3) h2 hst hc, In.keep hE hIn hF hsw, hSz,
    Fix.keep hFix fun o ho => kA o (by omega) (by omega), hOb, hk, (kA _ (by omega) (by omega)).trans h40,
    (kA _ (by omega) (by omega)).trans h48, (kA _ (by omega) (by omega)).trans h58,
    elist_frame hel hF fun a h1 h2 hS => ?_⟩
  have o6 := hOb.2.2.2.2.2
  simp only [GenF.Layouts.E.byteSize] at o6
  rw [pw_toNat hOb ht64] at h1 h2
  rw [List.length_map] at h2
  unfold Scr at hS
  omega

/-- **The allocator kept** by stores into the scratch. -/
theorem Hp.keepS (hW : WindowsH X.env X.top X.m) (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat)
    {M M' : MachineState} {lv : List Hole} {δ : Nat} (hH : Hp X M lv δ) (hF : FrameW (Scr X) M M') :
    Hp X M' lv δ := by
  obtain ⟨h, hA, hhi⟩ := hH
  have hs := sp_toNat (X := X) (by omega)
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  exact ⟨h, Rv64mc.ProofF.Heap.allocAt_keep hA hF fun a ha => ⟨by unfold Scr at ha; omega,
    by unfold Scr at ha; omega⟩, hhi⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
  {nN nM need : Nat}

/-- A frame access's side goals, no code at a store read through the stores; never the main goal. -/
macro "sp_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic|
  (fail_if_success show rvIsa.Total _ _ _ _ _) <;> first
  | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
  | (rw [fr_toNat $htop (by norm_num)]; omega)
  | ((try simp only [Lprog.RiscV.noCodeAt_setMem])
     exact (WindowsH.after $hwin $hcode).noCodeAt (by rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
      (by decide)))

-- the executor's run through the three reversals and the 24 pieces' stores
set_option maxHeartbeats 360000 in
set_option rv_sym.heap true in
/-- **The spread**: the plain loop's head with `i = 0`. -/
theorem spread : SpreadGoal env p i L nN nM need := by
  intro X Q ret rest bO k r M he F hE hP kI
  obtain ⟨hPs, hk8, h50, h18, h25, h19, h20, hH⟩ := hP
  have hcode := hPs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hPs.1.1
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat := by have := F.roomD; rw [← he] at this; omega
  have hFix := hPs.2.2.2.1
  have m198 : M.getMem (X.sp + 408#64) = 0xff00#64 := hFix.2.2.2.2.2.2.2.2.2.1
  have m190 : M.getMem (X.sp + 400#64) = 0x3333333333333333#64 := hFix.2.2.2.2.2.2.2.2.1
  have m1b8 : M.getMem (X.sp + 440#64) = 0x5555555555555555#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m1c0 : M.getMem (X.sp + 448#64) = 0x0f0f0f0f0f0f0f0f#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m1c8 : M.getMem (X.sp + 456#64) = 0xff000000#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold AtO at kI ⊢
  rv_introT h2
  rv_symTH hp stop [426]
  all_goals try sp_side htop hwin hcode
  -- each reversal named by `reverse_net` once the masks are the frame's constants
  refine total_upd .x10 (v := (r .x18).reverse) ?_ ?_
  · rv_mem
    simp only [m198, m190, m1b8, m1c0, m1c8]
    rw [← reverse_net]
    unfold swapBits bswap
    with_reducible rfl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [532]
  all_goals try sp_side htop hwin hcode
  refine total_upd .x10 (v := (r .x25).reverse) ?_ ?_
  · rv_mem
    simp only [m198, m190, m1b8, m1c0, m1c8]
    rw [← reverse_net]
    unfold swapBits bswap
    with_reducible rfl
  rw [Tactic.rf_set_x10]
  rv_symTH hp stop [642]
  all_goals try sp_side htop hwin hcode
  refine total_upd .x15 (v := (r .x25 ^^^ r .x18).reverse) ?_ ?_
  · rv_mem
    simp only [m198, m190, m1b8, m1c0, m1c8]
    rw [← reverse_net]
    unfold swapBits bswap
    with_reducible rfl
  rw [Tactic.rf_set_x15]
  rv_symTH hp stop [666]
  all_goals try sp_side htop hwin hcode
  -- the stores all land in the scratch
  have hSz := hPs.2.2.1
  have hk := hPs.2.2.2.2.2.1
  have f18 : M.getMem (X.sp + 24#64) = pw bO + 16#64 := hFix.2.2.2.1
  have f20 : M.getMem (X.sp + 32#64) = pw bO + 8#64 := hFix.2.2.2.2.1
  have m1a0 : M.getMem (X.sp + 416#64) = 0x1111111111111111#64 := hFix.2.2.2.2.2.2.2.2.2.2.1
  have m1a8 : M.getMem (X.sp + 424#64) = 0x2222222222222222#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.1
  have m1b0 : M.getMem (X.sp + 432#64) = 0x4444444444444444#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m1d0 : M.getMem (X.sp + 464#64) = 0x8888888888888888#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have f50 : M.getMem (X.sp + 80#64) = BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.tag := h50
  have hst := hPs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine kI _ _ ⟨Pass.keepS hE hwin hsl hPs ?_ ?_ ?_ rfl ?_, hk8, Nat.two_pow_pos _, ?_, ?_, ?_, ?_, h20, ?_, ?_, ?_,
    Hp.keepS hwin hsl hH ?_⟩
  · rv_frameTH
    all_goals (simp only [Scr]; rw [fr_toNat htop (by norm_num), sp_toNat htop]; omega)
  · simp only [MachineState.code_setMem]
    exact hcode
  · rv_staticTH
    all_goals (right; rw [fr_toNat htop (by norm_num)]; omega)
  · rw [stepAt_length, curAt_length hSz hk.le, hSz.2]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [Ctx.at_]
    rv_mem
    exact f50
  · simp only [Pieces, Ctx.at_]
    rv_mem
    simp only [h18, h25, m1a0, m1a8, m1b0, m1d0, BitVec.xor_comm (Model.limbs (X.pt.getD k 0)).2, and_self]
  · simp only [Ctx.at_]
    rv_mem
    exact h20
  · simp only [Ctx.at_]
    rv_mem
    exact h19
  · simp only [Ctx.at_]
    rv_mem
    rfl
  · rv_mem
    rw [f18]
  · rv_mem
    rw [f20]
  · rv_frameTH
    all_goals (simp only [Scr]; rw [fr_toNat htop (by norm_num), sp_toNat htop]; omega)

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.spread
