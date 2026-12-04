/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Spread

  **The plain pass's spread** (labels 180 to 357): from `PlAt` the straight line writes the 24 pieces of
  `r = point[k]` (`Pieces`), the widened masks at `0x158`, `0x108`, `0x160`, the high end at `0x68`, and sets the
  cursors and the masks `0xff00`, `0xff000000`, reaching the plain loop's head `InAt` with `j = 0`. The executor is
  stopped after each of the three bit reversals (of `limb₁`, `limb₂`, and their sum) and the value named by
  `reverse_net`. Every store lands in the scratch (`Scr`), so `Pass` and the allocator are kept (`Pass.keep`,
  `Hp.keep`); `stepAt pt k 0` is `outAt pt k` by definition.

  ## Main results

  * `spread`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.SpreadKeep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

/-- A frame access's side goals: its window, its alignment, no code at a store; never the main goal. -/
macro "spread_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic|
  (fail_if_success show rvIsa.Total _ _ _ _ _) <;> first
  | (rw [inWindow_iff, sp_toNat $htop]; omega)
  | (rw [sp_toNat $htop]; omega)
  | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
  | (rw [fr_toNat $htop (by norm_num)]; omega)
  | (refine WindowsH.noCodeAt (WindowsH.after $hwin ?_) ?_ (by decide)
     · first | (simp only [MachineState.code_setMem]; with_reducible exact $hcode) | with_reducible exact $hcode
     · first | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega) | (rw [inWindow_iff, sp_toNat $htop]; omega)))

-- the executor's run over the spread's instructions, with the side goals it leaves
set_option maxHeartbeats 320000 in
set_option rv_sym.heap true in
/-- **The spread**: the plain loop's head with `j = 0`. -/
theorem spread : SpreadGoal env p i L nN nM need := by
  intro X Q ret rest bO k r M he F hE hP kI
  obtain ⟨⟨⟨h2, hsv⟩, hIn, hFix, hOb, hMk, hk, h40, h48, hel⟩, hk8, h19, h20, h6, h16, hH⟩ := hP
  have hcode := hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  unfold AtO at kI ⊢
  have h2c := h2
  rv_introT h2
  rv_symTH hp stop [466]
  all_goals try spread_side htop hwin hcode
  have f0 : M.getMem X.sp = 0x55555555#64 := by have := hFix.1; simpa [Ctx.at_] using this
  have f8 : M.getMem (X.sp + 8#64) = 0x33333333#64 := hFix.2.1
  have f10 : M.getMem (X.sp + 16#64) = 0x0f0f0f0f#64 := hFix.2.2.1
  have f170 : M.getMem (X.sp + 368#64) = 0xff000000#64 := hFix.2.2.2.2.2.2.2.2.1
  have f188 : M.getMem (X.sp + 392#64) = 0xff00#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.1
  have f18 : M.getMem (X.sp + 24#64) = pw bO + 8#64 := hFix.2.2.2.1
  have f198 : M.getMem (X.sp + 408#64) = 0x8888888888888888#64 := hFix.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hst := hsv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn := hE.n_lt
  have m1 : (0x0f0f0f0f#64 : Word) + 0x0f0f0f0f#64 <<< 32 = 0x0f0f0f0f0f0f0f0f#64 := by decide
  have m2 : (0x33333333#64 : Word) + 0x33333333#64 <<< 32 = 0x3333333333333333#64 := by decide
  have m3 : (0x55555555#64 : Word) + 0x55555555#64 <<< 32 = 0x5555555555555555#64 := by decide
  -- each reversal named by `reverse_net` once the masks are the frame's constants
  refine total_upd .x10 (v := (r .x19).reverse) ?_ ?_
  · rv_mem
    simp only [f0, f8, f10, f170, f188, hMk.2.1, m1, m2, m3]
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [572]
  all_goals try spread_side htop hwin hcode
  refine total_upd .x10 (v := (r .x20).reverse) ?_ ?_
  · rv_mem
    simp only [f0, f8, f10, f170, f188, hMk.2.1, m1, m2, m3]
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [688]
  all_goals try spread_side htop hwin hcode
  refine total_upd .x10 (v := (r .x19 ^^^ r .x20).reverse) ?_ ?_
  · rv_mem
    simp only [f0, f8, f10, f170, f188, hMk.2.1, m1, m2, m3]
    rw [← reverse_net, BitVec.xor_comm (r .x19)]
    simp only [swapBits, bswap]
  rv_symTH hp stop [714]
  all_goals try spread_side htop hwin hcode
  -- the stores all land in the scratch
  refine kI _ _ ⟨Pass.keep he F hE (xs := stepAt X.pt k 0) (r := r) (M := M)
    ⟨⟨h2c, hsv⟩, hIn, hFix, hOb, hMk, hk, h40, h48, hel⟩ ?_ ?_ ?_ ?_ ?_ ?_, hk8, Nat.two_pow_pos _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, Hp.keep he F hH ?_⟩
  · rv_frameTH
    all_goals (simp only [Scr]; rw [fr_toNat htop (by norm_num), sp_toNat htop]; omega)
  · simp only [MachineState.code_setMem]
  · rv_staticTH
    all_goals (right; rw [fr_toNat htop (by norm_num)]; omega)
  · rv_mem
    rfl
  · unfold Masks
    rv_mem
    exact hMk
  · rw [stepAt_len, Nat.mod_eq_of_lt (show X.pt.length < 64 from hn)]; rfl
  · simp only [Pieces, Ctx.at_]
    rv_mem
    simp only [h19, h20, hMk.1, hMk.2.2.1, hMk.2.2.2, f198, BitVec.xor_comm (Model.limbs (X.pt.getD k 0)).2,
      and_self]
  · simp only [Ctx.at_]
    rv_mem
    simp only [f10, m1]
  · simp only [Ctx.at_]
    rv_mem
    simp only [f8, m2]
  · simp only [Ctx.at_]
    rv_mem
    simp only [f0, m3]
  · simp only [Ctx.at_]
    rv_mem
    simp only [f18, h6, h16]
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
      show 8 + (16 * 2 ^ k + 16 * 2 ^ k) = 8 + 32 * 2 ^ k by omega]
  · rv_mem
    simp only [f18]
  · rv_mem
    simp only [f18, h6]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_zero]
  · rv_mem
    exact f188
  · rv_mem
    exact f170
  · rv_frameTH
    all_goals (simp only [Scr]; rw [fr_toNat htop (by norm_num), sp_toNat htop]; omega)

end Rv64mc.ProofF.Multilinear.EqKernel

/-- info: 'Rv64mc.ProofF.Multilinear.EqKernel.spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.spread
