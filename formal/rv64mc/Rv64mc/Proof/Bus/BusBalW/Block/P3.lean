/-
  Rv64mc.Proof.Bus.BusBalW.Block.P3

  The block's coordinates' setup (template labels 701 to 715 or 727, `b1_3bg`: `BusBalT.b1_3b` carrying any fact
  `V` of the memory and four registers, and with no coordinate their count `0`) and the definitions the inner loop
  with values reads: the block's form after its first `c` coordinates (`bfPart`), `add_scaled`'s two total contracts
  in one (`addG`: `AddScaledFreshT`'s and `AddScaledF`'s, the latter's extra precondition and its `self` value sealed
  by `Hide`).

  ## Main definitions

  * `bfPart`, `AS7G`

  ## Main results

  * `bfPart_zero`, `bfPart_succ`, `bfPart_all`, `addG`, `b1_3bg`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P2
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff ExtraF)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)

/-- **Block `b`'s form after its first `c` coordinates**: `constant(beta)`, then `add_scaled` of each coordinate by
    its slot's weight. -/
def bfPart (b : BusBlock) (ws : List E) (beta : E) (c : Nat) : Form :=
  (b.coordinates.zipIdx.take c).foldl
    (fun form (coordinate, slot) ↦ Model.addScaledRust form coordinate (ws.getD slot 0)) (Model.constantRust beta)

theorem bfPart_zero (b : BusBlock) (ws : List E) (beta : E) : bfPart b ws beta 0 = Model.constantRust beta := rfl

theorem bfPart_succ (b : BusBlock) (ws : List E) (beta : E) {c : Nat} (hc : c < b.coordinates.length) :
    bfPart b ws beta (c + 1) = Model.addScaledRust (bfPart b ws beta c) b.coordinates[c] (ws.getD c 0) := by
  unfold bfPart
  rw [fold_succ _ _ _ _ (by simpa using hc)]
  simp [List.getElem_zipIdx]

theorem bfPart_all (b : BusBlock) (ws : List E) (beta : E) :
    bfPart b ws beta b.coordinates.length = Model.blockFormRust b ws beta := by
  unfold bfPart Model.blockFormRust
  rw [List.take_of_length_le (by simp)]

/-- `add_scaled`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def AS7G (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.AddScaledT.PreT env regs m

/-- **`add_scaled`'s two total contracts in one**: `AddScaledFreshT`'s and, its extra precondition sealed,
    `AddScaledF`'s `self` value, sealed. -/
theorem addG {env : Env} {p : Lprog (Op Reg) Reg} {i nS : Nat}
    (hadd : Layout.AddScaledFreshT.SpecT env p i nS) (haddF : Layout.AddScaledF.SpecF env p i nS)
    (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) :
    HoldsT env p i nS (fun r m => AS7G env r m ∧ Hide (ExtraF env f os w lo lo2 hi2 r m))
      (fun r m r' m' => Layout.AddScaledFreshT.PostT env r m r' m' ∧
        Hide (SelfV env lo (r .x10) m' (Model.addScaledRust f ⟨os⟩ w).terms))
      Layout.AddScaledT.OutT AbortStop :=
  Isa.TContract.mono (HoldsT.and_both hadd (haddF f os w lo lo2 hi2))
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hE⟩, hal⟩, hw⟩ => by
      unfold AS7G at hP
      exact ⟨⟨he, hs, hst, hn, ⟨hP, hP, hide_iff.1 hE⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨hq, _, hv⟩⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨hq, hide_iff.2 hv⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

set_option rv_sym.heap true in
/-- **`b1_3b` carrying `V` and `x19`, `x18`, `x27`, `x25`.** -/
theorem b1_3bg (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (V : MachineState → Prop) (y19 y18 y27 y25 : Word)
    (hloop : ∀ R M, ILInv env ret top regs m k M1 t1 t2 t3 cnt j 0 R M → V M → R .x19 = y19 → R .x18 = y18 →
      R .x27 = y27 → R .x25 = y25 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BFInv env ret top regs m k M1 t1 t2 t3 cnt j R M → V M → (NCm top k M1 j m).toNat = 0 →
      R .x19 = y19 → R .x18 = y18 → R .x27 = y27 → R .x25 = y25 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BEInv env ret top regs m k M1 t1 t2 t3 cnt j R M → V M → R .x19 = y19 → R .x18 = y18 →
      R .x27 = y27 → R .x25 = y25 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h9, h20, Nc, hM⟩ hV h19 h18 h27 h25
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hY := PLift.up (And.intro (crd_ok hC hlim hM hk3) (And.intro (inWindow_iff.mp (wts_ok hM hk3).1) hM.2.2.1))
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 (cmem_bmem hM)
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) ∧ R .x19 = y19 ∧
      R .x18 = y18 ∧ R .x27 = y27 ∧ R .x25 = y25 := ⟨h2, h8, h24, h9, h20, h19, h18, h27, h25⟩
  have hX := PLift.up (And.intro hM hV)
  clear hB h2 h8 h23 h24 h9 h20 hM hV h19 h18 h27 h25
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hlim]
  all_goals subst hBd
  · obtain ⟨⟨c16, -, -, -, -⟩, -, -⟩ := hY.down
    rw [c16] at hc
    exact hnext _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, Nc, hX.down.1⟩ hX.down.2 (by rw [hc]; rfl) rfl rfl rfl rfl
  · obtain ⟨⟨c16, c8, -, -, cb⟩, hw, sL⟩ := hY.down
    rw [c16] at hc ⊢
    rw [c8, sL.2.2.2.1, sL.2.2.2.2.1, sL.2.2.2.2.2.1]
    have hn0 : (NCm top k M1 j m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hloop _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, by omega, Nc, hX.down.1⟩ hX.down.2
      rfl rfl rfl rfl
    · simp only [Tactic.rf_get_x22]; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf_get_x26]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x23]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x21]; rw [cnt_val, dec_val hn0 (by omega)]

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.b1_3bg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.b1_3bg

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.addG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.addG
