/-
  Rv64mc.Proof.Bus.BusBalBC.CB5

  The block's coordinates over a join parameter `J` reading only the claims' words (template labels 701 to 715 or
  727): `BusBalB.PC.b1_3bB`, which writes nothing, with `J` carried.

  ## Main results

  * `b1_3bG`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PCB5

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx RW NCm blk_at crd_ok wts_ok cmem_bmem)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option rv_sym.heap true in
/-- **The block's coordinates** (labels 701 to 715, or 727 with none), `CX` and `J` carried. -/
theorem b1_3bG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {J : MachineState → Prop}
    (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hloop : ∀ R M, ILInvB env ret top regs m k M1 t1 t2 t3 cnt j 0 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BFInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BEInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h24, h9, h20, Nc, l, hM, hCX⟩, hjM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hnw := nc_le hk3 (by omega) hM hCX
  have hY := PLift.up (And.intro (crd_ok hC hlim hM hk3) (And.intro (inWindow_iff.mp (wts_ok hM hk3).1) hM.2.2.1))
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 (cmem_bmem hM)
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) := ⟨h2, h8, h24, h9, h20⟩
  have hX := PLift.up (And.intro hM (And.intro hCX hnw))
  have hJp := PLift.up hjM
  clear hB h2 h8 h23 h24 h9 h20 hM hCX hnw hjM
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by have := hW.heapEnd_le; omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hlim]
  all_goals subst hBd
  · obtain ⟨⟨c16, -, -, -, -⟩, -, -⟩ := hY.down
    obtain ⟨hM, hCX, -⟩ := hX.down
    rw [c16] at hc
    have e0 : (NCm top k M1 j m).toNat = 0 := by rw [hc]; rfl
    refine hnext _ _ ⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, Nc, l, hM, ?_⟩, hJp.down⟩
    rw [e0]
    exact ⟨bxc_mono hCX.1 (by omega), hCX.2⟩
  · obtain ⟨⟨c16, c8, -, -, cb⟩, hw, sL⟩ := hY.down
    obtain ⟨hM, hCX, hnw⟩ := hX.down
    rw [c16] at hc ⊢
    rw [c8, sL.2.2.2.1, sL.2.2.2.2.1, sL.2.2.2.2.2.1]
    have hn0 : (NCm top k M1 j m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hloop _ _ ⟨⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, hnw.1, Nc, l, hM,
      by simpa using hCX⟩, hJp.down⟩
    · simp only [Tactic.rf_get_x22]; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf_get_x26]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x23]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf_get_x21]; rw [BusBalT.cnt_val, BusBalT.dec_val hn0 (by omega)]

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_3bG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_3bG
