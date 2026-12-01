/-
  Rv64mc.Proof.Bus.BusBalBC.CB1

  The block loop of `verify_bus_balance`'s side loop over a join parameter `J` reading only the claims' words, its
  first instructions (template labels 674 to 687): `BusBalB.PC.b1_0B` and `b1_1B`, which write nothing, with `J`
  carried.

  ## Main results

  * `b1_0G`, `b1_1G`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PCB1

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx RW blk_at sh24 sh48 sh16)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option rv_sym.heap true in
/-- **Block `j`'s address** (labels 674 to 679), `J` carried. -/
theorem b1_0G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) {J : MachineState → Prop} (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BAInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BLInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, h24, h13, hj, hc1, hc2, hD, hS, hL⟩, hXB⟩, hjM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 := ⟨h2, h8, h23, h24, h13⟩
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have sA := hL.2.1
  have hX := PLift.up (And.intro hD (And.intro hS (And.intro hL (And.intro hj (And.intro hc1 (And.intro hc2
    hXB))))))
  have hJp := PLift.up hjM
  clear hB h2 h8 h23 h24 h13 hD hS hL hj hc1 hc2 hXB hjM
  generalize hjw : BitVec.ofNat 64 j = jw at hR
  rv_introT hR
  rv_symT hp stop [1358] with [hlim]
  subst hjw
  rw [sA, sh48, sh16]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hX.down
  exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, a1, a2, a3, a4, a5, a6⟩, a7⟩, hJp.down⟩

set_option rv_sym.heap true in
/-- **Block `j`'s owner** (labels 679 to 687), below the forms' count, `J` carried. -/
theorem b1_1G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {J : MachineState → Prop} (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (j : Nat)
    (hnext : ∀ R M, BCInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BAInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, h24, h13, h12, h20, hM⟩, hXB⟩, hjM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 hM
  obtain ⟨l, bc, -, -, hjl, -, how, hown, h6⟩ := own_model hC hlim hk3 hM hXB
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨R1, hI⟩ := hM.1.2.1
  have hF := BusBalT.linv_lframe hI
  have hk := hM.1.2.2.1
  have ed0 : M.getMem (top + 18446744073709550672#64) = vecLen M1 (top + 18446744073709551128#64) := by
    rw [hk.2.1 _ (by tn) (by tn)]; exact hF.2.2.2.2.2.2.2.2.2.2.1
  have ec8 : M.getMem (top + 18446744073709550664#64) = vecPtr M1 (top + 18446744073709551128#64) := by
    rw [hk.2.1 _ (by tn) (by tn)]; exact hF.2.2.2.2.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
      R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) := ⟨h2, h8, h23, h24, h13, h12, h20⟩
  have hlt : (M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64)).toNat <
      (M.getMem (top + 18446744073709550672#64)).toNat := by
    have e : M.getMem (RW top k 24 M1 + BitVec.ofNat 64 (48 * j) + 40#64) =
        BitVec.ofNat 64 (sideBl l k)[j].owner := how
    rw [e, ed0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact lt_of_lt_of_le hown (by unfold FHt at h6; omega)
  have hX := PLift.up (And.intro hM (And.intro hXB hjM))
  clear hB h2 h8 h23 h24 h13 h12 h20 hM hI hF hk hXB how hjM
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3 hlt
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1374] with [hlim, hlt]
  all_goals subst hBd
  · exact absurd (BitVec.le_def.mp hc) (by omega)
  rw [ec8, sh24]
  rw [ed0] at hc
  exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, BitVec.lt_def.mp hc, rfl, hX.down.1⟩, hX.down.2.1⟩,
    hX.down.2.2⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_0G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_0G

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_1G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_1G
