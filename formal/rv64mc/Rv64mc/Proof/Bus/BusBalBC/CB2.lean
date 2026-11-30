/-
  Rv64mc.Proof.Bus.BusBalBC.CB2

  The block loop of `verify_bus_balance`'s side loop over a join parameter `J` reading only the claims' words, labels
  687 to 692: `BusBalB.PC.b1_2B`, which writes nothing, with `J` carried.

  ## Main results

  * `b1_2G`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PCB2

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx BB FF RW dmem_nlo ff_at)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option rv_sym.heap true in
/-- **The owner's `Vec<Form>` length checked against `k`** (labels 687 to 692), `J` carried. -/
theorem b1_2G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {J : MachineState → Prop} (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (j : Nat)
    (hnext : ∀ R M, BDInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BCInvB env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, h24, h13, h12, h20, ho, h10, hM⟩, hXB⟩, hjM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  have hN := dmem_nlo hM.1
  obtain ⟨-, f1, f2, f3⟩ := ff_at hW hlim hM hN ho
  have h3 := ff_len hC hlim hk3 hM hXB
  have hlt : k < (M.getMem (FF top k M1 j M + 16#64)).toNat := by omega
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have e98 : M.getMem (top + 18446744073709550616#64) = t2 := hM.2.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
      R .x20 = BB top k M1 j ∧ R .x10 = FF top k M1 j M := ⟨h2, h8, h23, h24, h13, h12, h20, h10⟩
  have hX := PLift.up (And.intro hM (And.intro hN hXB))
  have hJp := PLift.up hjM
  clear hB h2 h8 h23 h24 h13 h12 h20 h10 hM hN hXB h3 hjM
  generalize hFd : FF top k M1 j M = F at hR f1 f2 f3 hlt
  have hfw : 0x10000000 ≤ F.toNat ∧ F.toNat + 24 ≤ 0x78000000 := ⟨f1, by omega⟩
  clear f1 f2
  generalize hBd : BB top k M1 j = B at hR
  generalize hjw : BitVec.ofNat 64 (16 * j) = jw at hR
  rv_introT hR
  rv_symT hp stop [1384] with [hlim, hlt]
  all_goals subst hFd hBd hjw
  · have hc' := BitVec.le_def.mp hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc'
    omega
  rw [e98]
  have hkc := BitVec.lt_def.mp hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hkc
  exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, rfl, ho, rfl, hkc, hX.down.1, hX.down.2.1⟩,
    hX.down.2.2⟩, hJp.down⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.b1_2G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.b1_2G
