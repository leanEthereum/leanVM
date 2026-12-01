/-
  Rv64mc.Proof.Bus.BusBalB.PCB2

  The block loop of `verify_bus_balance`'s side loop with no abort, labels 687 to 692: `BusBalT.SideB3`'s `b1_2`
  with `BXJ` carried (`BDInvB`). The owner's `Vec<Form>` has three forms (`FormsM`), so `k < 3` passes the check
  and `panic_bounds_check` at label 927 is not reached (`ff_len`).

  ## Main definitions

  * `BDInvB`

  ## Main results

  * `ff_len`, `b1_2B`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB1

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BMem BCInv BDInv BB OW FF RW BKeep dmem_nlo ff_at)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- At label 692: `BDInv` and `BXJ`. -/
def BDInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BDInv env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ BXJ env top regs m (bud k j) k j M

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The owner's `Vec<Form>` has three forms**: its length word `[FF + 16]` is `3`. -/
theorem ff_len {k j c : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk : k < 3)
    (h : BMem env ret top regs m k M1 t1 t2 t3 cnt j M) (hX : BXJ env top regs m c k j M) :
    (M.getMem (FF top k M1 j M + 16#64)).toNat = 3 := by
  obtain ⟨l, bc, -, -, hjl, -, how, hown, -⟩ := own_model hC hlim hk h hX
  obtain ⟨-, -, -, -, -, -, -, W, -, hF⟩ := hX
  have hK := h.1.2.2.1
  have hFp : vecPtr M (FHt top) = vecPtr M1 (FHt top) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hK.2.2.2 _ (by tn) (by tn)
  have e : FF top k M1 j M = vecPtr M (FHt top) + BitVec.ofNat 64 (24 * (sideBl l k)[j].owner) := by
    unfold FF OW; rw [how, hFp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e]
  exact (hF.2.1 _ hown).1

set_option rv_sym.heap true in
/-- **The owner's `Vec<Form>` length checked against `k`** (labels 687 to 692), `BXJ` carried:
    `panic_bounds_check` at 927 not reached. -/
theorem b1_2B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BDInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BCInvB env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h24, h13, h12, h20, ho, h10, hM⟩, hXB⟩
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
  clear hB h2 h8 h23 h24 h13 h12 h20 h10 hM hN hXB h3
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
  exact hnext _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, rfl, ho, rfl, hkc, hX.down.1, hX.down.2.1⟩,
    hX.down.2.2⟩

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.b1_2B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.b1_2B
