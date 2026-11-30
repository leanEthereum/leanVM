/-
  Rv64mc.Proof.Bus.BusBalBC.CT2

  The side loop's tail over a join parameter `J` reading only the claims' words, its middle parts (template labels
  822 to 836): `BusBalB.PC.ecB` (`grow_one` on the full totals, `J` across it and the new pointer's copy, `j_grow`)
  and `edB` (which only reads).

  ## Main results

  * `ecG`, `edG`
-/

import Rv64mc.Proof.Bus.BusBalBC.CT1
import Rv64mc.Proof.Bus.BusBalB.PCT3

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx GePre dmem_grow slT_keep)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option rv_sym.heap true in
/-- **`grow_one` on the full totals with no abort** (labels 822 to 827), `J` carried. -/
theorem ecG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nG : Nat} (hnG : 1152 + nG ≤ need) (hgo : GoEW env p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {J : MachineState → Prop} (hJ : KeepJ top J) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word)
    (hpush : ∀ R M, EPInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EGInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1644, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, hfull, hD, hS, hX⟩, j, hj, hXT⟩, hjM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hgo' := ge_sealedB (ret := ret) hgo hC.tO hlim hW.top_le
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hk2 : (M.getMem (top + 18446744073709551104#64)).toNat ≤ 2 := by
    rw [hfull, BitVec.toNat_ofNat]; omega
  have hfit : (env.next M).toNat + tailB ≤ env.heapEnd.toNat := fit3 hXT.1.2 (tail_bb hk3 hj) hCB.fit
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h23⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hfull hX)))
  have hZ := PLift.up (And.intro hXT (And.intro hj (And.intro hk2 hfit)))
  have hJp := PLift.up hjM
  clear h2 h8 h23 hB hD hS hfull hX hXT hj hk2 hfit hjM
  rv_introT hR
  rv_symT hp stop [1654] with [hL, hlim, h16] using [hgo']
  · obtain ⟨hD, -, -, -⟩ := hY.down
    obtain ⟨-, -, hk2, hfit⟩ := hZ.down
    unfold GePreB GePre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact ⟨⟨trivial, trivial, hT.1, hD.1⟩, hk2, hfit⟩
  · obtain ⟨hD, hS, hfull, hX⟩ := hY.down
    obtain ⟨hXT, hj, -, -⟩ := hZ.down
    unfold GePostB at hret1_16
    obtain ⟨hGP, hbud⟩ := hret1_16
    obtain ⟨M0, -, -, -, -, hP0⟩ := hD.2.2.2.2.2.2.2
    obtain ⟨d, x, hk, fr⟩ := dmem_grow hC.tO hlim hD hfull hk3 hGP rfl hX
    exact hpush _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, hk, d, slT_keep (by omega) fr hS, x⟩, j, hj,
      bxt_grow hC hlim hXT hGP hbud hP0.2.1⟩, j_grow hJ hJp.down hlim hD hGP⟩

set_option rv_sym.heap true in
/-- **The push's address** (labels 827 to 836), `J` carried (nothing is written). -/
theorem edG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    {J : MachineState → Prop} (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hnext : ∀ R M, EQInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EPInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, hk, hD, hS, hX⟩, j, hj, hXT⟩, hjM⟩
  have hlim := hstk
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h23⟩
  have h68 : M.getMem (top + 18446744073709550568#64) = vecPtr M (top + 18446744073709551104#64) := by
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact hT.2.2.1
  have hf8 : M.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 k <<< 4 := hS.2.2.2.2.2.2.2
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hX (And.intro hXT hj))))
  have hJp := PLift.up hjM
  clear h2 h8 h23 hD hS hX hXT hj hjM
  rv_introT hR
  rv_symT hp stop [1672] with [hlim, h16]
  obtain ⟨hD, hS, hX, hXT, hj⟩ := hY.down
  refine hnext _ _ ⟨⟨?_, j, hj, hXT⟩, hJp.down⟩
  refine ⟨rfl, rfl, ?_, hk3, ?_, hk, hD, hS, hX⟩
  · show BitVec.ofNat 64 k + 1#64 = _
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · show M.getMem _ + M.getMem _ = _
    rw [h68, hf8]

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.ecG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.ecG

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.edG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.edG
