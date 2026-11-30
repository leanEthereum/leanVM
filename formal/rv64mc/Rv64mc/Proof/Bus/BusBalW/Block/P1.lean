/-
  Rv64mc.Proof.Bus.BusBalW.Block.P1

  The block loop's first instructions (template labels 674 to 692) with values: `BusBalT`'s `b1_0x`, `b1_1x` and
  `b1_2` again, carrying any fact `V` of the memory (they store nothing) and the sum's limbs in `x19`, `x18`.

  ## Main results

  * `b1_0g`, `b1_1g`, `b1_2g`
-/

import Rv64mc.Proof.Bus.BusBalW.Joins

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option rv_sym.heap true in
/-- **`b1_0x` carrying `V` and `x19`, `x18`.** -/
theorem b1_0g (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (V : MachineState → Prop) (y19 y18 : Word)
    (hnext : ∀ R M, BAInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M → V M → R .x19 = y19 →
      R .x18 = y18 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M → V M → R .x19 = y19 →
      R .x18 = y18 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, hj, hc1, hc2, hD, hS, hL⟩ hN hV h19 h18
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x19 = y19 ∧ R .x18 = y18 :=
    ⟨h2, h8, h23, h24, h13, h19, h18⟩
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have sA := hL.2.1
  have hX := PLift.up (And.intro hV (And.intro hN (And.intro hD (And.intro hS (And.intro hL
    (And.intro hj (And.intro hc1 hc2)))))))
  clear hB h2 h8 h23 h24 h13 hD hS hL hj hc1 hc2 hN hV h19 h18
  generalize hjw : BitVec.ofNat 64 j = jw at hR
  rv_introT hR
  rv_symT hp stop [1358] with [hlim]
  subst hjw
  rw [sA, sh48, sh16]
  exact hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, hX.down.2.2⟩ hX.down.2.1 hX.down.1 rfl rfl

set_option rv_sym.heap true in
/-- **`b1_1x` carrying `V` and `x19`, `x18`.** -/
theorem b1_1g (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nB : Nat} (hnB : 1152 + nB ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (V : MachineState → Prop) (y19 y18 : Word)
    (hnext : ∀ R M, BCInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M → V M → R .x19 = y19 →
      R .x18 = y18 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BAInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M → V M → R .x19 = y19 →
      R .x18 = y18 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1358, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, h12, h20, hM⟩ hN hV h19 h18
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨b1, b2, b3, -, -⟩ := blk_at hC hk3 hM
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨R1, hI⟩ := hM.1.2.1
  have hF := linv_lframe hI
  have hk := hM.1.2.2.1
  have ed0 : M.getMem (top + 18446744073709550672#64) = vecLen M1 (top + 18446744073709551128#64) := by
    rw [hk.2.1 _ (by tn) (by tn)]; exact hF.2.2.2.2.2.2.2.2.2.2.1
  have ec8 : M.getMem (top + 18446744073709550664#64) = vecPtr M1 (top + 18446744073709551128#64) := by
    rw [hk.2.1 _ (by tn) (by tn)]; exact hF.2.2.2.2.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
      R .x20 = RW top k 24 M1 + BitVec.ofNat 64 (48 * j) ∧ R .x19 = y19 ∧ R .x18 = y18 :=
    ⟨h2, h8, h23, h24, h13, h12, h20, h19, h18⟩
  have hX := PLift.up (And.intro hV (And.intro hM hN))
  clear hB h2 h8 h23 h24 h13 h12 h20 hM hI hF hk hN hV h19 h18
  generalize hBd : RW top k 24 M1 + BitVec.ofNat 64 (48 * j) = B at hR b1 b2 b3
  have hbw : 0x10000000 ≤ B.toNat ∧ B.toNat + 48 ≤ 0x78000000 := ⟨b1, by omega⟩
  clear b1 b2
  rv_introT hR
  rv_symT hp stop [1374] with [hL, hlim] using [hpb]
  subst hBd
  rw [ec8, sh24]
  rw [ed0] at hc
  refine hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, ?_, rfl, hX.down.2.1⟩ hX.down.2.2 hX.down.1 rfl rfl
  exact BitVec.lt_def.mp hc

set_option rv_sym.heap true in
/-- **`b1_2` carrying `V` and `x19`, `x18`.** -/
theorem b1_2g (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nB : Nat} (hnB : 1152 + nB ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat) (V : MachineState → Prop) (y19 y18 : Word)
    (hnext : ∀ R M, BDInv env ret top regs m k M1 t1 t2 t3 cnt j R M → V M → R .x19 = y19 → R .x18 = y18 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BCInv env ret top regs m k M1 t1 t2 t3 cnt j R M → NLo env top m M → V M → R .x19 = y19 →
      R .x18 = y18 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, h12, h20, ho, h10, hM⟩ hN hV h19 h18
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨-, f1, f2, f3⟩ := ff_at hW hlim hM hN ho
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have e98 : M.getMem (top + 18446744073709550616#64) = t2 := hM.2.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x12 = BitVec.ofNat 64 (16 * j) ∧
      R .x20 = BB top k M1 j ∧ R .x10 = FF top k M1 j M ∧ R .x19 = y19 ∧ R .x18 = y18 :=
    ⟨h2, h8, h23, h24, h13, h12, h20, h10, h19, h18⟩
  have hX := PLift.up (And.intro hV (And.intro hM hN))
  clear hB h2 h8 h23 h24 h13 h12 h20 h10 hM hN hV h19 h18
  generalize hFd : FF top k M1 j M = F at hR f1 f2 f3
  have hfw : 0x10000000 ≤ F.toNat ∧ F.toNat + 24 ≤ 0x78000000 := ⟨f1, by omega⟩
  clear f1 f2
  generalize hBd : BB top k M1 j = B at hR
  generalize hjw : BitVec.ofNat 64 (16 * j) = jw at hR
  rv_introT hR
  rv_symT hp stop [1384] with [hL, hlim] using [hpb]
  subst hFd hBd hjw
  rw [e98]
  have hkc := BitVec.lt_def.mp hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hkc
  exact hnext _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, rfl, ho, rfl, hkc, hX.down.2.1, hX.down.2.2⟩ hX.down.1
    rfl rfl

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.b1_2g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.b1_2g
