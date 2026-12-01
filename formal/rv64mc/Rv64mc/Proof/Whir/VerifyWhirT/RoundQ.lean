/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundQ

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>`, seventh part: the challenge pushed onto
  `alphas` (template steps 222 to 230, program counters 444 to 462), cut at step 227 (pc 454) after the two heap
  stores, so that the loads of the rounds' header read a memory variable; then the rounds' room checked (steps 231
  to 236, to step 109, pc 218).

  ## Main definitions

  * `QInv`: the state at step 227, the memory as the two stores over a memory with `SM`
  * `TInv`: the state at step 109

  ## Main results

  * `qm`: `BaseM` across the two stores
  * `pa_ok`: steps 222 to 226; `pb_ok`: steps 227 to 230, to `PInv`; `pc_ok`: steps 231 to 236, to `TInv`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundP

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **`BaseM` across the challenge's two stores** into `alphas`' buffer, which has room. -/
theorem qm {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat} {v1 v2 : Word}
    (h : SM env ret top regs m lv r M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hlt : vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64))
    (hX : X = (M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64)
      v2) :
    BaseM env ret top regs m X ∧ env.next X = env.next M := by
  subst hX
  set a := M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) with ha
  have hlay := env.layout
  obtain ⟨-, -, w128, -, -, -, hLv⟩ := h
  have hB := hLv.base
  have hnM := hB.1.1.2.1
  obtain ⟨-, ⟨-, -, hbA, -⟩, hlA⟩ := hLv.aV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbA
  have hlt' := BitVec.lt_def.1 hlt
  set n := (vecLen M (top + 18446744073709551296#64)).toNat with hn
  set P := vecPtr M (top + 18446744073709551296#64) with hP
  set C := (vecCap M (top + 18446744073709551296#64)).toNat with hC
  have hfA := hLv.aF
  unfold FreshV at hfA
  have hC0 : C ≠ 0 := by omega
  have hfr : (env.next m).toNat ≤ P.toNat := hfA.resolve_left fun e => hC0 (by rw [hC, e]; rfl)
  obtain ⟨-, hlive, -⟩ := hbA.resolve_left (by rw [← hC]; exact hC0)
  unfold Env.Live at hlive
  have ea : a.toNat = P.toNat + 16 * n := by
    show (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64)).toNat = _
    rw [hLv.aP, w128, ← hP, toNat_add_ofNat (by omega)]
  have ea8 : (a + 8#64).toNat = P.toNat + 16 * n + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), ea]
  obtain ⟨b1, n1⟩ := base_fresh hB hO0 hlim (a := a) (v := v1) (by omega) (by omega)
  obtain ⟨b2, n2⟩ := base_fresh b1 hO0 hlim (a := a + 8#64) (v := v2) (by omega) (by rw [n1]; omega)
  exact ⟨b2, n2.trans n1⟩

/-- **After the challenge's two stores** (step 227): the memory is the two stores over a memory with `SM`, `alphas`
    below its capacity, `x27` its length, `x9` sixteen times it. -/
def QInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  ∃ (M : MachineState) (v1 v2 : Word), R .x2 = top + 18446744073709550912#64 ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧
    R .x9 = BitVec.ofNat 64 (16 * (vecLen M (top + 18446744073709551296#64)).toNat) ∧
    vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) ∧
    SM env ret top regs m lv r M ∧
    X = (M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64) v2

set_option rv_sym.heap true in
/-- **The challenge's two words stored** (steps 222 to 226) at `ptr + 16 len` of `alphas`. -/
theorem pa_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {lv r : Nat}
    (hok : ∀ R X, QInv env ret top regs m lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ R .x27 = vecLen M (top + 18446744073709551296#64) ∧
      vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) ∧
      SM env ret top regs m lv r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h27, hlt, hS⟩
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  rv_introT h2
  have hX := PLift.up (And.intro hS (And.intro h27 hlt))
  clear hS h27 hlt
  rv_symT hp stop [454] with [hstk]
  all_goals
    obtain ⟨hS, h27, hlt⟩ := hX.down
    have E := el_goals hS hW hlt
  rotate_right
  · gen_mem
    exact hok _ _ ⟨M, _, _, rfl, h27, hS.2.2.1, hlt, hS, hXe.symm⟩
  all_goals
    first
      | with_reducible exact E.1 | with_reducible exact E.2.1 | with_reducible exact E.2.2.1
      | with_reducible exact E.2.2.2

set_option rv_sym.heap true in
/-- **`alphas`' length raised** (steps 227 to 230): the rounds' header loaded, `sp + 0x190 := len + 1`, to `PInv`. -/
theorem pb_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv r : Nat}
    (hok : ∀ R M, PInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, QInv env ret top regs m lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, X⟩ := by
  intro R X ⟨M, v1, v2, h2, h27, h9, hlt, hS, hX⟩
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  clear hpre
  obtain ⟨hBX, -⟩ := qm hS hO0 hstk hlt hX
  have hc0 := hBX.1.2.1
  have hn0 := hBX.1.1.1
  have hs0 := hBX.1.2.2.1
  have hnM := hBX.1.1.2.1
  clear hBX
  rv_introT h2
  have hY := PLift.up (And.intro hS (And.intro h27 (And.intro h9 (And.intro hlt hX))))
  clear hS h27 h9 hlt hX
  rv_symT hp stop [462] with [hstk]
  obtain ⟨hS, h27, h9, hlt, hX⟩ := hY.down
  gen_mem
  obtain ⟨hlen, hr, hlr, w120, hRd, hL', k1, k2⟩ := pm (Z := X) (v1 := v1) (v2 := v2) hS hO0 hstk (le_trans hn0 hnM) hlt
    (w := R .x27 + 1#64) (by rw [h27]) (by rw [← hXe, hX])
  rw [← hX] at k1 k2
  refine hok _ _ ⟨(vecLen M (top + 18446744073709551296#64)).toNat, rfl, ?_, hlen, h9, k2, k1, hr, hlr, w120,
    hRd, hL'⟩
  show R .x27 + 1#64 = _
  rw [h27]
  apply BitVec.eq_of_toNat_eq
  have := (vecLen M (top + 18446744073709551296#64)).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- **The rounds' push** (step 109, pc 218): `alphas`' length `n + 1` in `x27`, `16 n` in `x9`, the rounds' length
    `r` in `x23`, below their capacity, the rounds left in `x18`, `RdW`, `LvM`. -/
def TInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ n : Nat, R .x2 = top + 18446744073709550912#64 ∧ R .x27 = BitVec.ofNat 64 (n + 1) ∧
    vecLen M (top + 18446744073709551296#64) = BitVec.ofNat 64 (n + 1) ∧ R .x9 = BitVec.ofNat 64 (16 * n) ∧
    R .x23 = BitVec.ofNat 64 r ∧ r < (vecCap M (top + 18446744073709551344#64)).toNat ∧
    R .x18 = BitVec.ofNat 64 ((vecCap M (top + 18446744073709551344#64)).toNat - r) ∧
    vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧ RdW top lv M ∧ LvM env ret top regs m lv M

set_option rv_sym.heap true in
/-- **The rounds' room checked** (steps 231 to 236): the rounds are below their capacity, so their `grow_one` is
    not reached; to step 109 (pc 218). -/
theorem pc_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {lv r : Nat}
    (hok : ∀ R M, TInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨n, h2, h27, hlen, h9, h23, h10, hr, hlr, w120, hRd, hLv⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  clear hB
  rv_introT h2
  have hY := PLift.up (And.intro hLv hRd)
  clear hLv hRd
  rv_symT hp stop [218, 466] with [hstk]
  · apply hok
    exact ⟨n, rfl, h27, hlen, h9, h23.trans hlr, hr, w120, hlr, hY.down.2, hY.down.1⟩
  · exfalso
    have e2 := congrArg BitVec.toNat (h23.symm.trans (hc.trans h10))
    rw [hlr, BitVec.toNat_ofNat] at e2
    have := (vecCap M (top + 18446744073709551344#64)).isLt
    omega

end Rv64mc.Proof.Whir.VerifyWhirT
