/-
  Rv64mc.Proof.Bus.BusBalW.Tail.Err

  `verify_bus_balance`'s (index 48) error paths with values: `BusBalT.Fin`'s ten paths re-run from `XInvF pc`, each
  ending in `FInvF`. A path's stores leave the result's first word the niche `-1`, the `Err` tag, so the spec's
  `Post` holds at the mirror's `none` (`a.G = none`, carried from `XInvF`).

  ## Main results

  * `err_okF`: `ErrF`
-/

import Rv64mc.Proof.Bus.BusBalW.FDefs

namespace Rv64mc.Proof.Bus.BusBalW.Tail

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx FInv XInv BaseM bres bres0)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- The spec's `Post` where the mirror fails: the result's first word is the `Err` tag. -/
theorem post_none {env : Env} {a : Arg} {regs : Reg → Word} {m M : MachineState} {R : Reg → Word}
    (hG : a.G = none) (h : M.getMem (regs .x10) = 18446744073709551615#64) :
    VerifyBusBalance.Post env a.l a.bc a.t regs m R M := by
  unfold VerifyBusBalance.Post
  rw [show (Model.verifyBusBalanceRust a.l a.bc).run a.t = none from hG]
  simpa only [ResultBusResultAt, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

set_option hygiene false in
/-- An error path's end at the epilogue: `BaseM` by `bres`, `ResOk`, `ClaimsFresh` and `Post` from the first word's
    niche. -/
local macro "err_finF" : tactic => `(tactic| (
  refine hfin _ _ ⟨⟨?_, ?_, fun h => absurd ?_ h, fun h => absurd ?_ h⟩, post_none hG ?_⟩
  · rfl
  · repeat (first | apply bres hC hlim (by omega) | apply bres0 hC hlim)
    exact hX.down
  all_goals repeat (first | rw [MachineState.getMem_setMem_eq] | rw [MachineState.getMem_setMem_ne
    (Tactic.ne_of_toNat (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))])))

set_option hygiene false in
/-- An error path to the epilogue: its stores into the result, then `err_finF`. -/
local macro "err_closeF" : tactic => `(tactic| (
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  first | err_finF | (rv_symT hp stop [138] with [hlim]; err_finF)))

set_option rv_sym.heap true in
/-- The error path from program counter `122`, with values. -/
theorem errF_122 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 122 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = 18446744073709551615#64 :=
    ⟨h2, h8, h9 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `130`, with values. -/
theorem errF_130 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 130 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `132`, with values. -/
theorem errF_132 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 132 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `298`, with values. -/
theorem errF_298 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 298 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `306`, with values. -/
theorem errF_306 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 306 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `316`, with values. -/
theorem errF_316 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 316 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 316, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 18446744073709551615#64 :=
    ⟨h2, h8, h13 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `548`, with values. -/
theorem errF_548 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 548 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `704`, with values. -/
theorem errF_704 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 704 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x10 = 18446744073709551615#64 :=
    ⟨h2, h8, h10 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `1796`, with values. -/
theorem errF_1796 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 1796 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1796, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeF

set_option rv_sym.heap true in
/-- The error path from program counter `1800`, with values. -/
theorem errF_1800 (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, XInvF env a ret top regs m 1800 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1800, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, hB, h9, h13, h10, h11⟩, hG⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS
  rcases h11 rfl with h | h
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 8#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_closeF
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 16#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_closeF

/-- **The error paths with values** (`ErrF`). -/
theorem err_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need) : ErrF env p i need := by
  intro a Q ret top rest regs m hstk _ hW hC hfin pc hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact errF_122 env a p i L hp hstk hn hW hC hfin
  · exact errF_130 env a p i L hp hstk hn hW hC hfin
  · exact errF_132 env a p i L hp hstk hn hW hC hfin
  · exact errF_298 env a p i L hp hstk hn hW hC hfin
  · exact errF_306 env a p i L hp hstk hn hW hC hfin
  · exact errF_316 env a p i L hp hstk hn hW hC hfin
  · exact errF_548 env a p i L hp hstk hn hW hC hfin
  · exact errF_704 env a p i L hp hstk hn hW hC hfin
  · exact errF_1796 env a p i L hp hstk hn hW hC hfin
  · exact errF_1800 env a p i L hp hstk hn hW hC hfin

end Rv64mc.Proof.Bus.BusBalW.Tail

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Tail.err_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Tail.err_okF
