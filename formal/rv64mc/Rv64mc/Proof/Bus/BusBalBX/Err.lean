/-
  Rv64mc.Proof.Bus.BusBalBX.Err

  Part D of `verify_bus_balance`'s third no-abort proof, the error paths: `BusBalB.PD`'s (`err_122B` to `err_1800B`)
  with the epilogue's join `FInvBX`. The result's first word is the niche `-1` at the epilogue, so `PostXX` holds
  vacuously too, read by the same macro.

  ## Main results

  * `err_122BX`, `err_130BX`, `err_132BX`, `err_298BX`, `err_306BX`, `err_316BX`, `err_548BX`, `err_704BX`,
    `err_1796BX`, `err_1800BX`, `errBX`
-/

import Rv64mc.Proof.Bus.BusBalBX.Defs

namespace Rv64mc.Proof.Bus.BusBalBX

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (Cont)
open Rv64mc.Proof.Bus.BusBalT (Ctx XInv)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- The result's first word read through the error path's stores. -/
local macro "tag_rd" : tactic => `(tactic| (
  repeat (first | rw [MachineState.getMem_setMem_eq] | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))])))

set_option hygiene false in
/-- An error path's end at the epilogue: `BaseM` by `bres`, `ResOk`, `ClaimsFresh`, `PostX` and `PostXX` from the
    first word's niche. -/
local macro "err_finB" : tactic => `(tactic| (
  refine hfin _ _ ⟨⟨⟨?_, ?_, fun h => absurd ?_ h, fun h => absurd ?_ h⟩, fun h => absurd ?_ h⟩,
    fun h => absurd ?_ h⟩
  · rfl
  · repeat (first | apply BusBalT.bres hC hlim (by omega) | apply BusBalT.bres0 hC hlim)
    exact hX.down
  · tag_rd
  · tag_rd
  · tag_rd
  · tag_rd))

set_option hygiene false in
/-- An error path to the epilogue: its stores into the result, then `err_finB`. -/
local macro "err_closeB" : tactic => `(tactic| (
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  first | err_finB | (rv_symT hp stop [138] with [hlim]; err_finB)))

set_option hygiene false in
/-- An error path's start: its facts, `BaseM` sealed. -/
local macro "err_start" : tactic => `(tactic| (
  intro R M ⟨h2, h8, hB, h9, h13, h10, h11⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hl := hC.wS.lt
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  clear hB
  have hwS := hC.wS
  have haS := hC.aS))

set_option rv_sym.heap true in
/-- The error path from program counter `122`. -/
theorem err_122BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 122 (XInv env ret top regs m 122) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = 18446744073709551615#64 :=
    ⟨h2, h8, h9 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `130`. -/
theorem err_130BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 130 (XInv env ret top regs m 130) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `132`. -/
theorem err_132BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 132 (XInv env ret top regs m 132) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `298`. -/
theorem err_298BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 298 (XInv env ret top regs m 298) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `306`. -/
theorem err_306BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 306 (XInv env ret top regs m 306) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `316`. -/
theorem err_316BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 316 (XInv env ret top regs m 316) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 18446744073709551615#64 :=
    ⟨h2, h8, h13 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `548`. -/
theorem err_548BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 548 (XInv env ret top regs m 548) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `704`. -/
theorem err_704BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 704 (XInv env ret top regs m 704) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x10 = 18446744073709551615#64 :=
    ⟨h2, h8, h10 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `1796`. -/
theorem err_1796BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 1796 (XInv env ret top regs m 1796) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `1800`. -/
theorem err_1800BX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (FInvBX env ret top regs m)) :
    Cont p i Q ret top rest 1800 (XInv env ret top regs m 1800) := by
  err_start
  rcases h11 rfl with h | h
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 8#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_closeB
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 16#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_closeB

/-- **The error paths with no abort**: each path's stores into the result, to `FInvBX`. -/
theorem errBX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : ErrStmtX env p i need := by
  intro Q ret top rest regs m hstk hW hC hfin pc hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact err_122BX env p i L hp hstk hn hW hC hfin
  · exact err_130BX env p i L hp hstk hn hW hC hfin
  · exact err_132BX env p i L hp hstk hn hW hC hfin
  · exact err_298BX env p i L hp hstk hn hW hC hfin
  · exact err_306BX env p i L hp hstk hn hW hC hfin
  · exact err_316BX env p i L hp hstk hn hW hC hfin
  · exact err_548BX env p i L hp hstk hn hW hC hfin
  · exact err_704BX env p i L hp hstk hn hW hC hfin
  · exact err_1796BX env p i L hp hstk hn hW hC hfin
  · exact err_1800BX env p i L hp hstk hn hW hC hfin

end Rv64mc.Proof.Bus.BusBalBX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.errBX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.errBX
