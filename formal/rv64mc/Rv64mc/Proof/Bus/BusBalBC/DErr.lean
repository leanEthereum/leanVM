/-
  Rv64mc.Proof.Bus.BusBalBC.DErr

  Part D of `verify_bus_balance`'s fourth no-abort proof, the error paths: `BusBalB.PD`'s (`err_122B` to
  `err_1800B`) with the epilogue's join `FInvB` and the result's first word, the niche `-1` (the `Err` tag), which the
  paths store and the macro reads at the run's end. Every later join that adds facts only unless `Err` takes it
  (`errCont_of`).

  ## Main results

  * `err_122G`, `err_130G`, `err_132G`, `err_298G`, `err_306G`, `err_316G`, `err_548G`, `err_704G`, `err_1796G`,
    `err_1800G`, `errG`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (Cont FInvB)
open Rv64mc.Proof.Bus.BusBalT (Ctx XInv)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- The result's first word read through the error path's stores. -/
local macro "tag_rd" : tactic => `(tactic| (
  repeat (first | rw [MachineState.getMem_setMem_eq] | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))])))

set_option hygiene false in
/-- An error path's end at the epilogue: `BaseM` by `bres`, `ResOk`, `ClaimsFresh` and `PostX` from the first
    word's niche, and that niche. -/
local macro "err_finB" : tactic => `(tactic| (
  refine hfin _ _ ⟨⟨⟨?_, ?_, fun h => absurd ?_ h, fun h => absurd ?_ h⟩, fun h => absurd ?_ h⟩, ?_⟩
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
theorem err_122G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 122 (XInv env ret top regs m 122) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = 18446744073709551615#64 :=
    ⟨h2, h8, h9 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `130`. -/
theorem err_130G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 130 (XInv env ret top regs m 130) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `132`. -/
theorem err_132G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 132 (XInv env ret top regs m 132) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `298`. -/
theorem err_298G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 298 (XInv env ret top regs m 298) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `306`. -/
theorem err_306G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 306 (XInv env ret top regs m 306) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `316`. -/
theorem err_316G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 316 (XInv env ret top regs m 316) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 18446744073709551615#64 :=
    ⟨h2, h8, h13 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `548`. -/
theorem err_548G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 548 (XInv env ret top regs m 548) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `704`. -/
theorem err_704G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 704 (XInv env ret top regs m 704) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x10 = 18446744073709551615#64 :=
    ⟨h2, h8, h10 rfl⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `1796`. -/
theorem err_1796G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 1796 (XInv env ret top regs m 1796) := by
  err_start
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8 h9 h13 h10 h11
  err_closeB

set_option rv_sym.heap true in
/-- The error path from program counter `1800`. -/
theorem err_1800G (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : Cont p i Q ret top rest 138 (fun R M => FInvB env ret top regs m R M ∧
      M.getMem (regs .x10) = 18446744073709551615#64)) :
    Cont p i Q ret top rest 1800 (XInv env ret top regs m 1800) := by
  err_start
  rcases h11 rfl with h | h
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 8#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_closeB
  · have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x11 = 16#64 := ⟨h2, h8, h⟩
    clear h2 h8 h9 h13 h10 h11 h
    err_closeB

/-- **The error paths with no abort**: each path's stores into the result, to `FInvB` with the `Err` tag. -/
theorem errG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : ErrStmtG env p i need := by
  intro Q ret top rest regs m hstk hW hC hfin pc hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact err_122G env p i L hp hstk hn hW hC hfin
  · exact err_130G env p i L hp hstk hn hW hC hfin
  · exact err_132G env p i L hp hstk hn hW hC hfin
  · exact err_298G env p i L hp hstk hn hW hC hfin
  · exact err_306G env p i L hp hstk hn hW hC hfin
  · exact err_316G env p i L hp hstk hn hW hC hfin
  · exact err_548G env p i L hp hstk hn hW hC hfin
  · exact err_704G env p i L hp hstk hn hW hC hfin
  · exact err_1796G env p i L hp hstk hn hW hC hfin
  · exact err_1800G env p i L hp hstk hn hW hC hfin

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.errG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.errG
