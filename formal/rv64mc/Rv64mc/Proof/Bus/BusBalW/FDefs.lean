/-
  Rv64mc.Proof.Bus.BusBalW.FDefs

  The vocabulary of `verify_bus_balance`'s (index 48) functional proof of `Defs.FnTB` (the values in the frame, what
  every group assumes) and the joins at the ends of the run. Each join is `BusBalT`'s invariant at the same program
  counter and, beside it, the mirror's values in memory and the whole run `a.G` as the rest of the run from there
  (`Run`):

  * `E14F` (instruction 14, after the prologue): the transcript at the entry's state;
  * `C2InvF` (266, the bytecode's share): the head's values `V1` in the frame, the four claims, the two `index_mle`s,
    the transcript at `tc`, `a.G = (fromShare a.l a.bc v).run tc`;
  * `OInvF` (843, the loop's exit): `a.G = some (r, tc)`, `r`'s parts in the frame (`ResV`);
  * `FInvF` (69, the epilogue): `FInv` and the spec's `Post`; `XInvF pc` (an error path's start): `XInv` and
    `a.G = none`.

  The joins between (`C2InvFB`, `LInvH`, `BLInvH`, `TlInvH`) and the head's, middle's and side loop's statements are
  in `Joins`; here the two groups after the side loop (`TailF`: 843 to 69; `ErrF`: each error path to 69), stated
  callee-free as `BusBalT.FwT`.

  ## Main definitions

  * `Arg`, `Arg.G`, `PreA`, `TrF`, `ErrPc`, `ClaimsV`, `PtV`, `V1At`, `SVals`, `LVals`, `ResV`, `Common`
  * `E14F`, `C2InvF`, `OInvF`, `FInvF`, `XInvF`
  * `TailF`, `ErrF`
-/

import Rv64mc.Proof.Bus.BusBalW.Defs
import Rv64mc.Proof.Bus.BusBalW.Run
import Rv64mc.Proof.Bus.BusBalT.SideOk
import Rv64mc.Proof.Bus.BusBalT.Total
import Rv64mc.Proof.Bus.BusLayoutW.Vals

namespace Rv64mc.Proof.Bus.BusBalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx EInv C2Inv LInv BLInv TlInv OInv FInv XInv RW BLA)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open Rv64mc.Spec.Bus

/-- `verify_bus_balance`'s arguments as the mirror takes them, and the transcript's state at the entry. -/
structure Arg where
  l : Model.LayoutRust
  bc : Model.BytecodeRust
  t : Model.TState

/-- The mirror's whole run from the entry's state. -/
abbrev Arg.G (a : Arg) : Option (Model.BusResultRust × Model.TState) := (Model.verifyBusBalanceRust a.l a.bc).run a.t

/-- The entry's functional facts, for `a`: `PreR` and `BcBound`. -/
def PreA (env : Env) (a : Arg) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyBusBalance.PreR env a.l a.bc a.t regs m ∧ BcBound a.l a.bc

/-- **The transcript at `tc`** in `M`, reading the entry's proof. -/
def TrF (env : Env) (a : Arg) (regs : Reg → Word) (M : MachineState) (tc : Model.TState) : Prop :=
  TranscriptAt env M (regs .x12) tc ∧ tc.proof = a.t.proof

/-- The error paths' starts (program counters), as `BusBalT.err_ok`'s. -/
def ErrPc (pc : Nat) : Prop :=
  pc = 122 ∨ pc = 130 ∨ pc = 132 ∨ pc = 298 ∨ pc = 306 ∨ pc = 316 ∨ pc = 548 ∨ pc = 704 ∨ pc = 1796 ∨ pc = 1800

/-! ### The values in the frame (`sp = top - 1152`) -/

/-- **The claims `cs`** at the `Vec<ColumnClaim>` header `h`, each claim's point live. -/
def ClaimsV (env : Env) (M : MachineState) (h : Word) (cs : List ColumnClaim) : Prop :=
  LiveVecAt env Layouts.ColumnClaim.byteSize (ArrayAt Layouts.ColumnClaim.byteSize (ColumnClaimAt env)) M h cs

/-- **The point** by its words `sp + 0xf0` (pointer), `sp + 0xe8` (length), its buffer live; **the tree values** by
    `sp + 0xe0` (pointer), `sp + 0xa0` (length). -/
def PtV (env : Env) (top : Word) (M : MachineState) (point treeValues : List E) : Prop :=
  SliceArgs EListAt M (M.getMem (top + 18446744073709550704#64)) (M.getMem (top + 18446744073709550696#64))
      (point.map Model.limbs) ∧
    env.Live M (M.getMem (top + 18446744073709550704#64)) (Layouts.E.byteSize * point.length) ∧
    SliceArgs EListAt M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64))
      (treeValues.map Model.limbs)

/-- **At the bytecode's share** (instruction 266): the weights at `sp + 0x1c8`, `beta`'s limbs at `sp + 0x100` and
    `sp + 0xf8`, `PtV`, `memory` at `sp + 0x1e0`, `memory_final`'s limbs at `sp + 0xc8`, `sp + 0xd0`,
    `bytecode_final`'s at `sp + 0xb8`, `sp + 0xc0`. -/
def V1At (env : Env) (top : Word) (M : MachineState) (v : V1) : Prop :=
  SliceArgs EListAt M (vecPtr M (top + 18446744073709550920#64)) (vecLen M (top + 18446744073709550920#64))
      (v.weights.map Model.limbs) ∧
    M.getMem (top + 18446744073709550720#64) = (Model.limbs v.beta).1 ∧
    M.getMem (top + 18446744073709550712#64) = (Model.limbs v.beta).2 ∧
    PtV env top M v.point v.treeValues ∧
    SliceArgs EListAt M (vecPtr M (top + 18446744073709550944#64)) (vecLen M (top + 18446744073709550944#64))
      (v.memory.map Model.limbs) ∧
    M.getMem (top + 18446744073709550664#64) = (Model.limbs v.memoryFinal).1 ∧
    M.getMem (top + 18446744073709550672#64) = (Model.limbs v.memoryFinal).2 ∧
    M.getMem (top + 18446744073709550648#64) = (Model.limbs v.bytecodeFinal).1 ∧
    M.getMem (top + 18446744073709550656#64) = (Model.limbs v.bytecodeFinal).2

/-- **What the side loop reads, with values**, at `M`: `PtV`; side `j`'s record at `sp + 0x2d8 + 80 j` (its
    fingerprints' `Vec<E>`, its weights' pointer and length at `+ 48`, `+ 56`, `beta`'s limbs at `+ 64`, `+ 72`) and
    its bus layout at `BLA top j` (the framework's and the tables' placements and their counts), each `ps[j]`'s;
    the claims at `sp + 0x1f8`; the bytecode point at `sp + 0x240`. -/
def SVals (env : Env) (a : Arg) (top : Word) (M : MachineState) (v : V1) (bcp : List E) (ps : List SideP) : Prop :=
  PtV env top M v.point v.treeValues ∧
    (∀ j (hj : j < ps.length),
      SliceArgs EListAt M (vecPtr M (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j)))
          (vecLen M (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j))) (ps[j].fps.map Model.limbs) ∧
        SliceArgs EListAt M (RW top j 48 M) (RW top j 56 M) (ps[j].weights.map Model.limbs) ∧
        RW top j 64 M = (Model.limbs ps[j].beta).1 ∧ RW top j 72 M = (Model.limbs ps[j].beta).2 ∧
        PlW M (vecPtr M (BLA top j)) ps[j].layout.framework ∧
        PlW M (vecPtr M (BLA top j + 24#64)) ps[j].layout.tables ∧
        (vecLen M (BLA top j)).toNat = ps[j].layout.framework.length ∧
        (M.getMem (BLA top j + 40#64)).toNat = ps[j].layout.tables.length) ∧
    ClaimsV env M (top + 18446744073709550968#64) (claimsOf a.l v) ∧
    EVecAt env M (top + 18446744073709551040#64) bcp

/-- **At the side loop's head, side `k`**: the run from there (`sidesRun` from side `k` over the forms and the totals
    so far, `k` of them), the transcript at `tc`, `SVals` over the three sides' parameters, the forms at
    `sp + 0x298`, the totals at `sp + 0x280`. -/
def LVals (env : Env) (a : Arg) (regs : Reg → Word) (top : Word) (M : MachineState) (k : Nat) (v : V1)
    (bcp pushF pullF : List E) (forms : List (List Form)) (totals : List E) (tc : Model.TState) : Prop :=
  a.G = (sidesRun a.l.tables v.point v.treeValues ((sidePs a.l v.weights v.beta pushF pullF).drop k) k forms
      totals).map (fun r => (resultOf a.l v bcp r, tc)) ∧
    TrF env a regs M tc ∧ totals.length = k ∧ SVals env a top M v bcp (sidePs a.l v.weights v.beta pushF pullF) ∧
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M
      (top + 18446744073709551128#64) forms ∧
    EVecAt env M (top + 18446744073709551104#64) totals

/-- **The result `r`'s parts in the frame**: the claims at `sp + 0x1f8`, the bytecode point at `sp + 0x240`, the
    point by its words (`PtV`'s first two conjuncts), the forms at `sp + 0x298`, the totals at `sp + 0x280`. -/
def ResV (env : Env) (top : Word) (M : MachineState) (r : Model.BusResultRust) : Prop :=
  ClaimsV env M (top + 18446744073709550968#64) r.claims ∧
    EVecAt env M (top + 18446744073709551040#64) r.bytecodePoint ∧
    SliceArgs EListAt M (M.getMem (top + 18446744073709550704#64)) (M.getMem (top + 18446744073709550696#64))
      (r.point.map Model.limbs) ∧
    env.Live M (M.getMem (top + 18446744073709550704#64)) (Layouts.E.byteSize * r.point.length) ∧
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M
      (top + 18446744073709551128#64) r.forms ∧
    EVecAt env M (top + 18446744073709551104#64) r.totals

/-! ### The join invariants -/

/-- **After the prologue** (instruction 14): `EInv`, the transcript at the entry's state. -/
def E14F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  EInv env ret top regs m R M ∧ TrF env a regs M a.t

/-- **At the bytecode's share** (instruction 266): `C2Inv`; the head's values `v` (`V1At`), the claims
    `claimsOf a.l v` at `sp + 0x1f8`, the two `index_mle`s' limbs at `sp + 0x210`, `sp + 0x218` (`memory_low`'s) and
    `sp + 0x220`, `sp + 0x228` (`bytecode_low`'s), the transcript at `tc`, the run from there `fromShare`. -/
def C2InvF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  C2Inv env ret top regs m R M ∧ ∃ v tc,
    a.G = (fromShare a.l a.bc v).run tc ∧ TrF env a regs M tc ∧ V1At env top M v ∧
    ClaimsV env M (top + 18446744073709550968#64) (claimsOf a.l v) ∧
    M.getMem (top + 18446744073709550992#64) = (Model.limbs (Model.indexMleRust (v.point.take a.l.logMemory))).1 ∧
    M.getMem (top + 18446744073709551000#64) = (Model.limbs (Model.indexMleRust (v.point.take a.l.logMemory))).2 ∧
    M.getMem (top + 18446744073709551008#64) =
      (Model.limbs (Model.indexMleRust (v.point.take a.l.logBytecode))).1 ∧
    M.getMem (top + 18446744073709551016#64) = (Model.limbs (Model.indexMleRust (v.point.take a.l.logBytecode))).2

/-- **At the side loop's exit** (instruction 843): `OInv`; the run's result `r` and its transcript `tc`, `r`'s parts
    in the frame. -/
def OInvF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  OInv env ret top regs m R M ∧ ∃ r tc, a.G = some (r, tc) ∧ TrF env a regs M tc ∧ ResV env top M r

/-- **At the epilogue** (instruction 69): `FInv` and the spec's two-sided `Post`. -/
def FInvF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FInv env ret top regs m R M ∧ VerifyBusBalance.Post env a.l a.bc a.t regs m R M

/-- **An error path's start** at `pc`: `XInv`, the mirror failing. -/
def XInvF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pc : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  XInv env ret top regs m pc R M ∧ a.G = none

/-! ### The groups' statements -/

/-- What every group assumes of the run: the abort's acceptance, the stack, the windows, `Ctx`, `PreA`, `x2` the
    stack top, the epilogue (`FInvF`) and the error paths (`XInvF`). -/
def Common (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i need : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) ∧
    env.stackLimit.toNat + need ≤ top.toNat ∧ top.toNat % 16 = 0 ∧ Windows env top m ∧ Ctx env top regs m ∧
    PreA env a regs m ∧ regs .x2 = top ∧
    (∀ R M, FInvF env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) ∧
    ∀ pc, ErrPc pc → ∀ R M, XInvF env a ret top regs m pc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

/-- **The result's stores** (instructions 843 to 69): from `OInvF` to `FInvF`. -/
def TailF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    Common env a p i need Q ret top rest regs m →
    ∀ R M, OInvF env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩

/-- **The error paths**: from `XInvF pc` to `FInvF`. -/
def ErrF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    (∀ R M, FInvF env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) →
    ∀ pc, ErrPc pc → ∀ R M, XInvF env a ret top regs m pc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

end Rv64mc.Proof.Bus.BusBalW
