/-
  Rv64mc.Proof.Bus.BusBalBX.Defs

  `verify_bus_balance`'s third no-abort contract (`specBX`), beside `BusBalB.specB`: the same precondition
  (`BusBalB.PreB`) and budget (`bbB`), and a postcondition adding, unless the result is `Err`, the result's point of
  the push layout's depth for every Model layout the entry's `Layout` holds (`pDepth`), and its three totals
  (`PostXX`), what `walk` reads after the call (54's `Shape.hEq`, `dot` at its label 526).

  The proof restates only the parts from where those facts are at hand: the side loop's exit (`OInvBX`: `OInvB`, the
  point's length word and the totals' length, `PtTot`), the result's stores and the epilogue (`FInvBX`), and, since
  every part's statement names the epilogue's join, the parts' statements over it (`PartAX`, `PartBX`, `PartCX`,
  `OkStmtX`, `FinStmtX`, `ErrStmtX`). The `Layout`'s depth is read alike by every Model layout it holds
  (`pDepth_unique`).

  ## Main definitions

  * `pDepth`, `PostXX`, `PostBX`, `specBX`, `PtTot`, `OInvBX`, `FInvBX`
  * `PartAX`, `PartBX`, `PartCX`, `OkStmtX`, `FinStmtX`, `ErrStmtX`

  ## Main results

  * `blocks_logRows`, `pDepth_unique`, `ptTot_of`
-/

import Rv64mc.Proof.Bus.BusBalB.Defs
import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.Bus.BusBalBX

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (PreB PostB FInvB OInvB C2InvB LInvB0 Cont ErrCont CtxB)
open Rv64mc.Proof.Bus.BusBalT (Ctx PostT Out EInv XInv)
open LeanVM.Protocol.Verifier (BusBlock)

/-- The push layout's depth of the Model layout `l`: the length of `verify_bus_balance`'s point. -/
abbrev pDepth (l : Model.LayoutRust) : Nat := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth

/-- **The postcondition's addition**: unless `sret` holds `Err`, the result's point (`+ 48`) of the push layout's
    depth of every Model layout the entry's `Layout` holds, and its totals (`+ 96`) three. -/
def PostXX (env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    (∀ l bc, Spec.Bus.LayoutAt env m (regs .x11) l bc → (vecLen m' (regs .x10 + 48#64)).toNat = pDepth l) ∧
      (vecLen m' (regs .x10 + 96#64)).toNat = 3

/-- The third postcondition with no abort: `BusBalB.PostB` and `PostXX`. -/
def PostBX (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostB env regs m r' m' ∧ PostXX env regs m m'

/-- **`verify_bus_balance` with no abort, its point's and totals' lengths**: `PreB` to `PostBX`. -/
def specBX (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostBX env) Out

/-! ## The `Layout`'s depth -/

theorem ofNat_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) :
    x = y := by
  have e := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e

/-- **A side's blocks' `log_rows`** are read alike by every Model value. -/
theorem blocks_logRows {env : Env} {m : MachineState} {a : Word} {bs bs' : List BusBlock}
    (h : Spec.Bus.BlocksAt env m a bs) (h' : Spec.Bus.BlocksAt env m a bs') :
    bs.map (·.logRows) = bs'.map (·.logRows) := by
  obtain ⟨p, c, hv, -⟩ := h
  obtain ⟨p', c', hv', -⟩ := h'
  have hp : p = p' := hv.ptr_eq.symm.trans hv'.ptr_eq
  subst hp
  have hlen : bs.length = bs'.length := by
    have := hv.len_le; have := hv.cap_lt; have := hv'.len_le; have := hv'.cap_lt
    exact ofNat_eq (by omega) (by omega) (hv.len_eq.symm.trans hv'.len_eq)
  refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
  simp only [List.getElem_map]
  have hk : k < bs.length := by simpa using h1
  have e1 := hv.elems k hk
  have e2 := hv'.elems k (hlen ▸ hk)
  exact ofNat_eq e1.2.2.1 e2.2.2.1 (e1.2.1.symm.trans e2.2.1)

/-- The depth of a stacking reads its blocks' `log_rows` only. -/
theorem depth_congr {fw : List Nat} {bs bs' : List BusBlock} (h : bs.map (·.logRows) = bs'.map (·.logRows)) :
    (Model.busLayoutRust fw bs).depth = (Model.busLayoutRust fw bs').depth := by
  simp only [Model.busLayoutRust, h]

/-- **The push layout's depth is read alike** by every Model layout the `Layout` at `a` holds. -/
theorem pDepth_unique {env : Env} {m : MachineState} {a : Word} {l l' : Model.LayoutRust}
    {bc bc' : Model.BytecodeRust} (h : Spec.Bus.LayoutAt env m a l bc) (h' : Spec.Bus.LayoutAt env m a l' bc') :
    pDepth l = pDepth l' := by
  have hm : l.logMemory = l'.logMemory :=
    ofNat_eq h.logMemory_lt h'.logMemory_lt (h.logMemory.symm.trans h'.logMemory)
  have hb : l.logBytecode = l'.logBytecode :=
    ofNat_eq h.logBytecode_lt h'.logBytecode_lt (h.logBytecode.symm.trans h'.logBytecode)
  unfold pDepth
  rw [hm, hb]
  exact depth_congr (blocks_logRows h.push h'.push)

/-! ## The joins -/

/-- **The point's length word** (`sp + 0xe8`) the push layout's depth of every Model layout the entry's `Layout`
    holds, and **the totals** (header at `sp + 0x280`) three. -/
def PtTot (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  (∀ l bc, Spec.Bus.LayoutAt env m (regs .x11) l bc →
      (M.getMem (top + 18446744073709550696#64)).toNat = pDepth l) ∧
    (vecLen M (top + 18446744073709551104#64)).toNat = 3

/-- **`PtTot` from the frame's words**: the point's length word the depth word (`PtLenW`), the push layout's in the
    frame (`BLM`) of a Model layout `LayoutOkI` (depth below `64`) the entry's `Layout` holds. -/
theorem ptTot_of {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hL : Spec.Bus.LayoutAt env m (regs .x11) l bc) (hI : Layout.LayoutOkB.LayoutOkI l)
    (hB : BusBalB.BLM top l M) (hP : BusBalB.PtLenW top M)
    (hT : (vecLen M (top + 18446744073709551104#64)).toNat = 3) : PtTot env top regs m M := by
  refine ⟨fun l' bc' hL' => ?_, hT⟩
  rw [← pDepth_unique hL hL']
  have hw : M.getMem (top + 18446744073709550800#64) = BitVec.ofNat 64 (pDepth l) := by
    have e := hB.1.2.2
    rwa [BitVec.add_assoc] at e
  have hd : pDepth l < 64 := (Layout.LayoutOkModel.LayoutBounds.busLayoutOk hI.ok.bounds).push.depth
  unfold BusBalB.PtLenW at hP
  rw [hP, hw, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- **At the side loop's exit** (instruction 843): `OInvB` and `PtTot`. -/
def OInvBX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  OInvB env ret top regs m R M ∧ PtTot env top regs m M

/-- **At the epilogue** (instruction 69): `FInvB` and, unless `Err`, `PostXX`'s facts. -/
def FInvBX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInvB env ret top regs m R M ∧ PostXX env regs m M

/-! ## The parts' statements over the new joins -/

/-- **Part A** (`BusBalB.PartA` over `FInvBX`). -/
def PartAX (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvBX env ret top regs m) →
    ErrCont env p i Q ret top rest regs m → Cont p i Q ret top rest 532 (C2InvB env ret top regs m) →
    Cont p i Q ret top rest 28 (fun R M => EInv env ret top regs m R M ∧ BusBalB.TXB env regs m 0 M)

/-- **Part B** (`BusBalB.PartB` over `FInvBX`). -/
def PartBX (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvBX env ret top regs m) →
    ErrCont env p i Q ret top rest regs m → Cont p i Q ret top rest 954 (LInvB0 env ret top regs m) →
    Cont p i Q ret top rest 532 (C2InvB env ret top regs m)

/-- **Part C, the side loop**: from `LInvB0` (pc 954) to `OInvBX` (pc 1686). -/
def PartCX (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvBX env ret top regs m) →
    ErrCont env p i Q ret top rest regs m → Cont p i Q ret top rest 1686 (OInvBX env ret top regs m) →
    Cont p i Q ret top rest 954 (LInvB0 env ret top regs m)

/-- **Part D, the result's stores**: from `OInvBX` (pc 1686) to `FInvBX` (pc 138). -/
def OkStmtX (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvBX env ret top regs m) →
    Cont p i Q ret top rest 1686 (OInvBX env ret top regs m)

/-- **Part D, the epilogue**: from `FInvBX` (pc 138) to the return with `PostBX`. -/
def FinStmtX (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ r' m', HoldsT.post env (PostBX env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Cont p i Q ret top rest 138 (FInvBX env ret top regs m)

/-- **Part D, the error paths**: from `XInv` at each `ErrPc` to `FInvBX`. -/
def ErrStmtX (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → Ctx env top regs m →
    Cont p i Q ret top rest 138 (FInvBX env ret top regs m) → ErrCont env p i Q ret top rest regs m

end Rv64mc.Proof.Bus.BusBalBX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.pDepth_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.pDepth_unique

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.ptTot_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.ptTot_of
