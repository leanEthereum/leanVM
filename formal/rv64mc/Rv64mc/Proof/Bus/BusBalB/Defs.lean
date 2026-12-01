/-
  Rv64mc.Proof.Bus.BusBalB.Defs

  What `verify_bus_balance`'s no-abort proof (`BusBalB`) shares: its contract, its budget and the join invariants
  between its four parts, fixed before the parts are proved.

  The function never aborts when, besides `BusBalT.PreTB`, the `Layout` at `a1` is a Model layout `l` with
  `LayoutOkI l` (its blocks of `tablesRust`'s shapes, its framework sizes at most `30`), no ground challenge waits,
  the proof's stream is `Placed`, the bytecode's blocks' positions are `Bytecode::evaluate`'s `PosW`, and the heap
  holds `bbB` (`CtxB`). The budget is one constant, the sum of the parts' allowances `cA` (to the bytecode's share,
  `verify_gkr_grand_products`' `gk 63` above all), `cB` (the bytecode's share and the forms, `Bytecode::evaluate`'s
  `evBudget` at a point of `34` above all) and `cS` per side (each block's `add_scaled`s at `asB 81 5 2` and
  `asB 258 81 2`): `bbB < 2^30` (`bbB_lt`).

  The parts (`BusBalT`'s cuts):

  * `PartA`: from the prologue (instruction 14, `BusBalT.EInv`) to the bytecode's share (instruction 266,
    `C2InvB`): bus layouts, grind, GKR, scalars, the claims;
  * `PartB`: from `C2InvB` to the side loop's head (instruction 477, `LInvB0`): the bytecode's share, the framework
    fingerprints, the forms;
  * `PartC`: the side loop, from `LInvB0` to its exit (instruction 843, `OInvB`);
  * `okB`, `finB`, `errB` (part D): the result's stores, the epilogue (`FInvB`) and the error paths (`BusBalT.XInv`).

  Each part's statement takes the epilogue's (`FInvB`) and the error paths' (`XInv` at `ErrPc`) continuations. Every
  join carries `TXB`: no ground challenge waiting and `NEXT` within the allowance so far. From the claims on, the
  values' length word (`sp + 0xa0`) is `3` (`ValLenW`, `verify_gkr_grand_products`' `ValLen`, for the side loop's
  `tree_values[side]`), the push layout's depth word (`sp + 0x150`) below `64` (`DepthW`) and the point's length
  (`PtLenW`), and the three bus layouts in the frame are the Model's of the entry's `Layout` (`LayM`: `eq_above`'s
  windows and `padding_weight`'s slices in the side loop). At the side loop's
  head the forms are six vectors of three empty `Form`s (`FormsInit`); at its exit and in the result, unless `Err`,
  six vectors of three Model forms, each reading only its table's `TABLE_WIDTHS[owner]` columns (`FormsOut`, what
  `table_sumcheck`'s `Shape.forms` asks of `walk`).

  ## Main definitions

  * `bbB`, `cA`, `cB`, `cS`, `CtxB`, `PreB`, `FormsOut`, `PostX`, `PostB`, `specB`
  * `RowsOk`, `TXB`, `ValLenW`, `DepthW`, `PtLenW`, `BLOne`, `BLM`, `LayM`, `PlOneW`, `PLW`, `LayM0`, `SideX`, `MemLen`,
    `FormsInit`, `ErrPc`, `C2InvB`, `LInvB0`,
    `OInvB`, `FInvB`
  * `PartA`, `PartB`, `PartC`, `OkStmt`, `FinStmt`, `ErrStmt`

  ## Main results

  * `c_vals`, `bbB_lt`
-/

import Rv64mc.Proof.Bus.BusBalT.Total
import Rv64mc.Proof.Layout.LayoutOkI
import Rv64mc.Proof.Transcript.TranscriptOkB
import Rv64mc.Proof.Field.ESumBlocksB
import Rv64mc.Spec.Bus.Repr
import Rv64mc.Proof.Bus.BusLayoutW

namespace Rv64mc.Proof.Bus.BusBalB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk LayoutOkI)
open Rv64mc.Proof.Bus.BusBalT (Ctx PreTB BcApart PostT Out EInv C2Inv LInv OInv FInv XInv)

/-! ## The budget -/

/-- The allowance to the bytecode's share (instruction 266). -/
def cA : Nat := 70000000
/-- The allowance of the bytecode's share and the forms (instructions 266 to 477). -/
def cB : Nat := 90000000
/-- The allowance of one side of the side loop. -/
def cS : Nat := 230000000

/-- **`verify_bus_balance`'s budget**: the parts' allowances, three sides. -/
def bbB : Nat := cA + cB + 3 * cS

theorem c_vals : cA = 70000000 ∧ cB = 90000000 ∧ cS = 230000000 ∧ bbB = 850000000 := ⟨rfl, rfl, rfl, rfl⟩

/-- **The budget is satisfiable**: below `2^30`. -/
theorem bbB_lt : bbB < 2 ^ 30 := by
  rw [c_vals.2.2.2]; norm_num

/-! ## The contract -/

/-- **Every `pull` and `count` block's `log_rows` at most the `push` depth**, the point's length (`point[..log_rows]`
    and `eq_above`'s windows on sides 1 and 2). True of `build_layout`'s value (`PC.buildLayoutRust_rowsOk`). -/
def RowsOk (l : Model.LayoutRust) : Prop :=
  ∀ b ∈ l.pull ++ l.count, b.logRows ≤ (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth

/-- The bytecode's address: the `Layout`'s word at `+ 0x90`. -/
abbrev bcA (regs : Reg → Word) (m : MachineState) : Word := m.getMem (regs .x11 + 144#64)

/-- **The entry's facts with no abort**, at the stack top `top`: the bytecode apart from the result and the
    transcript; no ground challenge waiting; the stream `Placed`; the `Layout` a Model layout `LayoutOkI`, `RowsOk`; the
    bytecode's blocks' positions `PosW` below `min(len, 2^14)` (`Bytecode::evaluate`'s); the heap holding `bbB`. -/
structure CtxB (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  bc : BcApart regs m
  gr : Ground m (regs .x12) false
  sp : StreamPlaced env m (regs .x12)
  lay : ∃ l bc, Spec.Bus.LayoutAt env m (regs .x11) l bc ∧ LayoutOkI l ∧ RowsOk l
  pos : Field.ESumBlocksB.PosW env m top (vecPtr m (bcA regs m)) 0 (vecLen m (bcA regs m)).toNat
    (min (m.getMem (bcA regs m + 24#64)).toNat (2 ^ 14))
  fit : (env.next m).toNat + bbB ≤ env.heapEnd.toNat

/-- **The precondition with no abort**: `PreTB` and `CtxB` at the entry's stack pointer. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreTB env regs m ∧ CtxB env (regs .x2) regs m

/-- `TABLE_WIDTHS[o]`. -/
abbrev wOf (o : Nat) : Nat := Model.tableWidthsRust.getD o 0

/-- **The forms at the `Vec<Vec<Form>>` header `a`**: six tables, each three Model forms reading only the table's
    first `TABLE_WIDTHS[owner]` columns. -/
def FormsOut (env : Env) (M : MachineState) (a : Word) : Prop :=
  (vecLen M a).toNat = 6 ∧ ∀ o, o < 6 → ∃ fs, Spec.Bus.FormsAt env M (vecPtr M a + BitVec.ofNat 64 (24 * o)) fs ∧
    fs.length = 3 ∧ ∀ f ∈ fs, FormIdxOk (wOf o) f

/-- **The postcondition's addition**: unless `sret` holds `Err`, no ground challenge waiting and the result's forms
    `FormsOut`. -/
def PostX (env : Env) (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    Ground m' (regs .x12) false ∧ FormsOut env m' (regs .x10 + 72#64)

/-- The postcondition with no abort: `BusBalT.PostT` and `PostX`. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PostX env regs m'

/-- **`verify_bus_balance` with no abort**: `PreB` to `PostB`, writing at most `BusBalT.Out`. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Out

/-! ## The join invariants -/

/-- **What every join carries**: no ground challenge waiting, `NEXT` within `c` of the entry's. -/
def TXB (env : Env) (regs : Reg → Word) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  Ground M (regs .x12) false ∧ (env.next M).toNat ≤ (env.next m).toNat + c

/-- The GKR values' length word (`sp + 0xa0`) is `3`. -/
def ValLenW (top : Word) (M : MachineState) : Prop := M.getMem (top + 18446744073709550624#64) = 3#64

/-- The push layout's depth word (`sp + 0x150`) is below `64`. -/
def DepthW (top : Word) (M : MachineState) : Prop := (M.getMem (top + 18446744073709550800#64)).toNat < 64

/-- The point's length word (`sp + 0xe8`) is the push layout's depth word. -/
def PtLenW (top : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550696#64) = M.getMem (top + 18446744073709550800#64)

/-- **One bus layout at `S`** in the frame: `bus_layout(fw, bs)`'s placements and depth (`BusLayoutW.PostF`'s). -/
def BLOne (M : MachineState) (S : Word) (fw : List Nat) (bs : List LeanVM.Protocol.Verifier.BusBlock) : Prop :=
  BusLayoutW.PlW M (vecPtr M S) (Model.busLayoutRust fw bs).framework ∧
    BusLayoutW.PlW M (vecPtr M (S + 24#64)) (Model.busLayoutRust fw bs).tables ∧
    M.getMem (S + 48#64) = BitVec.ofNat 64 (Model.busLayoutRust fw bs).depth

/-- **The three bus layouts** (`sp + 0x120`, `sp + 0x158`, `sp + 0x190`) of the Model layout `l`. -/
def BLM (top : Word) (l : Model.LayoutRust) (M : MachineState) : Prop :=
  BLOne M (top + 18446744073709550752#64) [0, l.logMemory, l.logBytecode] l.push ∧
    BLOne M (top + 18446744073709550808#64) [0, l.logMemory, l.logBytecode] l.pull ∧
    BLOne M (top + 18446744073709550864#64) [] l.count

/-- **The Model layout's facts a join carries**: some `l` the entry's `Layout` holds, `LayoutOkI`, its three bus
    layouts in the frame (`BLM`). -/
def LayM (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  ∃ l bc, Spec.Bus.LayoutAt env m (regs .x11) l bc ∧ LayoutOkI l ∧ RowsOk l ∧ BLM top l M

/-- One bus layout's placements' buffers (at `S`) ending at or below `W`. -/
def PlOneW (M : MachineState) (S : Word) (fw : List Nat) (bs : List LeanVM.Protocol.Verifier.BusBlock) (W : Nat) :
    Prop :=
  ((Model.busLayoutRust fw bs).framework.length = 0 ∨
      (vecPtr M S).toNat + 16 * (Model.busLayoutRust fw bs).framework.length ≤ W) ∧
    ((Model.busLayoutRust fw bs).tables.length = 0 ∨
      (vecPtr M (S + 24#64)).toNat + 16 * (Model.busLayoutRust fw bs).tables.length ≤ W)

/-- The three bus layouts' placements' buffers ending at or below `W`. -/
def PLW (top : Word) (l : Model.LayoutRust) (M : MachineState) (W : Nat) : Prop :=
  PlOneW M (top + 18446744073709550752#64) [0, l.logMemory, l.logBytecode] l.push W ∧
    PlOneW M (top + 18446744073709550808#64) [0, l.logMemory, l.logBytecode] l.pull W ∧
    PlOneW M (top + 18446744073709550864#64) [] l.count W

/-- **`LayM` at the side loop's head**: and some `W` below which the placements' buffers end, at or above which every
    piece of the forms (`FSep`) and the totals' buffer (`TotOk`, none pushed) lie, so the loop's writes miss the
    placements. -/
def LayM0 (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  ∃ l bc W, Spec.Bus.LayoutAt env m (regs .x11) l bc ∧ LayoutOkI l ∧ RowsOk l ∧ BLM top l M ∧
    PLW top l M W.toNat ∧
    BusBalT.FSep env W M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat ∧
    BusBalT.TotOk env top W M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat 0

/-- **The side records' lengths** (`S = sp + 0x2d8`, `80` bytes a side): side `j`'s framework fingerprints (`+ 16`)
    `3`, `3`, `0` (`dot(framework_selectors, shifted)`'s equal lengths) and its weights' length (`+ 56`) at least
    `16`, `16`, `1` (`side_weights[slot]`). -/
def SideX (top : Word) (M : MachineState) : Prop :=
  ∀ j, j < 3 → vecLen M (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j)) =
      BitVec.ofNat 64 (if j = 2 then 0 else 3) ∧
    (if j = 2 then 1 else 16) ≤ (M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j + 56))).toNat

/-- **`memory`'s length** (`next_scalars(2)`, its header at `sp + 0x1e0`) at least `2`: `closure#2`'s `LenOk`. -/
def MemLen (top : Word) (M : MachineState) : Prop := 2 ≤ (vecLen M (top + 18446744073709550944#64)).toNat

/-- **The forms at the side loop's head** (header at `sp + 0x298`): six vectors of three empty `Form`s. -/
def FormsInit (top : Word) (M : MachineState) : Prop :=
  (vecLen M (top + 18446744073709551128#64)).toNat = 6 ∧ ∀ o, o < 6 →
    (vecLen M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o))).toNat = 3 ∧ ∀ s, s < 3 →
      (vecLen M (vecPtr M (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * o)) +
        BitVec.ofNat 64 (24 * s))).toNat = 0

/-- The error paths' starts (`BusBalT.err_ok`'s). -/
def ErrPc (pc : Nat) : Prop :=
  pc = 122 ∨ pc = 130 ∨ pc = 132 ∨ pc = 298 ∨ pc = 306 ∨ pc = 316 ∨ pc = 548 ∨ pc = 704 ∨ pc = 1796 ∨ pc = 1800

/-- **At the bytecode's share** (instruction 266): `C2Inv`, `TXB` within `cA`, `ValLenW`, `DepthW`, `PtLenW`,
    `LayM`, `MemLen`. -/
def C2InvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  C2Inv env ret top regs m R M ∧ TXB env regs m cA M ∧ ValLenW top M ∧ DepthW top M ∧ PtLenW top M ∧
    LayM env top regs m M ∧ MemLen top M

/-- **At the side loop's head, side `0`** (instruction 477): `LInv 0`, `TXB` within `cA + cB`, `ValLenW`, `DepthW`,
    `PtLenW`, `LayM0`, `FormsInit`, `SideX`. -/
def LInvB0 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  LInv env ret top regs m 0 R M ∧ TXB env regs m (cA + cB) M ∧ ValLenW top M ∧ DepthW top M ∧ PtLenW top M ∧
    LayM0 env top regs m M ∧ FormsInit top M ∧ SideX top M

/-- **At the side loop's exit** (instruction 843): `OInv`, `TXB` within `bbB`, the forms (at `sp + 0x298`)
    `FormsOut`. -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  OInv env ret top regs m R M ∧ TXB env regs m bbB M ∧ FormsOut env M (top + 18446744073709551128#64)

/-- **At the epilogue** (instruction 69): `FInv` and, unless `Err`, `PostX`'s facts. -/
def FInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInv env ret top regs m R M ∧ PostX env regs M

/-! ## The parts' statements -/

/-- The run from `⟨i, pc⟩` under `I` reaches `Q`. -/
abbrev Cont (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (I : (Reg → Word) → MachineState → Prop) : Prop :=
  ∀ R M, I R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

/-- The error paths' continuations. -/
abbrev ErrCont (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ pc, ErrPc pc → Cont p i Q ret top rest pc (XInv env ret top regs m pc)

/-- **Part A**: from the prologue (pc 28, `EInv` and `TXB` within `0`: the prologue only stores into the frame) to
    `C2InvB` (pc 532). -/
def PartA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvB env ret top regs m) →
    ErrCont env p i Q ret top rest regs m → Cont p i Q ret top rest 532 (C2InvB env ret top regs m) →
    Cont p i Q ret top rest 28 (fun R M => EInv env ret top regs m R M ∧ TXB env regs m 0 M)

/-- **Part B**: from `C2InvB` (pc 532) to `LInvB0` (pc 954). -/
def PartB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvB env ret top regs m) →
    ErrCont env p i Q ret top rest regs m → Cont p i Q ret top rest 954 (LInvB0 env ret top regs m) →
    Cont p i Q ret top rest 532 (C2InvB env ret top regs m)

/-- **Part C, the side loop**: from `LInvB0` (pc 954) to `OInvB` (pc 1686). -/
def PartC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvB env ret top regs m) →
    ErrCont env p i Q ret top rest regs m → Cont p i Q ret top rest 1686 (OInvB env ret top regs m) →
    Cont p i Q ret top rest 954 (LInvB0 env ret top regs m)

/-- **Part D, the result's stores**: from `OInvB` (pc 1686) to `FInvB` (pc 138). -/
def OkStmt (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvB env ret top regs m) →
    Cont p i Q ret top rest 1686 (OInvB env ret top regs m)

/-- **Part D, the epilogue**: from `FInvB` (pc 138) to the return with `PostB`. -/
def FinStmt (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ r' m', HoldsT.post env (PostB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Cont p i Q ret top rest 138 (FInvB env ret top regs m)

/-- **Part D, the error paths**: from `XInv` at each `ErrPc` to `FInvB`. -/
def ErrStmt (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → Ctx env top regs m →
    Cont p i Q ret top rest 138 (FInvB env ret top regs m) → ErrCont env p i Q ret top rest regs m

end Rv64mc.Proof.Bus.BusBalB

/-- info: 'Rv64mc.Proof.Bus.BusBalB.bbB_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.bbB_lt
