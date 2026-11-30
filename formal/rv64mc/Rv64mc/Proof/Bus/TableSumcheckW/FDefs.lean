/-
  Rv64mc.Proof.Bus.TableSumcheckW.FDefs

  The corrected functional contract of `table_sumcheck` (index 54, `FnTB`) and the join invariants its functional
  parts share.

  **Finding.** `Defs.FnT` (over `TableSumcheck.PreR`) is false of the binary: `PreR` states the heights
  (`UsizesAt`) and the forms' monomial indices (`FormsAt`, `TermIn`) as `BitVec.ofNat 64` of naturals, so a height or
  an index `≥ 2^64` is stored reduced mod `2^64`, while the mirror reads the natural. With a height `2^64` (word `0`)
  the code takes `n_rounds = 0` and `point[..0]`, the mirror `2^64` rounds and the whole point; with an index `2^64`
  (word `0`) `Form::evaluate` returns the row's first column where `formEvaluateRust` reads `0` past the row. Both
  runs return. `FnTB` adds the bound (`Bounds`): every height and every index below `2^64`, true at the one caller
  (`walk`: heights at most `30`, indices below a table's width).

  The parts are cut where `TableSumcheckT`'s are, carrying beside its invariants the mirror's values: the arguments
  `a : Arg`, the transcript at the current state (`TrF`), the claim's limbs at `sp + 8`, `sp` (`ClaimF`), and the
  whole run `a.G` as the rest of the run from there (`TableSumcheckW.Run`). The joins between the four groups of
  parts: `E29F` (after the prologue), `S203F` (the weights), `S312F`/`S481F` (the rows), `S349F`/`S427F` (a terminal
  pass's middle, `MidOkF`); every path ends in the epilogue (`ret_okF`) with `PostKF`.

  ## Main definitions

  * `Arg`, `Arg.G`, `Bounds`, `PreB`, `FnTB`, `specWB`, `PreA`, `PostKF`
  * `TrF`, `ClaimF`, `RowsF`, `wts`, `termRest`, `termTail`
  * `E29F`, `S203F`, `S312F`, `S481F`, `S349F`, `S427F`, `MidOkF`

  ## Main results

  * `ofTB`, `ret_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Defs
import Rv64mc.Proof.Bus.TableSumcheckW.Facts
import Rv64mc.Proof.Bus.TableSumcheckT.TC
import Rv64mc.Spec.Bus.BusR

namespace Rv64mc.Proof.Bus.TableSumcheckW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (PreT PostT Out tr Ctx BaseM PostK E29 S203 S312 S481 S349 S427 RowsT)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- `table_sumcheck`'s arguments as the mirror takes them, and the transcript's state at the entry. -/
structure Arg where
  tables : List Model.TableRust
  heights : List Nat
  forms : List (List Form)
  cps : List E
  fps : List E
  eqp : List E
  target : E
  t : Model.TState

/-- The mirror's whole run from the entry's state. -/
abbrev Arg.G (a : Arg) : Option (List (List E × List E) × Model.TState) :=
  TableSumcheckW.G a.tables a.heights a.forms a.cps a.fps a.eqp a.target a.t

/-- **The `usize`s the code reads as words are below `2^64`**: the heights, the forms' monomial indices. -/
def Bounds (heights : List Nat) (forms : List (List Form)) : Prop :=
  (∀ h ∈ heights, h < 2 ^ 64) ∧ ∀ fs ∈ forms, ∀ f ∈ fs, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < 2 ^ 64

/-- **The corrected functional precondition**: `PreF` and `Bounds`. -/
def PreB (env : Env) (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env tables heights forms cps fps eqp target t regs m ∧ Bounds heights forms

/-- **The corrected functional total contract of `table_sumcheck`.** -/
def FnTB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights forms cps fps eqp target t,
    HoldsT env p i need (PreB env tables heights forms cps fps eqp target t)
      (PostF env tables heights forms cps fps eqp target t) Out AbortStop

/-- **Its windowed partial contract.** -/
def specWB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights forms cps fps eqp target t,
    HoldsW env p i need (PreB env tables heights forms cps fps eqp target t)
      (PostF env tables heights forms cps fps eqp target t) Out

theorem ofTB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnTB env p i need) : specWB env p i need :=
  fun tables heights forms cps fps eqp target t => (h tables heights forms cps fps eqp target t).holds_abort_code

/-- The entry's functional facts, for `a`: `PreR` and `Bounds`. -/
def PreA (env : Env) (a : Arg) (regs : Reg → Word) (m : MachineState) : Prop :=
  TableSumcheck.PreR env a.tables a.heights a.forms a.cps a.fps a.eqp a.target a.t regs m ∧ Bounds a.heights a.forms

/-- What the run gives with values: `PostK` and the spec's `Post`. -/
def PostKF (env : Env) (a : Arg) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PostK env regs m r' m' ∧ TableSumcheck.Post env a.tables a.heights a.forms a.cps a.fps a.eqp a.target a.t regs m r' m'

/-! ### What the parts carry -/

/-- **The transcript at `tc`** in `M`, reading the entry's proof. -/
def TrF (env : Env) (a : Arg) (top : Word) (m M : MachineState) (tc : Model.TState) : Prop :=
  TranscriptAt env M (tr m top) tc ∧ tc.proof = a.t.proof

/-- **The claim `c`** (`sumcheck`'s) at `sp + 8` (its first limb) and `sp` (its second), `sp = top - 336`. -/
def ClaimF (top : Word) (M : MachineState) (c : E) : Prop :=
  M.getMem (top + 18446744073709551288#64) = (Model.limbs c).1 ∧
    M.getMem (top + 18446744073709551280#64) = (Model.limbs c).2

/-- **The rows `rs` at `RP`**: each 48 bytes, its point and its values `Vec<E>`s, live. -/
def RowsF (env : Env) (M : MachineState) (RP : Word) (rs : List (List E × List E)) : Prop :=
  ArrayAt Layouts.VecEVecE.byteSize (EvaluationsAt env) M RP rs

/-- The weights at the point `pt`. -/
abbrev wts (a : Arg) (pt : List E) : List E := Model.tableWeightsRust a.tables.length a.heights a.eqp pt

/-- The checked terminal against the claim, from the table `t` with the accumulator `acc` (`afterRows_run`'s checked
    arm). -/
def termRest (a : Arg) (ws : List E) (claim : E) (rs : List (List E × List E)) (tc : Model.TState) (t : Nat)
    (acc : E × Nat) : Option (List (List E × List E) × Model.TState) :=
  ((termsFrom a.cps a.fps ((zip4 a.tables rs a.forms ws).drop t) acc).map Prod.fst).bind fun term =>
    if term = claim then some (rs, tc) else none

/-- The pass `t`'s rest once its constraints' `dot` gave `s`: the forms' `dot`, the accumulator's update, then the
    passes from `t + 1`. -/
def termTail (a : Arg) (ws : List E) (claim : E) (rs : List (List E × List E)) (tc : Model.TState) (t : Nat)
    (acc : E × Nat) (s : E) : Option (List (List E × List E) × Model.TState) :=
  (Model.dotRust a.fps ((a.forms.getD t []).map fun f => Model.formEvaluateRust f (rs.getD t default).2)).bind
    fun v => termRest a ws claim rs tc (t + 1)
      (acc.1 + ws.getD t 0 * (s + v), acc.2 + (a.tables.getD t default).nConstraints)

/-! ### The join invariants -/

/-- **After the prologue** (instruction 29): `E29`, the transcript at the entry's state. -/
def E29F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  E29 env ret top regs m R M ∧ TrF env a top m M a.t

/-- **The weights computed** (instruction 203): `S203`; the point `pt` at `(P, N)`, its weights at `W` (the
    tables' count), the claim, the transcript at `tc`, and the run from there the rows' (`afterWeights`). -/
def S203F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S203 env ret top regs m P N W R M ∧ ∃ pt claim tc,
    a.G = (afterWeights a.tables a.heights a.forms a.cps a.fps claim pt (wts a pt)).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M P N (pt.map Model.limbs) ∧
    SliceArgs EListAt M W (regs .x12) ((wts a pt).map Model.limbs)

/-- **The rows collected, none** (instruction 312): `S312`; the rows `rs` (`n` of them) at `RP`, the weights, the
    claim, the transcript at `tc`, and the run from there `afterRows`. -/
def S312F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S312 env ret top regs m P N W RP n R M ∧ ∃ pt claim tc rs,
    a.G = (afterRows a.tables a.forms a.cps a.fps (wts a pt) claim rs).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M W (regs .x12) ((wts a pt).map Model.limbs) ∧
    rs.length = n ∧ RowsF env M RP rs

/-- **The rows collected** (instruction 481): `S481`, and as `S312F`. -/
def S481F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S481 env ret top regs m P N W RP n R M ∧ ∃ pt claim tc rs,
    a.G = (afterRows a.tables a.forms a.cps a.fps (wts a pt) claim rs).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M W (regs .x12) ((wts a pt).map Model.limbs) ∧
    rs.length = n ∧ RowsF env M RP rs

/-- **A terminal pass's start** (instruction 349), the table `t`: `S349`; checked, the run from there `termRest` at
    the accumulator `acc`: its first limb at `sp + 0x80`, its second at `sp + 0x88`, its cursor in `x20`; the
    weight's limbs at `sp + 0x78` and in `x23`; the table's `n_constraints` in `x21` and opcode in `x25`. -/
def S349F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S349 env ret top regs m W RP n Z t R M ∧ ∃ ws claim tc rs acc,
    tc.checked = true ∧ a.G = termRest a ws claim rs tc t acc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M W (regs .x12) (ws.map Model.limbs) ∧
    rs.length = n ∧ RowsF env M RP rs ∧
    (R .x20).toNat = acc.2 ∧ M.getMem (top + 18446744073709551408#64) = (Model.limbs acc.1).1 ∧
    M.getMem (top + 18446744073709551416#64) = (Model.limbs acc.1).2 ∧
    M.getMem (top + 18446744073709551400#64) = (Model.limbs (ws.getD t 0)).1 ∧ R .x23 = (Model.limbs (ws.getD t 0)).2 ∧
    (R .x21).toNat = (a.tables.getD t default).nConstraints ∧
    R .x25 = BitVec.ofNat 64 (a.tables.getD t default).opcode

/-- **A terminal pass's forms' values** (instruction 427), the table `t`: `S427`; checked, the run from there
    `termTail` at the accumulator `acc` and the constraints' `dot` `s` (its limbs in `x25`, `x26`); the values at `B`
    (the forms `t` evaluated on the row `t`'s values), the next cursor `acc.2 + n_constraints` in `x18`, the
    accumulator and the weight as at `S349F`. -/
def S427F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (B : Word) (c : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S427 env ret top regs m W RP n Z t B c R M ∧ ∃ ws claim tc rs acc s,
    tc.checked = true ∧ a.G = termTail a ws claim rs tc t acc s ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M W (regs .x12) (ws.map Model.limbs) ∧
    rs.length = n ∧ RowsF env M RP rs ∧
    R .x25 = (Model.limbs s).1 ∧ R .x26 = (Model.limbs s).2 ∧
    SliceArgs EListAt M B (BitVec.ofNat 64 c)
      (((a.forms.getD t []).map fun f => Model.formEvaluateRust f (rs.getD t default).2).map Model.limbs) ∧
    (R .x18).toNat = acc.2 + (a.tables.getD t default).nConstraints ∧
    M.getMem (top + 18446744073709551408#64) = (Model.limbs acc.1).1 ∧
    M.getMem (top + 18446744073709551416#64) = (Model.limbs acc.1).2 ∧
    M.getMem (top + 18446744073709551400#64) = (Model.limbs (ws.getD t 0)).1 ∧ R .x23 = (Model.limbs (ws.getD t 0)).2

/-- **A terminal pass's middle** (instructions 349 to 426): from `S349F` to `S427F`. -/
def MidOkF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) : Prop :=
  (∀ B c R M, S427F env a ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, S349F env a ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **The epilogue with values** (instruction 76): `TableSumcheckT.ret_ok` with the spec's `Post` at the memory the
    epilogue starts from (it only loads). -/
theorem ret_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hx2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → RowsT env m M (regs .x10)) ∧
      TableSumcheck.Post env a.tables a.heights a.forms a.cps a.fps a.eqp a.target a.t regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hRows, hPo⟩
  have hM := hB.1
  have hT := hB.2.1
  have hP := hB.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hPo' := PLift.up hPo
  clear hPo
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  refine ⟨?_, hM_1, hM_3, ⟨⟨by rw [hx2]; exact hT, by rw [hx2]; exact hP, hRows⟩, hPo'.down⟩⟩
  rv_closeT

end Rv64mc.Proof.Bus.TableSumcheckW

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.ret_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.ret_okF
