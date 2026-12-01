/-
  Rv64mc.Proof.WalkW.Defs

  What `walk`'s (index 42) functional proof shares, fixed before its parts: its contract, the functional facts each
  join carries beside `WalkT`'s cut, and the parts' statements.

  **The contract** (`FnT`): from `WalkT.PreT`, `Execution.PreAl` (the arguments' values, the proof's leaves aligned)
  and the bytecode's length below `2^64` (`CtxF`, which `verify_bus_balance`'s corrected contract `BusBalW.FnTB`
  asks, `BcBound`; `main` owes it from `Bytecode::new`, `Model.newRust_length`), the run returns with `WalkT.PostT`
  and `Execution.PostC` (the result `Ok` exactly where `Model.verifyExecutionRust` succeeds), or ends with `a0 = 2`.
  `specW`, its windowed partial form, follows (`ofT`), and gives the windowed form over `PreAl`, `PreT` and `CtxF`
  (`postCW_of`).

  **The joins.** Each cut `Ik` of `WalkT/Cuts.lean` gets a functional fact `Fk` (the join `IkW` is `Ik ∧ Fk`):
  the rest of the run from the transcript at hand (`Rest`, `Model.lean`'s continuation for that cut) succeeds exactly
  where the whole run from `t0` does, with the transcript at `tr top` the Model's, and the values the continuation
  reads where the binary keeps them. The ghosts known from `read_ood` on are a `Gh` (the layout, the announced rows,
  the rate, the stack's root, the out-of-domain point and value) with the facts the Model gives of them (`GhOk`). The
  exits carry `RetW`: the result's tag is `Ok` exactly where the whole run succeeds; every error exit has stored the
  `Err` tag where the rest of the run fails, and `S10` stores `Ok` where `finish` succeeds.

  Where the binary keeps the ghosts: the `Layout` at `sp + 0x200` (`lay`, `BuiltLayoutAt`); the root at `sp + 0x380`
  (`rootA`); until `verify_bus_balance` returns, the rate in `s2`, the out-of-domain point in `s5` (pointer), `s4`
  (length), its value's limbs in `s11`, `s9` (`FrR`); from `S3` on, the rate at `sp + 0x68`, the point at `sp + 0x58`,
  `sp + 0x60`, the value's limbs at `sp + 0x48`, `sp + 0x40` (`FrF`).

  **At `verify_stacked_opening`** (`I691W`) the join also carries what its functional contract
  (`VerifyStackedOpeningW.FnB`) asks beyond the values (`B66`: the stream `Placed`, the claims fitting the stack, the
  heap holding `svBudget`, the claims `Placed`), the no-abort facts `walk`'s no-abort proof (track B3d) carries at its
  `I691B`.

  ## Main definitions

  * `CtxF`, `PreF`, `PostF`, `FnT`, `specW`, `InvW`, `PartW`, `RunEq`, `Rest`, `RetW`, `Gh`, `GhOk`, `BusOk`, `FrR`,
    `FrF`, `CCs`, `B66`
  * the functional facts `F23` to `F702` and joins `I23W` to `I702W`, `X201W`, `X236W`, `X192W`, `X712W`
  * the parts `S0W` to `S10W`, `P45W`, `P48W`, `P66W`, `E712W`, `E192W`, `E236W`

  ## Main results

  * `ofT`, `postCW_of`, `RunEq.bind_some`, `RunEq.bind_none`, `RetW.of_err`, `RetW.of_ok`, `postC_of_retW`
-/

import Rv64mc.Proof.WalkT.S0
import Rv64mc.Proof.WalkT.CutsA
import Rv64mc.Proof.WalkW.Model
import Rv64mc.Spec.Walk.ExecutionC
import Rv64mc.Spec.Layout.BuildLayout
import Rv64mc.Spec.Bus.TableSumcheck
import Rv64mc.Spec.Keccak.VerifyKeccak
import Rv64mc.Spec.Whir.StackedOpening
import Rv64mc.Proof.Whir.VerifyStackedOpeningB.Defs
import Rv64mc.Proof.Transcript.TranscriptOkB

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Spec.Walk (ResultOkAt)
open Rv64mc.Spec.Walk.Execution (PreAl PostC)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Spec.Bus (ColumnClaimAt FormsAt ResultBusResultAt ResultEvaluationsAt EvaluationsAt)
open Rv64mc.Spec.Bus.TableSumcheck (ESlice)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Proof.Runtime.WinB (Placed)

/-! ## The contract -/

/-- **What `walk` owes beyond its two contracts' preconditions**: the bytecode's length below `2^64`. -/
def CtxF (bc : Model.BytecodeRust) : Prop := bc.len < 2 ^ 64

/-- **The functional precondition**: the total one, the aligned partial one, `CtxF`. -/
def PreF (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ PreAl env bc pi pf regs m ∧ CtxF bc

/-- **The functional postcondition**: the total one and the two-sided one. -/
def PostF (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PostC bc pi pf regs m r' m'

/-- **`walk`'s functional total contract**, for every bytecode, public input and proof. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc pi pf, HoldsT env p i need (PreF env bc pi pf) (PostF env bc pi pf) Out AbortStop

/-- **Its windowed partial form.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc pi pf, HoldsW env p i need (PreF env bc pi pf) (PostC bc pi pf) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun bc pi pf => ((h bc pi pf).holds_abort_code).mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩)
    fun _ _ _ _ h => h

/-- **`specW` over `PreAl`, `PreT` and `CtxF`** to `PostC`, windowed (not `PreAl` alone, which reads `bc.len` only
    modulo `2^64`). -/
theorem postCW_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specW env p i need)
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} :
    HoldsW env p i need (fun regs m => PreAl env bc pi pf regs m ∧ PreT env regs m ∧ CtxF bc) (PostC bc pi pf)
      Out :=
  (h bc pi pf).mono (fun _ _ h => ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, h.2⟩) (fun _ _ _ _ _ h => h) fun _ _ _ _ h => h

/-! ## The functional parts -/

/-- A functional cut's state predicate: a cut of `WalkT` for every bytecode, public input and proof. -/
abbrev InvW := Model.BytecodeRust → List (BitVec 8) → Proof → Inv

/-- **A functional part of `walk`**: `WalkT.Part` with the entry's `PreAl` and `CtxF`, its cuts `InvW`s. -/
def PartW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : InvW) (outs : List (Nat × InvW)) :
    Prop :=
  ∀ (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Ctx env top regs m → PreAl env bc pi pf regs m → CtxF bc →
    (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 (o.2 bc pi pf)) →
    Goes env p i Q ret top rest regs m pc (I bc pi pf)

/-! ## What the joins carry -/

/-- **The rest of the run is `k` from `tk`**: it succeeds exactly where the whole run from `t0` does. -/
def RunEq (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (k : Model.TM Model.SummaryRust)
    (tk : Model.TState) : Prop :=
  ((kAnn bc pi).run (t0 bc pi pf)).isSome = (k.run tk).isSome

/-- **`RunEq`, the transcript at `tr top` `tk`.** -/
def Rest (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (M : MachineState)
    (k : Model.TM Model.SummaryRust) (tk : Model.TState) : Prop :=
  RunEq bc pi pf k tk ∧ TranscriptAt env M (tr top) tk

theorem RunEq.bind_some {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {α : Type}
    {x : Model.TM α} {f : α → Model.TM Model.SummaryRust} {tk t' : Model.TState} {a : α}
    (h : RunEq bc pi pf (x >>= f) tk) (hx : x.run tk = some (a, t')) : RunEq bc pi pf (f a) t' := by
  unfold RunEq at h ⊢
  rw [h, run_bind_some hx]

theorem RunEq.bind_none {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {α : Type}
    {x : Model.TM α} {f : α → Model.TM Model.SummaryRust} {tk : Model.TState}
    (h : RunEq bc pi pf (x >>= f) tk) (hx : x.run tk = none) :
    ((kAnn bc pi).run (t0 bc pi pf)).isSome = false := by
  unfold RunEq at h
  rw [h, run_bind_none hx]
  rfl

/-- **At an exit**: the result is `Ok` exactly where the whole run succeeds. -/
def RetW (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (regs : Reg → Word) (M : MachineState) :
    Prop :=
  ResultOkAt M (regs .x10) ↔ ((kAnn bc pi).run (t0 bc pi pf)).isSome = true

theorem RetW.of_err {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false)
    (ht : M.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultSummary.tagOffset) =
      BitVec.ofNat 64 Layouts.ResultSummary.Err.tag) : RetW bc pi pf regs M := by
  unfold RetW ResultOkAt
  rw [h, ht]
  simp

theorem RetW.of_ok {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = true) (ht : ResultOkAt M (regs .x10)) :
    RetW bc pi pf regs M :=
  ⟨fun _ => h, fun _ => ht⟩

/-- **`PostC` from `RetW`**, the run whole from `t0`. -/
theorem postC_of_retW {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {m : MachineState} {r' : Reg → Word} {M : MachineState} (h : RetW bc pi pf regs M) :
    PostC bc pi pf regs m r' M := by
  unfold PostC
  rw [verifyExecution_isSome]
  exact h

/-- The values known from `read_ood` on. -/
structure Gh where
  /-- The `Layout`. -/
  layout : Model.LayoutRust
  /-- The announced table rows. -/
  rows : List (BitVec 64)
  /-- `log_inv_rate`. -/
  rate : BitVec 64
  /-- The stack's root. -/
  root : List (BitVec 8)
  /-- The out-of-domain point. -/
  oodPoint : List E
  /-- The out-of-domain value. -/
  oodValue : E

/-- **What the Model gives of the ghosts**: the layout `build_layout`'s, `stack_log` and the rate checked, the
    out-of-domain point of `stack_log` elements. -/
def GhOk (bc : Model.BytecodeRust) (g : Gh) : Prop :=
  (∃ lm, Model.buildLayoutRust bc.len lm g.rows = some g.layout) ∧ 16 ≤ g.layout.stackLog ∧
    g.layout.stackLog ≤ 30 ∧ 1 ≤ g.rate.toNat ∧ g.rate.toNat ≤ 4 ∧ g.oodPoint.length = g.layout.stackLog

/-- `verify_bus_balance`'s mirror returned `bus` from some transcript. -/
def BusOk (layout : Model.LayoutRust) (bc : Model.BytecodeRust) (bus : Model.BusResultRust) : Prop :=
  ∃ t t', (Model.verifyBusBalanceRust layout bc).run t = some (bus, t')

/-- The `Layout`'s address, `sp + 0x200`. -/
abbrev lay (top : Word) : Word := top + 18446744073709550864#64

/-- The callees' result slot, `sp + 0x2c0`. -/
abbrev slot (top : Word) : Word := top + 18446744073709551056#64

/-- The stack's root, `sp + 0x380`. -/
abbrev rootA (top : Word) : Word := top + 18446744073709551248#64

/-- The stack claims' header, `sp + 0x458`. -/
abbrev sclA (top : Word) : Word := top + 18446744073709551464#64

/-- **The ghosts until `verify_bus_balance` returns**: the `Layout` at `lay`, the root, the rate in `s2`, the
    out-of-domain point (pointer `s5`, length `s4`) and its value's limbs (`s11`, `s9`). -/
def FrR (env : Env) (bc : Model.BytecodeRust) (top : Word) (R : Reg → Word) (M : MachineState) (g : Gh) : Prop :=
  BuiltLayoutAt env M (lay top) g.layout bc ∧ DigestAt M (rootA top) g.root ∧ R .x18 = g.rate ∧
    ESlice env M (R .x21) (R .x20) g.oodPoint ∧ R .x27 = (Model.limbs g.oodValue).1 ∧
    R .x25 = (Model.limbs g.oodValue).2

/-- **The ghosts from `S3` on**: the `Layout`, the root, the rate at `sp + 0x68`, the out-of-domain point (pointer
    `sp + 0x58`, length `sp + 0x60`), its value's limbs at `sp + 0x48`, `sp + 0x40`. -/
def FrF (env : Env) (bc : Model.BytecodeRust) (top : Word) (M : MachineState) (g : Gh) : Prop :=
  BuiltLayoutAt env M (lay top) g.layout bc ∧ DigestAt M (rootA top) g.root ∧
    M.getMem (top + 18446744073709550456#64) = g.rate ∧
    ESlice env M (M.getMem (top + 18446744073709550440#64)) (M.getMem (top + 18446744073709550448#64)) g.oodPoint ∧
    M.getMem (top + 18446744073709550424#64) = (Model.limbs g.oodValue).1 ∧
    M.getMem (top + 18446744073709550416#64) = (Model.limbs g.oodValue).2

/-- **Column claims `cs` from `q`, `n` of them**, each `ColumnClaimAt`, the array live. -/
def CCs (env : Env) (M : MachineState) (q n : Word) (cs : List ColumnClaim) : Prop :=
  SliceArgs (ArrayAt Layouts.ColumnClaim.byteSize (ColumnClaimAt env)) M q n cs ∧
    env.Live M q (Layouts.ColumnClaim.byteSize * cs.length)

/-- **What `verify_stacked_opening`'s functional contract asks beyond the values** at `I691` (`VerifyStackedOpeningB
    .PreB` at the call's registers: the claims' slice `s5`, `s6`, `stack_log`, the rate): the stream `Placed`, the
    claims fitting a point of `stack_log` variables, the heap holding `svBudget`, the claims `Placed`. -/
def B66 (env : Env) (top : Word) (R : Reg → Word) (M : MachineState) (g : Gh) : Prop :=
  Transcript.TranscriptOkB.StreamPlaced env M (tr top) ∧
    ((R .x22).toNat ≤ 512 → Whir.StackClaimsOkB.StackClaimsOk g.layout.stackLog (R .x21) (R .x22).toNat M) ∧
    (∀ regs' : Reg → Word, regs' .x15 = R .x22 → regs' .x12 = BitVec.ofNat 64 g.layout.stackLog →
      regs' .x13 = g.rate → Fits env Whir.VerifyStackedOpeningB.svBudget regs' M) ∧
    ((R .x22).toNat = 0 ∨ Placed env M (R .x21) (80 * (R .x22).toNat))

/-! ## The functional facts at the cuts -/

section Facts

variable (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (R : Reg → Word)
  (M : MachineState)

/-- `I23`: the run from `t0` whole. -/
def F23 : Prop := Rest env bc pi pf top M (kAnn bc pi) (t0 bc pi pf)

/-- `I73`: the checks passed; `build_layout`'s arguments: `log_memory` in `s4`, the six rows from `s1` (allocated),
    the rate in `s2`. -/
def F73 : Prop :=
  ∃ (lm : BitVec 64) (rows : List (BitVec 64)) (rate : BitVec 64) (tk : Model.TState),
    Rest env bc pi pf top M (kBuild bc pi lm rows rate) tk ∧ R .x20 = lm ∧ rows.length = 6 ∧ WordsAt M (R .x9) rows ∧
      env.Live M (R .x9) 48 ∧ R .x18 = rate

/-- `I85`: `build_layout` returned `Ok(layout)` at `slot`, from the six announced rows. -/
def F85 : Prop :=
  ∃ (layout : Model.LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64) (tk : Model.TState),
    Rest env bc pi pf top M (kLay bc pi layout rows rate) tk ∧ R .x18 = rate ∧
      BuiltLayoutAt env M (slot top) layout bc ∧ (∃ lm, Model.buildLayoutRust bc.len lm rows = some layout) ∧
      rows.length = 6

/-- `I129`: the root read, `read_ood` returned. -/
def F129 : Prop :=
  ∃ (g : Gh) (tk : Model.TState),
    Rest env bc pi pf top M (kBus bc pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue) tk ∧ GhOk bc g ∧
      FrR env bc top R M g

/-- `I138`: `verify_bus_balance` returned `Ok(bus)` at `slot`. -/
def F138 : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (tk : Model.TState),
    Rest env bc pi pf top M (kTab pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus) tk ∧ GhOk bc g ∧
      FrR env bc top R M g ∧ BusOk g.layout bc bus ∧ ResultBusResultAt env M (slot top) (some bus)

/-- `I252`: `xi`'s powers at `sp + 0x3b0`; the bus result's claims (pointer `sp + 0x90`, count `sp + 0x70`), point
    (`s2`, `sp + 0x88`), totals (`s9`, `s10`) and forms (`sp + 0x78`, `sp + 0x80`). -/
def F252 : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (xiPowers : List E) (tk : Model.TState),
    Rest env bc pi pf top M (kDot pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus xiPowers) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧ BusOk g.layout bc bus ∧
      Spec.Bus.EVecAt env M (top + 18446744073709551296#64) xiPowers ∧
      CCs env M (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) bus.claims ∧
      ESlice env M (R .x18) (M.getMem (top + 18446744073709550488#64)) bus.point ∧
      ESlice env M (R .x25) (R .x26) bus.totals ∧
      SliceArgs (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M (M.getMem (top + 18446744073709550472#64))
        (M.getMem (top + 18446744073709550480#64)) bus.forms ∧
      env.Live M (M.getMem (top + 18446744073709550472#64)) (Layouts.Vec.byteSize * bus.forms.length)

/-- `I285`: `table_sumcheck` returned at `slot`, its post's match on the mirror from `tk` (the transcript before
    the call); the claims as in `I252`. -/
def F285 : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (xiPowers : List E) (target : E) (tk : Model.TState),
    RunEq bc pi pf (kTS pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus xiPowers target) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧ BusOk g.layout bc bus ∧
      CCs env M (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) bus.claims ∧
      let nC := (g.layout.tables.map Model.TableRust.nConstraints).sum
      match (Model.tableSumcheckRust g.layout.tables g.layout.tableLogHeights bus.forms (xiPowers.take nC)
          (xiPowers.drop nC) bus.point target).run tk with
      | some (evs, t') => ResultEvaluationsAt env M (slot top) (some evs) ∧ TranscriptAt env M (tr top) t'
      | none => ResultEvaluationsAt env M (slot top) none

/-- `I524`: the column claims (header `sp + 0x3c8`: capacity, pointer, length) the bus's, the tables' and the public
    input's; the rows (pointer `sp + 0x30`, count `sp + 0x28`) the tables' evaluations. -/
def F524 : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (claims : List ColumnClaim) (evs : List (List E × List E))
    (tk : Model.TState),
    Rest env bc pi pf top M (kKec g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus claims evs) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧
      CCs env M (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64)) claims ∧
      SliceArgs (ArrayAt Layouts.VecEVecE.byteSize (EvaluationsAt env)) M (M.getMem (top + 18446744073709550400#64))
        (M.getMem (top + 18446744073709550392#64)) evs

/-- `I541`: `verify_keccak` returned `Ok(openings)` at `slot`; the stream's position before it `ks`. -/
def F541 : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (claims : List ColumnClaim) (openings : Model.KeccakOpenings) (ks : ℕ)
    (tk : Model.TState),
    Rest env bc pi pf top M (Model.TM.streamPosition >>= fun ke =>
      kRing g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus claims openings ks ke) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧
      CCs env M (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64)) claims ∧
      OpeningsAt env M (slot top) openings

/-- `I661`: the stack claims at `sclA` the placed ring claim alone; the iterator over the column claims `cl` (from
    `q`, `n` of them, `WalkT.I661`'s); the rest is `verify_stacked_opening` on `stackClaims`. -/
def F661 : Prop :=
  ∃ (g : Gh) (q : Model.PlacementRust) (rw : Model.RingWeightRust) (rt : E) (cl : List ColumnClaim)
    (s : Model.SummaryRust) (tk : Model.TState),
    Rest env bc pi pf top M
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧ ClaimsAt env M (vecPtr M (sclA top)) [(.placedRing q rw, rt)] ∧
      ∃ n : Word, CCs env M (M.getMem (slot top)) n cl

/-- `I665`: the stack claims at `sclA` the ring claim and each column claim's on the stack. -/
def F665 : Prop :=
  ∃ (g : Gh) (q : Model.PlacementRust) (rw : Model.RingWeightRust) (rt : E) (cl : List ColumnClaim)
    (s : Model.SummaryRust) (tk : Model.TState),
    Rest env bc pi pf top M
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧
      ClaimsAt env M (vecPtr M (sclA top)) ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)) ∧
      (vecLen M (sclA top)).toNat = 1 + (cl.filterMap (Model.onStackRust g.layout)).length

/-- `I691`: the stack claims' slice (`s5`, `s6`) `stackClaims`, and `B66`. -/
def F691 : Prop :=
  ∃ (g : Gh) (cs : List (Model.StackWeightRust × E)) (s : Model.SummaryRust) (tk : Model.TState),
    Rest env bc pi pf top M (kOpen g.root g.layout.stackLog g.rate.toNat cs s) tk ∧ GhOk bc g ∧ FrF env bc top M g ∧
      (∃ q rw rt cl, cs = stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) ∧ ClaimsAt env M (R .x21) cs ∧
      (R .x22).toNat = cs.length ∧ B66 env top R M g

/-- `I702`: `verify_stacked_opening` returned `Ok`; the rest is `finish`. -/
def F702 : Prop := ∃ (s : Model.SummaryRust) (tk : Model.TState), Rest env bc pi pf top M (kFin s) tk

end Facts

/-! ## The joins -/

/-- `I23` with `F23`. -/
def I23W : InvW := fun bc pi pf env ret top regs m R M => I23 env ret top regs m R M ∧ F23 env bc pi pf top M
/-- `I73` with `F73`. -/
def I73W : InvW := fun bc pi pf env ret top regs m R M => I73 env ret top regs m R M ∧ F73 env bc pi pf top R M
/-- `I85` with `F85`. -/
def I85W : InvW := fun bc pi pf env ret top regs m R M => I85 env ret top regs m R M ∧ F85 env bc pi pf top R M
/-- `I129a` (`I129`, `s3 = -1`, which the code compares `verify_bus_balance`'s tag with) with `F129`. -/
def I129W : InvW := fun bc pi pf env ret top regs m R M => I129a env ret top regs m R M ∧ F129 env bc pi pf top R M
/-- `I138` with `F138`. -/
def I138W : InvW := fun bc pi pf env ret top regs m R M => I138 env ret top regs m R M ∧ F138 env bc pi pf top R M
/-- `I252` with `F252`. -/
def I252W : InvW := fun bc pi pf env ret top regs m R M => I252 env ret top regs m R M ∧ F252 env bc pi pf top R M
/-- `I285` with `F285`. -/
def I285W : InvW := fun bc pi pf env ret top regs m R M => I285 env ret top regs m R M ∧ F285 env bc pi pf top M
/-- `I524` with `F524`. -/
def I524W : InvW := fun bc pi pf env ret top regs m R M => I524 env ret top regs m R M ∧ F524 env bc pi pf top M
/-- `I541` with `F541`. -/
def I541W : InvW := fun bc pi pf env ret top regs m R M => I541 env ret top regs m R M ∧ F541 env bc pi pf top M
/-- `I661` with `F661`. -/
def I661W : InvW := fun bc pi pf env ret top regs m R M => I661 env ret top regs m R M ∧ F661 env bc pi pf top M
/-- `I665` with `F665`. -/
def I665W : InvW := fun bc pi pf env ret top regs m R M => I665 env ret top regs m R M ∧ F665 env bc pi pf top M
/-- `I691` with `F691`. -/
def I691W : InvW := fun bc pi pf env ret top regs m R M => I691 env ret top regs m R M ∧ F691 env bc pi pf top R M
/-- `I702` with `F702`. -/
def I702W : InvW := fun bc pi pf env ret top regs m R M => I702 env ret top regs m R M ∧ F702 env bc pi pf top M
/-- `X201` with `RetW`. -/
def X201W : InvW := fun bc pi pf env ret top regs m R M => X201 env ret top regs m R M ∧ RetW bc pi pf regs M
/-- `X236` with `RetW`. -/
def X236W : InvW := fun bc pi pf env ret top regs m R M => X236 env ret top regs m R M ∧ RetW bc pi pf regs M
/-- `X192` with `RetW`. -/
def X192W : InvW := fun bc pi pf env ret top regs m R M => X192 env ret top regs m R M ∧ RetW bc pi pf regs M
/-- `X712` with `RetW`. -/
def X712W : InvW := X192W

/-! ## The parts -/

/-- `S0W`: from `I14a` (the memory at or above `top` the entry's, where `PreAl`'s objects are read), through
    `Transcript::new`, the transcript `t0`. -/
def S0W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 28 (fun _ _ _ => I14a) [(46, I23W)]
/-- `S1W`: the announced words and their checks. -/
def S1W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 46 I23W [(146, I73W), (402, X201W)]
/-- `P45W`: `build_layout`. -/
def P45W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 146 I73W [(170, I85W), (402, X201W)]
/-- `S2W`: `stack_log`'s check, the root, `read_ood`. -/
def S2W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 170 I85W [(258, I129W), (472, X236W)]
/-- `P48W`: `verify_bus_balance`. -/
def P48W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 258 I129W [(276, I138W), (472, X236W)]
/-- `S3W`: the grind, `xi`, `powers`. -/
def S3W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 276 I138W [(504, I252W), (384, X192W)]
/-- `S4W`: `dot`, `table_sumcheck`. -/
def S4W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 504 I252W [(570, I285W), (384, X192W)]
/-- `S5W`: the column claims, the public input's claims. -/
def S5W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 570 I285W [(1048, I524W), (384, X192W)]
/-- `S6W`: `verify_keccak`. -/
def S6W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 1048 I524W [(1082, I541W), (384, X192W)]
/-- `S7W`: the outputs' claim, `ring_switch`, the placed ring claim. -/
def S7W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 1082 I541W [(1322, I661W), (384, X192W)]
/-- `S8W`: `extend_desugared`. -/
def S8W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 1322 I661W [(1330, I665W), (384, X192W)]
/-- `S9W`: the out-of-domain claim pushed. -/
def S9W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 1330 I665W [(1382, I691W), (384, X192W)]
/-- `P66W`: `verify_stacked_opening`. -/
def P66W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 1382 I691W [(1404, I702W), (1424, X712W)]
/-- `S10W`: `finish`, the `Summary` or an error stored. -/
def S10W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 1404 I702W [(1424, X712W)]
/-- `E712W`: the stack claims dropped, the result kept. -/
def E712W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 1424 X712W [(384, X192W)]
/-- `E192W`: the bus forms dropped, the result kept. -/
def E192W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 384 X192W [(472, X236W)]
/-- `E236W`: the `Layout` dropped, the result kept. -/
def E236W (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 472 X236W [(402, X201W)]

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.ofT
