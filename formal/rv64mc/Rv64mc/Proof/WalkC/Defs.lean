/-
  Rv64mc.Proof.WalkC.Defs

  `walk`'s (index 42) combined contract, functional and with no abort, and the joins and parts its proof shares,
  fixed before the parts are proved.

  **Why one contract.** `verify_stacked_opening`'s only functional contract (`VerifyStackedOpeningW.FnB`) is a no-abort
  contract: it asks `Fits svBudget`, which only the no-abort proof's joins carry (`WalkB.TB`, track P8's finding F1);
  so do `verify_bus_balance`'s and `table_sumcheck`'s contracts with the separations `S5` needs (`BusBalBS.FnTS`,
  `TableSumcheckBF.FnTF`, finding F2). Part statements in continuation form over different cuts do not compose, so
  the functional facts run over the no-abort cuts: each join is the no-abort proof's cut (`WalkB`'s, with its
  strengthenings `I14aB`, `I85Y`, `I129Y`, `I138X` to `I541X`, `I665X`, `I691X`) and track P8's functional fact `Fk`.

  **The contract** (`FnC`): from `WalkB.PreB` (which holds `WalkT.PreT`), `Execution.PreAl` and `WalkW.CtxF`, the run
  returns with `WalkT.PostT` and `Execution.PostC` (the result `Ok` exactly where `Model.verifyExecutionRust`
  succeeds), and never aborts. `specW_of` gives the windowed functional form.

  **The joins' additions to `Fk`.** At `I138C` and `I252C` the bus claims' points apart from the claims' buffer
  (`BusBalBS.SepAt` of `verify_bus_balance`'s `PostS`, then `SepQ` of the moved header), which `S4` turns into
  `S5`'s `Sep5` (`F285s`) with `table_sumcheck`'s `RowsFresh`. At `I691C`, `F691` without `B66`, which `I691X` and the
  entry's `CtxB` give.

  ## Main definitions

  * `PreC`, `FnC`, `PartC`, `SepQ`, `F691C`
  * the joins `I14C`, `I23C`, `I73C`, `I85C`, `I129C`, `I138C`, `I252C`, `I285C`, `I524C`, `I661C`, `I665C`,
    `I691C`, `I702C`, the exits `X201C`, `X236C`, `X192C`, `X712C`
  * the parts `S0C`, `S1C`, `P45C`, `S2C`, `P48C`, `P66C`, `S10C`, `E712C`, `E192C`, `E236C` (the parts between, over
    the stronger joins the proofs need, are stated in their modules: `P48S4`, `S524Defs`, `S8Defs`, `S9Defs`)

  ## Main results

  * `specW_of`, `postCW_of`
-/

import Rv64mc.Proof.WalkW.S5WDefs
import Rv64mc.Proof.WalkB.DefsY
import Rv64mc.Proof.WalkB.S0
import Rv64mc.Proof.WalkB.S9
import Rv64mc.Proof.Bus.BusBalBS.Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx PreT PostT Out I702 X201 X236 X192 X712)
open Rv64mc.Proof.WalkW (InvW CtxF PostF RunEq Rest Gh GhOk FrF RetW F23 F73 F85 F129 F138 F252 F285s F524 F541
  F661 F665 F702 kOpen stackClaims)
open Rv64mc.Proof.WalkB (CtxB PreB I14aB I23B I73B I85Y I129Y I138X I252X I285X I524X I541X I661B I665X I691X)
open Rv64mc.Spec.Walk.Execution (PreAl PostC)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)

/-! ## The contract -/

/-- **The combined precondition**: the no-abort one (with `WalkT.PreT`), the aligned partial one, `CtxF`. -/
def PreC (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreB env regs m ∧ PreAl env bc pi pf regs m ∧ CtxF bc

/-- **`walk` functionally and with no abort**, for every bytecode, public input and proof: `PreC` to `WalkT.PostT`
    and the two-sided `Execution.PostC`, writing at most `WalkT.Out`, no stopping set. -/
def FnC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc pi pf, HoldsT env p i need (PreC env bc pi pf) (PostF env bc pi pf) Out

/-- **The windowed partial form**, under `PreC`. -/
theorem specW_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnC env p i need) :
    ∀ bc pi pf, HoldsW env p i need (PreC env bc pi pf) (PostC bc pi pf) Out :=
  fun bc pi pf => (((h bc pi pf).mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim).holds_abort_code).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩) fun _ _ _ _ h => h

/-- **The two-sided windowed form** over `PreAl`, `PreT`, `CtxB` and `CtxF` (`VerifyExecution.specAlCWB`; a contract
    over `PreAl` alone would be false, since `PreAl` reads `bc.len` only modulo `2^64`). -/
theorem postCW_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnC env p i need)
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} :
    HoldsW env p i need
      (fun regs m => PreAl env bc pi pf regs m ∧ PreT env regs m ∧ CtxB env (regs .x2) regs m ∧ CtxF bc)
      (PostC bc pi pf) Out :=
  (specW_of h bc pi pf).mono (fun _ _ h => ⟨⟨⟨h.1.2.1, h.1.2.2.1⟩, h.1.1, h.1.2.2.2⟩, h.2⟩) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ h => h

/-! ## The parts -/

/-- **A combined part of `walk`**: `WalkT.Part` with no abort accepted, the entry's `CtxB`, `PreAl` and `CtxF`, its
    cuts `InvW`s. -/
def PartC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : InvW) (outs : List (Nat × InvW)) :
    Prop :=
  ∀ (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Ctx env top regs m → CtxB env top regs m → PreAl env bc pi pf regs m → CtxF bc →
    (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 (o.2 bc pi pf)) →
    Goes env p i Q ret top rest regs m pc (I bc pi pf)

/-! ## What the joins add to `Fk` -/

/-- **The first `n` column claims of the buffer `[q, q + 48 c)` have their points apart from it** (`BusBalBS.SepAt`
    over a pointer and a capacity rather than a header). -/
def SepQ (M : MachineState) (q c : Word) (n : Nat) : Prop :=
  ∀ j, j < n → Bus.BusBalBS.PtA M (q + BitVec.ofNat 64 (48 * j)) q c.toNat

/-- **`I691`'s functional fact** without `B66` (which `I691X` and the entry's `CtxB` give): the rest is
    `verify_stacked_opening` on the stack claims at the slice `s5`, `s6`. -/
def F691C (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ (g : Gh) (cs : List (Model.StackWeightRust × E)) (s : Model.SummaryRust) (tk : Model.TState),
    Rest env bc pi pf top M (kOpen g.root g.layout.stackLog g.rate.toNat cs s) tk ∧ GhOk bc g ∧ FrF env bc top M g ∧
      (∃ q rw rt cl, cs = stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) ∧ ClaimsAt env M (R .x21) cs ∧
      (R .x22).toNat = cs.length

/-! ## The joins -/

/-- Step 28, the prologue done: `I14aB` (no functional fact: the transcript does not exist yet). -/
def I14C : InvW := fun _ _ _ => I14aB
/-- Step 46: `I23B` with `F23`. -/
def I23C : InvW := fun bc pi pf env ret top regs m R M => I23B env ret top regs m R M ∧ F23 env bc pi pf top M
/-- Step 146: `I73B` with `F73`. -/
def I73C : InvW := fun bc pi pf env ret top regs m R M => I73B env ret top regs m R M ∧ F73 env bc pi pf top R M
/-- Step 170: `I85Y` with `F85`. -/
def I85C : InvW := fun bc pi pf env ret top regs m R M => I85Y env ret top regs m R M ∧ F85 env bc pi pf top R M
/-- Step 258: `I129Y` (with `s3 = -1`) with `F129`. -/
def I129C : InvW := fun bc pi pf env ret top regs m R M =>
  I129Y env ret top regs m R M ∧ F129 env bc pi pf top R M
/-- Step 276: `I138X` with `F138` and the result's claims' points apart from their buffer. -/
def I138C : InvW := fun bc pi pf env ret top regs m R M =>
  I138X env ret top regs m R M ∧ F138 env bc pi pf top R M ∧
    Bus.BusBalBS.SepAt M (WalkW.slot top) (vecLen M (WalkW.slot top)).toNat
/-- Step 504: `I252X` with `F252` and the claims' (capacity `s7`, pointer `sp + 0x90`, count `sp + 0x70`) points
    apart from their buffer. -/
def I252C : InvW := fun bc pi pf env ret top regs m R M =>
  I252X env ret top regs m R M ∧ F252 env bc pi pf top R M ∧
    SepQ M (M.getMem (top + 18446744073709550496#64)) (R .x23) (M.getMem (top + 18446744073709550464#64)).toNat
/-- Step 570: `I285X` with `F285s` of the claims' buffer (capacity `s7`, pointer `sp + 0x90`). -/
def I285C : InvW := fun bc pi pf env ret top regs m R M =>
  I285X env ret top regs m R M ∧ F285s env bc pi pf top M (R .x23) (M.getMem (top + 18446744073709550496#64))
/-- Step 1048: `I524X` with `F524`. -/
def I524C : InvW := fun bc pi pf env ret top regs m R M => I524X env ret top regs m R M ∧ F524 env bc pi pf top M
/-- Step 1322: `I661B` with `F661`. -/
def I661C : InvW := fun bc pi pf env ret top regs m R M => I661B env ret top regs m R M ∧ F661 env bc pi pf top M
/-- Step 1330: `I665X` with `F665`. -/
def I665C : InvW := fun bc pi pf env ret top regs m R M => I665X env ret top regs m R M ∧ F665 env bc pi pf top M
/-- Step 1382: `I691X` with `F691C`. -/
def I691C : InvW := fun bc pi pf env ret top regs m R M =>
  I691X env ret top regs m R M ∧ F691C env bc pi pf top R M
/-- Step 1404: `I702` with `F702`. -/
abbrev I702C : InvW := WalkW.I702W
/-- The exits: `WalkT`'s with `RetW`. -/
abbrev X201C : InvW := WalkW.X201W
/-- `X236` with `RetW`. -/
abbrev X236C : InvW := WalkW.X236W
/-- `X192` with `RetW`. -/
abbrev X192C : InvW := WalkW.X192W
/-- `X712` with `RetW`. -/
abbrev X712C : InvW := WalkW.X192W

/-- `S0C`: through `Transcript::new`. -/
def S0C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := PartC env p i need 28 I14C [(46, I23C)]
/-- `S1C`: the announced words, their checks, the rows' copy. -/
def S1C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 46 I23C [(146, I73C), (402, X201C)]
/-- `P45C`: `build_layout`. -/
def P45C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 146 I73C [(170, I85C), (402, X201C)]
/-- `S2C`: the `Layout` moved, `stack_log`'s check, the root, `read_ood`. -/
def S2C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 170 I85C [(258, I129C), (472, X236C)]
/-- `P48C`: `verify_bus_balance`. -/
def P48C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 258 I129C [(276, I138C), (472, X236C)]
/-- `P66C`: `verify_stacked_opening`. -/
def P66C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 1382 I691C [(1404, I702C), (1424, X712C)]
/-- `S10C`: `finish`, the `Summary` or an error stored. -/
def S10C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 1404 I702C [(1424, X712C)]
/-- `E712C`: the stack claims dropped, the result kept. -/
def E712C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 1424 X712C [(384, X192C)]
/-- `E192C`: the bus forms dropped, the result kept. -/
def E192C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 384 X192C [(472, X236C)]
/-- `E236C`: the `Layout` dropped, the result kept. -/
def E236C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 472 X236C [(402, X201C)]

end Rv64mc.Proof.WalkC
