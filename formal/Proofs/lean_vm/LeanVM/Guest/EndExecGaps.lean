/-
  LeanVM.Guest.EndExecGaps

  What the executor's completeness on the guest rests on (`ExecGaps`), every field proved by
  `EndExecFinal.lean`'s `execGaps`.
-/

module

public import LeanVM.Guest.EndExecDefs
public import LeanVM.Guest.Budget.ClosedDefs
public import LeanVM.Guest.Budget.DeployedBudget
public import LeanVM.Guest.B1.Pcs.Placed

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)
open LeanVM.Guest.Mode
open LeanVM.Prover.Exec
open scoped ENNReal

@[expose] public section

/-- **`verify_lean_pcs_statement` is complete on a raw statement's claims and openings**, at the
deployed instance (`B1.Pcs.PcsCompleteW`): what the guest's completeness takes of the leanPCS
verifier's functions. -/
abbrev PcsStatementComplete : Prop :=
  B1.Pcs.PcsCompleteW B2C.fs B2C.cert B1.Pcs.pcsHints B1.Pcs.pcsT B1.Pcs.pcsB

/-- **Every node within the budget has a reference run** (`Ref.Ok`): its run on the honest memory valid, within the
executor's `maxSteps` steps (`refRunExists`, `CoreMode/Fam/Ref.lean`). -/
def RefRunExists : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
      ∃ r : Ref, r.iv = iv ∧ r.s = s ∧ r.w = w ∧ r.Ok ∧ r.n ≤ maxSteps

/-- **What the executor's completeness on the guest rests on**, every field proved by `execGaps`
(`EndExecFinal.lean`), for the certificates `Ks` (`main`'s `Km`, their program `E0`), the other tracks' invariant `X` and the
prologue's states `Pro`, each read at a node's reference run `r` (`Ref.Ok`) and the executor's
tables `C` for its advice. `X` is read at the states where an instruction starts, before its hints;
a hint's obligation is at the state its predecessors at that pc reach. -/
structure ExecGaps (Ks : List Mode.Cert) (Km : Mode.Cert) (E0 : Mode.Env) (X Pro : Ref → St → Prop) : Prop where
  /-- Every function the run enters meets its frame interface (`FnSpec`: the core route's, its
  checks kernel-checked), its certificate tied to the others (`CoreMode.coreFacts`, `assemble`). -/
  certs : ModeCerts Ks Km E0
  /-- The children's loops, `main_loop3` and `main_loop4` complete by trees exact on the memory
  (the exactness track: `Budget.mainExactHyp_of_vs`). -/
  mainExact : Budget.MainExactHyp
  /-- Every node within the budget has a reference run (`RefRunExists`, proved by `refRunExists`). -/
  refRun : RefRunExists
  /-- Each allocation hint's needs once its inputs are written, after the pc's hints before it: a
  reservation at the bump pointer, below `maxCells`, of the size the tree allocates there (the
  allocation track: `YAlloc` in `X`, the compiler's reservation order). -/
  hintAlloc : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s, OnRun X r s → ∀ pre h post,
    (C.hints[s.pc]?).getD [] = pre ++ h :: post → ∀ s1, pre.foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → isAllocHint h = true → HintIn s1 h → HintOk C (refMem r.img) s1 h
  /-- Each witness hint pops the next entry of its stream, the reference's words at its
  destination, after the pc's hints before it (the hint bridge: the alignment's soundness pairing
  each ISA hint with its core atom on the instance's path, and the tree track's cursor,
  `TrackOk.witness_next`, in `X`). -/
  hintWitness : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s, OnRun X r s → ∀ pre h post,
    (C.hints[s.pc]?).getD [] = pre ++ h :: post → ∀ s1, pre.foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → isWitnessHint h = true → HintIn s1 h → HintOk C (refMem r.img) s1 h
  /-- Each computed hint's destination holds, on the reference, its formula of its inputs, at any
  state the pc's hints reach (the hint bridge with the tree's exactness, `Ref.Ok.tree`'s `ExactAt`). -/
  hintComputed : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s h, OnRun X r s →
    h ∈ (C.hints[s.pc]?).getD [] → isAllocHint h = false → isWitnessHint h = false → ∀ s1,
    Moves (refMem r.img) s s1 → HintIn s1 h → HintOk C (refMem r.img) s1 h
  /-- Each certificate's residuals hold of the reference at the state's frame (the residuals by
  family: `ResFam`'s obligations from the honest-child hypotheses, `WalkKnown`, `LoadsIn` and
  `BufsOk`). -/
  res : ∀ r, r.Ok → ResRef guestProgram r.img r.n Ks (X r)
  /-- Each function's termination facts at its entry, on the reference (from the loops' instances
  in the honest tree, through the frame-to-instance map in `X`). -/
  term : TermRef Ks X
  /-- After the pc's hints, a `DEREF`'s pointer and a taken `JUMP`'s frame are powers below
  `maxCells` on the reference, and a `KECCAK`'s input and writes are the reference's (`RefOk`, from
  the reference step, as `ref_mul` reads a `MUL`). -/
  ref : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op, OnRun X r s →
    C.ops[s.pc]? = some op → ∀ s1, ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 →
      Moves (refMem r.img) s s1 → RefOk (refMem r.img) s1 op
  /-- Each step, its hints and its instruction, the instruction moded, keeps `X` (the tree track
  along the reference run, `RefTrace`, and the allocation track). -/
  keepOp : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op s1 s', OnRun X r s →
    C.ops[s.pc]? = some op → ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → OpModed (refMem r.img) s1 op → runOp C s1 op = .ok s' →
      X r { s' with steps := s'.steps + 1 }
  /-- Each step, its hints and its instruction, keeps the cells the run touches within the
  reference's `2^κ` (the reference step reads every cell the instruction touches). -/
  usedOp : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op s1 s', OnRun X r s →
    C.ops[s.pc]? = some op → ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → runOp C s1 op = .ok s' → s'.mem.used ≤ 2 ^ r.κ
  /-- `__jump_tables`' straight-line `SET`s write the jump table and fall into `main`'s entry
  (the prologue). -/
  pro : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op, OnRun X r s → Pro r s →
    C.ops[s.pc]? = some op →
    StepOk C (refMem r.img) (fun s' ↦ Pro r s' ∨ StartMain Km E0 s') op ((C.hints[s.pc]?).getD []) s
  /-- `X` and the prologue at the executor's initial state. -/
  init : ∀ r, r.Ok → ∀ C m, Ctx.of guestProgram r.adv = .ok C → initMem r.adv r.input = .ok m →
    X r (initSt C r.adv m) ∧ Pro r (initSt C r.adv m)
  /-- `X` keeps the cells the run touches within the reference's `2^κ`. -/
  used : ∀ r, r.Ok → ∀ s, X r s → s.mem.used ≤ 2 ^ r.κ
  /-- Each frame of a function on the core route has an honest valuation, at each state of its
  run (the tree track's frame-to-instance map, `X`, and what the completeness check reads of the
  frame, `FrameHolds`). -/
  core : CoreHonAll Ks X
  /-- A placed `KECCAK`'s cells the frame walk does not know written hold zero past its value on
  the reference (the honest memory of a fresh slot). -/
  placed : PlacedZAll Ks X

end

end LeanVM.Guest.EndExec
