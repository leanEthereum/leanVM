/-
  LeanVM.Guest.CoreMode.Fam.ResGaps

  `ExecGaps` assembled from its parts, the residuals at the honest frames and the termination facts
  at the entered instances (`Res.lean`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.Res
public import LeanVM.Guest.EndExecGaps
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B2C (idxOf entryOf FrameHolds plumbOf fsN fn_of_idx)
open LeanVM.Guest.Bridge (FnAl ProgAl AtPc Ent entOf alOf)
open LeanVM.Prover.Exec

@[expose] public section

/-! ## The assembly -/

/-- **`ExecGaps` with the residuals at the honest frames and the termination facts at the entered
instances**: `ResTop` for `res` and `TermNode` for the termination facts. -/
theorem ExecGaps.ofR {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {A : FnId → FnAl}
    {Y : Ref → St → Prop}
    (certs : ModeCerts Ks Km E0) (main : MainOk Km E0) (mainExact : Budget.MainExactHyp)
    (refRun : RefRunExists)
    (hintAlloc : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s, OnRun (XOf Y) r s → ∀ pre h post,
      (C.hints[s.pc]?).getD [] = pre ++ h :: post → ∀ s1, pre.foldlM (runHint C) s = .ok s1 →
      Moves (refMem r.img) s s1 → isAllocHint h = true → HintIn s1 h → HintTok s1 h → HintOk C (refMem r.img) s1 h)
    (hintWitness : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s, OnRun (XOf Y) r s → ∀ pre h post,
      (C.hints[s.pc]?).getD [] = pre ++ h :: post → ∀ s1, pre.foldlM (runHint C) s = .ok s1 →
      Moves (refMem r.img) s s1 → isWitnessHint h = true → HintIn s1 h → HintTok s1 h → HintOk C (refMem r.img) s1 h)
    (hintComputed : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s h, OnRun (XOf Y) r s →
      h ∈ (C.hints[s.pc]?).getD [] → isAllocHint h = false → isWitnessHint h = false → ∀ s1,
      Moves (refMem r.img) s s1 → HintIn s1 h → HintTok s1 h → HintOk C (refMem r.img) s1 h)
    (resTop : ResTop Ks A) (termNode : TermNode Ks)
    (progAl : ProgAl guestProgram coreProgram A) (mainAt : entOf A fn_idx% «main» = End.mainEntry) (layout : AlLayout A)
    (jumpCells : JumpCellsAt A) (entries : ∀ K ∈ Ks, K.F.entry ≠ 0) (derefPow : DerefPow Y)
    (hintsUsed : HintsUsed Y) (opFacts : OpFacts Y) (keepY : KeepY Y) (initY : InitY Y)
    (core : CoreHonAll Ks (XOf Y)) (tok : TokAll Ks (XOf Y)) :
    ExecGaps Ks Km E0 (XOf Y) (fun _ ↦ ProAt) where
  certs := certs
  mainExact := mainExact
  refRun := refRun
  hintAlloc := hintAlloc
  hintWitness := hintWitness
  hintComputed := hintComputed
  res := res_of_top certs entries progAl mainAt jumpCells layout resTop
  term := termRef_of_node certs entries progAl mainAt jumpCells layout termNode
  ref _ hr _ hC _ _ hon hop := refOk_X progAl mainAt jumpCells derefPow hr hC hon hop
  keepOp _ hr _ hC _ _ _ _ hon hop e1 hm hmo e := keep_X opFacts hintsUsed keepY hr hC hon hop e1 hm hmo e
  usedOp _ hr _ hC _ _ _ _ hon hop e1 hm e := used_X opFacts hintsUsed hr hC hon hop e1 hm e
  pro _ _ _ hC _ _ hon hP hop :=
    pro_step main certs.pows (certs.env Km certs.main).2.2.1 (certs.env Km certs.main).2.2.2.1
      certs.mainTerm hC rfl hP hon.2.1 hop
  init _ hr _ _ hC hm := ⟨init_X initY hr hC hm, pro_init hm⟩
  used _ _ _ hX := hX.2.1
  core := core
  tok := tok

end

end LeanVM.Guest.EndExec
