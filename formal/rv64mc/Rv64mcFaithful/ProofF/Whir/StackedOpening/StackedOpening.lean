/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.StackedOpening

  **`verify_stacked_opening` keeps its contract** (`VsoC`, `Contract.lean`) on any program holding its faithful
  template, from the parts' goals (`Parts.lean`), the template's Link facts and its callees' contracts. `run`
  composes the parts from the entry: A1, then the levels by induction on the levels left (`levels`): a level's rounds
  by induction on the rounds left (`rounds`, A3 to A6), A7, then a non-final level's reads, its batched queries by
  induction on the queries left (`queries`, A9 and A10) and A11 to A14 back to the next level's head, or the final
  level (`final`: A15, its checks by induction on the checks left (`checks`, A16), A17 to A19). The drops (A21) go to
  `M`, and `M`, `XC`, `XS` (A22) to `X`, from which the epilogue (`epi`, labels 1449 to 1465) returns.

  `A19MleGoal` is not needed and has no proof: `A19Goal` runs from C16 to `D1` or `D2` directly, its proof
  (`a19_run`) running labels 1929 to 1937 itself.

  ## Main results

  * `checks`, `queries`, `rounds`, `final`, `levels`: the loops and the final level
  * `epi`: the epilogue, from `X` to the return
  * `run`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Lemmas

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- **The final level's checks**, from check `k` (C13) to C14 or a drop, by induction on the checks left. -/
theorem checks (hA16 : A16Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    (k14 : ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M)
    (kD1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (kD2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) :
    ∀ d k, F.queries.length - k = d → ∀ t' r M, C13At X cfg sc ℓ s c al rs sub F k t' r M →
      AtV p i Q ret top rest 3472 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd t' r M h
    have hk := h.2.2.1
    exact (hA16 X Q ret top rest cfg sc ℓ s c al rs sub F hH).2 k
      (fun t' r M h' => ih _ (by omega) (k + 1) rfl t' r M h') k14 kD1 kD2 t' r M h

/-- **The batched queries**, from query `k` (C7) to C8, by induction on the queries left. -/
theorem queries (hA9 : A9Goal env p i L n need) (hA10 : A10Goal env p i L n need)
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {R : Reads}
    (k8 : ∀ b t' r M, C8At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1838 r M) :
    ∀ d k b, R.queries.length - k = d → ∀ t' r M, C7At X cfg sc ℓ s c al rs sub R k b t' r M →
      AtV p i Q ret top rest 1598 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k b hd t' r M h
    have hk := h.2.1
    exact (hA9 X Q ret top rest cfg sc ℓ s c al rs sub R hH).2 k b (fun v t' r M h' =>
      hA10 X Q ret top rest cfg sc ℓ s c al rs sub R k b v hH
        (fun t' r M h'' => ih _ (by omega) (k + 1) _ rfl t' r M h'') (k8 _) t' r M h') t' r M h

/-- **A level's rounds**, from round `j` (C3) to C4 or `M`, by induction on the rounds left. -/
theorem rounds (hA3 : A3Goal env p i L n need) (hA4 : A4Goal env p i L n need) (hA5 : A5Goal env p i L n need)
    (hA6 : A6Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust}
    {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    (k4 : ∀ c al rs t' r M, C4At X cfg sc ℓ s c al rs t' r M → AtV p i Q ret top rest 362 r M)
    (kM : ∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) :
    ∀ d j c al rs, foldOf cfg ℓ - j = d → ∀ t' r M, C3At X cfg sc ℓ s j c al rs t' r M →
      AtV p i Q ret top rest 608 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j c al rs hd t' r M h
    have hj := h.1
    exact hA3 X Q ret top rest cfg sc ℓ s j c al rs hH (fun table alpha beta t' r M ha =>
      hA4 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH (fun t' r M hb =>
        hA5 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH (fun t' r M hc =>
          hA6 X Q ret top rest cfg sc ℓ s j c al rs table alpha beta hH
            (fun t' r M h' => ih _ (by omega) (j + 1) _ _ _ rfl t' r M h') (k4 _ _ _) t' r M hc) t' r M hb)
        t' r M ha) kM t' r M h

/-- **The final level**, from C11 to a drop: A15, the checks, A17 to A19. -/
theorem final (hA15 : A15Goal env p i L n need) (hA16 : A16Goal env p i L n need) (hA17 : A17Goal env p i L n need)
    (hA18 : A18Goal env p i L n need) (hA19 : A19Goal env p i L n need) (hH : Hyp env p i L n need X Q ret top)
    (kD1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (kD2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    (kD3 : ∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) {cfg : Model.WhirConfigRust} {sc : List E}
    {ℓ : Nat} {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust}
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (h : C11At X cfg sc ℓ s c al rs sub t' r M) :
    AtV p i Q ret top rest 2932 r M := by
  refine hA15 X Q ret top rest cfg sc ℓ s c al rs sub hH (fun F t' r M h12 => ?_) kD3 kD1 kD2 t' r M h
  have k14 : ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M :=
    fun t' r M h14 => hA17 X Q ret top rest cfg sc ℓ s c al rs sub F hH (fun tail c' w0 t' r M h15 =>
      hA18 X Q ret top rest cfg sc ℓ s al rs sub F tail c' w0 hH (fun w t' r M h16 =>
        hA19 X Q ret top rest cfg sc ℓ s al rs sub F tail c' w hH kD1 kD2 t' r M h16) kD1 kD2 t' r M h15)
      kD1 kD2 t' r M h14
  exact (hA16 X Q ret top rest cfg sc ℓ s c al rs sub F hH).1 (checks hA16 hH k14 kD1 kD2 _ 0 rfl) k14 t' r M h12

/-- **The levels**, from level `ℓ`'s head (C2) to a drop or `M`, by induction on the levels left: the rounds, then
a non-final level's reads, queries and glued claims back to the next level's head, or the final level. -/
theorem levels (hA2 : A2Goal env p i L n need) (hA3 : A3Goal env p i L n need) (hA4 : A4Goal env p i L n need)
    (hA5 : A5Goal env p i L n need) (hA6 : A6Goal env p i L n need) (hA7 : A7Goal env p i L n need)
    (hA8 : A8Goal env p i L n need) (hA9 : A9Goal env p i L n need) (hA10 : A10Goal env p i L n need)
    (hA11 : A11Goal env p i L n need) (hA12 : A12Goal env p i L n need) (hA13 : A13Goal env p i L n need)
    (hA14 : A14Goal env p i L n need) (hA15 : A15Goal env p i L n need) (hA16 : A16Goal env p i L n need)
    (hA17 : A17Goal env p i L n need) (hA18 : A18Goal env p i L n need) (hA19 : A19Goal env p i L n need)
    (hH : Hyp env p i L n need X Q ret top)
    (kD0 : ∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M)
    (kD1 : ∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M)
    (kD2 : ∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M)
    (kD3 : ∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M)
    (kM : ∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) {cfg : Model.WhirConfigRust} {sc : List E} :
    ∀ d ℓ s, cfg.folds.length - ℓ = d → ∀ t' r M, C2At X cfg sc ℓ s t' r M → AtV p i Q ret top rest 294 r M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro ℓ s hd t' r M h
    have hℓ : ℓ < cfg.folds.length := h.1.1.2.2.2
    refine hA2 X Q ret top rest cfg sc ℓ s hH
      (rounds hA3 hA4 hA5 hA6 hH (fun c al rs t' r M h4 => ?_) kM _ 0 _ _ _ rfl) t' r M h
    refine hA7 X Q ret top rest cfg sc ℓ s c al rs hH (fun sub t' r M h5 => ?_)
      (fun sub => final hA15 hA16 hA17 hA18 hA19 hH kD1 kD2 kD3) t' r M h4
    refine hA8 X Q ret top rest cfg sc ℓ s c al rs sub hH (fun R t' r M h6 => ?_) kD0 kD3 kM t' r M h5
    have k8 : ∀ b t' r M, C8At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1838 r M :=
      fun b t' r M h8 => hA11 X Q ret top rest cfg sc ℓ s c al rs sub R b hH (fun t' r M h9 =>
        hA12 X Q ret top rest cfg sc ℓ s c al rs sub R b hH (fun t' r M h10 =>
          hA13 X Q ret top rest cfg sc ℓ s c al rs sub R b hH (fun t' r M h10a =>
            hA14 X Q ret top rest cfg sc ℓ s c al R b hH
              (fun t' r M h2 => ih _ (by omega) (ℓ + 1) _ rfl t' r M h2) t' r M h10a) t' r M h10) t' r M h9) t' r M h8
    exact (hA9 X Q ret top rest cfg sc ℓ s c al rs sub R hH).1 (queries hA9 hA10 hH k8 _ 0 0 rfl) (k8 0) t' r M h6

set_option rv_sym.heap true in
/-- **The epilogue** (labels 1449 to 1465): from `X`, the saved registers reloaded, the return with `VsoC`'s post. -/
theorem epi (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) (hk : Rets X p Q ret top rest)
    {r : Reg → Word} {M : MachineState} (hX : XAt X r M) : AtV p i Q ret top rest 2898 r M := by
  obtain ⟨v8, v22, hFr, ⟨⟨h2, h23, -, -, -⟩, -, -, -, hH⟩, hRes⟩ := hX
  have hp := F.hp
  have hL := F.hL
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hroom := F.room
  have hal := F.al
  have hW := F.win
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hspn : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcM
  have hR := And.intro h2 h23
  obtain ⟨-, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, hFM, hstM, -⟩ := hFr
  unfold AtV
  rv_introT hR
  rv_symT hp stop [] with [hL]
  · rw [Tactic.rf_get_x1]
    exact s1.trans hE.1.1.1
  refine hk _ _ ⟨⟨?_, hFM, hstM, ?_⟩, hcM⟩
  · simp only [AbiRegs, Tactic.rf]
    exact ⟨by simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, hx2], s8, s9, s18, s19, s20,
      s21, s22, s23, s24, s25, s26, s27⟩
  obtain ⟨lv, ⟨g, hA⟩, -, -, hd⟩ := hH
  rw [List.diff_nil] at hd
  subst hd
  refine ⟨g, X.live, hA, PostRel.refl _ _ _ _, rfl, ?_⟩
  obtain ⟨hOk, hErr, hNF⟩ := hRes
  unfold VsoPost
  rw [Tactic.rf_get_x10]
  split
  · rename_i t' hrun
    by_cases hw : r .x9 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag
    · obtain ⟨t'', h1, hT⟩ := hOk hw
      change vsoRun X.t X.d X.cs X.regs = _ at h1
      rw [hrun] at h1
      cases h1
      exact ⟨hw, hT⟩
    · have h1 := hErr hw
      change vsoRun X.t X.d X.cs X.regs = _ at h1
      rw [hrun] at h1
      cases h1
  · rename_i hrun
    have hw : r .x9 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag := fun hw => by
      obtain ⟨t'', h1, -⟩ := hOk hw
      change vsoRun X.t X.d X.cs X.regs = _ at h1
      rw [hrun] at h1
      cases h1
    exact ⟨hw, hNF hw⟩

/-- **`verify_stacked_opening` from its entry**, for one call `X`: the parts composed, the loops by induction on what
is left, to the contract's return (`Rets`, through the epilogue) or its exact stop (`Stops`, in the parts). -/
theorem run (hA1 : A1Goal env p i L n need) (hA2 : A2Goal env p i L n need) (hA3 : A3Goal env p i L n need)
    (hA4 : A4Goal env p i L n need) (hA5 : A5Goal env p i L n need) (hA6 : A6Goal env p i L n need)
    (hA7 : A7Goal env p i L n need) (hA8 : A8Goal env p i L n need) (hA9 : A9Goal env p i L n need)
    (hA10 : A10Goal env p i L n need) (hA11 : A11Goal env p i L n need) (hA12 : A12Goal env p i L n need)
    (hA13 : A13Goal env p i L n need) (hA14 : A14Goal env p i L n need) (hA15 : A15Goal env p i L n need)
    (hA16 : A16Goal env p i L n need) (hA17 : A17Goal env p i L n need) (hA18 : A18Goal env p i L n need)
    (hA19 : A19Goal env p i L n need) (hA21 : A21Goal env p i L n need) (hA22 : A22Goal env p i L n need)
    (hH : Hyp env p i L n need X Q ret top) (hk : Rets X p Q ret top rest) :
    AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨hXe, F, hE, -⟩ := id hH
  subst hXe
  obtain ⟨kM, kXC, kXS⟩ := hA22 X Q ret top rest hH fun r M h => epi F hE hk h
  obtain ⟨kD0, kD1, kD2, kD3⟩ := hA21 X Q ret top rest hH kM
  obtain ⟨g, hA, -, hτ⟩ := hE.1.2.2.2.1.2
  exact hA1 X Q ret top rest hH (fun _ _ s t' r M h => levels hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hA13
    hA14 hA15 hA16 hA17 hA18 hA19 hH kD0 kD1 kD2 kD3 kM _ 0 s rfl t' r M h) kXS kXC X.regs X.m
    ⟨rfl, rfl, hE.1.2.2.2.1.1.2, g, hA, hτ⟩

/-- **`verify_stacked_opening` keeps `VsoC`**, for every `need` with room for its frame (`0x380` bytes) and the
deepest callee's `n`, from the parts' goals, the template and its Link facts, the image's allocator and its static,
and the callees' contracts at `n`. -/
theorem total (hA1 : A1Goal env p i L n need) (hA2 : A2Goal env p i L n need) (hA3 : A3Goal env p i L n need)
    (hA4 : A4Goal env p i L n need) (hA5 : A5Goal env p i L n need) (hA6 : A6Goal env p i L n need)
    (hA7 : A7Goal env p i L n need) (hA8 : A8Goal env p i L n need) (hA9 : A9Goal env p i L n need)
    (hA10 : A10Goal env p i L n need) (hA11 : A11Goal env p i L n need) (hA12 : A12Goal env p i L n need)
    (hA13 : A13Goal env p i L n need) (hA14 : A14Goal env p i L n need) (hA15 : A15Goal env p i L n need)
    (hA16 : A16Goal env p i L n need) (hA17 : A17Goal env p i L n need) (hA18 : A18Goal env p i L n need)
    (hA19 : A19Goal env p i L n need) (hA21 : A21Goal env p i L n need) (hA22 : A22Goal env p i L n need)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hAff : AffSpecT env p L.allocateFirstFit.idx)
    (hD : DeallocSpecTC env p L.deallocate.idx n) (hGE : GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx n)
    (hGF : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx n)
    (hGG : GrowOneSpecT env 8 80 p L.rawVecGluedClaim_GrowOne.idx n) (hDx : DuplexC env p L.duplex.idx n)
    (hPw : PowersC env p L.powers.idx n) (hDot : DotC env p L.dot.idx n)
    (hCfg : DeriveConfigC env p L.deriveConfig.idx n) (hRoots : SubspaceRootsC env p L.subspaceRoots.idx n)
    (hInv : KInvC env p L.inv.idx n) (hNs : NextScalarsC env p L.nextScalars.idx n)
    (hGr : GrindCheckC env p L.grindCheck.idx n) (hCl : ClmulC env p L.clmul.idx n)
    (hOod : ReadOodC env p L.readOod.idx n) (hSq : SampleQueriesC env p L.sampleQueries.idx n)
    (hMk : MerkleC env p L.merkle.idx n) (hAt : SubspaceAtC env p L.«at».idx n)
    (hNv : NovelEvalC env p L.novelEval.idx n) (hLn : LanesOfC env p L.closure0.idx n)
    (hFr : FoldRowC env p L.foldRow.idx n) (hFe : FromElemOptEC env p L.fromElemGlobal.idx n)
    (hSc : SumcheckC env p L.sumcheck.idx n) (hCc : ConcatSliceEC env p L.concat.idx n)
    (hC1 : Closure1C env p L.closure1.idx n) (hGl : GluedEvalC env p L.evaluate.idx n)
    (hMul : EMulC env p L.mul.idx n) (hMle : MultilinearEvalEC env p L.multilinearEvalE.idx n)
    (hCO : AbortsH env p L.capacityOverflow.idx 0) (hPB : AbortsH env p L.panicBoundsCheck.idx 0)
    (hSI : AbortsH env p L.sliceIndexFail.idx 0) (hHt : HaltH env p L.halt.idx) (hn : 0x380 + n ≤ need) :
    VsoC env p i need := by
  intro t bs d cs cb live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨-, hst, -, ⟨⟨hown, -⟩, -⟩, hal⟩, hwin⟩ := id hpre
  subst hown
  let X : Ctx := ⟨env, regs, m, t, bs, d, cs, cb, live, τ⟩
  have F : Fx env p i L n top m := ⟨hp, hL, hae, hDA, hAff, hD, hGE, hGF, hGG, hDx, hPw, hDot, hCfg, hRoots, hInv,
    hNs, hGr, hCl, hOod, hSq, hMk, hAt, hNv, hLn, hFr, hFe, hSc, hCc, hC1, hGl, hMul, hMle, hCO, hPB, hSI, hHt,
    by omega, hal, hwin⟩
  exact run (X := X) hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hA13 hA14 hA15 hA16 hA17 hA18 hA19 hA21
    hA22 ⟨rfl, F, hpre, hstop⟩ hk

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.total
