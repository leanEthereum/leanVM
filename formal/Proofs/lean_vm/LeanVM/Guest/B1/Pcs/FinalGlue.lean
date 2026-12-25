/-
  LeanVM.Guest.B1.Pcs.FinalGlue

  `pcs_final`'s placed statement from its node at its honest valuation.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalAt

/-!
# `pcs_final`, placed, from its node

`completeAt_flatGRBK` gives a flat function's tree as the node at its honest valuation, with the
function's buffers in the returned layout. Here that form is brought to `pcs_final`'s statement.

* `completeAtDTBR_of_fbt`: a function complete at the frame pointer on words that do not depend on
  it, whose result is fixed, is complete placed returning that result and no buffer.
* `CompleteAtDTBR.chooseRun`: a callee that returns a pointer to a run it wrote returns it at an
  address that is a function of its frame pointer.
* `finalKid_of_placedAt`: a callee placed at callee `j`'s shape and pops is complete at the frame
  pointer by trees of `FinalKidT`.
* `FinalSel`: the level's three selectors at a valuation.
* **`pcs_final_placed_of_node`**: `PcsFinalPlaced H n` from the node at a valuation whose
  dispatches are in range, at the level's selectors, its path's events exact and its callees'
  trees of `FinalKidT`, within the words of `finalShp`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## Forms of completeness -/

/-- **Complete at the frame pointer on fixed words, with a fixed result, is complete placed
returning no buffer**: the returned layout joins the function's own, and the trees' predicate is
weakened knowing the tree's name and that it is valid. -/
theorem completeAtDTBR_of_fbt {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : ℕ → List E → Layout → Prop}
    {T T' : Reader → Tree → Prop} {B : ℕ} {rets0 : List E}
    (h : CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args Out T B)
    (hO : ∀ fp rets L, Out fp rets L → rets = rets0)
    (hT : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets0) T' B := fun fp ↦ by
  obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  refine ⟨n, Lout ++ Lown, rets, [], hn, ⟨hO fp rets Lout ho, rfl⟩, hw, hd, fun rd hl hm ↦ ?_⟩
  obtain ⟨t, ⟨h1, h2, h3, h4, h5, h6, -⟩, hTt⟩ := hr rd hl hm
  exact ⟨t, ⟨h1, h2, h3, h4, h5, h6, fun i hi ↦ by
    obtain ⟨q, hq, -⟩ := hi
    exact absurd hq List.not_mem_nil⟩, hT rd t rets h1 h2 hTt⟩

/-- **A callee that returns a pointer to a run it wrote** (`RunOut`) returns it at an address that
is a function of its frame pointer. -/
theorem CompleteAtDTBR.chooseRun {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {S : KeccakState} {pre post : List E}
    {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert κ f Lin args (RunOut S pre post) T B) :
    ∃ q : ℕ → ℕ, CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args
      (fun fp rets L ↦ rets = pre ++ ofK (addressOfIndex (q fp)) :: post ∧
        L = [(q fp, cellsList S)]) T B := by
  unfold CompleteAtDTBR at h
  choose n Lown rets Lout hn ho hw hd hr using h
  unfold RunOut at ho
  choose q hq1 hq2 using ho
  exact ⟨q, fun fp ↦ ⟨n fp, Lown fp, rets fp, Lout fp, hn fp, ⟨hq1 fp, hq2 fp⟩, hw fp, hd fp,
    hr fp⟩⟩

/-- **A placed callee is callee `j` of `pcs_final`**: complete at the frame pointer by trees of
`FinalKidT`, from its placed lemma at callee `j`'s shape and pops. -/
theorem finalKid_of_placedAt {openings : List LeanPcs.Opening} {n j : ℕ} (hj : j < 8)
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    (h : PlacedAt cert ((finalKidNames n).getD j 0) Lin args Out ((finalKidShps n).getD j (.skip 0))
      ((finalKidPops n openings).getD j [])) :
    ∃ v, ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v ∧
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD j 0)
        (fun _ ↦ Lin) args (fun _ ↦ Out) (FinalKidT openings n) v := by
  obtain ⟨v, hv, hc⟩ := h
  exact ⟨v, hv, CompleteAtFBT.monoN (fun fp ↦ hc fp) fun rd t _ hn _ hp ↦ ⟨j, hj, hn, hp⟩⟩

/-! ## The statement from the node -/

/-- **The level's selectors at a valuation**: the grind's bits at the value `8`, the final
polynomial's selector at `4` and the pair at `10`, each in the exponent. -/
def FinalSel (n : ℕ) (σ : Val) : Prop :=
  logG (σ (.n 8)) = levelFoldGrind n (levelCount n - 1) ∧
    logG (σ (.n 4)) = residualVars n - 1 ∧ logG (σ (.n 10)) = levelPair n (levelCount n - 1)

/-- **`pcs_final` is complete, placed, from its node**: for `2^n` words, where its callees'
functions are distinct and `v` is the words of `finalShp`, if on the caller's words the function
is complete at the frame pointer within `v`, returning the closing claim and the polynomial at the
closing challenges, by the node at a valuation whose dispatches are in range, at the level's
selectors, its path's events exact and its callees' trees of `FinalKidT`, then
`PcsFinalPlaced H n`. -/
theorem pcs_final_placed_of_node {n : ℕ} (H : FinalHonest) (hnd : (finalKidNames n).Nodup)
    {v : ℕ}
    (hv : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (hnode : ∀ (lvE lsE ptE sqE fsE curE : ℕ) (Lin : Layout),
      (sqE, expTabAllWords) ∈ Lin →
      (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1, (rootScalars H.root).2]) ∈ Lin →
      (fsE, cellsList H.S) ∈ Lin →
      (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin →
      (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
        gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
        gen ^ (levelCapDepth n (levelCount n - 1) - pcsCapMin),
        gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin →
      (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
        (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin →
      (ptE, H.alphas ++ H.tail) ∈ Lin →
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «pcs_final»
        (fun _ ↦ Lin)
        [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
        (fun _ rets _ ↦ rets = [H.claimF, multilinearEval H.fold H.tail])
        (fun rd t ↦ ∃ σ ks bufs, t = .node fn_idx% «pcs_final» σ bufs ks ∧
          (∀ s ∈ finalFlat, DispOk σ s) ∧ (∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ) ∧
          FinalSel n σ ∧
          KidsT (flatCalls finalFlat σ) (List.replicate 8 (FinalKidT H.openings n rd)) ks) v) :
    PcsFinalPlaced cert H n := by
  intro lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur hpt
  refine ⟨v, hv, completeAtDTBR_of_fbt
    (hnode lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur hpt) (fun _ _ _ h ↦ h)
    fun rd t rets hn hval hT ↦ ?_⟩
  obtain ⟨σ, ks, bufs, rfl, hdo, hex, ⟨h8, h4, h10⟩, hK⟩ := hT
  exact finalNode_placedT H.openings hnd hval hdo hex h8 h4 h10 hK

end
end LeanVM.Guest.B1.Pcs
