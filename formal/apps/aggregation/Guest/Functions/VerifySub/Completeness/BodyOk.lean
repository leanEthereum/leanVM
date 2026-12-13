/-
  Guest.Functions.VerifySub.Completeness.BodyOk

  `verify_sub`'s body's facts on its oracle's valuation, its frames' match from the values they pass and
  its slots' frames.
-/

module

public import Guest.Functions.VerifySub.Completeness.Obl
public import Guest.Functions.VerifySub.Completeness.Calls

/-!
# The body's facts

`vsBodyOk_of`: `VsBodyOk` from, on every frame pointer, callees' results and memory, words `kw` whose
valuation resolves the dispatches, makes the grinds' window hints exact, holds the body, reads its loads
in the regions, gives the frames of the non-slot callees their values (`VsBodyVals`) and matches the four
slots' frames (`certify_placement`, `verify_tables`, `open_stacked`, the terminal). The oracle's values
are the oracle's (`vsOracleVals_of`), the frames match (`vs_callsMatchV`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Parameters
open Common

@[expose] public section

/-- **The body's facts on the oracle's valuation**, from its values and its slots' frames. -/
theorem vsBodyOk_of {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ sqE : ℕ} {Q : ℕ → VsKidSlots} {own : ℕ → List (List E)}
    {Lin : Main.Layout} {args : List E} (hl : args.length = 6)
    (h : ∀ fp (outs : List (List E × Main.Layout)), outs.length = 16 →
      OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
      ∃ kw : ℕ → E, (∀ s ∈ vsCPre, DispOk (vsσAt fs cert args rd fp kw outs) s) ∧
        (∀ a ∈ vsGrindHints, a.Exact rd (vsσAt fs cert args rd fp kw outs)) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd (vsσAt fs cert args rd fp kw outs) (fn% «verify_sub»).body False
          (fun r => r = []) ∧
        (∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i,
          (vsσAt fs cert args rd fp kw outs q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i ∨
            outRegion (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs i)) ∧
        VsBodyVals S (vsBases fs fp) sqE outs (vsσAt fs cert args rd fp kw outs) ∧
        ∀ j ∈ [3, 9, 14, 15], FrameOk (vsσAt fs cert args rd fp kw outs) (vsFrame (vsσAt fs cert args rd fp kw outs) j)
          (kidAt (vsKidsAt S fs cert sqE Q fp) [] outs j) (outs.getD j ([], []))) :
    VsBodyOk S fs cert κ sqE Q own Lin args := by
  intro fp outs hlen ho rd hlow hB hLin hLo
  obtain ⟨kw, hdo, hx, hh, hld, hv, hslot⟩ := h fp outs hlen ho rd hlow hB hLin hLo
  have V : VsFrameVals S (vsBases fs fp) sqE (vsRunsAt cert fp) outs (vsσAt fs cert args rd fp kw outs) :=
    { vsOracleVals_of (rd := rd) hl kw (vsBases_length fs fp) (vsRunsAt cert fp) outs, hv with }
  exact ⟨kw, hdo, hx, hh, vs_callsMatchV S V ho hlen hslot, hld⟩

end
end LeanVM.Guest.Functions.VerifySub
