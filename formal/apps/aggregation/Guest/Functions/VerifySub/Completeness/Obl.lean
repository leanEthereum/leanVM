/-
  Guest.Functions.VerifySub.Completeness.Obl

  `verify_sub`'s lift obligations on its oracle's valuation: the property `vsQnV` its node's valuation
  satisfies, and `VsObl` from the callees' regions and reads and the body's facts on that valuation.
-/

module

public import Guest.Functions.VerifySub.CompleteA
public import Guest.Functions.VerifySub.Completeness.Oracle
public import Guest.Exact.Defs

/-!
# The obligations on the oracle

At frame pointer `fp` the own buffers start at `vsBases fs fp`, the frame runs at `vsRunsAt cert fp`.
On callees' results `outs`, a memory `rd` and words `kw` for the values nothing else fixes (the `KECCAK`
outputs), `verify_sub`'s valuation is `vsσ rd (vsWo kw (vsBases fs fp) (vsRunsAt cert fp) outs) args`.

`vsQnV`: the node's valuation is that one, at some `fp`, `kw` and `outs` satisfying the callees' `Out`s,
on a memory holding the frame runs and the own buffers, its dispatches resolved and its inlined grinds'
window hints exact (`vsGrindHints`: their words are oracle words). `VsBodyOk`: on every such `fp`, `outs` and
memory, some `kw` makes the body hold with its dispatches, window hints, frames and loads. `vsObl_of`: `VsObl` for
`vsQnV` from the callees' regions and reads and `VsBodyOk`; the parameters, allocations and `frameAddr`s
are the oracle's (`vs_oracle_static`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Parameters
open Common

@[expose] public section

/-- The own buffers' first words at frame pointer `fp`. -/
def vsBases (fs : FnId → ℕ) (fp : ℕ) : List ℕ := bases (fp + fs fn_idx% «verify_sub») vsSizes

theorem vsBases_length (fs : FnId → ℕ) (fp : ℕ) : (vsBases fs fp).length = 18 := length_bases

/-- `verify_sub`'s valuation at frame pointer `fp` on the callees' results `outs` and the words `kw`. -/
noncomputable def vsσAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (args : List E) (rd : Reader) (fp : ℕ)
    (kw : ℕ → E) (outs : List (List E × Main.Layout)) : Val :=
  vsσ rd (vsWo kw (vsBases fs fp) (vsRunsAt cert fp) outs) args

/-- **`verify_sub`'s inlined grinds' window hints**: the out-of-domain sample's on `.n 303`, the ring map's
on `.n 679`. -/
def vsGrindHints : List Atom :=
  [.hint (.windowsExp (.n 303) 15 11 4 (.stack [.n 315, .n 316, .n 317, .n 318])),
    .hint (.windowsExp (.n 303) 59 5 1 (.stack [.n 319])),
    .hint (.windowsExp (.n 679) 13 11 4 (.stack [.n 691, .n 692, .n 693, .n 694])),
    .hint (.windowsExp (.n 679) 57 7 1 (.stack [.n 695]))]

/-- **`verify_sub`'s node's valuation**: the oracle's at some frame pointer, words and callees' results
satisfying their `Out`s, on a memory holding the frame runs and the own buffers. -/
def vsQnV {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) (fs : FnId → ℕ)
    (cert : FnId → V → ℕ) (sqE : ℕ) (Q : ℕ → VsKidSlots) (own : ℕ → List (List E)) (args : List E)
    (rd : Reader) (σ : Val) : Prop :=
  ∃ fp kw outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs ∧
    σ = vsσAt fs cert args rd fp kw outs ∧
    MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) ∧
    (∀ s ∈ vsCPre, DispOk σ s) ∧ ∀ a ∈ vsGrindHints, a.Exact rd σ

theorem vsQnV_disp {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {sqE : ℕ} {Q : ℕ → VsKidSlots} {own : ℕ → List (List E)}
    {args : List E} {rd : Reader} {σ : Val} (h : vsQnV S fs cert sqE Q own args rd σ) :
    ∀ s ∈ vsCPre, DispOk σ s :=
  let ⟨_, _, _, _, _, _, hd, _⟩ := h; hd

theorem vsQnV_grindExact {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {sqE : ℕ} {Q : ℕ → VsKidSlots} {own : ℕ → List (List E)}
    {args : List E} {rd : Reader} {σ : Val} (h : vsQnV S fs cert sqE Q own args rd σ) :
    ∀ a ∈ vsGrindHints, a.Exact rd σ :=
  let ⟨_, _, _, _, _, _, _, hx⟩ := h; hx

/-- **The body's facts on the oracle's valuation**: on callees' results satisfying their `Out`s and a
memory holding the frame runs, the own buffers, the caller's words and the callees' buffers, some words
`kw` make the dispatches resolve, the grinds' window hints exact, the body hold, the frames match the callees and every load read the
caller's words, the frame runs, the own buffers or a callee's buffer. -/
def VsBodyOk {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) (fs : FnId → ℕ)
    (cert : FnId → V → ℕ) (κ : ℕ) (sqE : ℕ) (Q : ℕ → VsKidSlots) (own : ℕ → List (List E)) (Lin : Main.Layout)
    (args : List E) : Prop :=
  ∀ fp (outs : List (List E × Main.Layout)), outs.length = 16 →
    OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
    MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
    MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
    ∃ kw : ℕ → E, (∀ s ∈ vsCPre, DispOk (vsσAt fs cert args rd fp kw outs) s) ∧
      (∀ a ∈ vsGrindHints, a.Exact rd (vsσAt fs cert args rd fp kw outs)) ∧
      Stmt.HoldsList (fun _ _ _ => True) rd (vsσAt fs cert args rd fp kw outs) (fn% «verify_sub»).body False
        (fun r => r = []) ∧
      CallsMatch (vsσAt fs cert args rd fp kw outs)
        ((vsCPre.filterMap (Stmt.callSF (vsσAt fs cert args rd fp kw outs))).map
          (Main.mkCall (vsσAt fs cert args rd fp kw outs)))
        (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs ∧
      ∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i,
        (vsσAt fs cert args rd fp kw outs q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i ∨
          outRegion (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs i)

/-- **`verify_sub`'s lift obligations on the oracle's valuation**, from its callees' regions (`hkr`) and
reads (`hkm`) and its body's facts (`hb`), for six arguments. -/
theorem vsObl_of {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ sqE : ℕ} {Q : ℕ → VsKidSlots} {own : ℕ → List (List E)}
    {Lin : Main.Layout} {args : List E} (hl : args.length = 6)
    (hkr : ∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs →
      RegionsOk (fun i => RegionL Lin i ∨
          RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i)
        (fun _ => False) (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs)
    (hkm : ∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
      MemL rd (Kid.lins (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs)))
    (hb : VsBodyOk S fs cert κ sqE Q own Lin args) :
    VsObl S fs cert κ sqE Q own Lin args (vsQnV S fs cert sqE Q own args) := by
  refine ⟨hkr, hkm, fun fp outs hlen ho rd hlow hB hLin hLo => ?_⟩
  obtain ⟨kw, hdo, hx, hh, hcm, hld⟩ := hb fp outs hlen ho rd hlow hB hLin hLo
  obtain ⟨hp, hal, hfa⟩ :=
    vs_oracle_static (rd := rd) kw (vsBases fs fp) (vsRunsAt cert fp) outs hl (vsBases_length fs fp)
  exact ⟨vsσAt fs cert args rd fp kw outs, ⟨fp, kw, outs, ho, rfl, hB, hdo, hx⟩, hp, hdo, hh, hal, hfa, hcm, hld⟩

end
end LeanVM.Guest.Functions.VerifySub
