/-
  LeanVM.Guest.B1.Tables.FlatLift

  A flat function evaluated forward (`Fwd.ev`), placed: from its honest valuation on every memory
  holding its layout, the uniform placed form.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.Calls
public import LeanVM.Guest.B1.Tables.VtC.Agree
public import LeanVM.Guest.B1.Fwd.FlatIte
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Place.OsKids

/-!
# Flat functions, placed

A flat function (its body flat statements then a `ret`) is complete on the caller's words `Lin` when, at every
frame pointer, its own buffers' words `own fp` (the allocator's sizes `sizes` from past its frame) and an oracle
`w fp` make the honest valuation (`Fwd.ev`) satisfy every statement (`VSH`, calls by relations loading from
the caller's words and the buffers) on every memory defined below `2^κ` holding `Lin` and the buffers, its loads
inside listed buffers of that layout (`LoadsInBuf`), its allocations the allocator's, its returns
`rets`. The callees' arguments and returns are the same on every such memory, the evaluations
agreeing off the range checks' reads (`ev_agree`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Calls -/

/-- A statement holds with calls by `C`, by the taken branch for an `ite`: mono in `C`. -/
theorem vsh_mono {C C' : CallRel} (hC : CallRel.Le C C') {rd : Reader} {σ : Val} :
    ∀ {s : Stmt}, VSH C rd σ s → VSH C' rd σ s
  | .atom _, h => h
  | .call .., h => hC _ _ _ h
  | .callIf .., h => ⟨h.1, fun hc ↦ hC _ _ _ (h.2 hc)⟩
  | .dispatch .., h => let ⟨j, hj, hx, hc⟩ := h; ⟨j, hj, hx, hC _ _ _ hc⟩
  | .ite .., h => ⟨h.1, fun hc t ht ↦ sholds_mono hC (h.2.1 hc t ht),
      fun hc t ht ↦ sholds_mono hC (h.2.2 hc t ht)⟩
  | .ret _, h => h
  | .match_ .., h => h
where
  sholds_mono {C C' : CallRel} (hC : CallRel.Le C C') {rd : Reader} {σ : Val} :
      ∀ {s : Stmt}, SHolds C rd σ s → SHolds C' rd σ s
    | .atom _, h => h
    | .call .., h => hC _ _ _ h
    | .callIf .., h => ⟨h.1, fun hc ↦ hC _ _ _ (h.2 hc)⟩
    | .dispatch .., h => let ⟨j, hj, hx, hc⟩ := h; ⟨j, hj, hx, hC _ _ _ hc⟩
    | .ite .., h => h
    | .ret _, h => h
    | .match_ .., h => h

end
end LeanVM.Guest.B1.Tables
