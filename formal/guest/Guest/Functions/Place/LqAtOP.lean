/-
  Guest.Functions.Place.LqAtOP

  `level_queries`' placed statement with its pops at an optional words bound, stated where `open_stacked`'s arm proof can take it.
-/

module

public import Guest.Functions.Place.Lq
public import Guest.Functions.Opening.QueriesPlacedDP
public import Guest.CompletenessBounds.Bounded

/-!
# `level_queries` with its pops, stated

* `lqCapE`: the cap's and the flags' entries, the honest words;
* `LqAtOP`: `level_queries` at an entry of `lqTable`, placed at an optional words bound (`CompleteAtOP`), popping `lqCapE` then `oqPops` of its queries;
* `CompleteAtOP.toDTBR`: within a bound, by a tree popping the entries.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
open LeanVM.Protocol.Verifier hiding Layout
open Pcs.Verifier

@[expose] public section

/-- **The cap's and the flags' entries**: the honest words. -/
def lqCapE (capW flW : List E) : List Pop := [("merkle_caps", capW), ("merkle_cap_active", flW)]

/-- **`level_queries` at an entry of `lqTable`, placed at an optional words bound, with its pops.** -/
def LqAtOP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu nhs hbits fin : ℕ) (Bd : Option ℕ) : Prop :=
  let s := lqOqS base folds leaf d cd mu nhs hbits fin
  ∀ (Lin : Layout) (lam lamInv : E) (ecoefs ehs epos eqp : ℕ) (rounds : List FoldRound)
    (hsv : List E) (eb qs : ℕ → ℕ) (rows : ℕ → List K) (sibs : ℕ → List Digest256)
    (capW flW : List E) (r0 r1 : E),
    rounds.length = s.folds → (s.final = 1 → hsv.length = s.nHs) →
    OqStatic s cd rounds hsv qs rows sibs q →
    LqCaps s cd q capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q ecoefs ehs epos eqp eb →
    (∀ rd, LowDef κ rd → MemL rd Lin → LqMem rd s cd q ecoefs ehs epos eqp rounds hsv eb qs) →
    CompleteAtOP fs cert κ name Lin
      [lam, lamInv, ofK (addressOfIndex ecoefs), ofK (addressOfIndex ehs),
        ofK (addressOfIndex epos), ofK (addressOfIndex eqp)]
      (Returns [r0, r1, lqSum s (Whir.lqOdd q base) (lqIters q base) lamInv rounds qs rows,
        lam ^ q]) Bd
      (fun _ => lqCapE capW flW ++ oqPops s (oqW qs rows sibs) q)

/-- **Within a bound, by a tree popping the entries.** -/
theorem CompleteAtOP.toDTBR {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {B : ℕ} {ps : Reader → List Pop}
    (h : CompleteAtOP fs cert κ f Lin args Out (some B) ps) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ t.pops coreProgram rd = ps rd) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn B rfl, ho, hw, hd, hr⟩

end
end LeanVM.Guest.Functions
