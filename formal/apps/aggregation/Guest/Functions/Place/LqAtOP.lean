/-
  Guest.Functions.Place.LqAtOP

  `level_queries`' placed statement with its pops at an optional words bound, stated where `open_stacked`'s arm proof can take it.
-/

module

public import Guest.Functions.Place.Lq
public import Guest.Functions.Place.LrpAt
public import Guest.CompletenessBounds.Bounded
public import Guest.Functions.Place.HelperAtPE

/-!
# `level_queries` with its pops, stated

* `lqCapE`: the cap's, the flags' and the distinct positions' count's entries, the honest words;
* `lqPopsE`: `level_queries`' entries: `lqCapE`, the opened positions' (`oqPops`), the repeats' (`lrpPops`);
* `LqAtOP`: `level_queries` at an entry of `lqTable`, placed at an optional words bound (`CompleteAtOP`), popping `lqPopsE`, level 0's rows leading with the `z` zeros `zeros` names;
* `LqAtOPE`: `LqAtOP` by a tree every node of which satisfies a node predicate;
* `CompleteAtOP.toDTBR`: within a bound, by a tree popping the entries.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
open LeanVM.Protocol.Verifier hiding Layout
open Pcs.Verifier

@[expose] public section

/-- **The cap's, the flags' and the count's entries**: the honest words, and `D` distinct
positions as `opening_queries` loops over them (`g^(D / 2)`, `g^(D % 2)` at level 0). -/
noncomputable def lqCapE (capW flW : List E) (base D : ℕ) : List Pop :=
  [("merkle_caps", capW), ("merkle_cap_active", flW),
    ("merkle_distinct",
      if base = 1 then [gen ^ lqIters base D, gen ^ lqOdd base D] else [gen ^ lqIters base D])]

/-- **`level_queries`' entries** at `q` queries, `D` of them opening a position. -/
noncomputable def lqPopsE (s : Oq) (q z : ℕ) (capW flW : List E) (D : ℕ) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ) : List Pop :=
  lqCapE capW flW s.base D ++
    oqPops s z slot tie (oqQW qs rows sibs) (lqOdd s.base D) (lqIters s.base D) ++
    lrpPops (q - D) other opener

/-- **`level_queries` at an entry of `lqTable`, placed at an optional words bound, with its pops.** -/
def LqAtOP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu nhs hbits fin : ℕ) (Bd : Option ℕ) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ecoefs ehs equeries etabs : ℕ) (rounds : List FoldRound)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (D : ℕ) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ)
    (capW flW : List E) (r0 r1 : E) (z : ℕ) (zeros : E),
    rounds.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < D, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu nhs hbits fin rounds hsv pq mk fd D slot tie qs rows sibs other opener →
    LqCaps s cd D capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q nhs fin ecoefs ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ecoefs ehs equeries etabs rounds hsv eb pq mk fd) →
    CompleteAtOP fs cert κ name Lin
      [lam, ofK (addressOfIndex ecoefs), ofK (addressOfIndex ehs), ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) Bd
      (fun _ => lqPopsE s q z capW flW D slot tie qs rows sibs other opener)

/-- **`LqAtOP` by a tree every node of which satisfies `Qn`.** -/
def LqAtOPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu nhs hbits fin : ℕ) (Bd : Option ℕ) (Qn : FnId → Val → Prop) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ecoefs ehs equeries etabs : ℕ) (rounds : List FoldRound)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (D : ℕ) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ)
    (capW flW : List E) (r0 r1 : E) (z : ℕ) (zeros : E),
    rounds.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < D, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu nhs hbits fin rounds hsv pq mk fd D slot tie qs rows sibs other opener →
    LqCaps s cd D capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q nhs fin ecoefs ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ecoefs ehs equeries etabs rounds hsv eb pq mk fd) →
    CompleteAtOPE fs cert κ name Lin
      [lam, ofK (addressOfIndex ecoefs), ofK (addressOfIndex ehs), ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) Bd
      (fun _ => lqPopsE s q z capW flW D slot tie qs rows sibs other opener) Qn

theorem LqAtOPE.toOP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {name : FnId}
    {q base folds leaf d cd mu nhs hbits fin : ℕ} {Bd : Option ℕ} {Qn : FnId → Val → Prop}
    (h : LqAtOPE fs cert κ name q base folds leaf d cd mu nhs hbits fin Bd Qn) :
    LqAtOP fs cert κ name q base folds leaf d cd mu nhs hbits fin Bd :=
  fun Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW r0 r1
    z zeros h1 h2 h3 h4 h5 h6 ↦
  (h Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW r0 r1 z
    zeros h1 h2 h3 h4 h5 h6).toOP

/-- **Within a bound, by a tree popping the entries, every node satisfying `Q`.** -/
theorem CompleteAtOPE.toDTBR {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {B : ℕ} {ps : Reader → List Pop} {Q : FnId → Val → Prop}
    (h : CompleteAtOPE fs cert κ f Lin args Out (some B) ps Q) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ t.pops coreProgram rd = ps rd ∧ t.Every Q) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn B rfl, ho, hw, hd, hr⟩

/-- **Within a bound, by a tree popping the entries.** -/
theorem CompleteAtOP.toDTBR {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {B : ℕ} {ps : Reader → List Pop}
    (h : CompleteAtOP fs cert κ f Lin args Out (some B) ps) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ t.pops coreProgram rd = ps rd) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn B rfl, ho, hw, hd, hr⟩

end
end LeanVM.Guest.Functions
