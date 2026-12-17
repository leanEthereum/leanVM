/-
  LeanVM.Guest.B1.Place.LqAtOP

  `level_queries`' placed statement with its pops at an optional words bound, stated where `open_stacked`'s arm proof can take it.
-/

module

public import LeanVM.Guest.B1.Place.Lq
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.B1.Place.HelperAtPE

/-!
# `level_queries` with its pops, stated

* `lqCapE`: the cap's and the flags' entries, the honest words;
* `lqPopsE`: `level_queries`' entries: `lqCapE`, then its paths' (`oqPops`);
* `LqAtOP`: `level_queries` at an entry of `lqTable`, placed at an optional words bound (`CompleteAtOP`), popping `lqPopsE`, level 0's rows leading with the `z` zeros `zeros` names;
* `LqAtOPE`: `LqAtOP` by a tree every node of which satisfies a node predicate;
* `CompleteAtOP.toDTBR`: within a bound, by a tree popping the entries.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- **The cap's and the flags' entries**: the honest words. -/
def lqCapE (capW flW : List E) : List Pop := [("merkle_caps", capW), ("merkle_cap_active", flW)]

/-- **`level_queries`' entries** at `q` queries. -/
noncomputable def lqPopsE (s : Oq) (q z : ℕ) (capW flW : List E) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) : List Pop :=
  lqCapE capW flW ++ oqPops s z slot tie (oqQW qs rows sibs) (lqOdd q s.base) (lqIters q s.base)

/-- **`level_queries` at an entry of `lqTable`, placed at an optional words bound, with its pops**: its third
argument the normalized polynomial's pointer at the final level (`fin = 1`), else `0`. -/
def LqAtOP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu fin : ℕ) (Bd : Option ℕ) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ealphas ehs equeries etabs : ℕ) (alphas : List E)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (capW flW : List E) (r0 r1 : E) (z : ℕ)
    (zeros : E),
    alphas.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < q, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu fin alphas hsv pq mk fd slot tie qs rows sibs →
    LqCaps s cd q capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q mu fin ealphas ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ealphas ehs equeries etabs alphas hsv eb pq mk fd) →
    CompleteAtOP fs cert κ name Lin
      [lam, ofK (addressOfIndex ealphas), if fin = 1 then ofK (addressOfIndex ehs) else 0,
        ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) Bd
      (fun _ => lqPopsE s q z capW flW slot tie qs rows sibs)

/-- **`LqAtOP` by a tree every node of which satisfies `Qn`.** -/
def LqAtOPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu fin : ℕ) (Bd : Option ℕ) (Qn : FnId → Val → Prop) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ealphas ehs equeries etabs : ℕ) (alphas : List E)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (capW flW : List E) (r0 r1 : E) (z : ℕ)
    (zeros : E),
    alphas.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < q, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu fin alphas hsv pq mk fd slot tie qs rows sibs →
    LqCaps s cd q capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q mu fin ealphas ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ealphas ehs equeries etabs alphas hsv eb pq mk fd) →
    CompleteAtOPE fs cert κ name Lin
      [lam, ofK (addressOfIndex ealphas), if fin = 1 then ofK (addressOfIndex ehs) else 0,
        ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) Bd
      (fun _ => lqPopsE s q z capW flW slot tie qs rows sibs) Qn

theorem LqAtOPE.toOP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {name : FnId}
    {q base folds leaf d cd mu fin : ℕ} {Bd : Option ℕ} {Qn : FnId → Val → Prop}
    (h : LqAtOPE fs cert κ name q base folds leaf d cd mu fin Bd Qn) :
    LqAtOP fs cert κ name q base folds leaf d cd mu fin Bd :=
  fun Lin lam ealphas ehs equeries etabs alphas hsv eb pq mk fd slot tie qs rows sibs capW flW r0 r1 z
    zeros h1 h2 h3 h4 h5 h6 ↦
  (h Lin lam ealphas ehs equeries etabs alphas hsv eb pq mk fd slot tie qs rows sibs capW flW r0 r1 z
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
end LeanVM.Guest.B1
