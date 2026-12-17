/-
  LeanVM.Guest.Bridge.AlignJump

  The alignment's jumps read by the tree track: at a branch, a table jump, a call site, a conditional call or a return, the frame's move on the side its path takes lands where the alignment puts that side.
-/

module

import LeanVM.Guest.Bridge.AlignTrack
public import LeanVM.Guest.Bridge.RefTrace
public import LeanVM.Guest.Bridge.AlignSpec

/-!
# The alignment's jumps and the tree track

A frame at the position a jump by its head statement steps from (`HeadAt`, as `atPc_step` leaves it) moves by its path's statement to a frame at the pc of the side it takes (`atPc_ite`, `atPc_arm`, `atPc_call`, `atPc_skip`, `atPc_callIf`), where the side lands (`atPc_of_lands`). Which side the run takes is the jump's semantics, left to the caller: the branch's cell holds `σ c`, the table jump's selector the arm, the call's destination its callee's entry.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Check (getF)

public section

variable {X : AlignCtx} {ent : FnId → ℕ} {al : FnId → ℕ → Option (List Stmt)}
variable {P : Core.Program} {rd : Reader} {Is : List Inst}

/-! ## The frame's move on the side its path takes -/

/-- **A branch**: the frame takes the side its valuation picks, at the fall-through pc on zero, at
the target otherwise. -/
theorem atPc_ite {e : Ent} (hent : ent e.I.t.name = X.entry) {i : ℕ} {c : V} {zb nb rest : List Stmt}
    (hp : e.pos = .ite c zb nb :: rest) {o : ℕ} (h1 : Lands flowAtom (al e.I.t.name) (i + 1) (zb ++ rest))
    (h2 : Lands flowAtom (al e.I.t.name) o (nb ++ rest)) (done : List Pop) (st : List Ent) :
    ∃ e', Move P rd Is (done, e :: st) (done, e' :: st) ∧ e'.I = e.I ∧ e'.fn = e.fn ∧ e'.nb = e.nb ∧
      AtPc ent al e' (if e.σ c = 0 then X.entry + (i + 1) else X.entry + o) := by
  refine ⟨_, .ite hp, rfl, rfl, rfl, ?_⟩
  by_cases h0 : e.σ c = 0
  · simp only [h0, ↓reduceIte]
    exact atPc_of_lands (e := e.adv (zb ++ rest) 1) hent rfl h1
  · simp only [h0, ↓reduceIte]
    exact atPc_of_lands (e := e.adv (nb ++ rest) 1) hent rfl h2

/-- **A table jump**: the frame takes the arm its path takes, at that arm's target. -/
theorem atPc_arm {e : Ent} (hent : ent e.I.t.name = X.entry) {x : V} {arms : List (List Stmt)} {rest : List Stmt}
    (hp : e.pos = .match_ x arms :: rest) {k : ℕ} (hk : k < arms.length) (hw : walkArms e.σ x 0 arms = walk e.σ arms[k])
    {o : ℕ} (ho : Lands flowAtom (al e.I.t.name) o (arms[k] ++ rest)) (done : List Pop) (st : List Ent) :
    ∃ e', Move P rd Is (done, e :: st) (done, e' :: st) ∧ e'.I = e.I ∧ e'.fn = e.fn ∧ e'.nb = e.nb ∧
      AtPc ent al e' (X.entry + o) :=
  ⟨_, .arm hk hp hw, rfl, rfl, rfl, atPc_of_lands (e := e.adv (arms[k] ++ rest) 0) hent rfl ho⟩

/-- **A call**: the callee entered, the caller at the site's return pc. -/
theorem atPc_call {e : Ent} (hent : ent e.I.t.name = X.entry) {f : FnId} {args rets : List V} {rest : List Stmt}
    (hp : e.pos = .call f args rets :: rest) {o : ℕ} (ho : Lands flowAtom (al e.I.t.name) o rest)
    {J : Inst} {fn : Fn} (hJ : J ∈ Is) (hk : e.I.t.kids[e.nc]? = some J.t) (hkf : e.I.kidFps[e.nc]? = some J.fp)
    (hf : P.find? J.t.name = some fn) (done : List Pop) (st : List Ent) :
    ∃ e', Move P rd Is (done, e :: st) (done, Ent.enter P J fn :: e' :: st) ∧ e'.I = e.I ∧ e'.fn = e.fn ∧
      e'.nb = e.nb ∧ AtPc ent al e' (X.entry + o) :=
  ⟨_, .call hp hJ hk hkf hf, rfl, rfl, rfl, atPc_of_lands (e := e.adv rest 1) hent rfl ho⟩

/-- **A conditional call not taken**: a phantom, the frame at the next pc. -/
theorem atPc_skip {e : Ent} (hent : ent e.I.t.name = X.entry) {i : ℕ} {c : V} {f : FnId} {args : List V}
    {rest : List Stmt} (hp : e.pos = .callIf c f args :: rest) (h0 : e.σ c = 0)
    (h1 : Lands flowAtom (al e.I.t.name) (i + 1) rest) (done : List Pop) (st : List Ent) :
    ∃ e', Move P rd Is (done, e :: st) (done, e' :: st) ∧ e'.I = e.I ∧ e'.fn = e.fn ∧ e'.nb = e.nb ∧
      AtPc ent al e' (X.entry + (i + 1)) :=
  ⟨_, .skip hp h0, rfl, rfl, rfl, atPc_of_lands (e := e.adv rest 2) hent rfl h1⟩

/-- **A conditional call taken at a site**: the callee entered, the caller at the next pc. -/
theorem atPc_callIf {e : Ent} (hent : ent e.I.t.name = X.entry) {i : ℕ} {c : V} {f : FnId} {args : List V}
    {rest : List Stmt} (hp : e.pos = .callIf c f args :: rest) (h0 : e.σ c ≠ 0)
    (h1 : Lands flowAtom (al e.I.t.name) (i + 1) rest) {J : Inst} {fn : Fn} (hJ : J ∈ Is)
    (hk : e.I.t.kids[e.nc]? = some J.t) (hkf : e.I.kidFps[e.nc]? = some J.fp) (hf : P.find? J.t.name = some fn)
    (done : List Pop) (st : List Ent) :
    ∃ e', Move P rd Is (done, e :: st) (done, Ent.enter P J fn :: e' :: st) ∧ e'.I = e.I ∧ e'.fn = e.fn ∧
      e'.nb = e.nb ∧ AtPc ent al e' (X.entry + (i + 1)) :=
  ⟨_, .callIf hp h0 hJ hk hkf hf, rfl, rfl, rfl, atPc_of_lands (e := e.adv rest 2) hent rfl h1⟩

/-- **A dispatch**: the callee its selector picks entered, the caller at the site's return pc. -/
theorem atPc_dispatch {e : Ent} (hent : ent e.I.t.name = X.entry) {x : V} {fs : List FnId}
    {args rets : List V} {rest : List Stmt} (hp : e.pos = .dispatch x fs args rets :: rest)
    {o : ℕ} (ho : Lands flowAtom (al e.I.t.name) o rest)
    {i : ℕ} (hi : i < fs.length) (hpk : pick e.σ x args rets 0 fs = .fall [.call fs[i] args rets])
    {J : Inst} {fn : Fn} (hJ : J ∈ Is) (hk : e.I.t.kids[e.nc]? = some J.t) (hkf : e.I.kidFps[e.nc]? = some J.fp)
    (hf : P.find? J.t.name = some fn) (done : List Pop) (st : List Ent) :
    ∃ e', Move P rd Is (done, e :: st) (done, Ent.enter P J fn :: e' :: st) ∧ e'.I = e.I ∧
      AtPc ent al e' (X.entry + o) :=
  ⟨_, .dispatch hi hp hpk hJ hk hkf hf, rfl, atPc_of_lands (e := e.adv rest 1) hent rfl ho⟩

theorem retNil_eq : ∀ {ss : List Stmt}, retNil ss = true → ss = [.ret []]
  | [.ret []], _ => rfl
  | [], h | [.atom _], h | [.ite ..], h | [.match_ ..], h | [.call ..], h | [.callIf ..], h | [.dispatch ..], h
  | [.ret (_ :: _)], h | _ :: _ :: _, h => by simp [retNil] at h

/-- **A loop's tail call**: the rest of the frame is atoms that pop nothing, then the closing `ret []`. -/
theorem tail_rest {rest p : List Stmt} (hs : Skips flowAtom rest p) (h : retNil p = true) :
    ∃ as : List Atom, (∀ a ∈ as, ∀ rd σ, a.pops rd σ = []) ∧ rest = as.map Stmt.atom ++ [.ret []] := by
  obtain ⟨as, has, rfl⟩ := hs
  exact ⟨as, fun a ha ↦ flowAtom_pops (has a ha), by rw [retNil_eq h]⟩

end

end LeanVM.Guest.Bridge
