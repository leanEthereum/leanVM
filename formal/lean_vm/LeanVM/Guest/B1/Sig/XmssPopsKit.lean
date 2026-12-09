/-
  LeanVM.Guest.B1.Sig.XmssPopsKit

  The witness entries a linked piece of a core body pops, named: a check the kernel evaluates per
  piece, and its soundness.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Pops
public import LeanVM.Guest.B1.Sig.PopsKit

/-!
# A piece's pops, named

A hint constrains nothing, so a block pops what its witness hints' destinations hold. Under the
valuation `m.sig ρ` a link gives the core values (each its term's word under the names' words
`ρ`), a destination whose term is a name `x` holds `ρ x`. So a piece of atoms, possibly ending in a
`match`, pops entries named by its map:

* `Map.atomsPops m ss`: the entries a block of atoms pops, each its stream and its stack
  destinations' names; none if a destination is not a name, a witness hint writes the heap, or a
  statement is not an atom;
* `PiecePops`, `Map.piecePopsOk`: a piece's entries as given (its leading atoms', then each arm's
  of its last `match`, on the selector's term), checked against the piece;
* `Map.atomsPops_sound`, `Map.piecePopsOk_none`, `Map.piecePopsOk_some`: under `m.sig ρ`, the piece
  falls through popping the named entries' words (`popsOf ρ`), the taken arm's after its atoms'.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable {X : Type}

/-- An entry a block pops, named: its stream and the names its words are. -/
abbrev PopN (X : Type) : Type := String × List X

/-- The entries named pops are under the names' words `ρ`. -/
def popsOf (ρ : X → E) (es : List (PopN X)) : List Pop := es.map fun e => (e.1, e.2.map ρ)

theorem popsOf_append (ρ : X → E) (a b : List (PopN X)) : popsOf ρ (a ++ b) = popsOf ρ a ++ popsOf ρ b :=
  List.map_append

/-- The name a value's term is, if it is one. -/
def Map.nameOf (m : Map X) (v : V) : Option X :=
  match m.h v with
  | .v x => some x
  | _ => none

/-- The entry an atom pops, named: `some none` for none, `some (some e)` for `e`, and `none` when a
witness hint writes the heap or a destination's term is not a name. -/
def Map.atomPop (m : Map X) : Atom → Option (Option (PopN X))
  | .hint (.witness s (.stack vs)) => (vs.mapM m.nameOf).map fun xs => some (s, xs)
  | .hint (.witness _ (.heap ..)) => none
  | _ => some none

/-- **The entries a block of atoms pops, named**; none if it has another statement or an atom
not named (`Map.atomPop`). -/
def Map.atomsPops (m : Map X) : List Stmt → Option (List (PopN X))
  | [] => some []
  | .atom a :: ss =>
      match m.atomPop a, m.atomsPops ss with
      | some o, some rest => some (o.toList ++ rest)
      | _, _ => none
  | _ :: _ => none

/-- **What a piece pops**: the entries its leading atoms pop, then, when it ends in a `match` on
the term `sel`, the entries of each arm. -/
structure PiecePops (X : Type) where
  pre : List (PopN X)
  sel : Option (Tm X × List (List (PopN X)))

/-- **A piece pops as given**: its atoms' entries are `pre`; with a selector, its last statement
is a `match` on a value whose term is the selector, its arms one for each given list, each a
block of atoms popping it. -/
def Map.piecePopsOk [DecidableEq X] (m : Map X) (sp : PiecePops X) (ss : List Stmt) : Bool :=
  match sp.sel with
  | none => decide (m.atomsPops ss = some sp.pre)
  | some (c, as) =>
      match ss.getLast? with
      | some (.match_ x arms) =>
          decide (m.atomsPops ss.dropLast = some sp.pre) && (m.h x).eqb c &&
            Nat.beq arms.length as.length && (arms.zip as).all fun p => decide (m.atomsPops p.1 = some p.2)
      | _ => false

/-! ## Soundness -/

variable {m : Map X} {ρ : X → E} {rd : Reader}

private theorem mapM_nameOf : ∀ {vs : List V} {xs : List X}, vs.mapM m.nameOf = some xs →
    vs.map (m.sig ρ) = xs.map ρ
  | [], xs, h => by simp at h; subst h; rfl
  | v :: vs, xs, h => by
    rw [List.mapM_cons] at h
    cases hv : m.nameOf v with
    | none => simp [hv] at h
    | some x =>
      cases hr : vs.mapM m.nameOf with
      | none => simp [hv, hr] at h
      | some ys =>
        simp [hv, hr] at h
        subst h
        have hx : m.h v = .v x := by
          unfold Map.nameOf at hv
          split at hv
          · cases hv; assumption
          · cases hv
        rw [List.map_cons, List.map_cons, mapM_nameOf hr]
        show (m.h v).eval ρ :: _ = _
        rw [hx, Tm.eval]

private theorem atomPop_sound {a : Atom} {o : Option (PopN X)} (h : m.atomPop a = some o) :
    a.pops rd (m.sig ρ) = popsOf ρ o.toList := by
  cases a with
  | hint hh =>
    cases hh with
    | witness s d =>
      cases d with
      | stack vs =>
        simp only [Map.atomPop, Option.map_eq_some_iff] at h
        obtain ⟨xs, hxs, rfl⟩ := h
        simp [Atom.pops, Hint.pops, Dest.words, popsOf, mapM_nameOf hxs]
      | heap => simp [Map.atomPop] at h
    | _ => simp only [Map.atomPop, Option.some.injEq] at h; subst h; rfl
  | _ => simp only [Map.atomPop, Option.some.injEq] at h; subst h; rfl

/-- **A block of atoms pops its named entries' words.** -/
theorem Map.atomsPops_sound : ∀ {ss : List Stmt} {es : List (PopN X)}, m.atomsPops ss = some es →
    FallPops rd (m.sig ρ) ss (popsOf ρ es)
  | [], es, h => by
    simp only [Map.atomsPops, Option.some.injEq] at h
    subst h
    exact FallPops.nil
  | .atom a :: ss, es, h => by
    unfold Map.atomsPops at h
    split at h
    · rename_i o rest ho hr
      simp only [Option.some.injEq] at h
      subst h
      rw [popsOf_append, ← atomPop_sound (rd := rd) ho]
      exact (Map.atomsPops_sound hr).cons_atom
    · cases h
  | .ite .. :: _, _, h | .match_ .. :: _, _, h | .call .. :: _, _, h | .callIf .. :: _, _, h
  | .dispatch .. :: _, _, h | .ret _ :: _, _, h => by simp [Map.atomsPops] at h

/-- **A piece without a selector** pops its atoms' named entries. -/
theorem Map.piecePopsOk_none [DecidableEq X] {sp : PiecePops X} {ss : List Stmt} (h : m.piecePopsOk sp ss = true)
    (hs : sp.sel = none) : FallPops rd (m.sig ρ) ss (popsOf ρ sp.pre) := by
  unfold Map.piecePopsOk at h
  rw [hs] at h
  exact Map.atomsPops_sound (of_decide_eq_true h)

/-- **A piece ending in a `match`** pops its atoms' named entries, then those of the arm its
selector takes. -/
theorem Map.piecePopsOk_some [DecidableEq X] {sp : PiecePops X} {ss : List Stmt} (h : m.piecePopsOk sp ss = true)
    {c : Tm X} {as : List (List (PopN X))} (hs : sp.sel = some (c, as)) {k : ℕ} (hk : k < as.length)
    (hk64 : k < 2 ^ 64 - 1) (hc : c.eval ρ = ofK (addressOfIndex k)) :
    FallPops rd (m.sig ρ) ss (popsOf ρ sp.pre ++ popsOf ρ (as.getD k [])) := by
  unfold Map.piecePopsOk at h
  rw [hs] at h
  simp only at h
  split at h
  · rename_i x arms hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hpre, hx⟩, hlen⟩, hall⟩ := h
    have hlen' : arms.length = as.length := Nat.eq_of_beq_eq_true hlen
    have hss : ss = ss.dropLast ++ [.match_ x arms] := by
      have := List.dropLast_append_getLast? (l := ss) (a := .match_ x arms) hl
      exact this.symm
    have hka : k < arms.length := by omega
    have harm : m.atomsPops arms[k] = some as[k] := by
      have := hall (arms[k], as[k]) (by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp; omega, by simp⟩)
      exact this
    rw [hss]
    refine (Map.atomsPops_sound hpre).append (FallPops.match_ hka hk64 ?_ ?_)
    · show (m.h x).eval ρ = _
      rw [Tm.eqb_sound hx, hc]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact Map.atomsPops_sound harm
  · cases h

end
end LeanVM.Guest.Ref
