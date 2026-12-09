/-
  LeanVM.Guest.B1.Common.FreeFills

  The filled entries of a block of atoms: each entry flagged by a free `KECCAK` after it takes the decoration's next
  entry, in order. A flat block of atoms and `match`es of atom arms walks along the atoms of the arms it takes, whose
  flags a decided check gives arm by arm.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefFills
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD

/-!
# Fills of a block of atoms

`popsFA rd σ as`: the entries the atoms `as` pop, each flagged by whether the next atom takes a hinted value
(`headFreeA`). `assignL fe` fills each flagged entry with the next entry of `fe`. Where every free atom follows at
once a `keccakFree` hint (`adjA`), the filled entries of `as`' events are `assignL fe (popsFA rd σ as)`
(`fills_atoms`), the free atoms are as many as the flagged entries (`free_count`), and `FreeAdjL` holds when `fe` has a
nonempty entry for each (`freeAdjL_atoms`).

`chosenA c ss`: the atoms of a block of atoms and `match`es of atom arms, at each `match` on `x` its arm `c x`; such a
block walks along them (`walk_chosenA`). `flagsOkP F p ss`, decided: each `match` on `x` has fewer than `2^32` arms,
each arm `k` atoms beginning with no free atom, its own free atoms after their hints and its flags `F x k`; a free atom
of the block follows at once a hint, no `match` is followed by a free atom. Then the flags of `chosenA c ss` are the
pieces `piecesP ss`, each atom's flags and each `match`'s `F x (c x)` (`flagsA_chosenA`), and its free atoms follow
their hints (`adjA_chosenA`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- Whether atoms begin with a `KECCAK` taking a hinted value. -/
def headFreeA : List Atom → Bool
  | a :: _ => a.isFree
  | [] => false

/-- How many entries an atom pops. -/
def npopsA : Atom → ℕ
  | .hint (.witness ..) => 1
  | .hint (.keccakFree _) => 1
  | _ => 0

/-- **Atoms' entries, flagged**: each by whether the next atom takes a hinted value. -/
def popsFA (rd : Reader) (σ : Val) : List Atom → List (Pop × Bool)
  | [] => []
  | a :: as => (a.pops rd σ).map (·, headFreeA as) ++ popsFA rd σ as

/-- **Atoms' flags**: one per entry, whether the next atom takes a hinted value. -/
def flagsA : List Atom → List Bool
  | [] => []
  | a :: as => List.replicate (npopsA a) (headFreeA as) ++ flagsA as

/-- A `keccakFree` hint. -/
def isKFree : Option Atom → Bool
  | some (.hint (.keccakFree _)) => true
  | _ => false

/-- **Each free atom follows at once a `keccakFree` hint**, `p` the atom before the first. -/
def adjA : Option Atom → List Atom → Bool
  | _, [] => true
  | p, a :: as => (!a.isFree || isKFree p) && adjA (some a) as

/-- **The flagged entries filled** with `fe`'s entries in order. -/
def assignL : List (List E) → List (Pop × Bool) → List Pop
  | _, [] => []
  | fe, (p, false) :: r => p :: assignL fe r
  | fe, (p, true) :: r => (p.1, fe.headD []) :: assignL fe.tail r

/-- An arm's atoms, if it is atoms only. -/
def armA : List Stmt → Option (List Atom)
  | [] => some []
  | .atom a :: ss => (armA ss).map (a :: ·)
  | _ :: _ => none

/-- **A flat block's atoms**, at each `match` on `x` the atoms of its arm `c x`. -/
def chosenA (c : V → ℕ) : List Stmt → List Atom
  | [] => []
  | .atom a :: ss => a :: chosenA c ss
  | .match_ x arms :: ss => ((armA (arms.getD (c x) [])).getD []) ++ chosenA c ss
  | _ :: ss => chosenA c ss

/-- Each arm from the `k`-th: atoms beginning with no free atom, its free atoms after their hints, its flags
`F x k`. -/
def armsOk (F : V → ℕ → List Bool) (x : V) : ℕ → List (List Stmt) → Bool
  | _, [] => true
  | k, arm :: arms =>
    (match armA arm with
      | some as => !as.isEmpty && !headFreeA as && adjA none as && flagsA as == F x k
      | none => false) && armsOk F x (k + 1) arms

/-- **A flat block whose flags `F` gives at its `match`es**, `p` the atom before it: atoms and `match`es of fewer than
`2^32` arms passing `armsOk`, each free atom right after a hint, none right after a `match`. -/
def flagsOkP (F : V → ℕ → List Bool) : Option Atom → List Stmt → Bool
  | _, [] => true
  | p, .atom a :: ss => (!a.isFree || isKFree p) && flagsOkP F (some a) ss
  | _, .match_ x arms :: ss => decide (arms.length < 2 ^ 32) && armsOk F x 0 arms && flagsOkP F none ss
  | _, _ :: _ => false

/-- Whether the next statement is an atom taking a hinted value. -/
def nextTop : List Stmt → Bool
  | .atom a :: _ => a.isFree
  | _ => false

/-- **A flat block's flags in pieces**: each atom's, each `match`'s by its selector. -/
def piecesP : List Stmt → List (List Bool ⊕ V)
  | [] => []
  | .atom a :: ss =>
    (if npopsA a = 0 then [] else [.inl (List.replicate (npopsA a) (nextTop ss))]) ++ piecesP ss
  | .match_ x _ :: ss => .inr x :: piecesP ss
  | _ :: ss => piecesP ss

/-- The pieces' flags, each `match` on `x` at its arm `c x`. -/
def evalP (F : V → ℕ → List Bool) (c : V → ℕ) (ps : List (List Bool ⊕ V)) : List Bool :=
  ps.flatMap fun q => match q with
    | .inl bs => bs
    | .inr x => F x (c x)

end

/-- The top-level `match`es: their selectors and arm counts. -/
@[expose] public def topMatchesF : List Stmt → List (V × ℕ)
  | [] => []
  | .match_ x arms :: ss => (x, arms.length) :: topMatchesF ss
  | _ :: ss => topMatchesF ss

public section

variable {rd : Reader} {σ : Val}

/-! ## Atoms -/

theorem pops_length (a : Atom) : (a.pops rd σ).length = npopsA a := by
  cases a with
  | hint h => cases h <;> rfl
  | _ => rfl

theorem nextFree_atoms : ∀ as : List Atom, nextFree (as.map Ev.atom) = headFreeA as
  | [] => rfl
  | a :: _ => by cases a <;> rfl

theorem popsFA_snd : ∀ as : List Atom, (popsFA rd σ as).map Prod.snd = flagsA as
  | [] => rfl
  | a :: as => by
    rw [popsFA, flagsA, List.map_append, popsFA_snd as, List.map_map, ← pops_length (rd := rd) (σ := σ),
      show (Prod.snd ∘ fun x : Pop => (x, headFreeA as)) = fun _ => headFreeA as from rfl, List.map_const']

theorem popsFA_fst : ∀ as : List Atom, (popsFA rd σ as).map Prod.fst = evPops rd σ (as.map Ev.atom)
  | [] => rfl
  | a :: as => by
    rw [popsFA, List.map_append, popsFA_fst as, List.map_map,
      show (Prod.fst ∘ fun x : Pop => (x, headFreeA as)) = id from rfl, List.map_id]
    simp only [evPops, List.map_cons, List.flatMap_cons, Ev.pops]

theorem zip_fst_snd {α β : Type} : ∀ l : List (α × β), (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.map_cons, List.zip_cons_cons, zip_fst_snd l]

/-- **Atoms' flagged entries are their entries with their flags.** -/
theorem popsFA_zip (as : List Atom) : popsFA rd σ as = (evPops rd σ (as.map Ev.atom)).zip (flagsA as) := by
  have h := zip_fst_snd (popsFA rd σ as)
  rw [popsFA_fst, popsFA_snd] at h
  exact h.symm

theorem headD_drop' {α : Type} (d : α) : ∀ (l : List α) (i : ℕ), (l.drop i).headD d = l.getD i d
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by rw [List.drop_succ_cons, headD_drop' d l i]; rfl

theorem tail_drop' {α : Type} : ∀ (l : List α) (i : ℕ), (l.drop i).tail = l.drop (i + 1)
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by rw [List.drop_succ_cons, tail_drop' l i]; rfl

theorem isKFree_some {a : Atom} (h : isKFree (some a) = true) : ∃ S, a = .hint (.keccakFree S) := by
  cases a with
  | hint hh =>
    cases hh with
    | keccakFree S => exact ⟨S, rfl⟩
    | _ => exact absurd h (by simp [isKFree])
  | _ => exact absurd h (by simp [isKFree])

/-- Entries flagged none are kept, before any. -/
theorem assignL_false_append (fe : List (List E)) (r : List (Pop × Bool)) :
    ∀ l : List Pop, assignL fe (l.map (·, false) ++ r) = l ++ assignL fe r
  | [] => rfl
  | p :: l => by rw [List.map_cons, List.cons_append, assignL, assignL_false_append fe r l]; rfl

theorem adjA_head {p : Option Atom} {a : Atom} {as : List Atom} (h : adjA p (a :: as) = true) :
    (!a.isFree || isKFree p) = true ∧ adjA (some a) as = true := by
  simpa [adjA] using h

/-- Atoms beginning with no free atom follow their hints whatever comes before. -/
theorem adjA_irrel {p q : Option Atom} : ∀ {as : List Atom}, headFreeA as = false → adjA p as = adjA q as
  | [], _ => rfl
  | a :: as, h => by simp only [headFreeA] at h; simp [adjA, h]

theorem freeAtoms_atom' (a : Atom) : freeAtoms [.atom a] = if a.isFree then [a] else [] := by
  unfold freeAtoms
  cases h : a.isFree <;> simp [h]

theorem calls_atom' (a : Atom) : calls [.atom a] = [] := rfl

/-- **The filled entries of atoms whose free atoms follow their hints**: the flagged entries filled with the entries
from the `i`-th. -/
theorem fills_atoms {fe : List (List E)} {Dk : ℕ → List MarkE} :
    ∀ (as : List Atom) (n i : ℕ), adjA none as = true →
      (evMEL rd σ fe Dk n i (as.map Ev.atom)).filterMap MarkE.fill = assignL (fe.drop i) (popsFA rd σ as)
  | [], _, _, _ => rfl
  | [a], n, i, h => by
    have ha : a.isFree = false := by simpa [adjA, isKFree] using h
    simp only [List.map_cons, List.map_nil, evMEL, evME, nextFree, popsFA, headFreeA, List.append_nil,
      List.filterMap_append, fillP, Bool.false_eq_true, ↓reduceIte]
    have hk : (kecE fe i a).filterMap MarkE.fill = [] := by cases a <;> rfl
    rw [hk, List.append_nil]
    induction a.pops rd σ with
    | nil => rfl
    | cons p ps ih => simp [MarkE.fill, assignL, ih]
  | a :: b :: rest, n, i, h => by
    obtain ⟨ha, hb⟩ := adjA_head h
    have ha' : a.isFree = false := by simpa [isKFree] using ha
    by_cases hbf : b.isFree = true
    · obtain ⟨hb1, hr⟩ := adjA_head hb
      obtain ⟨S, rfl⟩ := isKFree_some (by simpa [hbf] using hb1)
      obtain ⟨msgs, tok, outs, imm, flags, rfl, hf⟩ := isFree_keccak hbf
      have hr' : adjA none rest = true := by
        rcases rest with _ | ⟨r, rest⟩
        · rfl
        · obtain ⟨h1, h2⟩ := adjA_head hr
          have : r.isFree = false := by simpa [isKFree, Atom.isFree, hf] using h1
          simp [adjA, this, h2]
      have ih := fills_atoms (fe := fe) (Dk := Dk) rest n (i + 1) hr'
      simp only [List.map_cons, evMEL, evME, nextFree, hf, Atom.pops, Hint.pops, fillP, ↓reduceIte, kecE,
        calls_atom', freeAtoms_atom', Atom.isFree, Bool.false_eq_true, List.length_nil, List.length_singleton,
        Nat.add_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.filterMap_cons,
        MarkE.fill, popsFA, headFreeA, List.append_nil] at ih ⊢
      rw [ih, assignL, headD_drop', tail_drop']
    · have hbf' : b.isFree = false := by simpa using hbf
      have hb' : adjA none (b :: rest) = true := by
        rw [adjA_irrel (by simp [headFreeA, hbf'])]; exact hb
      have ih := fills_atoms (fe := fe) (Dk := Dk) (b :: rest) n i hb'
      have hnf : nextFree ((b :: rest).map Ev.atom) = false := by rw [nextFree_atoms]; exact hbf'
      have e1 : (evME rd σ fe Dk n i ((b :: rest).map Ev.atom) (.atom a)).filterMap MarkE.fill = a.pops rd σ := by
        simp only [evME, hnf]; exact fill_atom_noFree rd σ fe i a _ ha'
      have e2 : popsFA rd σ (a :: b :: rest) = (a.pops rd σ).map (·, false) ++ popsFA rd σ (b :: rest) := by
        rw [popsFA]; simp only [headFreeA, hbf']
      have e3 : (freeAtoms [Ev.atom a]).length = 0 := by rw [freeAtoms_atom', ha']; rfl
      rw [List.map_cons, evMEL, List.filterMap_append, e1, calls_atom', e3, List.length_nil, Nat.add_zero,
        Nat.add_zero, ih, e2, assignL_false_append]

/-- **As many free atoms as flagged entries**, one more when the atoms begin with a free one. -/
theorem free_count : ∀ (p : Option Atom) (as : List Atom), adjA p as = true →
    (as.filter Atom.isFree).length = (flagsA as).count true + (if headFreeA as then 1 else 0)
  | _, [], _ => rfl
  | p, a :: as, h => by
    obtain ⟨h1, h2⟩ := adjA_head h
    have ih := free_count (some a) as h2
    have hc : (flagsA (a :: as)).count true = (if headFreeA as then npopsA a else 0) + (flagsA as).count true := by
      rw [flagsA, List.count_append, List.count_replicate]
      cases headFreeA as <;> rfl
    rw [hc, List.filter_cons]
    cases hfa : headFreeA as
    · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at ih
      cases ha : a.isFree
      · simp only [Bool.false_eq_true, ↓reduceIte, headFreeA, ha]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte, headFreeA, ha, List.length_cons]; omega
    · rcases as with _ | ⟨b, as⟩
      · simp [headFreeA] at hfa
      · obtain ⟨hb, -⟩ := adjA_head h2
        simp only [headFreeA] at hfa
        obtain ⟨S, rfl⟩ := isKFree_some (by simpa [hfa] using hb)
        simp only [headFreeA, hfa, ↓reduceIte] at ih
        have e1 : (Atom.hint (.keccakFree S)).isFree = false := rfl
        have e2 : npopsA (.hint (.keccakFree S)) = 1 := rfl
        rw [e1, e2]
        simp only [headFreeA, e1, Bool.false_eq_true, ↓reduceIte]
        omega

theorem freeAtoms_atoms : ∀ as : List Atom, freeAtoms (as.map Ev.atom) = as.filter Atom.isFree
  | [] => rfl
  | a :: as => by
    rw [List.map_cons, freeAtoms_cons, freeAtoms_atoms as, freeAtoms_atom', List.filter_cons]
    split <;> rfl

/-- An event list's free atoms before a free one are fewer than all. -/
theorem freeAtoms_lt {A B : List Ev} {a : Atom} (ha : a.isFree = true) :
    (freeAtoms A).length < (freeAtoms (A ++ .atom a :: B)).length := by
  rw [freeAtoms_append', freeAtoms_cons, freeAtoms_atom']
  simp [ha]

/-- **Each free atom of atoms then non-atom events follows at once a `keccakFree` hint**, `p` the atom before. -/
theorem adj_events {T : List Ev} (hT : ∀ e ∈ T, ∀ a, e ≠ .atom a) :
    ∀ (p : Option Atom) (as : List Atom) (A : List Ev) (a : Atom) (B : List Ev), adjA p as = true →
      as.map Ev.atom ++ T = A ++ .atom a :: B → a.isFree = true →
      ∃ S, A.getLast?.or (p.map Ev.atom) = some (.atom (.hint (.keccakFree S)))
  | _, [], A, a, B, _, he, _ => by
    exact absurd rfl (hT (.atom a) (by rw [List.map_nil, List.nil_append] at he; rw [he]; simp) a)
  | p, b :: as, [], a, B, h, he, ha => by
    simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq, Ev.atom.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨h1, -⟩ := adjA_head h
    rw [ha] at h1
    rcases p with _ | p
    · simp [isKFree] at h1
    · obtain ⟨S, rfl⟩ := isKFree_some (by simpa using h1)
      exact ⟨S, rfl⟩
  | p, b :: as, x :: A, a, B, h, he, ha => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨S, hS⟩ := adj_events hT (some b) as A a B (adjA_head h).2 he ha
    refine ⟨S, ?_⟩
    rw [List.getLast?_cons]
    rcases hA : A.getLast? with _ | y
    · rw [hA] at hS; simpa using hS
    · rw [hA] at hS; simpa using hS

/-- **`FreeAdjL` of atoms then non-atom events**, the atoms' free ones after their hints, `fe` nonempty at each. -/
theorem freeAdjL_atoms {fe : List (List E)} {i : ℕ} {T : List Ev} (hT : ∀ e ∈ T, ∀ a, e ≠ .atom a)
    {as : List Atom} (h : adjA none as = true)
    (hfe : ∀ j < (as.filter Atom.isFree).length, fe.getD (i + j) [] ≠ []) :
    FreeAdjL fe i (as.map Ev.atom ++ T) := by
  intro A a B hes ha
  obtain ⟨S, hS⟩ := adj_events hT none as A a B h hes ha
  refine ⟨⟨S, by simpa using hS⟩, hfe _ ?_⟩
  have hl := freeAtoms_lt (A := A) (B := B) ha
  rw [← hes, freeAtoms_append', freeAtoms_atoms] at hl
  have hT' : freeAtoms T = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun e he => ?_
    cases e with
    | atom b => exact absurd rfl (hT _ he b)
    | _ => rfl
  rw [hT', List.append_nil] at hl
  exact hl

/-! ## Appending events -/

theorem evME_congr {fe : List (List E)} {Dk : ℕ → List MarkE} {n i : ℕ} {es es' : List Ev}
    (h : nextFree es = nextFree es') (e : Ev) : evME rd σ fe Dk n i es e = evME rd σ fe Dk n i es' e := by
  cases e <;> simp only [evME, h]

theorem nextFree_append {A B : List Ev} (hB : nextFree B = false) : nextFree (A ++ B) = nextFree A := by
  rcases A with _ | ⟨e, A⟩
  · exact hB
  · cases e with
    | atom a => cases a <;> rfl
    | _ => rfl

/-- **`evMEL` of events appended**, the second beginning with no free atom. -/
theorem evMEL_append {fe : List (List E)} {Dk : ℕ → List MarkE} {B : List Ev} (hB : nextFree B = false) :
    ∀ (A : List Ev) (n i : ℕ), evMEL rd σ fe Dk n i (A ++ B) =
      evMEL rd σ fe Dk n i A ++ evMEL rd σ fe Dk (n + (calls A).length) (i + (freeAtoms A).length) B
  | [], _, _ => by simp [evMEL, calls, freeAtoms]
  | e :: A, n, i => by
    have hc : (calls (e :: A)).length = (calls [e]).length + (calls A).length := by
      rw [show e :: A = [e] ++ A from rfl]; unfold calls; rw [List.filterMap_append, List.length_append]
    have hf : (freeAtoms (e :: A)).length = (freeAtoms [e]).length + (freeAtoms A).length := by
      rw [freeAtoms_cons, List.length_append]
    rw [List.cons_append, evMEL, evMEL, evMEL_append hB A, evME_congr (nextFree_append hB), List.append_assoc, hc, hf,
      Nat.add_assoc, Nat.add_assoc]

/-! ## Filling -/

theorem assignL_append : ∀ (f1 f2 : List (List E)) (L1 L2 : List (Pop × Bool)),
    (L1.map Prod.snd).count true = f1.length → assignL (f1 ++ f2) (L1 ++ L2) = assignL f1 L1 ++ assignL f2 L2
  | f1, f2, [], L2, h => by
    rw [List.map_nil, List.count_nil] at h
    rw [List.eq_nil_of_length_eq_zero h.symm]; rfl
  | f1, f2, (p, false) :: L1, L2, h => by
    rw [List.map_cons, List.count_cons] at h
    rw [List.cons_append, assignL, assignL, assignL_append f1 f2 L1 L2 (by simpa using h)]; rfl
  | [], f2, (p, true) :: L1, L2, h => by simp at h
  | g :: f1, f2, (p, true) :: L1, L2, h => by
    rw [List.map_cons, List.count_cons] at h
    rw [List.cons_append, List.cons_append, assignL, assignL, List.headD_cons, List.tail_cons, List.headD_cons,
      List.tail_cons, assignL_append f1 f2 L1 L2 (by simpa using h)]
    rfl

/-- **Entries flagged at a predicate** filled with its entries in order. -/
theorem assignL_flatMap {α : Type} (S : String) (q : α → Bool) (g : α → List E) :
    ∀ l : List α, assignL (l.flatMap fun x => if q x then [g x] else []) (l.map fun x => ((S, []), q x)) =
      l.map fun x => (S, if q x then g x else [])
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.map_cons, List.map_cons]
    cases hx : q x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, assignL, assignL_flatMap S q g l]
    · simp only [↓reduceIte, List.singleton_append, assignL, List.headD_cons, List.tail_cons,
        assignL_flatMap S q g l]

/-- Entries flagged none are kept. -/
theorem assignL_false (fe : List (List E)) : ∀ l : List Pop, assignL fe (l.map (·, false)) = l
  | [] => rfl
  | p :: l => by rw [List.map_cons, assignL, assignL_false fe l]

theorem zip_map_map {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map fun x => (f x, g x)
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.map_cons, List.zip_cons_cons, zip_map_map f g l, List.map_cons]

/-! ## Flat blocks -/

theorem walk_armA : ∀ (arm : List Stmt) {as : List Atom}, armA arm = some as → walk σ arm = .fall (as.map Ev.atom)
  | [], _, h => by cases h; rfl
  | .atom a :: ss, as, h => by
    simp only [armA, Option.map_eq_some_iff] at h
    obtain ⟨as', h', rfl⟩ := h
    rw [walk, walk1, walk_armA ss h']
    rfl
  | .ite .. :: _, _, h | .match_ .. :: _, _, h | .call .. :: _, _, h | .callIf .. :: _, _, h
  | .dispatch .. :: _, _, h | .ret .. :: _, _, h => by simp [armA] at h

theorem walkArms_at' {x : V} : ∀ (arms : List (List Stmt)) (j k : ℕ) (hk : k < arms.length),
    σ x = ofK (addressOfIndex (j + k)) → j + k < 2 ^ 64 - 1 → walkArms σ x j arms = walk σ arms[k]
  | [], _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | a :: as, j, 0, _, hx, _ => by
    unfold walkArms
    split_ifs with h
    · rfl
    · exact absurd (by simpa using hx) h
  | a :: as, j, k + 1, hk, hx, hlt => by
    unfold walkArms
    split_ifs with h
    · have := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
        (ofK_injective (h.symm.trans hx))
      omega
    · rw [walkArms_at' as (j + 1) k (by simpa using hk) (by rw [hx]; congr 2; omega) (by omega)]
      rfl

theorem armsOk_at {F : V → ℕ → List Bool} {x : V} : ∀ {arms : List (List Stmt)} {j k : ℕ}, armsOk F x j arms = true →
    (hk : k < arms.length) → ∃ as, armA (arms[k]'hk) = some as ∧ as ≠ [] ∧ headFreeA as = false ∧ adjA none as = true ∧
      flagsA as = F x (j + k)
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | arm :: arms, j, 0, h, _ => by
    simp only [armsOk, Bool.and_eq_true] at h
    obtain ⟨h1, -⟩ := h
    split at h1
    · next as has =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h1
      obtain ⟨⟨⟨hne, hf⟩, hadj⟩, hfl⟩ := h1
      exact ⟨as, has, hne, hf, hadj, by rw [Nat.add_zero]; exact hfl⟩
    · cases h1
  | arm :: arms, j, k + 1, h, hk => by
    simp only [armsOk, Bool.and_eq_true] at h
    obtain ⟨as, h1, h2, h3, h4, h5⟩ := armsOk_at h.2 (k := k) (by simpa using hk)
    exact ⟨as, h1, h2, h3, h4, by rw [h5]; congr 1; omega⟩

variable {F : V → ℕ → List Bool} {c : V → ℕ}

/-- **A flat block walks along its chosen atoms**, each `match` on `x` taking its arm `c x`. -/
theorem walk_chosenA : ∀ {p : Option Atom} (ss : List Stmt), flagsOkP F p ss = true →
    (∀ q ∈ topMatchesF ss, c q.1 < q.2 ∧ σ q.1 = ofK (addressOfIndex (c q.1))) →
    walk σ ss = .fall ((chosenA c ss).map Ev.atom)
  | _, [], _, _ => rfl
  | p, .atom a :: ss, h, hm => by
    simp only [flagsOkP, Bool.and_eq_true] at h
    rw [walk, walk1, walk_chosenA ss h.2 (fun q hq => hm q (by simpa [topMatchesF] using hq))]
    rfl
  | p, .match_ x arms :: ss, h, hm => by
    simp only [flagsOkP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, ha⟩, hs⟩ := h
    obtain ⟨hk, hx⟩ := hm (x, arms.length) (by simp [topMatchesF])
    simp only at hk hx
    obtain ⟨as, has, -⟩ := armsOk_at ha hk
    rw [walk, walk1, walkArms_at' arms 0 (c x) hk (by rw [Nat.zero_add]; exact hx) (by omega), walk_armA _ has,
      walk_chosenA ss hs (fun q hq => hm q (by simp [topMatchesF, hq])), chosenA, List.getD_eq_getElem _ _ hk, has,
      Option.getD_some, List.map_append]
    rfl
  | _, .ite .. :: _, h, _ | _, .call .. :: _, h, _ | _, .callIf .. :: _, h, _ | _, .dispatch .. :: _, h, _
  | _, .ret .. :: _, h, _ => by simp [flagsOkP] at h

theorem chosen_match {x : V} {arms : List (List Stmt)} {ss : List Stmt} (ha : armsOk F x 0 arms = true)
    (hk : c x < arms.length) : ∃ as, chosenA c (.match_ x arms :: ss) = as ++ chosenA c ss ∧ as ≠ [] ∧
      headFreeA as = false ∧ adjA none as = true ∧ flagsA as = F x (c x) := by
  obtain ⟨as, has, h2, h3, h4, h5⟩ := armsOk_at ha hk
  refine ⟨as, by rw [chosenA, List.getD_eq_getElem _ _ hk, has, Option.getD_some], h2, h3, h4, by
    rw [h5, Nat.zero_add]⟩

theorem headFreeA_append {A B : List Atom} (hA : A ≠ []) : headFreeA (A ++ B) = headFreeA A := by
  rcases A with _ | ⟨a, A⟩
  · exact absurd rfl hA
  · rfl

/-- The chosen atoms begin with a free one only where the block begins with one. -/
theorem headFree_chosen : ∀ {p : Option Atom} (ss : List Stmt), flagsOkP F p ss = true →
    (∀ q ∈ topMatchesF ss, c q.1 < q.2) → headFreeA (chosenA c ss) = nextTop ss
  | _, [], _, _ => rfl
  | _, .atom a :: ss, _, _ => rfl
  | p, .match_ x arms :: ss, h, hm => by
    simp only [flagsOkP, Bool.and_eq_true] at h
    obtain ⟨as, he, hne, hf, -⟩ := chosen_match (ss := ss) h.1.2 (hm (x, arms.length) (by simp [topMatchesF]))
    rw [he, headFreeA_append hne, hf]; rfl
  | _, .ite .. :: _, h, _ | _, .call .. :: _, h, _ | _, .callIf .. :: _, h, _ | _, .dispatch .. :: _, h, _
  | _, .ret .. :: _, h, _ => by simp [flagsOkP] at h

theorem nextTop_none : ∀ {ss : List Stmt}, flagsOkP F none ss = true → nextTop ss = false
  | [], _ => rfl
  | .atom a :: _, h => by
    simp only [flagsOkP, Bool.and_eq_true, isKFree, Bool.or_false, Bool.not_eq_true'] at h
    exact h.1
  | .match_ .. :: _, _ => rfl
  | .ite .. :: _, _ | .call .. :: _, _ | .callIf .. :: _, _ | .dispatch .. :: _, _ | .ret .. :: _, _ => rfl

theorem flagsA_append {B : List Atom} (hB : headFreeA B = false) :
    ∀ A : List Atom, flagsA (A ++ B) = flagsA A ++ flagsA B
  | [] => rfl
  | a :: A => by
    rw [List.cons_append, flagsA, flagsA, flagsA_append hB A, List.append_assoc]
    congr 2
    rcases A with _ | ⟨b, A⟩
    · exact hB
    · rfl

/-- **The flags of a flat block's chosen atoms are its pieces'.** -/
theorem flagsA_chosenA : ∀ {p : Option Atom} (ss : List Stmt), flagsOkP F p ss = true →
    (∀ q ∈ topMatchesF ss, c q.1 < q.2) → flagsA (chosenA c ss) = evalP F c (piecesP ss)
  | _, [], _, _ => rfl
  | p, .atom a :: ss, h, hm => by
    simp only [flagsOkP, Bool.and_eq_true] at h
    have hm' : ∀ q ∈ topMatchesF ss, c q.1 < q.2 := fun q hq => hm q (by simpa [topMatchesF] using hq)
    rw [chosenA, flagsA, flagsA_chosenA ss h.2 hm', headFree_chosen ss h.2 hm']
    simp only [piecesP, evalP, List.flatMap_append]
    split
    · next h0 => rw [h0]; rfl
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | p, .match_ x arms :: ss, h, hm => by
    simp only [flagsOkP, Bool.and_eq_true] at h
    have hm' : ∀ q ∈ topMatchesF ss, c q.1 < q.2 := fun q hq => hm q (by simp [topMatchesF, hq])
    obtain ⟨as, he, -, -, -, hfl⟩ := chosen_match (ss := ss) h.1.2 (hm (x, arms.length) (by simp [topMatchesF]))
    rw [he, flagsA_append (by rw [headFree_chosen ss h.2 hm']; exact nextTop_none h.2), hfl,
      flagsA_chosenA ss h.2 hm']
    simp only [piecesP, evalP, List.flatMap_cons]
  | _, .ite .. :: _, h, _ | _, .call .. :: _, h, _ | _, .callIf .. :: _, h, _ | _, .dispatch .. :: _, h, _
  | _, .ret .. :: _, h, _ => by simp [flagsOkP] at h

theorem adjA_append {p : Option Atom} {B : List Atom} (hB : headFreeA B = false) (hB' : adjA none B = true) :
    ∀ {A : List Atom}, adjA p A = true → adjA p (A ++ B) = true
  | [], _ => by rw [List.nil_append, adjA_irrel hB]; exact hB'
  | a :: A, h => by
    obtain ⟨h1, h2⟩ := adjA_head h
    simp only [List.cons_append, adjA, h1, adjA_append hB hB' h2, Bool.and_self]

/-- **A flat block's chosen atoms follow their hints.** -/
theorem adjA_chosenA : ∀ {p : Option Atom} (ss : List Stmt), flagsOkP F p ss = true →
    (∀ q ∈ topMatchesF ss, c q.1 < q.2) → adjA p (chosenA c ss) = true
  | _, [], _, _ => rfl
  | p, .atom a :: ss, h, hm => by
    simp only [flagsOkP, Bool.and_eq_true] at h
    rw [chosenA, adjA, h.1, adjA_chosenA ss h.2 fun q hq => hm q (by simpa [topMatchesF] using hq)]
    rfl
  | p, .match_ x arms :: ss, h, hm => by
    simp only [flagsOkP, Bool.and_eq_true] at h
    have hm' : ∀ q ∈ topMatchesF ss, c q.1 < q.2 := fun q hq => hm q (by simp [topMatchesF, hq])
    obtain ⟨as, he, -, hf, hadj, -⟩ := chosen_match (ss := ss) h.1.2 (hm (x, arms.length) (by simp [topMatchesF]))
    rw [he]
    exact adjA_append (by rw [headFree_chosen ss h.2 hm']; exact nextTop_none h.2) (adjA_chosenA ss h.2 hm')
      (by rw [adjA_irrel hf]; exact hadj)
  | _, .ite .. :: _, h, _ | _, .call .. :: _, h, _ | _, .callIf .. :: _, h, _ | _, .dispatch .. :: _, h, _
  | _, .ret .. :: _, h, _ => by simp [flagsOkP] at h

end

end LeanVM.Guest.Memory
