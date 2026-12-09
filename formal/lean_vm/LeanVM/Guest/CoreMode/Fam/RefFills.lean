/-
  LeanVM.Guest.CoreMode.Fam.RefFills

  A decorated tree's entries with each `KECCAK`'s hinted value filled in (`Tree.fills`): where every free `KECCAK`
  follows at once the hint of its value (`FreeAdj`) and the filled entries are pushes, stream by stream, each free
  occurrence's entry is the push its hint pops (`freeEntsH_of_fills`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefMarks
public import LeanVM.Guest.CoreMode.Fam.RefKSpec

/-!
# The filled entries

`Tree.marksE P rd t d` lists the marks of `t` (`Tree.marks`) with the decoration's entries: an entry popped with its
fill, the entry with its words, or, when the event after its atom is a free `KECCAK` atom, that `KECCAK`'s entry
(`fillP`); a `KECCAK` atom with its entry (`Tree.kEnts`). Forgetting the entries gives the marks (`marksE_mark`), and
the `KECCAK`s' entries are `Tree.kEnts` (`marksE_ent`). `Tree.fills` is the fills in order: the entries `Tree.pops`
lists, a free `KECCAK`'s hint's with its entry's words.

`FreeAdj P f σ fe`: on the node's path each free `KECCAK` atom follows at once a `keccakFree` hint atom, and its entry
is no empty list. At every node, it makes each free `KECCAK`'s mark follow at once its hint's entry filled with its
entry (`KecOk`), so `FreeEntsH H t rd d` holds when the fills are the pushes `H`, stream by stream
(`freeEntsH_of_fills`): each free occurrence `j`'s entry is the push at the index `i` of its stream `S` the hint pops
(`EndExec.KfAt`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **A mark with its entry**: an entry popped, its fill and its flag; or a `KECCAK` atom, with its entry if it takes
a hinted value. -/
inductive MarkE where
  | pop (p q : Pop) (fl : Bool)
  | kec (e : Option (List E))

/-- The mark. -/
def MarkE.mark : MarkE → Mark
  | .pop p _ fl => .pop p fl
  | .kec e => .kec e.isSome

/-- A `KECCAK` mark's entry. -/
def MarkE.ent : MarkE → Option (Option (List E))
  | .pop .. => none
  | .kec e => some e

/-- An entry's fill. -/
def MarkE.fill : MarkE → Option Pop
  | .pop _ q _ => some q
  | .kec _ => none

/-- **An entry's fill**: flagged by a free `KECCAK` after it, its stream with that `KECCAK`'s entry `e`. -/
def fillP (fl : Bool) (e : List E) (p : Pop) : Pop := if fl then (p.1, e) else p

/-- A `KECCAK` atom's mark with its entry, the `i`-th of `fe` if it takes a hinted value. -/
def kecE (fe : List (List E)) (i : ℕ) : Atom → List MarkE
  | .keccak _ _ _ _ flags => [.kec (if flags.free then some (fe.getD i []) else none)]
  | _ => []

/-- **The marks of one event with their entries**, the node's entries `fe` from the `i`-th, the events `es` after it:
an atom's entries filled when `es` begins with a free `KECCAK`, then its `KECCAK` mark; an entered call's callee's
(`Dk n`); none for another. -/
def evME (rd : Reader) (σ : Val) (fe : List (List E)) (Dk : ℕ → List MarkE) (n i : ℕ) (es : List Ev) :
    Ev → List MarkE
  | .atom a => (a.pops rd σ).map (fun p ↦ .pop p (fillP (nextFree es) (fe.getD i []) p) (nextFree es)) ++ kecE fe i a
  | .call .. => Dk n
  | _ => []

/-- `evME` of events in order, the call index advancing at each frame set up, the entry at each free `KECCAK`. -/
def evMEL (rd : Reader) (σ : Val) (fe : List (List E)) (Dk : ℕ → List MarkE) : ℕ → ℕ → List Ev → List MarkE
  | _, _, [] => []
  | n, i, e :: es =>
    evME rd σ fe Dk n i es e ++ evMEL rd σ fe Dk (n + (calls [e]).length) (i + (freeAtoms [e]).length) es

mutual
/-- **The marks of a decorated tree with their entries**, its callees' at their calls; a phantom has none. -/
noncomputable def Tree.marksE (P : Core.Program) (rd : Reader) : Tree → KDec → List MarkE
  | t@(.node _ σ _ kids), .node _ fe ds =>
    evMEL rd σ fe (fun i ↦ (Tree.marksEKids P rd kids ds).getD i []) 0 0 (t.events P)
  | .phantom .., _ => []

/-- `Tree.marksE` of each callee with its decoration. -/
noncomputable def Tree.marksEKids (P : Core.Program) (rd : Reader) : List Tree → List KDec → List (List MarkE)
  | k :: ks, d :: ds => k.marksE P rd d :: Tree.marksEKids P rd ks ds
  | _, _ => []
end

/-- **A decorated tree's filled entries**: the entries it pops in order, a free `KECCAK`'s hint's with its entry. -/
noncomputable def Tree.fills (P : Core.Program) (rd : Reader) (t : Tree) (d : KDec) : List Pop :=
  (t.marksE P rd d).filterMap MarkE.fill

/-- **Each free `KECCAK` of events follows at once a `keccakFree` hint**, its entry in `fe` from the `i`-th no empty
list. -/
def FreeAdjL (fe : List (List E)) (i : ℕ) (es : List Ev) : Prop :=
  ∀ A a B, es = A ++ .atom a :: B → a.isFree = true →
    (∃ S, A.getLast? = some (.atom (.hint (.keccakFree S)))) ∧ fe.getD (i + (freeAtoms A).length) [] ≠ []

/-- **A node's free `KECCAK`s follow at once their hints**, their entries `fe` no empty lists (`FreeAdjL` of its
path's events). -/
def FreeAdj (P : Core.Program) (f : FnId) (σ : Val) (fe : List (List E)) : Prop :=
  FreeAdjL fe 0 ((Tree.node f σ [] []).events P)

/-- **Each free `KECCAK`'s mark follows at once its hint's entry, filled with its entry**, no empty list. -/
def KecOk (M : List MarkE) : Prop :=
  ∀ M1 e M2, M = M1 ++ .kec (some e) :: M2 → e ≠ [] ∧ ∃ M0 S fl, M1 = M0 ++ [.pop (S, []) (S, e) fl]

/-- An entry's fill keeps its stream. -/
def MarkE.SOk : MarkE → Prop
  | .pop p q _ => q.1 = p.1
  | .kec _ => True

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **Each free occurrence's entry is the push its hint pops**: occurrence `j`'s entry is the push of `H` at index `i`
of the stream `S` of the hint popped at once before it, the `i`-th of `S` (`KfAt`). -/
def FreeEntsH (H : List Pop) (t : Tree) (rd : Reader) (d : KDec) : Prop :=
  ∀ j e, (t.kEnts coreProgram d)[j]? = some (some e) → ∃ S i, KfAt t rd j S i ∧ (H.filter (·.1 == S))[i]? = some (S, e)

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

variable {P : Core.Program} {rd : Reader}

/-! ## The marks and the entries -/

theorem ent_atom (rd : Reader) (σ : Val) (fe : List (List E)) (Dk : ℕ → List (Option (List E))) (n i : ℕ)
    (a : Atom) (fl : Bool) (e : List E) :
    ((a.pops rd σ).map (fun p ↦ MarkE.pop p (fillP fl e p) fl) ++ kecE fe i a).filterMap MarkE.ent =
      evEnts fe Dk n i (.atom a) := by
  rw [List.filterMap_append, List.filterMap_map]
  have h1 : (a.pops rd σ).filterMap (MarkE.ent ∘ fun p ↦ MarkE.pop p (fillP fl e p) fl) = [] :=
    List.filterMap_eq_nil_iff.mpr fun _ _ ↦ rfl
  rw [h1, List.nil_append]
  cases a <;> rfl

theorem evMEL_ent {σ : Val} {fe : List (List E)} {DkM : ℕ → List MarkE} {DkE : ℕ → List (Option (List E))}
    (h : ∀ k, (DkM k).filterMap MarkE.ent = DkE k) :
    ∀ (n i : ℕ) (es : List Ev), (evMEL rd σ fe DkM n i es).filterMap MarkE.ent = evEntsL fe DkE n i es
  | _, _, [] => rfl
  | n, i, e :: es => by
    rw [evMEL, evEntsL, List.filterMap_append, evMEL_ent h _ _ es]
    congr 1
    cases e with
    | atom a => exact ent_atom rd σ fe DkE n i a _ _
    | call => exact h n
    | inK | skip => rfl

mutual
/-- **The marks' entries are the decoration's entries** of the occurrences. -/
theorem marksE_ent : ∀ (t : Tree) (d : KDec), (t.marksE P rd d).filterMap MarkE.ent = t.kEnts P d
  | .node f σ bufs kids, .node sp fe ds => by
    rw [Tree.marksE, Tree.kEnts]
    exact evMEL_ent (fun i ↦ marksEKids_ent kids ds i) 0 0 _
  | .phantom .., _ => by rw [Tree.marksE, Tree.kEnts]; rfl

theorem marksEKids_ent : ∀ (ks : List Tree) (ds : List KDec) (i : ℕ),
    ((Tree.marksEKids P rd ks ds).getD i []).filterMap MarkE.ent = (Tree.kEntsKids P ks ds).getD i []
  | [], _, _ => by simp [Tree.marksEKids, Tree.kEntsKids]
  | _ :: _, [], _ => by simp [Tree.marksEKids, Tree.kEntsKids]
  | k :: ks, d :: ds, 0 => by
    simp only [Tree.marksEKids, Tree.kEntsKids, List.getD_cons_zero]; exact marksE_ent k d
  | k :: ks, d :: ds, i + 1 => by
    simp only [Tree.marksEKids, Tree.kEntsKids, List.getD_cons_succ]; exact marksEKids_ent ks ds i
end

theorem mark_atom (rd : Reader) (σ : Val) (fe : List (List E)) (i : ℕ) (a : Atom) (fl : Bool) (e : List E) :
    ((a.pops rd σ).map (fun p ↦ MarkE.pop p (fillP fl e p) fl) ++ kecE fe i a).map MarkE.mark =
      (a.pops rd σ).map (fun p ↦ Mark.pop p fl) ++ kecM a := by
  rw [List.map_append, List.map_map]
  congr 1
  cases a with
  | keccak _ _ _ _ flags => cases h : flags.free <;> simp [kecE, kecM, MarkE.mark, h]
  | _ => rfl

theorem evMEL_mark {σ : Val} {fe : List (List E)} {DkE : ℕ → List MarkE} {DkM : ℕ → List Mark}
    (h : ∀ k, (DkE k).map MarkE.mark = DkM k) :
    ∀ (n i : ℕ) (es : List Ev), (evMEL rd σ fe DkE n i es).map MarkE.mark = evML rd σ DkM n es
  | _, _, [] => rfl
  | n, i, e :: es => by
    rw [evMEL, evML, List.map_append, evMEL_mark h _ _ es]
    congr 1
    cases e with
    | atom a => exact mark_atom rd σ fe i a _ _
    | call => exact h n
    | inK | skip => rfl

mutual
/-- **Forgetting the entries gives the marks**, the decoration covering every callee. -/
theorem marksE_mark {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop} :
    ∀ (t : Tree) (d : KDec), t.EveryD Q d → (t.marksE P rd d).map MarkE.mark = t.marks P rd
  | .node f σ bufs kids, .node sp fe ds, h => by
    rw [Tree.marksE, Tree.marks]
    exact evMEL_mark (fun i ↦ marksEKids_mark kids ds h.2 i) 0 0 _
  | .phantom .., _, _ => by rw [Tree.marksE, Tree.marks]; rfl

theorem marksEKids_mark {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop} :
    ∀ (ks : List Tree) (ds : List KDec), Tree.EveryDKids Q ks ds → ∀ i,
      ((Tree.marksEKids P rd ks ds).getD i []).map MarkE.mark = (Tree.marksKids P rd ks).getD i []
  | [], _, _, _ => by simp [Tree.marksEKids, Tree.marksKids]
  | _ :: _, [], h, _ => h.elim
  | k :: ks, d :: ds, h, 0 => by
    simp only [Tree.marksEKids, Tree.marksKids, List.getD_cons_zero]; exact marksE_mark k d h.1
  | k :: ks, d :: ds, h, i + 1 => by
    simp only [Tree.marksEKids, Tree.marksKids, List.getD_cons_succ]; exact marksEKids_mark ks ds h.2 i
end

/-! ## The free `KECCAK`s' marks -/

theorem kecOk_nil : KecOk [] := fun M1 e M2 h ↦ by
  have := congrArg List.length h; simp at this

theorem kecOk_of_none {M : List MarkE} (h : ∀ e, MarkE.kec (some e) ∉ M) : KecOk M := fun M1 e M2 hM ↦
  absurd (by rw [hM]; simp) (h e)

theorem KecOk.append {A B : List MarkE} (hA : KecOk A) (hB : KecOk B) : KecOk (A ++ B) := by
  intro M1 e M2 h
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hB'⟩ | ⟨c', hA', hB'⟩
  · obtain ⟨he, M0, S, fl, rfl⟩ := hB a' e M2 hB'
    exact ⟨he, A ++ M0, S, fl, by rw [List.append_assoc]⟩
  · cases c' with
    | nil =>
      simp only [List.nil_append] at hB'
      obtain ⟨-, M0, S, fl, h0⟩ := hB [] e M2 (by rw [← hB']; rfl)
      have := congrArg List.length h0; simp at this
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hB'
      obtain ⟨rfl, rfl⟩ := hB'
      exact hA M1 e c'' hA'

theorem kecOk_pair {S : String} {e : List E} {fl : Bool} {M : List MarkE} (he : e ≠ []) (h : KecOk M) :
    KecOk (.pop (S, []) (S, e) fl :: .kec (some e) :: M) := by
  have h2 : KecOk [.pop (S, []) (S, e) fl, .kec (some e)] := by
    intro M1 e' M2 hM
    match M1, hM with
    | [], hM => simp at hM
    | [x], hM =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, MarkE.kec.injEq, Option.some.injEq] at hM
      obtain ⟨rfl, rfl, -⟩ := hM
      exact ⟨he, [], S, fl, rfl⟩
    | x :: y :: M1', hM =>
      have := congrArg List.length hM; simp at this
  exact h2.append h

theorem freeAtoms_cons (e : Ev) (es : List Ev) : freeAtoms (e :: es) = freeAtoms [e] ++ freeAtoms es := by
  rw [show e :: es = [e] ++ es from rfl, freeAtoms, List.filterMap_append]; rfl

theorem freeAtoms_append' (A B : List Ev) : freeAtoms (A ++ B) = freeAtoms A ++ freeAtoms B := by
  rw [freeAtoms, List.filterMap_append]; rfl

/-- `FreeAdjL` past events whose last is no `keccakFree` hint followed by a free `KECCAK`. -/
theorem FreeAdjL.drop {fe : List (List E)} {i : ℕ} {C es : List Ev} (h : FreeAdjL fe i (C ++ es))
    (hC : ∀ S a B, C.getLast? = some (.atom (.hint (.keccakFree S))) → es = .atom a :: B → a.isFree = false) :
    FreeAdjL fe (i + (freeAtoms C).length) es := by
  intro A a B hes ha
  obtain ⟨⟨S, hS⟩, hne⟩ := h (C ++ A) a B (by rw [hes, List.append_assoc]) ha
  refine ⟨?_, by rwa [freeAtoms_append', List.length_append, ← Nat.add_assoc] at hne⟩
  rcases List.eq_nil_or_concat' A with rfl | ⟨A', x, rfl⟩
  · rw [List.append_nil] at hS
    rw [hC S a B hS (by simpa using hes)] at ha
    exact absurd ha Bool.false_ne_true
  · rw [← List.append_assoc, List.getLast?_concat] at hS
    exact ⟨S, by rw [List.getLast?_concat, hS]⟩

theorem isFree_keccak {a : Atom} (h : a.isFree = true) :
    ∃ msgs tok outs imm flags, a = .keccak msgs tok outs imm flags ∧ flags.free = true := by
  cases a with
  | keccak msgs tok outs imm flags => exact ⟨msgs, tok, outs, imm, flags, rfl, h⟩
  | _ => simp [Atom.isFree] at h

/-- **A path whose free `KECCAK`s follow their hints**: its marks' free `KECCAK`s follow their hints' entries. -/
theorem evMEL_kecOk {σ : Val} {fe : List (List E)} {Dk : ℕ → List MarkE} (hk : ∀ k, KecOk (Dk k)) :
    ∀ (es : List Ev) (n i : ℕ), FreeAdjL fe i es → KecOk (evMEL rd σ fe Dk n i es)
  | [], _, _, _ => kecOk_nil
  | e :: es, n, i, hA => by
    by_cases hx : ∃ S a es', e = .atom (.hint (.keccakFree S)) ∧ es = .atom a :: es' ∧ a.isFree = true
    · obtain ⟨S, a, es', rfl, rfl, ha⟩ := hx
      obtain ⟨msgs, tok, outs, imm, flags, rfl, hf⟩ := isFree_keccak ha
      have hne := (hA [.atom (.hint (.keccakFree S))] _ es' rfl ha).2
      have hA' := FreeAdjL.drop (C := [.atom (.hint (.keccakFree S)), .atom (.keccak msgs tok outs imm flags)])
        (es := es') hA (fun S' a' B' hS _ ↦ by simp at hS)
      have ih := evMEL_kecOk (σ := σ) hk es' n _ hA'
      simp only [freeAtoms, List.filterMap_cons, Atom.isFree, hf, ↓reduceIte, List.filterMap_nil] at hne ih
      simp only [evMEL, evME, Atom.pops, Core.Hint.pops, nextFree, hf, fillP, ↓reduceIte, kecE, calls,
        List.filterMap_cons, Ev.call?, List.filterMap_nil, List.length_nil, Nat.add_zero, freeAtoms, Atom.isFree,
        Bool.false_eq_true, List.length_singleton, List.map_cons, List.map_nil, List.nil_append,
        List.cons_append]
      exact kecOk_pair hne ih
    · have hA' := FreeAdjL.drop (C := [e]) (es := es) hA (fun S a B hS hes ↦ by
        cases ha' : a.isFree
        · rfl
        · exact absurd ⟨S, a, B, by simpa using hS, hes, ha'⟩ hx)
      rw [evMEL]
      refine KecOk.append ?_ (evMEL_kecOk hk es _ _ hA')
      cases e with
      | atom a =>
        cases hfa : a.isFree
        · refine kecOk_of_none fun e' he' ↦ ?_
          simp only [evME, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
            false_or] at he'
          cases a with
          | keccak _ _ _ _ flags =>
            simp only [Atom.isFree] at hfa
            simp [kecE, hfa] at he'
          | _ => simp [kecE] at he'
        · obtain ⟨⟨S, hS⟩, -⟩ := hA [] a es rfl hfa
          simp at hS
      | call => exact hk n
      | inK | skip => exact kecOk_nil
termination_by es => es.length

theorem evMEL_sOk {σ : Val} {fe : List (List E)} {Dk : ℕ → List MarkE} (hk : ∀ k, ∀ m ∈ Dk k, m.SOk) :
    ∀ (n i : ℕ) (es : List Ev), ∀ m ∈ evMEL rd σ fe Dk n i es, m.SOk
  | _, _, [], m, hm => by simp [evMEL] at hm
  | n, i, e :: es, m, hm => by
    rw [evMEL, List.mem_append] at hm
    rcases hm with hm | hm
    · cases e with
      | atom a =>
        rw [evME, List.mem_append, List.mem_map] at hm
        rcases hm with ⟨p, -, rfl⟩ | hm
        · simp only [MarkE.SOk, fillP]; split <;> rfl
        · cases a <;> simp [kecE] at hm
          subst hm; trivial
      | call => exact hk n m hm
      | inK | skip => simp [evME] at hm
    · exact evMEL_sOk hk _ _ es m hm

mutual
/-- **The marks of a tree whose nodes' free `KECCAK`s follow their hints**: each free `KECCAK`'s mark follows at
once its hint's entry, filled with its entry. -/
theorem marksE_kecOk : ∀ (t : Tree) (d : KDec), t.EveryD (fun f σ _ fe ↦ FreeAdj P f σ fe) d →
    KecOk (t.marksE P rd d)
  | .node f σ bufs kids, .node sp fe ds, h => by
    rw [Tree.marksE]
    have hev : (Tree.node f σ bufs kids).events P = (Tree.node f σ [] []).events P := rfl
    rw [hev]
    exact evMEL_kecOk (fun i ↦ marksEKids_kecOk kids ds h.2 i) _ 0 0 h.1
  | .phantom .., _, _ => by rw [Tree.marksE]; exact kecOk_nil

theorem marksEKids_kecOk : ∀ (ks : List Tree) (ds : List KDec),
    Tree.EveryDKids (fun f σ _ fe ↦ FreeAdj P f σ fe) ks ds → ∀ i, KecOk ((Tree.marksEKids P rd ks ds).getD i [])
  | [], _, _, _ => by simp only [Tree.marksEKids, List.getD_nil]; exact kecOk_nil
  | _ :: _, [], h, _ => h.elim
  | k :: ks, d :: ds, h, 0 => by
    simp only [Tree.marksEKids, List.getD_cons_zero]; exact marksE_kecOk k d h.1
  | k :: ks, d :: ds, h, i + 1 => by
    simp only [Tree.marksEKids, List.getD_cons_succ]; exact marksEKids_kecOk ks ds h.2 i
end

mutual
/-- **Every fill keeps its entry's stream.** -/
theorem marksE_sOk : ∀ (t : Tree) (d : KDec), ∀ m ∈ t.marksE P rd d, m.SOk
  | .node f σ bufs kids, .node sp fe ds => by
    rw [Tree.marksE]
    exact evMEL_sOk (fun i ↦ marksEKids_sOk kids ds i) 0 0 _
  | .phantom .., _ => by rw [Tree.marksE]; simp

theorem marksEKids_sOk : ∀ (ks : List Tree) (ds : List KDec) (i : ℕ),
    ∀ m ∈ (Tree.marksEKids P rd ks ds).getD i [], m.SOk
  | [], _, _ => by simp [Tree.marksEKids]
  | _ :: _, [], _ => by simp [Tree.marksEKids]
  | k :: ks, d :: ds, 0 => by
    simp only [Tree.marksEKids, List.getD_cons_zero]; exact marksE_sOk k d
  | k :: ks, d :: ds, i + 1 => by
    simp only [Tree.marksEKids, List.getD_cons_succ]; exact marksEKids_sOk ks ds i
end

/-! ## Counting -/

theorem kecF_mark : ∀ M : List MarkE,
    (M.map MarkE.mark).filterMap Mark.kecF = (M.filterMap MarkE.ent).map Option.isSome
  | [] => rfl
  | .pop .. :: M => by
    rw [List.map_cons, List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]; exact kecF_mark M
  | .kec e :: M => by
    rw [List.map_cons, List.filterMap_cons_some (f := Mark.kecF) rfl, List.filterMap_cons_some (f := MarkE.ent) rfl,
      List.map_cons, kecF_mark M]

theorem count_fill (S : String) : ∀ M : List MarkE, (∀ m ∈ M, m.SOk) →
    ((M.filterMap MarkE.fill).filter (·.1 == S)).length =
      ((((M.map MarkE.mark).filterMap Mark.popF).map Prod.fst).filter (·.1 == S)).length
  | [], _ => rfl
  | .kec e :: M, h => by
    rw [List.map_cons, List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]
    exact count_fill S M fun m hm ↦ h m (List.mem_cons_of_mem _ hm)
  | .pop p q fl :: M, h => by
    have hq : q.1 = p.1 := h _ List.mem_cons_self
    have ih := count_fill S M fun m hm ↦ h m (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, MarkE.mark, List.filterMap_cons, MarkE.fill, Mark.popF, List.map_cons,
      List.filter_cons, hq]
    split <;> simp [ih]

/-- **The `j`-th `KECCAK` mark's place.** -/
theorem split_ent : ∀ {M : List MarkE} {j : ℕ} {e : Option (List E)}, (M.filterMap MarkE.ent)[j]? = some e →
    ∃ M1 M2, M = M1 ++ .kec e :: M2 ∧ (M1.filterMap MarkE.ent).length = j
  | [], _, _, h => by simp at h
  | .pop p q fl :: M, j, e, h => by
    rw [List.filterMap_cons_none rfl] at h
    obtain ⟨M1, M2, rfl, hl⟩ := split_ent h
    exact ⟨.pop p q fl :: M1, M2, rfl, by rw [List.filterMap_cons_none rfl]; exact hl⟩
  | .kec e' :: M, 0, e, h => by
    simp only [List.filterMap_cons, MarkE.ent, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], M, rfl, rfl⟩
  | .kec e' :: M, j + 1, e, h => by
    change (e' :: M.filterMap MarkE.ent)[j + 1]? = some e at h
    rw [List.getElem?_cons_succ] at h
    obtain ⟨M1, M2, rfl, hl⟩ := split_ent h
    refine ⟨.kec e' :: M1, M2, rfl, ?_⟩
    change (e' :: M1.filterMap MarkE.ent).length = j + 1
    rw [List.length_cons, hl]

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

public section

/-- **Each free occurrence's entry is the push its hint pops**, where every node's free `KECCAK`s follow at once their
hints (`FreeAdj`) and the fills are the pushes `H`, stream by stream. -/
theorem freeEntsH_of_fills {H : List Pop} {t : Tree} {rd : Reader} {d : KDec}
    (hA : t.EveryD (fun f σ _ fe ↦ FreeAdj coreProgram f σ fe) d) (hS : SameStreams (t.fills coreProgram rd d) H) :
    FreeEntsH H t rd d := by
  intro j e hj
  rw [← marksE_ent (rd := rd)] at hj
  obtain ⟨M1, M2, hM, hl⟩ := split_ent hj
  obtain ⟨hne, M0, S, fl, rfl⟩ := marksE_kecOk (rd := rd) t d hA M1 e M2 hM
  have hsok := marksE_sOk (P := coreProgram) (rd := rd) t d
  rw [hM] at hsok
  have hs0 : ∀ m ∈ M0, m.SOk := fun m hm ↦ hsok m (by simp [hm])
  refine ⟨S, (((M0.map MarkE.mark).filterMap Mark.popF).map Prod.fst |>.filter (·.1 == S)).length, ?_, ?_⟩
  · refine ⟨M0.map MarkE.mark, M2.map MarkE.mark, fl, ?_, ?_, rfl⟩
    · rw [← marksE_mark t d hA, hM]
      simp [MarkE.mark]
    · rw [kecF_mark, List.length_map, ← hl, List.filterMap_append]
      simp [MarkE.ent]
  · have hf : t.fills coreProgram rd d = M0.filterMap MarkE.fill ++ (S, e) :: M2.filterMap MarkE.fill := by
      rw [Tree.fills, hM, List.filterMap_append, List.filterMap_append,
        List.filterMap_cons_none (a := MarkE.kec (some e)) rfl]
      simp [MarkE.fill]
    have hget : ((t.fills coreProgram rd d).filter (·.1 == S))[
        (((M0.map MarkE.mark).filterMap Mark.popF).map Prod.fst |>.filter (·.1 == S)).length]? = some (S, e) := by
      rw [hf, List.filter_append, ← count_fill S M0 hs0, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp
    obtain ⟨q, hq, hm⟩ := (hS S).getElem? hget
    rcases hm with rfl | ⟨-, h0, -⟩
    · exact hq
    · exact absurd h0 hne

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- The fills of each callee with its decoration. -/
noncomputable def Tree.fillsKids (P : Core.Program) (rd : Reader) (ks : List Tree) (ds : List KDec) :
    List (List Pop) :=
  (Tree.marksEKids P rd ks ds).map (List.filterMap MarkE.fill)

end

public section

variable {P : Core.Program} {rd : Reader}

/-! ## Off free `KECCAK`s -/

theorem nextFree_of_nil : ∀ {es : List Ev}, freeAtoms es = [] → nextFree es = false
  | [], _ => rfl
  | .atom (.keccak _ _ _ _ flags) :: es, h => by
    cases hf : flags.free
    · exact hf
    · simp [freeAtoms, Atom.isFree, hf] at h
  | .atom (.const ..) :: _, _ | .atom (.add ..) :: _, _ | .atom (.mul ..) :: _, _ | .atom (.copy ..) :: _, _
  | .atom (.load ..) :: _, _ | .atom (.assertEq ..) :: _, _ | .atom (.assertNe ..) :: _, _
  | .atom (.rangeCheck ..) :: _, _ | .atom (.assertInK ..) :: _, _ | .atom (.frameAddr ..) :: _, _
  | .atom (.touch ..) :: _, _ | .atom (.hint ..) :: _, _ | .inK .. :: _, _ | .call .. :: _, _
  | .skip .. :: _, _ => rfl

theorem fill_atom_noFree (rd : Reader) (σ : Val) (fe : List (List E)) (i : ℕ) (a : Atom) (e : List E)
    (ha : a.isFree = false) :
    ((a.pops rd σ).map (fun p ↦ MarkE.pop p (fillP false e p) false) ++ kecE fe i a).filterMap MarkE.fill =
      a.pops rd σ := by
  rw [List.filterMap_append, List.filterMap_map]
  have h2 : (kecE fe i a).filterMap MarkE.fill = [] := by cases a <;> rfl
  rw [h2, List.append_nil]
  induction a.pops rd σ <;> simp_all [MarkE.fill, fillP]

/-- **Off free `KECCAK`s a path's fills are its entries**, its callees' fills spliced in at their calls, a skipped
call's none. -/
theorem evMEL_fill_splice {σ : Val} {fe : List (List E)} {Dk : ℕ → List MarkE} :
    ∀ (es : List Ev) (n i : ℕ) (ks : List (List Pop)), freeAtoms es = [] →
      (∀ k, (Dk (n + k)).filterMap MarkE.fill = ks.getD k []) →
      (∀ k c, (calls es)[k]? = some c → c.taken = false → ks.getD k [] = []) →
      (evMEL rd σ fe Dk n i es).filterMap MarkE.fill = splice rd σ es ks
  | [], _, _, _, _, _, _ => rfl
  | e :: es, n, i, ks, hf, hk, hs => by
    have hf2 : freeAtoms es = [] := by rw [freeAtoms_cons] at hf; exact (List.append_eq_nil_iff.mp hf).2
    rw [evMEL, List.filterMap_append]
    have htail : ∀ k, ks.tail.getD k [] = ks.getD (k + 1) [] := fun k ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail]
    have hhead : ks.headD [] = ks.getD 0 [] := by cases ks <;> rfl
    cases e with
    | atom a =>
      have ha : a.isFree = false := by
        cases h : a.isFree
        · rfl
        · simp [freeAtoms, h] at hf
      have hc : calls (Ev.atom a :: es) = calls es := rfl
      simp only [evME, nextFree_of_nil hf2, splice, Bridge.calls_atom1, List.length_nil, Nat.add_zero]
      rw [fill_atom_noFree rd σ fe i a _ ha, evMEL_fill_splice es n _ ks hf2 hk (fun k c h ↦ hs k c (by
        rw [hc]; exact h))]
    | inK c =>
      have hc : calls (Ev.inK c :: es) = calls es := rfl
      simp only [evME, List.filterMap_nil, List.nil_append, splice, Bridge.calls_inK1, List.length_nil, Nat.add_zero]
      exact evMEL_fill_splice es n _ ks hf2 hk (fun k c' h ↦ hs k c' (by rw [hc]; exact h))
    | call f args rets =>
      have h0 := hk 0
      rw [Nat.add_zero] at h0
      have hc : calls (Ev.call f args rets :: es) = ⟨f, args, rets, true⟩ :: calls es := rfl
      have hc1 : (calls [Ev.call f args rets]).length = 1 := rfl
      simp only [evME, splice, hc1]
      rw [h0, hhead, evMEL_fill_splice es (n + 1) _ ks.tail hf2 (fun k ↦ by
        rw [show n + 1 + k = n + (k + 1) by omega, hk (k + 1), htail]) (fun k c h hc' ↦ by
        rw [htail]; exact hs (k + 1) c (by rw [hc, List.getElem?_cons_succ]; exact h) hc')]
    | skip f args =>
      have hc : calls (Ev.skip f args :: es) = ⟨f, args, [], false⟩ :: calls es := rfl
      have hc1 : (calls [Ev.skip f args]).length = 1 := rfl
      have h0 : ks.getD 0 [] = [] := hs 0 ⟨f, args, [], false⟩ (by rw [hc]; rfl) rfl
      simp only [evME, List.filterMap_nil, List.nil_append, splice, hc1]
      rw [hhead, h0, List.nil_append, evMEL_fill_splice es (n + 1) _ ks.tail hf2 (fun k ↦ by
        rw [show n + 1 + k = n + (k + 1) by omega, hk (k + 1), htail]) (fun k c h hc' ↦ by
        rw [htail]; exact hs (k + 1) c (by rw [hc, List.getElem?_cons_succ]; exact h) hc')]

theorem fillsKids_getD (ks : List Tree) (ds : List KDec) (k : ℕ) :
    ((Tree.marksEKids P rd ks ds).getD k []).filterMap MarkE.fill = (Tree.fillsKids P rd ks ds).getD k [] := by
  rw [Tree.fillsKids, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (Tree.marksEKids P rd ks ds)[k]? <;> rfl

/-- **A node with no free `KECCAK` fills as it pops**: its entries, its callees' fills spliced in at their calls, a
skipped call's callee filling nothing. -/
theorem fills_node_noFree {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {sp : V → KeccakState}
    {fe : List (List E)} {ds : List KDec} (hf : freeAtoms ((Tree.node f σ bufs kids).events P) = [])
    (hs : ∀ k c, (calls ((Tree.node f σ bufs kids).events P))[k]? = some c → c.taken = false →
      (Tree.fillsKids P rd kids ds).getD k [] = []) :
    (Tree.node f σ bufs kids).fills P rd (.node sp fe ds) =
      splice rd σ ((Tree.node f σ bufs kids).events P) (Tree.fillsKids P rd kids ds) := by
  rw [Tree.fills, Tree.marksE]
  exact evMEL_fill_splice _ 0 0 _ hf (fun k ↦ by rw [Nat.zero_add]; exact fillsKids_getD kids ds k) hs


/-- `splice` reads its callees' lists only through their entries. -/
theorem splice_getD {σ : Val} : ∀ (es : List Ev) {ks ks' : List (List Pop)}, (∀ k, ks.getD k [] = ks'.getD k []) →
    splice rd σ es ks = splice rd σ es ks'
  | [], _, _, _ => rfl
  | .atom a :: es, ks, ks', h => by rw [splice, splice, splice_getD es h]
  | .inK _ :: es, ks, ks', h => by rw [splice, splice, splice_getD es h]
  | .call .. :: es, ks, ks', h => by
    have h0 := h 0
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?,
      ← List.head?_eq_getElem?, ← List.headD_eq_head?_getD, ← List.headD_eq_head?_getD] at h0
    rw [splice, splice, h0, splice_getD es (ks := ks.tail) (ks' := ks'.tail) fun k ↦ by
      have := h (k + 1)
      rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← List.getElem?_tail, ← List.getElem?_tail,
        ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD] at this]
  | .skip .. :: es, ks, ks', h => by
    have h0 := h 0
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?,
      ← List.head?_eq_getElem?, ← List.headD_eq_head?_getD, ← List.headD_eq_head?_getD] at h0
    rw [splice, splice, h0, splice_getD es (ks := ks.tail) (ks' := ks'.tail) fun k ↦ by
      have := h (k + 1)
      rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← List.getElem?_tail, ← List.getElem?_tail,
        ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD] at this]

/-- A phantom callee's fills are none. -/
theorem fillsKids_phantom : ∀ (ks : List Tree) (ds : List KDec) (k : ℕ) {f : FnId} {σ : Val},
    ks[k]? = some (.phantom f σ) → (Tree.fillsKids P rd ks ds).getD k [] = []
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _ => by simp [Tree.fillsKids, Tree.marksEKids]
  | k :: ks, d :: ds, 0, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [Tree.fillsKids, Tree.marksEKids, Tree.marksE]
  | k :: ks, d :: ds, i + 1, _, _, h => by
    simp only [List.getElem?_cons_succ] at h
    have := fillsKids_phantom ks ds i h
    simpa [Tree.fillsKids, Tree.marksEKids] using this

/-- A node of no free `KECCAK` on its path. -/
abbrev NoFree (P : Core.Program) (f : FnId) (σ : Val) (_ : V → KeccakState) (_ : List (List E)) : Prop :=
  freeAtoms ((Tree.node f σ [] []).events P) = []

/-- A callee at a call's index is a phantom when the call is skipped. -/
theorem kidsValid_skip {rd' : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Tree} {k : ℕ} {c : Call} {kid : Tree},
    Tree.KidsValid P rd' σ cs ks → cs[k]? = some c → ks[k]? = some kid →
      c.taken = false → ∃ g σg, kid = .phantom g σg
  | [], _, _, _, _, _, hc, _ => by simp at hc
  | _ :: _, [], _, _, _, hv, _, _ => hv.elim
  | c' :: cs, k' :: ks, 0, c, kid, hv, hc, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hk
    subst hc hk
    obtain ⟨-, hkv, -⟩ := hv
    intro ht
    rw [ht] at hkv
    simp only [Bool.false_eq_true, ↓reduceIte] at hkv
    exact hkv.1
  | c' :: cs, k' :: ks, i + 1, c, kid, hv, hc, hk => by
    simp only [List.getElem?_cons_succ] at hc hk
    exact kidsValid_skip hv.2.2 hc hk

mutual
/-- **A valid tree with no free `KECCAK` fills as it pops.** -/
theorem fills_eq_pops {rd' : Reader} : ∀ (t : Tree) (d : KDec) {args rets : List E}, t.Valid P rd' args rets →
    t.EveryD (NoFree P) d → t.fills P rd d = t.pops P rd
  | .node f σ b kids, .node sp fe ds, _, _, hv, hd => by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    have he : (Tree.node f σ b kids).events P = es := events_node hf hw
    obtain ⟨-, hget⟩ := LeanVM.Guest.B2C.kidsValid_get hkv
    have hs : ∀ k c, (calls ((Tree.node f σ b kids).events P))[k]? = some c → c.taken = false →
        (Tree.fillsKids P rd kids ds).getD k [] = [] := fun k c hc ht ↦ by
      rw [he] at hc
      obtain ⟨kid, hk, -, -⟩ := hget k c hc
      obtain ⟨g, σg, rfl⟩ := kidsValid_skip hkv hc hk ht
      exact fillsKids_phantom kids ds k hk
    rw [fills_node_noFree (by exact hd.1) hs, Tree.pops_node hf hw, he]
    exact splice_getD es fun k ↦ fillsKids_eq_pops (calls es) kids ds hkv hd.2 k
  | .phantom .., _, _, _, hv, _ => hv.elim

theorem fillsKids_eq_pops {rd' : Reader} {σ : Val} : ∀ (cs : List Call) (ks : List Tree) (ds : List KDec),
    Tree.KidsValid P rd' σ cs ks → Tree.EveryDKids (NoFree P) ks ds → ∀ k,
      (Tree.fillsKids P rd ks ds).getD k [] = (Tree.popsKids P rd ks).getD k []
  | [], [], _, _, _, _ => by cases ‹List KDec› <;> simp [Tree.fillsKids, Tree.marksEKids, Tree.popsKids]
  | _ :: _, _ :: _, [], _, hd, _ => hd.elim
  | c :: cs, kid :: ks, d :: ds, hv, hd, 0 => by
    obtain ⟨-, hk, -⟩ := hv
    simp only [Tree.fillsKids, Tree.marksEKids, Tree.popsKids, List.map_cons, List.getD_cons_zero]
    split at hk
    · exact fills_eq_pops kid d hk hd.1
    · obtain ⟨⟨g, σg, rfl⟩, -⟩ := hk
      simp [Tree.marksE, Tree.pops]
  | c :: cs, kid :: ks, d :: ds, hv, hd, i + 1 => by
    have := fillsKids_eq_pops cs ks ds hv.2.2 hd.2 i
    simpa [Tree.fillsKids, Tree.marksEKids, Tree.popsKids] using this
  | [], _ :: _, _, hv, _, _ => hv.elim
  | _ :: _, [], _, hv, _, _ => hv.elim
end


end

end LeanVM.Guest.Memory
