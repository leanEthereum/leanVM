/-
  LeanVM.Guest.B1.Sig.TopPops

  What both schemes' completeness shares: blocks of atoms, `match`es whose arms pop alike and calls,
  with their pops; the pushes as the guest pops them.
-/

module

public import LeanVM.Guest.B1.Sig.PopsKit
public import Statement.LeanVmGuestProver
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD

/-!
# Blocks, their pops, and the signatures' pushes

An atom pops an item (`atomItem`): a witness hint its stream and destination, a `KECCAK`'s hinted
value its stream and no cells. A block of top-level atoms, `match`es whose arms are atoms popping the
same items (`armsAlike`), and calls (`topOkC`) falls through, under a valuation taking an arm at each
`match`, popping its items with each call's entries spliced in (`topOkC_splicePops`).

The guest pops a `KECCAK`'s hinted value with no words, where the pushes hold its two cells:
`freeMute fr qs` is the pushes `qs` with each entry of a stream of `fr` emptied, which they match
(`freeMute_match`); `sameStreams_of_split` compares the two kinds of streams apart.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

theorem PopMatch.fst {p q : Pop} (h : PopMatch p q) : p.1 = q.1 := by
  rcases h with rfl | ⟨h, -, -⟩
  · rfl
  · exact h

theorem PopsMatch.filter (s : String) : ∀ {a b : List Pop}, PopsMatch a b →
    PopsMatch (a.filter (·.1 == s)) (b.filter (·.1 == s))
  | [], [], _ => trivial
  | p :: a, q :: b, ⟨h, t⟩ => by
    rw [List.filter_cons, List.filter_cons, PopMatch.fst h]
    split
    · exact ⟨h, PopsMatch.filter s t⟩
    · exact PopsMatch.filter s t
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- **Pops matching pushes entry by entry match them stream by stream.** -/
theorem PopsMatch.sameStreams {a b : List Pop} (h : PopsMatch a b) : SameStreams a b := fun s => h.filter s

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Items -/

/-- What an atom pops: a witness hint's stream and destination, a `KECCAK`'s hinted value's stream
and no cells. -/
def atomItem : Atom → Option (String × Dest)
  | .hint (.witness s d) => some (s, d)
  | .hint (.keccakFree s) => some (s, .stack [])
  | _ => none

/-- An item's entry: its stream and its destination's words. -/
def itemPop (rd : Reader) (σ : Val) (p : String × Dest) : Pop := (p.1, p.2.words rd σ)

/-- An arm's items, if it is atoms only. -/
def armItems : List Stmt → Option (List (String × Dest))
  | [] => some []
  | .atom a :: ss => (armItems ss).map ((atomItem a).toList ++ ·)
  | _ :: _ => none

/-- Arms of atoms only, popping the same items. -/
def armsAlike : List (List Stmt) → Bool
  | [] => true
  | a :: as => (armItems a).isSome && as.all fun b => armItems b == armItems a

/-- Top-level atoms, `match`es of arms popping alike, and calls. -/
def topOkC : List Stmt → Bool
  | [] => true
  | .atom _ :: ss => topOkC ss
  | .match_ _ arms :: ss => armsAlike arms && topOkC ss
  | .call .. :: ss => topOkC ss
  | _ :: _ => false

/-- The top-level items, a `match`'s its first arm's, and the calls (`none`), in order. -/
def topItems : List Stmt → List (Option (String × Dest))
  | [] => []
  | .atom a :: ss => (atomItem a).toList.map some ++ topItems ss
  | .match_ _ arms :: ss => ((armItems (arms.headD [])).getD []).map some ++ topItems ss
  | .call .. :: ss => none :: topItems ss
  | _ :: ss => topItems ss

/-- The top-level `match`es: their scrutinees and arm counts. -/
def topMatchesC : List Stmt → List (V × Nat)
  | [] => []
  | .match_ x arms :: ss => (x, arms.length) :: topMatchesC ss
  | _ :: ss => topMatchesC ss

/-- The calls among the items. -/
def nCalls : List (Option (String × Dest)) → Nat
  | [] => 0
  | none :: is => nCalls is + 1
  | some _ :: is => nCalls is

/-- The items' pops, each call's entries from `ks` in turn. -/
def itemPops (rd : Reader) (σ : Val) : List (Option (String × Dest)) → List (List Pop) → List Pop
  | [], _ => []
  | some p :: is, ks => itemPop rd σ p :: itemPops rd σ is ks
  | none :: is, ks => ks.headD [] ++ itemPops rd σ is ks.tail

variable {rd : Reader} {σ : Val}

theorem Atom.pops_item (a : Atom) : a.pops rd σ = (atomItem a).toList.map (itemPop rd σ) := by
  cases a with
  | hint h => cases h <;> rfl
  | _ => rfl

theorem nCalls_some_append (l : List (String × Dest)) (is : List (Option (String × Dest))) :
    nCalls (l.map some ++ is) = nCalls is := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem itemPops_some_append (l : List (String × Dest)) (is : List (Option (String × Dest))) (ks : List (List Pop)) :
    itemPops rd σ (l.map some ++ is) ks = l.map (itemPop rd σ) ++ itemPops rd σ is ks := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- Items without calls pop their entries. -/
theorem itemPops_some (l : List (String × Dest)) (ks : List (List Pop)) :
    itemPops rd σ (l.map some) ks = l.map (itemPop rd σ) := by
  have := itemPops_some_append (rd := rd) (σ := σ) l [] ks
  rwa [List.append_nil, show itemPops rd σ [] ks = [] from rfl, List.append_nil] at this

theorem armItems_fallPops : ∀ (ss : List Stmt) {l : List (String × Dest)}, armItems ss = some l →
    FallPops rd σ ss (l.map (itemPop rd σ))
  | [], _, h => by cases h; exact FallPops.nil
  | .atom a :: ss, l, h => by
    simp only [armItems, Option.map_eq_some_iff] at h
    obtain ⟨l', h', rfl⟩ := h
    rw [List.map_append, ← Atom.pops_item]
    exact (armItems_fallPops ss h').cons_atom
  | .ite .. :: _, _, h | .match_ .. :: _, _, h | .call .. :: _, _, h | .callIf .. :: _, _, h
  | .dispatch .. :: _, _, h | .ret .. :: _, _, h => by simp [armItems] at h

/-- **A `match` of arms popping alike pops its first arm's items**, whichever arm it takes. -/
theorem armsAlike_fallPops {x : V} {arms : List (List Stmt)} (h : armsAlike arms = true) {k : ℕ}
    (hk : k < arms.length) (hk64 : k < 2 ^ 64 - 1) (hx : σ x = ofK (addressOfIndex k)) :
    FallPops rd σ [.match_ x arms] (((armItems (arms.headD [])).getD []).map (itemPop rd σ)) := by
  rcases arms with _ | ⟨a, as⟩
  · exact absurd hk (Nat.not_lt_zero _)
  simp only [armsAlike, Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨l, hl⟩, hall⟩ := h
  have hkl : armItems (a :: as)[k] = some l := by
    cases k with
    | zero => exact hl
    | succ j => rw [List.getElem_cons_succ, hall _ (List.getElem_mem _), hl]
  simp only [List.headD_cons, hl, Option.getD_some]
  exact FallPops.match_ hk hk64 hx (armItems_fallPops _ hkl)

/-- **A block of atoms, `match`es of arms popping alike and calls pops its items**, each call's
entries spliced in, when each `match` takes an arm. -/
theorem topOkC_splicePops : ∀ (ss : List Stmt) (ks : List (List Pop)), topOkC ss = true →
    nCalls (topItems ss) = ks.length →
    (∀ p ∈ topMatchesC ss, ∃ k < p.2, k < 2 ^ 64 - 1 ∧ σ p.1 = ofK (addressOfIndex k)) →
    SplicePops rd σ ss ks (itemPops rd σ (topItems ss) ks)
  | [], ks, _, hn, _ => by
    obtain rfl : ks = [] := List.eq_nil_of_length_eq_zero hn.symm
    exact ⟨[], rfl, rfl, rfl⟩
  | .atom a :: ss, ks, h, hn, hm => by
    simp only [topItems, nCalls_some_append] at hn ⊢
    rw [itemPops_some_append, ← Atom.pops_item]
    exact (SplicePops.of_fallPops (FallPops.atom a)).append
      (topOkC_splicePops ss ks h hn fun p hp => hm p (by simpa [topMatchesC] using hp))
  | .match_ x arms :: ss, ks, h, hn, hm => by
    simp only [topOkC, Bool.and_eq_true] at h
    simp only [topItems, nCalls_some_append] at hn ⊢
    obtain ⟨k, hk, hk64, hx⟩ := hm (x, arms.length) (by simp [topMatchesC])
    rw [itemPops_some_append]
    exact (SplicePops.of_fallPops (armsAlike_fallPops h.1 hk hk64 hx)).append
      (topOkC_splicePops ss ks h.2 hn fun p hp => hm p (by simp [topMatchesC, hp]))
  | .call f args rets :: ss, ks, h, hn, hm => by
    obtain ⟨k, ks, rfl⟩ : ∃ k t, ks = k :: t := List.exists_cons_of_ne_nil (by
      rintro rfl; simp [topItems, nCalls] at hn)
    exact (SplicePops.call f args rets k).append
      (topOkC_splicePops ss ks h (by simpa [topItems, nCalls] using hn) fun p hp => hm p (by simpa [topMatchesC] using hp))
  | .ite .. :: _, _, h, _, _ | .callIf .. :: _, _, h, _, _ | .dispatch .. :: _, _, h, _, _
  | .ret .. :: _, _, h, _, _ => by simp [topOkC] at h

/-- A block with no calls that splices nothing falls through. -/
theorem fallPops_of_splicePops {ss : List Stmt} {ps : List Pop} (h : SplicePops rd σ ss [] ps) :
    FallPops rd σ ss ps := by
  obtain ⟨es, hw, hc, rfl⟩ := h
  have hc' : calls es = [] := List.eq_nil_of_length_eq_zero hc
  exact ⟨es, hw, hc', (splice_nil_of_calls es hc').symm⟩

/-- **A body ending in a `return`** after a block popping `ps` returns popping `ps`. -/
theorem retPops_of_getLast {ss : List Stmt} {vs : List V} {ps : List Pop}
    (h : ss.getLast? = some (.ret vs)) (hf : FallPops rd σ ss.dropLast ps) :
    ∃ es, walk σ ss = .ret es vs ∧ calls es = [] ∧ evPops rd σ es = ps := by
  have e := List.dropLast_append_getLast? _ h
  rw [← e]
  exact retPops_of_fallPops hf

/-- Every entry's term is the map's. -/
def termsOk {X : Type} [DecidableEq X] (m : Map X) (l : List (ℕ × Tm X)) : Bool :=
  l.all fun p => (m.e p.1).1.eqb p.2

theorem termsOk_sound {X : Type} [DecidableEq X] {m : Map X} {l : List (ℕ × Tm X)} (h : termsOk m l = true)
    (ρ : X → E) {k : ℕ} {t : Tm X} (hk : (k, t) ∈ l) : m.sig ρ (.n k) = t.eval ρ := by
  have := Tm.eqb_sound (List.all_eq_true.mp h _ hk)
  show (m.e k).1.eval ρ = _
  rw [this]

/-! ## Pops against pushes -/

section Match

variable {a b : List Pop}

/-- **The pushes as the guest pops them**: each entry of a `KECCAK` hinted value's stream (`fr`) with no words. -/
def freeMute (fr : List String) (qs : List Pop) : List Pop :=
  qs.map fun q => if fr.contains q.1 then (q.1, []) else q

theorem freeMute_append (fr : List String) (qs qs' : List Pop) :
    freeMute fr (qs ++ qs') = freeMute fr qs ++ freeMute fr qs' := List.map_append

/-- An 18-byte value's two cells. -/
theorem valueCells_length (v : HashSig.Digest) : (Prover.valueCells v).length = 2 := by
  simp [Prover.valueCells, Prover.cellsOfBytes, HashSig.littleEndianBytes]

/-- **The guest's pops match the pushes**, each hinted value's two cells. -/
theorem freeMute_match {fr : List String} : ∀ {qs : List Pop},
    (∀ q ∈ qs, fr.contains q.1 = true → q.2.length = 2) → PopsMatch (freeMute fr qs) qs
  | [], _ => trivial
  | q :: qs, h => by
    refine ⟨?_, freeMute_match fun q' hq' => h q' (List.mem_cons_of_mem _ hq')⟩
    show PopMatch (if fr.contains q.1 then (q.1, []) else q) q
    split
    · exact .inr ⟨rfl, rfl, h q (List.mem_cons_self ..) ‹_›⟩
    · exact .inl rfl

/-- The pushes of `fr`'s streams as the guest pops them: their streams, with no words. -/
theorem freeMute_filter (fr : List String) (qs : List Pop) :
    freeMute fr (qs.filter (fr.contains ·.1)) = ((qs.map Prod.fst).filter fr.contains).map fun s => (s, []) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : fr.contains q.1 = true
    · simp only [List.filter_cons, List.map_cons, h, ↓reduceIte, freeMute, List.map_cons] at ih ⊢
      exact congrArg _ ih
    · simp only [List.filter_cons, List.map_cons, h, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

/-- Each stream of a list is in its part of `fr`'s streams or in the other. -/
theorem filter_split (fr : List String) (a : List Pop) (s : String) :
    a.filter (·.1 == s) =
      if fr.contains s then (a.filter (fr.contains ·.1)).filter (·.1 == s)
      else (a.filter (!fr.contains ·.1)).filter (·.1 == s) := by
  split <;> rw [List.filter_filter] <;> refine List.filter_congr fun p _ => ?_ <;>
    by_cases e : p.1 = s <;> simp_all

/-- **Two lists agree stream by stream** when the entries of `fr`'s streams do and the others do. -/
theorem sameStreams_of_split (fr : List String)
    (hk : SameStreams (a.filter (!fr.contains ·.1)) (b.filter (!fr.contains ·.1)))
    (hf : SameStreams (a.filter (fr.contains ·.1)) (b.filter (fr.contains ·.1))) : SameStreams a b := by
  intro s
  rw [filter_split fr a s, filter_split fr b s]
  split
  · exact hf s
  · exact hk s

end Match

end
end LeanVM.Guest.B1.Sig
