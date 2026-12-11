/-
  LeanVM.Guest.B1.Sig.TopPops

  What both schemes' completeness shares: blocks of atoms, `match`es of atom arms and calls, with
  their pops.
-/

module

public import LeanVM.Guest.B1.Sig.PopsKit
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD

/-!
# Blocks, their pops, and the signatures' pushes

An atom pops an item (`atomItem`): a witness hint its stream and destination. A block of top-level
atoms, `match`es whose arms are atoms popping the same items (`armsAlike`), and calls (`topOkC`)
falls through, under a valuation taking an arm at each `match`, popping its items with each call's
entries spliced in (`topOkC_splicePops`). Where a `match`'s arms are atoms popping items of their
own (`topOkV`), the block pops, at each `match`, the items of the arm it takes (`topPopsV`,
`topOkV_splicePops`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Items -/

/-- What an atom pops: a witness hint's stream and destination. -/
def atomItem : Atom → Option (String × Dest)
  | .hint (.witness s d) => some (s, d)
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

/-! ## Arms popping items of their own -/

/-- Arms of atoms only. -/
def armsAtoms (arms : List (List Stmt)) : Bool := arms.all fun a => (armItems a).isSome

/-- Top-level atoms, `match`es of arms of atoms, and calls. -/
def topOkV : List Stmt → Bool
  | [] => true
  | .atom _ :: ss => topOkV ss
  | .match_ _ arms :: ss => armsAtoms arms && topOkV ss
  | .call .. :: ss => topOkV ss
  | _ :: _ => false

/-- The top-level calls. -/
def topCalls : List Stmt → Nat
  | [] => 0
  | .call .. :: ss => topCalls ss + 1
  | _ :: ss => topCalls ss

/-- The entries a top-level block pops, the `match` on `x` its arm `sel x`'s items, each call's
entries from `ks` in turn. -/
def topPopsV (rd : Reader) (σ : Val) (sel : V → Nat) : List Stmt → List (List Pop) → List Pop
  | [], _ => []
  | .atom a :: ss, ks => a.pops rd σ ++ topPopsV rd σ sel ss ks
  | .match_ x arms :: ss, ks =>
      ((armItems (arms.getD (sel x) [])).getD []).map (itemPop rd σ) ++ topPopsV rd σ sel ss ks
  | .call .. :: ss, ks => ks.headD [] ++ topPopsV rd σ sel ss ks.tail
  | _ :: ss, ks => topPopsV rd σ sel ss ks

/-- **A `match` of atom arms pops the items of the arm it takes.** -/
theorem armsAtoms_fallPops {x : V} {arms : List (List Stmt)} (h : armsAtoms arms = true) {k : ℕ}
    (hk : k < arms.length) (hk64 : k < 2 ^ 64 - 1) (hx : σ x = ofK (addressOfIndex k)) :
    FallPops rd σ [.match_ x arms] (((armItems (arms.getD k [])).getD []).map (itemPop rd σ)) := by
  have hs := List.all_eq_true.mp h _ (List.getElem_mem hk)
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hs
  rw [List.getD_eq_getElem _ _ hk, hl, Option.getD_some]
  exact FallPops.match_ hk hk64 hx (armItems_fallPops _ hl)

/-- **A block of atoms, `match`es of atom arms and calls pops, at each `match`, its arm's items**,
each call's entries spliced in, when each `match` on `x` takes the arm `sel x`. -/
theorem topOkV_splicePops (sel : V → Nat) : ∀ (ss : List Stmt) (ks : List (List Pop)), topOkV ss = true →
    topCalls ss = ks.length →
    (∀ p ∈ topMatchesC ss, sel p.1 < p.2 ∧ sel p.1 < 2 ^ 64 - 1 ∧ σ p.1 = ofK (addressOfIndex (sel p.1))) →
    SplicePops rd σ ss ks (topPopsV rd σ sel ss ks)
  | [], ks, _, hn, _ => by
    obtain rfl : ks = [] := List.eq_nil_of_length_eq_zero hn.symm
    exact ⟨[], rfl, rfl, rfl⟩
  | .atom a :: ss, ks, h, hn, hm => by
    have e := (SplicePops.of_fallPops (rd := rd) (σ := σ) (FallPops.atom a)).append
      (topOkV_splicePops sel ss ks h hn fun p hp => hm p (by simpa [topMatchesC] using hp))
    simpa [topPopsV] using e
  | .match_ x arms :: ss, ks, h, hn, hm => by
    simp only [topOkV, Bool.and_eq_true] at h
    obtain ⟨hk, hk64, hx⟩ := hm (x, arms.length) (by simp [topMatchesC])
    have e := (SplicePops.of_fallPops (armsAtoms_fallPops (rd := rd) h.1 hk hk64 hx)).append
      (topOkV_splicePops sel ss ks h.2 hn fun p hp => hm p (by simp [topMatchesC, hp]))
    simpa [topPopsV] using e
  | .call f args rets :: ss, ks, h, hn, hm => by
    obtain ⟨k, ks, rfl⟩ : ∃ k t, ks = k :: t := List.exists_cons_of_ne_nil (by
      rintro rfl; simp [topCalls] at hn)
    have e := (SplicePops.call (rd := rd) (σ := σ) f args rets k).append
      (topOkV_splicePops sel ss ks h (by simpa [topCalls] using hn) fun p hp => hm p (by simpa [topMatchesC] using hp))
    simpa [topPopsV] using e
  | .ite .. :: _, _, h, _, _ | .callIf .. :: _, _, h, _, _ | .dispatch .. :: _, _, h, _, _
  | .ret .. :: _, _, h, _, _ => by simp [topOkV] at h

/-! ## Items as a list, the arms left to choose -/

/-- A block's top-level items in order, each `match` its scrutinee and arms. -/
def topItemsS : List Stmt → List ((String × Dest) ⊕ (V × List (List Stmt)))
  | [] => []
  | .atom a :: ss => (atomItem a).toList.map Sum.inl ++ topItemsS ss
  | .match_ x arms :: ss => Sum.inr (x, arms) :: topItemsS ss
  | _ :: ss => topItemsS ss

/-- An item's entries, a `match`'s the items of its arm `sel x`. -/
def selItems (sel : V → Nat) : (String × Dest) ⊕ (V × List (List Stmt)) → List (String × Dest)
  | .inl i => [i]
  | .inr (x, arms) => (armItems (arms.getD (sel x) [])).getD []

/-- **A block without calls pops its items**, each `match` its chosen arm's. -/
theorem topPopsV_eq (sel : V → Nat) : ∀ (ss : List Stmt) (ks : List (List Pop)), topCalls ss = 0 →
    topPopsV rd σ sel ss ks = ((topItemsS ss).flatMap (selItems sel)).map (itemPop rd σ)
  | [], _, _ => rfl
  | .atom a :: ss, ks, h => by
    simp only [topPopsV, topItemsS, Atom.pops_item, List.flatMap_append, List.map_append,
      topPopsV_eq sel ss ks (by simpa [topCalls] using h)]
    cases atomItem a <;> rfl
  | .match_ x arms :: ss, ks, h => by
    simp only [topPopsV, topItemsS, List.flatMap_cons, List.map_append, selItems,
      topPopsV_eq sel ss ks (by simpa [topCalls] using h)]
  | .call .. :: _, _, h => by simp [topCalls] at h
  | .ite .. :: ss, ks, h | .callIf .. :: ss, ks, h | .dispatch .. :: ss, ks, h | .ret .. :: ss, ks, h => by
    simp only [topPopsV, topItemsS]
    exact topPopsV_eq sel ss ks (by simpa [topCalls] using h)

/-! ## The items' shape, the arms by scrutinee -/

/-- An item's shape: a `match` its scrutinee alone. -/
def shapeOf : (String × Dest) ⊕ (V × List (List Stmt)) → (String × Dest) ⊕ V
  | .inl i => .inl i
  | .inr (x, _) => .inr x

/-- The arms of the first `match` on `x`. -/
def armsAt : List ((String × Dest) ⊕ (V × List (List Stmt))) → V → List (List Stmt)
  | [], _ => []
  | .inl _ :: L, x => armsAt L x
  | .inr (y, arms) :: L, x => if y = x then arms else armsAt L x

/-- A shape's entries, a `match` on `x` the items of its arm `sel x` among `A x`. -/
def shapeItems (sel : V → Nat) (A : V → List (List Stmt)) : (String × Dest) ⊕ V → List (String × Dest)
  | .inl i => [i]
  | .inr x => (armItems ((A x).getD (sel x) [])).getD []

/-- **Items by shape**: with distinct scrutinees, the chosen arms' items are each scrutinee's arms'. -/
theorem flatMap_selItems (sel : V → Nat) : ∀ (L : List ((String × Dest) ⊕ (V × List (List Stmt)))),
    ((L.map shapeOf).filterMap Sum.getRight?).Nodup →
    L.flatMap (selItems sel) = (L.map shapeOf).flatMap (shapeItems sel (armsAt L))
  | [], _ => rfl
  | .inl i :: L, h => by
    simp only [List.flatMap_cons, List.map_cons, shapeOf, selItems, shapeItems]
    have h' : ((L.map shapeOf).filterMap Sum.getRight?).Nodup := by
      simpa only [List.map_cons, shapeOf, List.filterMap_cons, Sum.getRight?] using h
    rw [flatMap_selItems sel L h']
    rfl
  | .inr (x, arms) :: L, h => by
    simp only [List.map_cons, shapeOf, List.filterMap_cons, Sum.getRight?, List.nodup_cons] at h
    simp only [List.flatMap_cons, List.map_cons, shapeOf, selItems, shapeItems, armsAt, ↓reduceIte]
    rw [flatMap_selItems sel L h.2]
    refine congrArg _ (List.flatMap_congr fun e he => ?_)
    rcases e with i | y
    · rfl
    · have hy : y ≠ x := fun e => h.1 (by
        subst e
        exact List.mem_filterMap.mpr ⟨.inr y, he, rfl⟩)
      simp [shapeItems, Ne.symm hy]

/-! ## Items read through a map -/

variable {X : Type} [DecidableEq X]

/-- A value is a top-level number in `lo ..< hi` whose map term is `t`. -/
noncomputable def valOk (m : Map X) (lo hi : Nat) (v : V) (t : Tm X) : Bool :=
  v.path == [] && v.tag == 0 && decide (lo ≤ v.idx) && decide (v.idx < hi) && (m.e v.idx).1.eqb t

theorem valOk_sound {m : Map X} {lo hi : Nat} {v : V} {t : Tm X} (h : valOk m lo hi v t = true) (ρ : X → E)
    {σ : Val} (hσ : ∀ k, lo ≤ k → k < hi → σ (.n k) = m.sig ρ (.n k)) : σ v = t.eval ρ := by
  simp only [valOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, ht⟩, hlo⟩, hhi⟩, he⟩ := h
  obtain ⟨p, tg, k⟩ := v
  simp only at hp ht hlo hhi he
  subst hp ht
  rw [hσ k hlo hhi]
  show (m.e k).1.eval ρ = _
  rw [Tm.eqb_sound he]

/-- Items whose stack cells read through a map are the expected terms. -/
noncomputable def itemsOk (m : Map X) (lo hi : Nat) : List (String × Dest) → List (String × List (Tm X)) → Bool
  | [], [] => true
  | (s, .stack vs) :: is, (s', ts) :: es =>
      s == s' && vs.length == ts.length && (vs.zip ts).all (fun p => valOk m lo hi p.1 p.2) && itemsOk m lo hi is es
  | _, _ => false

/-- **Items read through a map pop their terms' words.** -/
theorem itemsOk_pops {m : Map X} {lo hi : Nat} (ρ : X → E) {σ : Val}
    (hσ : ∀ k, lo ≤ k → k < hi → σ (.n k) = m.sig ρ (.n k)) :
    ∀ (is : List (String × Dest)) (es : List (String × List (Tm X))), itemsOk m lo hi is es = true →
      is.map (itemPop rd σ) = es.map fun e => (e.1, e.2.map (Tm.eval ρ))
  | [], [], _ => rfl
  | (s, .stack vs) :: is, (s', ts) :: es, h => by
    simp only [itemsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hs, hl⟩, hv⟩, hr⟩ := h
    subst hs
    rw [List.map_cons, List.map_cons, itemsOk_pops ρ hσ is es hr]
    refine congrArg (· :: _) (Prod.ext rfl ?_)
    show vs.map σ = ts.map (Tm.eval ρ)
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1
    rw [List.getElem_map, List.getElem_map]
    exact valOk_sound (hv (vs[i], ts[i]'(by omega)) (List.mem_iff_getElem.mpr
      ⟨i, by simp [hl]; omega, by simp⟩)) ρ hσ
  | [], _ :: _, h | _ :: _, [], h | (_, .heap ..) :: _, _ :: _, h => by simp [itemsOk] at h

/-- An arm of atoms whose items read through a map are the expected terms. -/
noncomputable def armOk (m : Map X) (lo hi : Nat) (arm : List Stmt) (es : List (String × List (Tm X))) : Bool :=
  match armItems arm with
  | some is => itemsOk m lo hi is es
  | none => false

theorem armOk_pops {m : Map X} {lo hi : Nat} (ρ : X → E) {σ : Val}
    (hσ : ∀ k, lo ≤ k → k < hi → σ (.n k) = m.sig ρ (.n k)) {arm : List Stmt} {es : List (String × List (Tm X))}
    (h : armOk m lo hi arm es = true) :
    ((armItems arm).getD []).map (itemPop rd σ) = es.map fun e => (e.1, e.2.map (Tm.eval ρ)) := by
  unfold armOk at h
  split at h
  · rename_i is he
    rw [he, Option.getD_some]
    exact itemsOk_pops ρ hσ is es h
  · simp at h

end
end LeanVM.Guest.B1.Sig
