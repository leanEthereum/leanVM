/-
  LeanVM.Guest.B1.Sig.TopPops

  What both schemes' completeness shares: what a block of atoms, `match`es of atom arms and calls pops,
  read through a link's map.
-/

module

public import LeanVM.Guest.B1.Sig.PopsKit
public import LeanVM.Guest.Ref.Link
public import LeanVM.Core.Memory.Tree
import Mathlib.Data.List.GetD
import Mathlib.Tactic.SplitIfs

/-!
# Blocks and their pops

An atom pops an item (`atomItem`): a witness hint its stream and destination. What a block of top-level atoms,
`match`es of atom arms and calls pops is written over a link's names (`PopExp`) and decided against the block through
the link's map (`chkS`): a witness hint pops its terms' words, a `match` on a term `t` the items of the arm that `t`'s
word names, a call its callee's entries (`chkS_splicePops`). Its calls and its atoms are those at its top level and in
its arms (`calls_chkS`, `atoms_chkS`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Protocol.Verifier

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

variable {rd : Reader} {σ : Val}

theorem Atom.pops_item (a : Atom) : a.pops rd σ = (atomItem a).toList.map (itemPop rd σ) := by
  cases a with
  | hint h => cases h <;> rfl
  | _ => rfl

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

/-- A block with no calls that splices nothing falls through. -/
theorem fallPops_of_splicePops {ss : List Stmt} {ps : List Pop} (h : SplicePops rd σ ss [] ps) :
    FallPops rd σ ss ps := by
  obtain ⟨es, hw, hc, rfl⟩ := h
  have hc' : calls es = [] := List.eq_nil_of_length_eq_zero hc
  exact ⟨es, hw, hc', (splice_nil_of_calls es hc').symm⟩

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

/-! ## Expected pops -/

/-- What a statement is expected to pop, read through a map: a witness hint's stream and its
cells' terms; a `match` on a term among `n` arms, arm `v` popping the items `A v`; a call. -/
inductive PopExp (X : Type) where
  | item (s : String) (ts : List (Tm X))
  | mat (t : Tm X) (n : ℕ) (A : ℕ → List (String × List (Tm X)))
  | call

/-- A block pops as expected: each hint its item's terms, each `match` on its term with its arm
count and each arm its items, each call in turn (atoms without a hint skipped). -/
noncomputable def chkS (m : Map X) (lo hi : ℕ) : List Stmt → List (PopExp X) → Bool
  | [], [] => true
  | .atom a :: ss, es =>
      match atomItem a, es with
      | none, es => chkS m lo hi ss es
      | some i, .item s ts :: es => itemsOk m lo hi [i] [(s, ts)] && chkS m lo hi ss es
      | some _, _ => false
  | .match_ x arms :: ss, .mat t n A :: es =>
      valOk m lo hi x t && arms.length == n &&
        (List.range n).all (fun v => armOk m lo hi (arms.getD v []) (A v)) && chkS m lo hi ss es
  | .call .. :: ss, .call :: es => chkS m lo hi ss es
  | _, _ => false

/-- An item's entry: its stream and its terms' words. -/
abbrev expItem (ρ : X → E) (e : String × List (Tm X)) : Pop := (e.1, e.2.map (Tm.eval ρ))

/-- The entries an expected block pops: a `match`'s arm the exponent of its term's word, each
call's entries from `ks` in turn. -/
noncomputable def expPops (ρ : X → E) : List (PopExp X) → List (List Pop) → List Pop
  | [], _ => []
  | .item s ts :: es, ks => expItem ρ (s, ts) :: expPops ρ es ks
  | .mat t _ A :: es, ks => (A (Memory.logG (t.eval ρ))).map (expItem ρ) ++ expPops ρ es ks
  | .call :: es, ks => ks.headD [] ++ expPops ρ es ks.tail

/-- The calls expected. -/
def expCalls : List (PopExp X) → ℕ
  | [] => 0
  | .call :: es => expCalls es + 1
  | _ :: es => expCalls es

/-- The `match`es expected: their terms and arm counts. -/
def matsOf : List (PopExp X) → List (Tm X × ℕ)
  | [] => []
  | .mat t n _ :: es => (t, n) :: matsOf es
  | _ :: es => matsOf es

omit [DecidableEq X] in
theorem mem_matsOf {t : Tm X} {n : ℕ} {A : ℕ → List (String × List (Tm X))} :
    ∀ {es : List (PopExp X)}, PopExp.mat t n A ∈ es → (t, n) ∈ matsOf es
  | [], h => by cases h
  | e :: es, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · have := mem_matsOf h
      cases e <;> simp [matsOf, this]

/-- **A block popping as expected pops the expected entries**: under a valuation whose words on
`lo ..< hi` are the map's, each `match` taking the arm its term's word names. -/
theorem chkS_splicePops {m : Map X} {lo hi : ℕ} {rd : Reader} {σ : Val} (ρ : X → E)
    (hσ : ∀ k, lo ≤ k → k < hi → σ (.n k) = m.sig ρ (.n k)) :
    ∀ (ss : List Stmt) (es : List (PopExp X)) (ks : List (List Pop)), chkS m lo hi ss es = true →
      expCalls es = ks.length →
      (∀ t n A, PopExp.mat t n A ∈ es → ∃ k < n, k < 2 ^ 64 - 1 ∧ t.eval ρ = ofK (addressOfIndex k)) →
      SplicePops rd σ ss ks (expPops ρ es ks)
  | [], [], ks, _, hn, _ => by
    obtain rfl : ks = [] := List.eq_nil_of_length_eq_zero hn.symm
    exact ⟨[], rfl, rfl, rfl⟩
  | .atom a :: ss, es, ks, h, hn, hm => by
    cases ha : atomItem a with
    | none =>
      simp only [chkS, ha] at h
      have e := (SplicePops.of_fallPops (rd := rd) (σ := σ) (FallPops.atom a)).append
        (chkS_splicePops ρ hσ ss es ks h hn hm)
      rwa [Atom.pops_item, ha, Option.toList_none, List.map_nil, List.nil_append, List.nil_append] at e
    | some i =>
      rcases es with _ | ⟨_ | _ | _, es⟩ <;> simp only [chkS, ha, Bool.false_eq_true] at h
      rename_i s ts
      rw [Bool.and_eq_true] at h
      have e := (SplicePops.of_fallPops (rd := rd) (σ := σ) (FallPops.atom a)).append
        (chkS_splicePops ρ hσ ss es ks h.2 (by simpa [expCalls] using hn)
          fun t n A hA => hm t n A (List.mem_cons_of_mem _ hA))
      rw [Atom.pops_item, ha, Option.toList_some, itemsOk_pops ρ hσ _ _ h.1, List.nil_append] at e
      exact e
  | .match_ x arms :: ss, .mat t n A :: es, ks, h, hn, hm => by
    simp only [chkS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨hx, hl⟩, ha⟩, hr⟩ := h
    obtain ⟨k, hk, hk64, ht⟩ := hm t n A List.mem_cons_self
    have hxk : σ x = ofK (addressOfIndex k) := (valOk_sound hx ρ hσ).trans ht
    have hok := ha k hk
    have hkl : k < arms.length := hl ▸ hk
    unfold armOk at hok
    split at hok
    · rename_i l hl'
      have hf : FallPops rd σ [.match_ x arms] (l.map (itemPop rd σ)) := by
        refine FallPops.match_ hkl hk64 hxk ?_
        rw [← List.getD_eq_getElem _ [] hkl]
        exact armItems_fallPops _ hl'
      have e := (SplicePops.of_fallPops hf).append (chkS_splicePops ρ hσ ss es ks hr (by simpa [expCalls] using hn)
        fun t n A hA => hm t n A (List.mem_cons_of_mem _ hA))
      rw [List.nil_append, itemsOk_pops ρ hσ _ _ hok] at e
      simpa only [expPops, ht, Memory.logG_spec hk64, List.singleton_append] using e
    · cases hok
  | .call f args rets :: ss, .call :: es, ks, h, hn, hm => by
    obtain ⟨k, ks, rfl⟩ : ∃ k t, ks = k :: t := List.exists_cons_of_ne_nil (by
      rintro rfl; simp [expCalls] at hn)
    exact (SplicePops.call (rd := rd) (σ := σ) f args rets k).append
      (chkS_splicePops ρ hσ ss es ks h (by simpa [expCalls] using hn)
        fun t n A hA => hm t n A (List.mem_cons_of_mem _ hA))
  | [], _ :: _, _, h, _, _ | .match_ .. :: _, [], _, h, _, _ | .match_ .. :: _, .item .. :: _, _, h, _, _
  | .match_ .. :: _, .call :: _, _, h, _, _ | .call .. :: _, [], _, h, _, _
  | .call .. :: _, .item .. :: _, _, h, _, _ | .call .. :: _, .mat .. :: _, _, h, _, _
  | .ite .. :: _, _, _, h, _, _ | .callIf .. :: _, _, _, h, _, _ | .dispatch .. :: _, _, _, h, _, _
  | .ret .. :: _, _, _, h, _, _ => by simp [chkS] at h

/-- The values a block returns, if it is a `return`. -/
def lastRet : Option Stmt → Option (List V)
  | some (.ret vs) => some vs
  | _ => none

theorem lastRet_eq {x : Option Stmt} {vs : List V} (h : lastRet x = some vs) : x = some (.ret vs) := by
  rcases x with _ | s
  · cases h
  · cases s <;> simp_all [lastRet]

/-! ## Runs of names -/

/-- A run of `n` names' terms. -/
def runE (n : ℕ) (f : ℕ → X) : List (Tm X) := (List.range n).map fun j => .v (f j)

/-- A hint's expected item: `n` names' terms. -/
def runI (s : String) (n : ℕ) (f : ℕ → X) : PopExp X := .item s (runE n f)

/-- A `match` whose arms pop nothing. -/
def matN (x : X) (n : ℕ) : PopExp X := .mat (.v x) n fun _ => []

/-! ## Expected pops of calls-free blocks -/

omit [DecidableEq X] in
theorem expPops_append_nc {ρ : X → E} : ∀ (a b : List (PopExp X)) (ks : List (List Pop)), expCalls a = 0 →
    expPops ρ (a ++ b) ks = expPops ρ a [] ++ expPops ρ b ks
  | [], _, _, _ => rfl
  | .item s ts :: a, b, ks, h => by
    rw [List.cons_append, expPops, expPops, expPops_append_nc a b ks (by simpa [expCalls] using h)]
    rfl
  | .mat t n A :: a, b, ks, h => by
    rw [List.cons_append, expPops, expPops, expPops_append_nc a b ks (by simpa [expCalls] using h),
      List.append_assoc]
  | .call :: _, _, _, h => by simp [expCalls] at h

omit [DecidableEq X] in
theorem expCalls_append (a b : List (PopExp X)) : expCalls (a ++ b) = expCalls a + expCalls b := by
  induction a with
  | nil => simp [expCalls]
  | cons e a ih =>
    cases e with
    | item s ts => simpa [expCalls] using ih
    | mat t n A => simpa [expCalls] using ih
    | call =>
      simp only [List.cons_append, expCalls, ih]
      omega

omit [DecidableEq X] in
theorem expCalls_flatMap_nc {α : Type} (f : α → List (PopExp X)) (hf : ∀ x, expCalls (f x) = 0) :
    ∀ l : List α, expCalls (l.flatMap f) = 0
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, expCalls_append, hf x, expCalls_flatMap_nc f hf l]

omit [DecidableEq X] in
theorem expPops_flatMap_nc {α : Type} {ρ : X → E} (f : α → List (PopExp X)) (hf : ∀ x, expCalls (f x) = 0) :
    ∀ l : List α, expPops ρ (l.flatMap f) [] = l.flatMap fun x => expPops ρ (f x) []
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, expPops_append_nc _ _ _ (hf x), expPops_flatMap_nc f hf l, List.flatMap_cons]

omit [DecidableEq X] in
/-- Dispatches whose arms pop nothing pop nothing. -/
theorem expPops_mats {α : Type} {ρ : X → E} (f : α → X) (n : ℕ) :
    ∀ l : List α, expPops ρ (l.map fun a => matN (f a) n) [] = []
  | [] => rfl
  | _ :: l => expPops_mats f n l

/-! ## The calls of a checked block -/

section Calls

/-- The top-level calls: their callees, arguments and returns. -/
def callsOf : List Stmt → List (FnId × List V × List V)
  | [] => []
  | .call f args rets :: ss => (f, args, rets) :: callsOf ss
  | _ :: ss => callsOf ss

theorem walkArms_fall {σ : Val} {x : V} {es : List Ev} :
    ∀ (arms : List (List Stmt)) (j : ℕ), walkArms σ x j arms = .fall es → ∃ b ∈ arms, walk σ b = .fall es
  | [], _, h => by rw [walkArms] at h; cases h
  | a :: as, j, h => by
    rw [walkArms] at h
    split_ifs at h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hw⟩ := walkArms_fall as (j + 1) h
      exact ⟨b, List.mem_cons_of_mem _ hb, hw⟩

theorem calls_armItems {σ : Val} : ∀ (ss : List Stmt) {l : List (String × Dest)} {es : List Ev},
    armItems ss = some l → walk σ ss = .fall es → calls es = []
  | [], _, _, _, hw => by rw [walk] at hw; cases hw; rfl
  | .atom a :: ss, l, es, h, hw => by
    simp only [armItems, Option.map_eq_some_iff] at h
    obtain ⟨l', h', -⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rw [calls_append', calls_armItems ss h' h2]
    rfl
  | .ite .. :: _, _, _, h, _ | .match_ .. :: _, _, _, h, _ | .call .. :: _, _, _, h, _
  | .callIf .. :: _, _, _, h, _ | .dispatch .. :: _, _, _, h, _ | .ret .. :: _, _, _, h, _ => by
    simp [armItems] at h

/-- **The calls a checked block sets up** are its top-level calls, each entered. -/
theorem calls_chkS {m : Map X} {lo hi : ℕ} {σ : Val} :
    ∀ (ss : List Stmt) (es : List (PopExp X)) {evs : List Ev}, chkS m lo hi ss es = true →
      walk σ ss = .fall evs → calls evs = (callsOf ss).map fun c => ⟨c.1, c.2.1, c.2.2, true⟩
  | [], _, _, _, hw => by rw [walk] at hw; cases hw; rfl
  | .atom a :: ss, es, evs, h, hw => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    have hr : ∃ es', chkS m lo hi ss es' = true := by
      cases ha : atomItem a with
      | none => simp only [chkS, ha] at h; exact ⟨_, h⟩
      | some i =>
        rcases es with _ | ⟨_ | _ | _, es⟩ <;> simp only [chkS, ha, Bool.false_eq_true, Bool.and_eq_true] at h
        exact ⟨_, h.2⟩
    obtain ⟨es', hr⟩ := hr
    rw [calls_append', calls_chkS ss es' hr h2]
    rfl
  | .match_ x arms :: ss, .mat t n A :: es, evs, h, hw => by
    simp only [chkS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨-, hl⟩, ha⟩, hr⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    obtain ⟨b, hb, hwb⟩ := walkArms_fall arms 0 h1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hok := ha k (hl ▸ hk)
    rw [List.getD_eq_getElem _ _ hk] at hok
    unfold armOk at hok
    split at hok
    · rename_i l hl'
      rw [calls_append', calls_armItems _ hl' hwb, calls_chkS ss es hr h2]
      rfl
    · cases hok
  | .call f args rets :: ss, .call :: es, evs, h, hw => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rw [calls_append', calls_chkS ss es h h2]
    rfl
  | .match_ .. :: _, [], _, h, _ | .match_ .. :: _, .item .. :: _, _, h, _
  | .match_ .. :: _, .call :: _, _, h, _ | .call .. :: _, [], _, h, _
  | .call .. :: _, .item .. :: _, _, h, _ | .call .. :: _, .mat .. :: _, _, h, _
  | .ite .. :: _, _, _, h, _ | .callIf .. :: _, _, _, h, _ | .dispatch .. :: _, _, _, h, _
  | .ret .. :: _, _, _, h, _ => by simp [chkS] at h

/-- A statement's atom. -/
def Stmt.atom? : Stmt → Option Atom
  | .atom a => some a
  | _ => none

/-- The top-level atoms and the atoms of the `match`es' arms. -/
def atomsOf : List Stmt → List Atom
  | [] => []
  | .atom a :: ss => a :: atomsOf ss
  | .match_ _ arms :: ss => arms.flatten.filterMap Stmt.atom? ++ atomsOf ss
  | _ :: ss => atomsOf ss

theorem atoms_armItems {σ : Val} : ∀ (ss : List Stmt) {l : List (String × Dest)} {es : List Ev},
    armItems ss = some l → walk σ ss = .fall es → ∀ a, Ev.atom a ∈ es → Stmt.atom a ∈ ss
  | [], _, _, _, hw, _, he => by rw [walk] at hw; cases hw; cases he
  | .atom b :: ss, l, es, h, hw, a, he => by
    simp only [armItems, Option.map_eq_some_iff] at h
    obtain ⟨l', h', -⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rcases List.mem_append.mp he with he | he
    · rw [List.mem_singleton, Ev.atom.injEq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (atoms_armItems ss h' h2 a he)
  | .ite .. :: _, _, _, h, _, _, _ | .match_ .. :: _, _, _, h, _, _, _ | .call .. :: _, _, _, h, _, _, _
  | .callIf .. :: _, _, _, h, _, _, _ | .dispatch .. :: _, _, _, h, _, _, _ | .ret .. :: _, _, _, h, _, _, _ => by
    simp [armItems] at h

/-- **The atoms a checked block runs** are among its atoms and its arms'. -/
theorem atoms_chkS {m : Map X} {lo hi : ℕ} {σ : Val} :
    ∀ (ss : List Stmt) (es : List (PopExp X)) {evs : List Ev}, chkS m lo hi ss es = true →
      walk σ ss = .fall evs → ∀ a, Ev.atom a ∈ evs → a ∈ atomsOf ss
  | [], _, _, _, hw, _, he => by rw [walk] at hw; cases hw; cases he
  | .atom b :: ss, es, evs, h, hw, a, he => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    have hr : ∃ es', chkS m lo hi ss es' = true := by
      cases ha : atomItem b with
      | none => simp only [chkS, ha] at h; exact ⟨_, h⟩
      | some i =>
        rcases es with _ | ⟨_ | _ | _, es⟩ <;> simp only [chkS, ha, Bool.false_eq_true, Bool.and_eq_true] at h
        exact ⟨_, h.2⟩
    obtain ⟨es', hr⟩ := hr
    rcases List.mem_append.mp he with he | he
    · rw [List.mem_singleton, Ev.atom.injEq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (atoms_chkS ss es' hr h2 a he)
  | .match_ x arms :: ss, .mat t n A :: es, evs, h, hw, a, he => by
    simp only [chkS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨-, hl⟩, ha⟩, hr⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    obtain ⟨b, hb, hwb⟩ := walkArms_fall arms 0 h1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hok := ha k (hl ▸ hk)
    rw [List.getD_eq_getElem _ _ hk] at hok
    unfold armOk at hok
    split at hok
    · rename_i l hl'
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨_, List.mem_flatten.mpr ⟨_, hb, atoms_armItems _ hl' hwb a he⟩, rfl⟩)
      · exact List.mem_append_right _ (atoms_chkS ss es hr h2 a he)
    · cases hok
  | .call f args rets :: ss, .call :: es, evs, h, hw, a, he => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rcases List.mem_append.mp he with he | he
    · simp at he
    · exact atoms_chkS ss es h h2 a he
  | .match_ .. :: _, [], _, h, _, _, _ | .match_ .. :: _, .item .. :: _, _, h, _, _, _
  | .match_ .. :: _, .call :: _, _, h, _, _, _ | .call .. :: _, [], _, h, _, _, _
  | .call .. :: _, .item .. :: _, _, h, _, _, _ | .call .. :: _, .mat .. :: _, _, h, _, _, _
  | .ite .. :: _, _, _, h, _, _, _ | .callIf .. :: _, _, _, h, _, _, _ | .dispatch .. :: _, _, _, h, _, _, _
  | .ret .. :: _, _, _, h, _, _, _ => by simp [chkS] at h

end Calls

end
end LeanVM.Guest.B1.Sig
