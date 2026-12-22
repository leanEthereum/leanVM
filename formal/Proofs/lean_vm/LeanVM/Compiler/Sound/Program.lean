/-
  LeanVM.Compiler.Sound.Program

  What a compiled program is made of: each function placed, and where its code lies in the
  assembled program.
-/

module

public import LeanVM.Compiler.Sound.Spec
public import LeanVM.Core.Lemmas

/-!
# The parts of a compiled program
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-! ## A body that holds reaches a `return` -/

section

variable {C : CallRel} {rd : Reader} {σ : Val}

mutual
theorem holds_reach : ∀ (s : Stmt) {next : Prop} {kret : List E → Prop},
    Stmt.Holds C rd σ s next kret → next ∨ ∃ rs, kret rs
  | .atom _, _, _, h => Or.inl h.2
  | .ite c z n, _, _, h => by
      by_cases hc : σ c = 0
      · exact holdsList_reach z (h.2.1 hc)
      · exact holdsList_reach n (h.2.2 hc)
  | .match_ x arms, _, _, h => holdsArms_reach x arms 0 h
  | .call .., _, _, h => Or.inl h.2
  | .callIf .., _, _, h => Or.inl h.2.2
  | .dispatch .., _, _, h => Or.inl h.2
  | .ret _, _, _, h => Or.inr ⟨_, h⟩

theorem holdsList_reach : ∀ (ss : List Stmt) {next : Prop} {kret : List E → Prop},
    Stmt.HoldsList C rd σ ss next kret → next ∨ ∃ rs, kret rs
  | [], _, _, h => Or.inl h
  | s :: ss, _, _, h => (holds_reach s h).elim (holdsList_reach ss) Or.inr

theorem holdsArms_reach (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {next : Prop}
    {kret : List E → Prop}, Stmt.HoldsArms C rd σ x j arms next kret → next ∨ ∃ rs, kret rs
  | [], _, _, _, h => h.elim
  | a :: as, j, _, _, h => h.elim (fun h => holdsList_reach a h.2) (holdsArms_reach x as (j + 1))
end

end

/-- A block ending in a `return` holds whatever follows it. -/
theorem holdsList_ret_any {C : CallRel} {rd : Reader} {σ : Val} {ss : List Stmt} {vs : List V}
    (h : ss.getLast? = some (.ret vs)) {next next' : Prop} {kret : List E → Prop}
    (hl : Stmt.HoldsList C rd σ ss next kret) : Stmt.HoldsList C rd σ ss next' kret := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [holdsList_append] at hl ⊢
  exact hl

/-! ## Signatures -/

theorem sigTable_fold : ∀ (p : List TracedFn) (m : FMap (ℕ × ℕ)) (g : FnId)
    (s : ℕ × ℕ), (p.foldl (fun m tf => m.insert tf.core.id (sigOf tf)) m)[g]? = some s →
      m[g]? = some s ∨ ∃ tf ∈ p, tf.core.id = g ∧ sigOf tf = s
  | [], _, _, _, h => Or.inl h
  | tf :: p, m, g, s, h => by
      rcases sigTable_fold p _ g s h with h' | ⟨tf', hm, hn, hs⟩
      · rw [KMap.getElem?_insert] at h'
        split at h'
        · next heq =>
          exact Or.inr ⟨tf, List.mem_cons_self, heq.symm, Option.some.inj h'⟩
        · exact Or.inl h'
      · exact Or.inr ⟨tf', List.mem_cons_of_mem _ hm, hn, hs⟩

/-- A name with a signature is a function of the program, of that signature. -/
theorem sigTable_get {p : List TracedFn} {g : FnId} {s : ℕ × ℕ} (h : (sigTable p)[g]? = some s) :
    ∃ tf ∈ p, tf.core.id = g ∧ sigOf tf = s := by
  rcases sigTable_fold p {} g s h with h' | h'
  · simp at h'
  · exact h'

/-- A callee is a function of the program other than `main`, of the call's arity. -/
theorem isCallee_get {p : List TracedFn} {g : FnId} {a r : ℕ}
    (h : isCallee (sigTable p) a r g = true) :
    g ≠ 1 ∧ ∃ tf ∈ p, tf.core.id = g ∧ sigOf tf = (a, r) := by
  simp only [isCallee, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  exact ⟨h.1, sigTable_get h.2⟩

/-! ## Distinct names -/

theorem namesDistinct_go : ∀ (l : List FnId) (seen : FMap Unit), namesDistinct.go l seen = true →
    l.Nodup ∧ ∀ n ∈ l, seen.get? n = none
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | n :: ns, seen, h => by
      simp only [namesDistinct.go, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hn, hrest⟩ := h
      obtain ⟨hnd, hfresh⟩ := namesDistinct_go ns _ hrest
      have hn' : seen.get? n = none := by simpa [KMap.contains] using hn
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun m hm => ?_⟩
      · have := hfresh n hm
        rw [KMap.get?_insert, ite_eq_left rfl] at this
        cases this
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hn'
        · have := hfresh m hm
          rw [KMap.get?_insert] at this
          split at this
          · cases this
          · exact this

theorem namesDistinct_nodup {l : List FnId} (h : namesDistinct l = true) : l.Nodup :=
  (namesDistinct_go l {} h).1

/-! ## Where a function's code lies -/

/-- A function of the lowered program is a function of the laid out one, with its name and code,
its frame grown by at most the jump tables' slots. -/
theorem withTables_split {fns : List Lowered} (slots : Array KVal) {pre post : List Lowered}
    {f : Lowered} (h : fns = pre ++ f :: post) :
    ∃ pre' f', (withTables fns slots).1 = pre' ++ f' :: post ∧ f'.id = f.id ∧
      f'.code = f.code ∧ f.frameSize ≤ f'.frameSize ∧ f'.frameSize ≤ f.frameSize + slots.size := by
  subst h
  cases pre with
  | nil =>
      simp only [List.nil_append, withTables]
      split
      · exact ⟨[], f, rfl, rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _⟩
      · exact ⟨[_], { f with frameSize := f.frameSize + slots.size }, rfl, rfl, rfl,
          Nat.le_add_right _ _, Nat.le_refl _⟩
  | cons m pre =>
      simp only [List.cons_append, withTables]
      split
      · exact ⟨m :: pre, f, rfl, rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _⟩
      · exact ⟨_ :: _ :: pre, f, rfl, rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _⟩

/-- A function past the first keeps its frame size when `main`'s frame takes the tables. -/
theorem withTables_keep {fns pre post : List Lowered} {f : Lowered} (slots : Array KVal)
    (h : fns = pre ++ f :: post) (hpre : pre ≠ []) :
    ∃ pre', (withTables fns slots).1 = pre' ++ f :: post := by
  subst h
  cases pre with
  | nil => exact absurd rfl hpre
  | cons m pre =>
      simp only [List.cons_append, withTables]
      split
      · exact ⟨m :: pre, rfl⟩
      · exact ⟨_ :: _ :: pre, rfl⟩

/-- The laid out functions have distinct names. -/
theorem withTables_nodup {fns : List Lowered} (slots : Array KVal)
    (hnd : (fns.map (·.id)).Nodup) (hjt : 0 ∉ fns.map (·.id)) :
    ((withTables fns slots).1.map (·.id)).Nodup := by
  cases fns with
  | nil => simp [withTables]
  | cons m rest =>
      simp only [withTables]
      split
      · exact hnd
      · simp only [List.map_cons] at hnd hjt ⊢
        exact List.nodup_cons.mpr ⟨hjt, hnd⟩

/-- The jump tables' slots are no more than the code. -/
theorem slots_le_total {fns : List Lowered} (slots : Array KVal) (hne : fns ≠ []) :
    slots.size ≤ totalSize (withTables fns slots).1 + (if slots.isEmpty then slots.size else 0) := by
  cases fns with
  | nil => exact absurd rfl hne
  | cons m rest =>
      simp only [withTables]
      split <;> simp

/-- In a list of distinct keys, a member is the one `find?` returns for its key. -/
theorem find?_of_nodup {α : Type} (key : α → FnId) : ∀ (l : List α) (x : α),
    (l.map key).Nodup → x ∈ l → l.find? (fun y => key y == key x) = some x
  | [], _, _, h => nomatch h
  | y :: l, x, hnd, h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have hne : key y ≠ key x := fun e => hnd.1 (e ▸ List.mem_map_of_mem h)
        rw [List.find?_cons_of_neg (by simpa using hne)]
        exact find?_of_nodup key l x hnd.2 h

/-! ## A function of a compiled program -/

/-- **A function of a compiled program**: what holds of its placed function, its code in the laid out program, the
slots its `match`es filled and its places. -/
structure FnAt {κ : ℕ} (W : World κ) (tf : TracedFn) (pf : Placed) (pre post : List Lowered)
    (f : Lowered) : Prop where
  mem : tf ∈ W.p
  ok : PlacedOk (loopTable W.p) (sigTable W.p) W.slots tf pf
  split : (withTables W.fns W.slots).1 = pre ++ f :: post
  name : f.id = tf.core.id
  code : opsOf f.code = blockOps pf.fn.body 0
  fills : FillsIn W.slots (blockFills tf.core.id pf.fn.body 0)
  frame : f.frameSize < 2 ^ 64 + W.slots.size
  locs : W.locs tf.core.id = pf.locs

/-- Every function of a compiled program is placed. -/
theorem World.Compiled.exists_placed {κ : ℕ} {W : World κ} (hW : W.Compiled) {tf : TracedFn}
    (htf : tf ∈ W.p) : ∃ pf, W.PlacedAs tf pf := by
  have hmem : tf.core.id ∈ W.placed.map (·.fn.id) := by
    rw [hW.names]
    exact List.mem_map_of_mem htf
  obtain ⟨pf, hpf, hname⟩ := List.mem_map.mp hmem
  exact ⟨pf, hpf, hname⟩

/-- **A placed function of a compiled program is a function of it**: its code and slots as `FnAt`
says. -/
theorem fnAt_of_placedAs {κ : ℕ} {W : World κ} (hW : W.Compiled) {tf : TracedFn} {pf : Placed}
    (htf : tf ∈ W.p) (hpa : W.PlacedAs tf pf) : ∃ pre post f, FnAt W tf pf pre post f := by
  have hok := hW.fn tf htf pf hpa
  obtain ⟨hmem, hname⟩ := hpa
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hmem
  have hsplit : W.fns = l.map (fun pf => (emitFn pf.fn).1) ++
      (emitFn pf.fn).1 :: r.map (fun pf => (emitFn pf.fn).1) := by
    rw [World.fns, hlr, List.map_append, List.map_cons]
  obtain ⟨pre', f', hs', hname', hcode, -, hframe⟩ := withTables_split W.slots hsplit
  refine ⟨pre', _, f', htf, hok, hs', hname'.trans hname, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hcode]
    exact emitFn_ops _
  · refine hW.fills x ?_
    simp only [fillsOf, List.mem_flatMap]
    refine ⟨pf, hmem, ?_⟩
    rw [emitFn_fills, hname]
    exact hx
  · have : (emitFn pf.fn).1.frameSize = pf.fn.frameSize := rfl
    have := hok.frameLt
    omega
  · have := find?_of_nodup (fun pf : Placed => pf.fn.id) W.placed pf
      (by rw [hW.names]; exact hW.nodup) hmem
    simp only [World.locs]
    rw [← hname, this]

/-- Every function of a compiled program is one. -/
theorem fnAt_of_mem {κ : ℕ} {W : World κ} (hW : W.Compiled) {tf : TracedFn} (htf : tf ∈ W.p) :
    ∃ pf pre post f, FnAt W tf pf pre post f :=
  let ⟨pf, hpa⟩ := hW.exists_placed htf
  ⟨pf, fnAt_of_placedAs hW htf hpa⟩

end
end LeanVM.Compiler
