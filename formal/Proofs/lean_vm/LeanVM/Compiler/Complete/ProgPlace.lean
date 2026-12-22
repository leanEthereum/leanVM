/-
  LeanVM.Compiler.Complete.ProgPlace

  What whole-program completeness needs of a compiled program: the functions
  found by name, the frame sizes of the layout, the parameters and returned values in their ABI
  cells, and no call of `main`.
-/

module

public import LeanVM.Compiler.Complete.ProgCompose
public import LeanVM.Compiler.Complete.Fn
public import LeanVM.Core.Memory.SizeTotal

/-!
# The program's facts

* `fnOf_spec`, `fnOf_of_mem`: `World.fnOf` finds every function of a compiled program, placed.
* `fsB_fn`, `fsB_main`: the layout's frame of a function is its placed frame, `main`'s with the
  jump tables after it from `tablesBase`.
* `placed_params`, `placed_rets`, `placed_size`: a placed function has its parameters in the
  argument cells, every `return`'s values in the return cells, and a frame that holds the calling
  convention's cells (with a registered loop helper's own pointer), from `PlacedOk`.
* `no_main_call`: no path calls `main`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The returned values of a path -/

theorem pre_retP {es : List Ev} {o : Out} {es' : List Ev} {vs : List V} (h : o.pre es = .ret es' vs) :
    ∃ es0, o = .ret es0 vs := by
  cases o with
  | fall _ => cases h
  | ret es0 vs0 => cases h; exact ⟨es0, rfl⟩
  | stuck => cases h

theorem seq_retP {o k : Out} {es : List Ev} {vs : List V} (h : o.seq k = .ret es vs) :
    (∃ e, o = .ret e vs) ∨ ∃ e, k = .ret e vs := by
  cases o with
  | fall e0 =>
    obtain ⟨e1, he⟩ := pre_retP h
    exact Or.inr ⟨e1, he⟩
  | ret e0 vs0 =>
    simp only [Out.seq, Out.ret.injEq] at h
    exact Or.inl ⟨e0, by rw [h.2]⟩
  | stuck => cases h

theorem pick_not_retP {σ : Val} {x : V} {args rets : List V} {es : List Ev} {vs : List V} :
    ∀ (fs : List FnId) (j : ℕ), pick σ x args rets j fs ≠ .ret es vs
  | [], _, h => by simp [pick] at h
  | f :: fs, j, h => by
    unfold pick at h
    split at h
    · cases h
    · exact pick_not_retP fs (j + 1) h

mutual
theorem walk1_retP {σ : Val} : ∀ (s : Stmt) {es : List Ev} {vs : List V}, walk1 σ s = .ret es vs →
    vs ∈ retS s
  | .atom _, _, _, h => by simp [walk1] at h
  | .ite c z n, es, vs, h => by
    simp only [walk1] at h
    obtain ⟨es0, h0⟩ := pre_retP h
    simp only [retS, List.mem_append]
    split_ifs at h0
    · exact Or.inl (walk_retP z h0)
    · exact Or.inr (walk_retP n h0)
  | .match_ x arms, es, vs, h => by
    simp only [walk1] at h
    exact walkArms_retP x arms 0 h
  | .call .., _, _, h => by simp [walk1] at h
  | .callIf .., _, _, h => by simp [walk1] at h
  | .dispatch x fs args rets, _, _, h => by
    simp only [walk1] at h; exact absurd h (pick_not_retP fs 0)
  | .ret vs', es, vs, h => by
    simp only [walk1, Out.ret.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [retS]

/-- **The values a path returns are a `return`'s.** -/
theorem walk_retP {σ : Val} : ∀ (ss : List Stmt) {es : List Ev} {vs : List V},
    walk σ ss = .ret es vs → vs ∈ retL ss
  | [], _, _, h => by simp [walk] at h
  | s :: ss, es, vs, h => by
    simp only [walk] at h
    simp only [retL, List.mem_append]
    rcases seq_retP h with ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (walk1_retP s he)
    · exact Or.inr (walk_retP ss he)

theorem walkArms_retP {σ : Val} (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {es : List Ev}
    {vs : List V}, walkArms σ x j arms = .ret es vs → vs ∈ retA arms
  | [], _, _, _, h => by simp [walkArms] at h
  | a :: as, j, es, vs, h => by
    unfold walkArms at h
    simp only [retA, List.mem_append]
    split_ifs at h
    · exact Or.inl (walk_retP a h)
    · exact Or.inr (walkArms_retP x as (j + 1) h)
end

/-! ## The program -/

section Program

variable {κ₀ : ℕ} {W : World κ₀}

theorem fnOf_spec {f : FnId} {tf : TracedFn} {pf : Placed} (h : W.fnOf f = some (tf, pf)) :
    tf ∈ W.p ∧ tf.core.id = f ∧ World.PlacedAs W tf pf ∧ W.locs f = pf.locs := by
  unfold World.fnOf at h
  split at h
  · next tf' pf' h1 h2 =>
    cases h
    have ht := List.find?_some h1
    have hp := List.find?_some h2
    simp only [beq_iff_eq] at ht hp
    refine ⟨List.mem_of_find?_eq_some h1, ht, ⟨List.mem_of_find?_eq_some h2, by rw [hp, ht]⟩, ?_⟩
    simp [World.locs, h2]
  · cases h

theorem placed_names (hW : W.Compiled) :
    W.placed.map (·.fn.id) = W.p.map (·.core.id) ∧ (W.p.map (·.core.id)).Nodup :=
  ⟨hW.names, hW.nodup⟩

theorem fnOf_of_mem (hW : W.Compiled) {tf : TracedFn} (htf : tf ∈ W.p) :
    ∃ pf, W.fnOf tf.core.id = some (tf, pf) ∧ World.PlacedAs W tf pf := by
  obtain ⟨hn, hnd⟩ := placed_names hW
  have h1 : W.p.find? (·.core.id == tf.core.id) = some tf := by
    cases h : W.p.find? (·.core.id == tf.core.id) with
    | none =>
      have := List.find?_eq_none.mp h tf htf
      simp at this
    | some tf' =>
      have ht := List.find?_some h
      simp only [beq_iff_eq] at ht
      rw [eq_of_name hnd (List.mem_of_find?_eq_some h) htf ht]
  have hmem : tf.core.id ∈ W.placed.map (·.fn.id) := by
    rw [hn]; exact List.mem_map_of_mem htf
  obtain ⟨pf, hpf, hpn⟩ := List.mem_map.mp hmem
  cases h2 : W.placed.find? (·.fn.id == tf.core.id) with
  | none =>
    have := List.find?_eq_none.mp h2 pf hpf
    simp [hpn] at this
  | some pf' =>
    have hp := List.find?_some h2
    simp only [beq_iff_eq] at hp
    refine ⟨pf', ?_, List.mem_of_find?_eq_some h2, hp⟩
    simp [World.fnOf, h1, h2]

theorem placed_params (hW : W.Compiled) {tf : TracedFn} {pf : Placed} (htf : tf ∈ W.p)
    (hpa : World.PlacedAs W tf pf) :
    ∀ k (hk : k < tf.core.params.length), cellP pf.locs tf.core.params[k] = some (2 + k) :=
  fun k hk => by simp [cellP, (hW.fn tf htf pf hpa).params k hk]

theorem placed_rets (hW : W.Compiled) {tf : TracedFn} {pf : Placed} (htf : tf ∈ W.p)
    (hpa : World.PlacedAs W tf pf) {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ tf.core.body = .ret es vs) :
    ∀ k (hk : k < vs.length), cellP pf.locs vs[k] = some (2 + tf.core.params.length + k) :=
  fun k hk => by simp [cellP, (hW.fn tf htf pf hpa).rets vs (walk_retP _ hw) k hk]

theorem placed_size (hW : W.Compiled) {tf : TracedFn} {pf : Placed} (htf : tf ∈ W.p)
    (hpa : World.PlacedAs W tf pf) :
    2 + tf.core.params.length ≤ pf.fn.frameSize ∧
      (registered (loopTable W.p) tf.core.id → 2 + tf.core.params.length < pf.fn.frameSize) := by
  have := (hW.fn tf htf pf hpa).size
  refine ⟨by split at this <;> omega, fun hr => ?_⟩
  have hr' : ((loopTable W.p)[tf.core.id]?).any (·.registered) = true := hr
  simp only [hr', ↓reduceIte] at this
  omega

/-- A function of a compiled program names no call of `main`. -/
theorem callee_ne_main (hW : W.Compiled) {tf : TracedFn} (htf : tf ∈ W.p) {g : FnId}
    (hg : g ∈ Stmt.blockCallees tf.core.body) : g ≠ 1 :=
  let ⟨pf, hpa⟩ := hW.exists_placed htf
  (hW.fn tf htf pf hpa).callees g hg

/-- **No path of a compiled program calls `main`.** -/
theorem no_main_call (hW : W.Compiled) {tf : TracedFn} (htf : tf ∈ W.p) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ tf.core.body = .ret es vs) : ∀ c ∈ calls es, c.f ≠ 1 := fun _ hc =>
  callee_ne_main hW htf (walk_callees (σ := σ) tf.core.body (by rw [hw]; exact hc))

theorem blockCallees_append_right {g : FnId} {l₂ : List Stmt} (h : g ∈ Stmt.blockCallees l₂) :
    ∀ l₁ : List Stmt, g ∈ Stmt.blockCallees (l₁ ++ l₂)
  | [] => h
  | s :: l₁ => by
    rw [List.cons_append, Stmt.blockCallees]
    exact List.mem_append_right _ (blockCallees_append_right h l₁)

/-- A loop helper calls itself, at its closing `callIf`. -/
theorem loop_self_callee {fn : Fn} (h : fn.loop = true) : fn.id ∈ Stmt.blockCallees fn.body := by
  unfold Fn.loop at h
  split at h
  · next c g a rest hr =>
    have hb : fn.body = rest.reverse ++ [.callIf c g a, .ret []] := by
      rw [← List.reverse_reverse fn.body, hr]
      simp
    rw [beq_iff_eq] at h
    rw [hb]
    exact blockCallees_append_right (by simp [Stmt.blockCallees, Stmt.callees, h]) _
  · cases h

/-- **`main` is no loop helper** in a compiled program: a loop helper calls itself, and no function
calls `main` (`no_main_call`'s check). -/
theorem loop_ne_main (hW : W.Compiled) {tf : TracedFn} (htf : tf ∈ W.p) (hl : tf.core.loop = true) :
    tf.core.id ≠ 1 :=
  callee_ne_main hW htf (loop_self_callee hl)

theorem tailKey_inj {a b : FnId} : tailKey a = tailKey b ↔ a = b := by
  unfold tailKey; omega

theorem le_tailKey (f : FnId) : 2048 ≤ tailKey f := by
  unfold tailKey; omega

/-- **A phantom's frame** at the back end's data: its function's tail, when no function is named
a tail key. -/
theorem fsB_tailKey (hnd : (W.p.map (·.core.id)).Nodup)
    (hs : ∀ tf ∈ W.p, tf.core.id < 2048) {tf : TracedFn} (htf : tf ∈ W.p) :
    W.fsB (tailKey tf.core.id) = World.tailB tf := by
  unfold World.fsB
  have h1 : W.p.find? (·.core.id == tailKey tf.core.id) = none := by
    rw [List.find?_eq_none]
    intro g hg he
    have := hs g hg
    rw [beq_iff_eq] at he
    rw [he] at this
    have := le_tailKey tf.core.id
    omega
  rw [h1]
  cases h2 : W.p.find? (fun g => tailKey g.core.id == tailKey tf.core.id) with
  | none =>
    have := List.find?_eq_none.mp h2 tf htf
    simp at this
  | some g =>
    have hg := List.find?_some h2
    rw [beq_iff_eq, tailKey_inj] at hg
    rw [eq_of_name hnd (List.mem_of_find?_eq_some h2) htf hg]

/-- **The layout's frame of a function but `main`** is its placed frame. -/
theorem fsB_fn (hW : W.Compiled) {tf : TracedFn} {pf : Placed} (htf : tf ∈ W.p)
    (hpa : World.PlacedAs W tf pf) (hm : tf.core.id ≠ 1) :
    W.fsB tf.core.id = pf.fn.frameSize := by
  rw [World.fsB_of_find ⟨tf, htf, rfl⟩]
  exact World.layout_frame_fn hW hpa hm

/-- **`main`'s frame in the layout** is its placed frame and the jump tables after it, from
`tablesBase`. -/
theorem fsB_main (hW : W.Compiled) {tf : TracedFn} {pf : Placed}
    (hpa : World.PlacedAs W tf pf) (hm : tf.core.id = 1) :
    W.layout.tablesBase = pf.fn.frameSize ∧ W.fsB 1 = pf.fn.frameSize + W.slots.size := by
  obtain ⟨hn, hnd⟩ := placed_names hW
  obtain ⟨hmem, hname⟩ := hpa
  have hex : ∃ g ∈ W.p, g.core.id = 1 := by
    have : 1 ∈ W.p.map (·.core.id) := by
      rw [← hn]; exact List.mem_map.mpr ⟨pf, hmem, hname.trans hm⟩
    simpa using this
  have hmain := (World.names hW).2.2.2
  obtain ⟨q, rest, hq⟩ : ∃ q rest, W.placed = q :: rest := by
    cases h : W.placed with
    | nil => rw [h] at hmem; cases hmem
    | cons q rest => exact ⟨q, rest, rfl⟩
  have hqn : q.fn.id = 1 := by
    have := congrArg List.head? hn
    rw [hq, hmain] at this
    simpa using this
  obtain rfl : pf = q := List.inj_on_of_nodup_map (hn ▸ hnd) hmem (by rw [hq]; exact List.mem_cons_self)
    (by rw [hname, hm, hqn])
  have hfns' : W.fns = (emitFn pf.fn).1 :: rest.map (fun pf => (emitFn pf.fn).1) := by
    rw [World.fns, hq, List.map_cons]
  have hndw := World.nodup hW
  have hmn : (emitFn pf.fn).1.id = 1 := hqn
  cases he : W.slots.isEmpty with
  | false =>
    have hsplit0 : (withTables W.fns W.slots).1 = [⟨0,
        W.slots.zipIdx.map fun (kv, j) => (⟨.set ((emitFn pf.fn).1.frameSize + j) kv, []⟩ : LInstr),
          (emitFn pf.fn).1.frameSize + W.slots.size⟩] ++
        ({ (emitFn pf.fn).1 with frameSize := (emitFn pf.fn).1.frameSize + W.slots.size } ::
          rest.map (fun pf => (emitFn pf.fn).1)) := by
      rw [hfns']
      simp [withTables, he]
    refine ⟨?_, ?_⟩
    · rw [World.layout, layoutOf, layout_tablesBase, hfns']
      simp [withTables, he]
      rfl
    · have hfr := layout_frame (withTables W.fns W.slots).2 hndw hsplit0
      rw [World.fsB_of_find hex]
      rw [World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hmn]
      rw [show (emitFn pf.fn).1.id = ({ (emitFn pf.fn).1 with
        frameSize := (emitFn pf.fn).1.frameSize + W.slots.size }  : Lowered).id from rfl, hfr]
      rfl
  | true =>
    have hsz : W.slots.size = 0 := by simpa using he
    have hsplit0 : (withTables W.fns W.slots).1 = [] ++
        ((emitFn pf.fn).1 :: rest.map (fun pf => (emitFn pf.fn).1)) := by
      rw [hfns']
      simp [withTables, he]
    refine ⟨?_, ?_⟩
    · rw [World.layout, layoutOf, layout_tablesBase, hfns']
      simp [withTables, he]
      rfl
    · have hfr := layout_frame (withTables W.fns W.slots).2 hndw hsplit0
      rw [World.fsB_of_find hex]
      rw [World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hmn, hfr, hsz]
      rfl

end Program

end
end LeanVM.Compiler.Complete
