module

public import ProverAsm.Model.Execute.Mem

/-!
# `Mem::spread` writes a class

`Mem::spread` (`execute.rs:622`) walks a write through the links, depth first. Started from a cell
`c` of a set `P` of cells (a link class) closed under the links, every other cell of which is
linked and reached from `c` by links, it writes `v` to every cell of `P`, clears their links and
touches nothing else (`spread_eq`). The proof is a loop invariant (`Inv`): the cells of `P` are
either untouched or written, the stack holds written cells whose links are not walked yet, and
every untouched cell is reached from the stack through untouched cells. Each pass pops one cell
and pushes only cells it writes, so the untouched cells and the stack together shrink by one a
pass, and the model's `used + 1` passes suffice.
-/

namespace ProverAsm.Model.Execute.Spread

open LeanVM LeanVM.Parameters LeanVM.Prover Relation

@[expose] public section

variable {T : Type} (m0 : Mem T) (P : Nat → Bool) (v : E)

/-- Cell `x` written with `v`. -/
def W (x : Nat) : Cell := { m0.cells x with word := v, state := .written }

/-- A link from `a` to an untouched cell `b` of `P`. -/
def R (m : Mem T) (a b : Nat) : Prop := b ∈ m0.links a ∧ P b ∧ m.cells b ≠ W m0 v b

/-- The untouched cells of `P` below `used`. -/
def cnt (m : Mem T) : Nat :=
  (List.range m0.used).countP fun x ↦ P x && decide (m.cells x ≠ W m0 v x)

/-- The fields `spread` keeps. -/
def Frame (m : Mem T) : Prop :=
  m.used = m0.used ∧ m.pages = m0.pages ∧ m.counts = m0.counts ∧
    m.unwrittenReads = m0.unwrittenReads ∧ m.g = m0.g

/-- The loop invariant without reachability. -/
structure InvB (todo : List Nat) (m : Mem T) : Prop where
  frame : Frame m0 m
  cellsOut : ∀ x, P x = false → m.cells x = m0.cells x
  linksOut : ∀ x, P x = false → m.links x = m0.links x
  cellsIn : ∀ x, P x → m.cells x = m0.cells x ∨ m.cells x = W m0 v x
  todoW : ∀ t ∈ todo, P t ∧ m.cells t = W m0 v t ∧ m.links t = m0.links t
  doneL : ∀ x, P x → m.cells x = W m0 v x → x ∉ todo → m.links x = []
  lnkL : ∀ x, P x → m.cells x ≠ W m0 v x → m.links x = m0.links x
  nodup : todo.Nodup

/-- The loop invariant. -/
structure Inv (todo : List Nat) (m : Mem T) : Prop extends InvB m0 P v todo m where
  reach : ∀ y, P y → m.cells y ≠ W m0 v y → ∃ t ∈ todo, TransGen (R m0 P v m) t y

/-- What `spread` started from. -/
structure Start (c : Nat) : Prop where
  pc : P c
  wc : m0.cells c = W m0 v c
  linked : ∀ x, P x → x ≠ c → (m0.cells x).state = .linked
  lt : ∀ x, P x → x < m0.used
  closed : ∀ x y, P x → y ∈ m0.links x → P y
  conn : ∀ y, P y → ReflTransGen (fun a b ↦ b ∈ m0.links a) c y

/-- What `spread` leaves: `P` written with `v`, its links cleared, the rest untouched. -/
structure Final (m : Mem T) : Prop where
  frame : Frame m0 m
  cellsOut : ∀ x, P x = false → m.cells x = m0.cells x
  linksOut : ∀ x, P x = false → m.links x = m0.links x
  cellsIn : ∀ x, P x → m.cells x = W m0 v x
  linksIn : ∀ x, P x → m.links x = []

variable {m0 P v}

theorem W_state (x : Nat) : (W m0 v x).state = .written := rfl
theorem W_word (x : Nat) : (W m0 v x).word = v := rfl

theorem W_update (x : Nat) : { W m0 v x with word := v, state := .written } = W m0 v x := rfl

/-- One fewer untouched cell. -/
theorem countP_update {f f' : Nat → Bool} {p : Nat} (hp : f p = true) (hp' : f' p = false)
    (hne : ∀ x, x ≠ p → f' x = f x) : ∀ {l : List Nat}, p ∈ l → l.Nodup →
    l.countP f = l.countP f' + 1
  | [], h, _ => by cases h
  | a :: l, h, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons, List.countP_cons]
    by_cases hap : a = p
    · subst hap
      have : l.countP f = l.countP f' :=
        List.countP_congr fun x hx ↦ by rw [hne x fun e ↦ hnd.1 (e ▸ hx)]
      rw [this, hp, hp']; simp
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hap
      · rw [countP_update hp hp' hne h hnd.2, hne a hap]; omega

theorem reach_P {S : Nat → Nat → Prop} {Q : Nat → Prop} (hS : ∀ a b, Q a → S a b → Q b) {a b : Nat}
    (h : ReflTransGen S a b) (ha : Q a) : Q b := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact hS _ _ ih hs

/-- The end of a path of links to untouched cells is an untouched cell. -/
theorem R_last {m : Mem T} {t z : Nat} (h : TransGen (R m0 P v m) t z) :
    P z ∧ m.cells z ≠ W m0 v z := by
  cases h with
  | single hb => exact hb.2
  | tail _ hb => exact hb.2

/-- The untouched cells reached from `t` stay reached from `t` or from a cell just written. -/
theorem transfer {m mm : Mem T} {N : Nat → Prop}
    (hN : ∀ z, P z → m.cells z ≠ W m0 v z → mm.cells z = W m0 v z → N z)
    {t y : Nat} (h : TransGen (R m0 P v m) t y) :
    mm.cells y ≠ W m0 v y → ∃ t', (t' = t ∨ N t') ∧ TransGen (R m0 P v mm) t' y := by
  induction h with
  | single hb =>
    intro hy
    exact ⟨t, .inl rfl, .single ⟨hb.1, hb.2.1, hy⟩⟩
  | @tail z y htz hzy ih =>
    intro hy
    by_cases hz : mm.cells z = W m0 v z
    · obtain ⟨hPz, hmz⟩ := R_last htz
      exact ⟨z, .inr (hN z hPz hmz hz), .single ⟨hzy.1, hzy.2.1, hy⟩⟩
    · obtain ⟨t', ht', hp⟩ := ih hz
      exact ⟨t', ht', hp.tail ⟨hzy.1, hzy.2.1, hy⟩⟩


theorem setCell_self (m : Mem T) (p : Nat) : m.setCell p (m.cells p) = m := by
  cases m
  simp only [Mem.setCell, Mem.mk.injEq, and_true]
  funext i
  split_ifs with h
  · subst h; rfl
  · rfl

theorem InvB.lt {todo : List Nat} {m : Mem T} {c : Nat} (hS : Start m0 P v c)
    (h : InvB m0 P v todo m) {p : Nat} (hp : P p) : p < m.used := by
  rw [h.frame.1]; exact hS.lt p hp

/-- `store` of `v` on a cell of `P`: no conflict; an untouched cell is written, and reported
linked. -/
theorem store_P {todo : List Nat} {m : Mem T} {c : Nat} (hS : Start m0 P v c)
    (h : InvB m0 P v todo m) {p : Nat} (hp : P p) :
    m.store p v = .ok (if m.cells p = W m0 v p then (false, m) else (true, m.setCell p (W m0 v p))) := by
  unfold Mem.store
  rw [Mem.ensure_of_lt (h.lt hS hp)]
  rcases h.cellsIn p hp with hc | hc
  · by_cases hw : m.cells p = W m0 v p
    · rw [hc] at hw
      rw [ite_eq_left (hc.trans hw)]
      rw [ite_eq_right (by rw [hc.trans hw]; simp [W_state, W_word])]
      have := setCell_self m p
      rw [hc.trans hw] at this ⊢
      simp only [W_update, this]; rfl
    · have hpc : p ≠ c := fun e ↦ hw (by rw [hc, e]; exact e ▸ hS.wc)
      have hl := hS.linked p hp hpc
      rw [ite_eq_right hw, ite_eq_right (by rw [hc, hl]; simp)]
      simp only [hc, hl]; rfl
  · rw [ite_eq_left hc, ite_eq_right (by rw [hc]; simp [W_state, W_word])]
    have := setCell_self m p
    rw [hc] at this ⊢
    simp only [W_update, this]; rfl

/-- The pass over a popped cell's links. -/
theorem spreadTo_spec {c : Nat} (hS : Start m0 P v c) : ∀ (ps todo : List Nat) (m : Mem T),
    (∀ p ∈ ps, P p) → InvB m0 P v todo m →
    ∃ todo' m', Mem.spreadTo v ps (todo, m) = .ok (todo', m') ∧ InvB m0 P v todo' m' ∧
      cnt m0 P v m' + todo'.length = cnt m0 P v m + todo.length ∧
      (∀ p ∈ ps, m'.cells p = W m0 v p) ∧
      (∀ z, P z → m.cells z ≠ W m0 v z → m'.cells z = W m0 v z → z ∈ todo') ∧
      (∀ z, P z → m'.cells z ≠ W m0 v z → m.cells z ≠ W m0 v z) ∧
      (∀ t ∈ todo, t ∈ todo') ∧ m'.links = m.links
  | [], todo, m, _, h => ⟨todo, m, rfl, h, rfl, by simp, fun z _ h1 h2 ↦ absurd h2 h1,
      fun _ _ h ↦ h, fun _ h ↦ h, rfl⟩
  | p :: ps, todo, m, hps, h => by
    have hp := hps p List.mem_cons_self
    simp only [Mem.spreadTo, bind, Except.bind, store_P hS h hp]
    by_cases hw : m.cells p = W m0 v p
    · rw [ite_eq_left hw]
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨todo', m', he, h', hc, hW, hN, hmono, hsub, hl⟩ :=
        spreadTo_spec hS ps todo m (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) h
      refine ⟨todo', m', he, h', hc, fun q hq ↦ ?_, hN, hmono, hsub, hl⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · by_contra hne; exact hmono q hp hne hw
      · exact hW q hq
    · rw [ite_eq_right hw]
      dsimp only [↓reduceIte]
      have hpo : m.cells p = m0.cells p := (h.cellsIn p hp).resolve_right hw
      have hpn : p ∉ todo := fun ht ↦ hw (h.todoW p ht).2.1
      -- the cell written and pushed
      have h1 : InvB m0 P v (p :: todo) (m.setCell p (W m0 v p)) := {
        frame := h.frame
        cellsOut x hx := by
          rw [Mem.cells_setCell, ite_eq_right (fun e ↦ by rw [e, hp] at hx; cases hx)]
          exact h.cellsOut x hx
        linksOut x hx := h.linksOut x hx
        cellsIn x hx := by
          rw [Mem.cells_setCell]; split_ifs with hxp
          · subst hxp; exact .inr rfl
          · exact h.cellsIn x hx
        todoW t ht := by
          rcases List.mem_cons.1 ht with rfl | ht
          · exact ⟨hp, by simp, h.lnkL t hp hw⟩
          · have := h.todoW t ht
            have htp : t ≠ p := fun e ↦ hpn (e ▸ ht)
            exact ⟨this.1, by rw [Mem.cells_setCell, ite_eq_right htp]; exact this.2.1, this.2.2⟩
        doneL x hx hxw hxt := by
          have hxp : x ≠ p := fun e ↦ hxt (e ▸ List.mem_cons_self)
          rw [Mem.cells_setCell, ite_eq_right hxp] at hxw
          exact h.doneL x hx hxw fun e ↦ hxt (List.mem_cons_of_mem _ e)
        lnkL x hx hxw := by
          by_cases hxp : x = p
          · subst hxp; simp at hxw
          · rw [Mem.cells_setCell, ite_eq_right hxp] at hxw
            exact h.lnkL x hx hxw
        nodup := List.nodup_cons.2 ⟨hpn, h.nodup⟩ }
      obtain ⟨todo', m', he, h', hc, hW, hN, hmono, hsub, hl⟩ :=
        spreadTo_spec hS ps (p :: todo) _ (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) h1
      have hcnt : cnt m0 P v m = cnt m0 P v (m.setCell p (W m0 v p)) + 1 := by
        unfold cnt
        refine countP_update (p := p) (by simp [hp, hw]) (by simp) (fun x hxp ↦ ?_)
          (List.mem_range.2 (by rw [← h.frame.1]; exact h.lt hS hp)) List.nodup_range
        rw [Mem.cells_setCell, ite_eq_right hxp]
      refine ⟨todo', m', he, h', by simp only [List.length_cons] at hc; omega, fun q hq ↦ ?_,
        fun z hz h1z h2z ↦ ?_, fun z hz h1z ↦ ?_, fun t ht ↦ hsub t (List.mem_cons_of_mem _ ht), ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · by_contra hne
          exact hmono q hp hne (by simp)
        · exact hW q hq
      · by_cases hzp : z = p
        · subst hzp; exact hsub z List.mem_cons_self
        · exact hN z hz (by rw [Mem.cells_setCell, ite_eq_right hzp]; exact h1z) h2z
      · have := hmono z hz h1z
        by_cases hzp : z = p
        · subst hzp; simp at this
        · rwa [Mem.cells_setCell, ite_eq_right hzp] at this
      · rw [hl]; rfl

theorem final_of_nil {m : Mem T} (h : Inv m0 P v [] m) : Final m0 P v m where
  frame := h.frame
  cellsOut := h.cellsOut
  linksOut := h.linksOut
  cellsIn x hx := by
    by_contra hne
    obtain ⟨t, ht, _⟩ := h.reach x hx hne
    cases ht
  linksIn x hx := by
    have hw : m.cells x = W m0 v x := by
      by_contra hne
      obtain ⟨t, ht, _⟩ := h.reach x hx hne
      cases ht
    exact h.doneL x hx hw (by simp)

/-- The loop of `spread`, given enough passes. -/
theorem loop_spec {c : Nat} (hS : Start m0 P v c) : ∀ (n : Nat) (todo : List Nat) (m : Mem T),
    Inv m0 P v todo m → cnt m0 P v m + todo.length ≤ n →
    ∃ m', Mem.spreadLoop v n todo m = .ok m' ∧ Final m0 P v m'
  | 0, todo, m, h, hn => by
    have : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨m, rfl, final_of_nil h⟩
  | _ + 1, [], m, h, _ => ⟨m, rfl, final_of_nil h⟩
  | n + 1, x :: rest, m, h, hn => by
    obtain ⟨hPx, hWx, hLx⟩ := h.todoW x List.mem_cons_self
    have hxr : x ∉ rest := (List.nodup_cons.1 h.nodup).1
    have h0 : InvB m0 P v rest (m.setLinks x []) := {
      frame := h.frame
      cellsOut := h.cellsOut
      linksOut y hy := by
        rw [Mem.links_setLinks, ite_eq_right (fun e ↦ by rw [e, hPx] at hy; cases hy)]
        exact h.linksOut y hy
      cellsIn := h.cellsIn
      todoW t ht := by
        have := h.todoW t (List.mem_cons_of_mem _ ht)
        rw [Mem.links_setLinks, ite_eq_right (fun (e : t = x) ↦ hxr (e ▸ ht))]
        exact this
      doneL y hy hyw hyt := by
        rw [Mem.links_setLinks]
        split_ifs with hyx
        · rfl
        · exact h.doneL y hy hyw (by simp [hyx, hyt])
      lnkL y hy hyw := by
        rw [Mem.links_setLinks, ite_eq_right (fun (e : y = x) ↦ hyw (by subst e; exact hWx))]
        exact h.lnkL y hy hyw
      nodup := (List.nodup_cons.1 h.nodup).2 }
    obtain ⟨todo', m', he, h', hc, hW, hN, hmono, hsub, _⟩ :=
      spreadTo_spec hS (m.links x) rest (m.setLinks x [])
        (fun p hp ↦ hS.closed x p hPx (hLx ▸ hp)) h0
    have hreach : ∀ y, P y → m'.cells y ≠ W m0 v y → ∃ t ∈ todo', TransGen (R m0 P v m') t y := by
      intro y hy hy'
      have hym : m.cells y ≠ W m0 v y := hmono y hy hy'
      obtain ⟨t, ht, hpath⟩ := h.reach y hy hym
      have hN' : ∀ z, P z → m.cells z ≠ W m0 v z → m'.cells z = W m0 v z → z ∈ todo' := hN
      rcases List.mem_cons.1 ht with rfl | ht
      · obtain ⟨z, hxz, hzy⟩ := TransGen.head'_iff.1 hpath
        have hzW : m'.cells z = W m0 v z := hW z (by rw [hLx]; exact hxz.1)
        have hzt : z ∈ todo' := hN' z hxz.2.1 hxz.2.2 hzW
        rcases reflTransGen_iff_eq_or_transGen.1 hzy with rfl | hzy
        · exact absurd hzW hy'
        · obtain ⟨t', ht', hp'⟩ := transfer hN' hzy hy'
          exact ⟨t', ht'.elim (fun e ↦ e ▸ hzt) id, hp'⟩
      · obtain ⟨t', ht', hp'⟩ := transfer hN' hpath hy'
        exact ⟨t', ht'.elim (fun e ↦ e ▸ hsub t ht) id, hp'⟩
    obtain ⟨mf, hmf, hf⟩ := loop_spec hS n todo' m' ⟨h', hreach⟩
      (by have : cnt m0 P v (m.setLinks x []) = cnt m0 P v m := rfl
          simp only [List.length_cons] at hn; omega)
    refine ⟨mf, ?_, hf⟩
    simp only [Mem.spreadLoop, bind, Except.bind, he]
    exact hmf

/-- **`spread` writes the class.** -/
theorem spread_eq {c : Nat} (hS : Start m0 P v c) : ∃ m', m0.spread c v = .ok m' ∧ Final m0 P v m' := by
  refine loop_spec hS _ [c] m0 ⟨?_, ?_⟩ ?_
  · exact {
      frame := ⟨rfl, rfl, rfl, rfl, rfl⟩
      cellsOut := fun _ _ ↦ rfl
      linksOut := fun _ _ ↦ rfl
      cellsIn := fun _ _ ↦ .inl rfl
      todoW := fun t ht ↦ by
        rw [List.mem_singleton.1 ht]; exact ⟨hS.pc, hS.wc, rfl⟩
      doneL := fun x hx hxw hxt ↦ by
        have hxc : x ≠ c := fun e ↦ hxt (e ▸ List.mem_singleton_self _)
        have := hS.linked x hx hxc
        rw [hxw] at this; cases this
      lnkL := fun _ _ _ ↦ rfl
      nodup := List.nodup_singleton c }
  · intro y hy hyw
    have hyc : y ≠ c := fun e ↦ hyw (e ▸ hS.wc)
    have key : ∀ z, ReflTransGen (fun a b ↦ b ∈ m0.links a) c z →
        z = c ∨ TransGen (R m0 P v m0) c z := by
      intro z hz
      induction hz with
      | refl => exact .inl rfl
      | @tail a b hca hab ih =>
        by_cases hbc : b = c
        · exact .inl hbc
        · have hPa : P a := reach_P (Q := fun x ↦ P x = true)
            (fun a b ha hab ↦ hS.closed a b ha hab) hca hS.pc
          have hPb := hS.closed a b hPa hab
          have hb : m0.cells b ≠ W m0 v b := by
            intro e; have := hS.linked b hPb hbc; rw [e] at this; cases this
          rcases ih with rfl | ih
          · exact .inr (.single ⟨hab, hPb, hb⟩)
          · exact .inr (ih.tail ⟨hab, hPb, hb⟩)
    rcases key y (hS.conn y hy) with rfl | h
    · exact absurd rfl hyc
    · exact ⟨c, List.mem_singleton_self _, h⟩
  · have : cnt m0 P v m0 ≤ m0.used := by
      unfold cnt; exact le_trans List.countP_le_length (by simp)
    simp only [List.length_singleton]; omega

end

end ProverAsm.Model.Execute.Spread
