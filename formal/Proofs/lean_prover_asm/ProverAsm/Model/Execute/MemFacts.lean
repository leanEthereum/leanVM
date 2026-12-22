module

public import ProverAsm.Model.Execute.Spread

/-!
# The memory facts

Every operation of the model's `Mem` against the statement's `Exec.Mem` under `MemRel`: a read, a
count, a write (a written cell, a free cell, or a cell of a link class, which `spread` writes
whole), a link, and `DEREF`'s cell mode. Together they are `memFacts`.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover Relation

@[expose] public section

variable {T : Type}

namespace MemRel

variable {rm rm' : Mem T} {sm : Exec.Mem}

/-- `MemRel` sees only the cells' states and words, the links, `used`, the pages and the reads. -/
theorem congr (h : MemRel rm sm) (hu : rm'.used = rm.used) (hp : rm'.pages = rm.pages)
    (hl : rm'.links = rm.links) (hr : rm'.unwrittenReads = rm.unwrittenReads)
    (hs : ∀ i, (rm'.cells i).state = (rm.cells i).state)
    (hw : ∀ i, (rm'.cells i).word = (rm.cells i).word) : MemRel rm' sm where
  used := hu.trans h.used
  pages := hu ▸ hp ▸ h.pages
  wf := h.wf
  state i := (hs i).trans (h.state i)
  word i := (hw i).trans (h.word i)
  above := h.above
  links x y hy := h.links x y (hl ▸ hy)
  conn x y k hx hy hk := hl ▸ h.conn x y k hx hy hk
  reads := hr.trans h.reads

theorem state_of_get_some (h : MemRel rm sm) {c : Nat} {w : E} (hg : sm.get c = some w) :
    (rm.cells c).state = .written ∧ (rm.cells c).word = w := by
  rw [h.state, h.word, sstate_of_get_some hg, Exec.Mem.peek_eq, hg]; exact ⟨rfl, rfl⟩

end MemRel

/-! ## Reads and counts -/

section Read

variable {m : Mem T} {c : Nat}

theorem read_fst : (m.read c).1 = (m.cells c).word := by
  unfold Mem.read; simp

@[simp] theorem read_cells (i : Nat) : (m.read c).2.2.cells i =
    if i = c then { m.cells c with state := .written, count := (m.cells c).count + 1 } else m.cells i := by
  unfold Mem.read; dsimp only; split <;> simp
@[simp] theorem read_used : (m.read c).2.2.used = (m.ensure c).used := by
  unfold Mem.read; dsimp only; split <;> simp
@[simp] theorem read_pages : (m.read c).2.2.pages = (m.ensure c).pages := by
  unfold Mem.read; dsimp only; split <;> simp
@[simp] theorem read_links : (m.read c).2.2.links = m.links := by
  unfold Mem.read; dsimp only; split <;> simp
@[simp] theorem read_g : (m.read c).2.2.g = m.g := by
  unfold Mem.read; dsimp only; split <;> simp
theorem read_reads : (m.read c).2.2.unwrittenReads =
    if (m.cells c).state = .written then m.unwrittenReads else m.unwrittenReads.push c := by
  unfold Mem.read; dsimp only; simp only [Mem.cells_ensure]; split <;> simp

@[simp] theorem bump_cells (i : Nat) : (m.bump c).2.cells i =
    if i = c then { m.cells c with count := (m.cells c).count + 1 } else m.cells i := by
  unfold Mem.bump; simp
@[simp] theorem bump_used : (m.bump c).2.used = (m.ensure c).used := by unfold Mem.bump; simp
@[simp] theorem bump_pages : (m.bump c).2.pages = (m.ensure c).pages := by unfold Mem.bump; simp
@[simp] theorem bump_links : (m.bump c).2.links = m.links := by unfold Mem.bump; simp
@[simp] theorem bump_g : (m.bump c).2.g = m.g := by unfold Mem.bump; simp
@[simp] theorem bump_reads : (m.bump c).2.unwrittenReads = m.unwrittenReads := by
  unfold Mem.bump; simp

end Read

theorem read_rel {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) (c : Nat) :
    (rm.read c).2.2.g = rm.g ∧
    match sm.read c with
    | .ok v => (rm.read c).1 = v ∧ MemRel (rm.read c).2.2 (sm.ensure c)
    | .error _ => Mem.Bad (rm.read c).2.2 := by
  refine ⟨read_g, ?_⟩
  rw [Exec.Mem.read_eq]
  rcases hg : sm.get c with _ | w
  · dsimp only
    have hs : (rm.cells c).state ≠ .written := by
      rw [h.state, sstate_of_get_none hg]; split_ifs <;> simp
    unfold Mem.Bad; rw [read_reads, ite_eq_right hs]; simp
  · dsimp only
    obtain ⟨hs, hw⟩ := h.state_of_get_some hg
    refine ⟨by rw [read_fst, hw], ?_⟩
    refine (h.ensure c).congr (by simp) (by simp) (by simp) (by rw [read_reads, ite_eq_left hs]; simp)
      (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [read_cells, Mem.cells_ensure]; split_ifs with hi
      · subst hi; exact hs.symm
      · rfl
    · simp only [read_cells, Mem.cells_ensure]; split_ifs with hi
      · subst hi; rfl
      · rfl

theorem bump_rel {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) (c : Nat) :
    MemRel (rm.bump c).2 (sm.ensure c) ∧ (rm.bump c).2.g = rm.g := by
  refine ⟨(h.ensure c).congr (by simp) (by simp) (by simp) (by simp) (fun i ↦ ?_) (fun i ↦ ?_), by simp⟩
  · simp only [bump_cells, Mem.cells_ensure]; split_ifs with hi
    · subst hi; rfl
    · rfl
  · simp only [bump_cells, Mem.cells_ensure]; split_ifs with hi
    · subst hi; rfl
    · rfl

/-! ## Writes -/

theorem store_eq (m : Mem T) (c : Nat) (v : E) : m.store c v =
    if (m.cells c).state = .written ∧ (m.cells c).word ≠ v
    then .error (.conflict c ((m.ensure c).word c) v)
    else .ok ((m.cells c).state == .linked,
      (m.ensure c).setCell c { m.cells c with word := v, state := .written }) := by
  unfold Mem.store; simp only [Mem.cells_ensure]; rfl

theorem put_eq (m : Mem T) (c : Nat) (v : E) : m.put c v =
    match m.store c v with
    | .error e => .error e
    | .ok (linked, m) => if linked then m.spread c v else .ok m := by
  unfold Mem.put
  simp only [bind, Except.bind]
  rcases m.store c v with _ | ⟨_, _⟩ <;> rfl

/-- A write to a free cell. -/
theorem put_free {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) {c : Nat} (hg : sm.get c = none)
    (hc : sm.clsOf c = none) (v : E) :
    MemRel ((rm.ensure c).setCell c { rm.cells c with word := v, state := .written })
      ((sm.ensure c).setCell c (.lit v)) where
  used := by simp only [Mem.used_setCell, Exec.Mem.setCell_used]; exact (h.ensure c).used
  pages := by simp only [Mem.used_setCell, Mem.pages_setCell]; exact (h.ensure c).pages
  wf := (h.wf.ensure c).setCell_lit hc v
  state i := by
    simp only [Mem.cells_setCell, Mem.cells_ensure]
    by_cases hi : i = c
    · subst hi
      rw [ite_eq_left rfl, sstate_of_get_some (v := v) (by rw [Exec.Mem.get_setCell_lit,
        ite_eq_left rfl])]
    · rw [ite_eq_right hi, h.state]
      unfold sstate
      rw [Exec.Mem.get_setCell_lit, Exec.Mem.clsOf_setCell, ite_eq_right hi, ite_eq_right hi]
      rfl
  word i := by
    simp only [Mem.cells_setCell, Mem.cells_ensure]
    rw [Exec.Mem.peek_eq, Exec.Mem.get_setCell_lit]
    by_cases hi : i = c
    · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [ite_eq_right hi, ite_eq_right hi, h.word]; rfl
  above i hi := by
    rw [Exec.Mem.setCell_used, Exec.Mem.ensure_used] at hi
    rw [Exec.Mem.get_setCell_lit, Exec.Mem.clsOf_setCell, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact h.above i (by omega)
  links x y hy := by
    simp only [Mem.links_setCell, Mem.links_ensure] at hy
    obtain ⟨⟨k, hk, hv⟩, hxy⟩ := h.links x y hy
    have hxc : x ≠ c := fun e ↦ by rw [e, hc] at hk; cases hk
    have hyc : y ≠ c := fun e ↦ by rw [e, hc, hk] at hxy; cases hxy
    refine ⟨⟨k, ?_, hv⟩, ?_⟩
    · rw [Exec.Mem.clsOf_setCell, ite_eq_right hxc]; exact hk
    · rw [Exec.Mem.clsOf_setCell, Exec.Mem.clsOf_setCell, ite_eq_right hxc, ite_eq_right hyc]
      exact hxy
  conn x y k hx hy hk := by
    simp only [Mem.links_setCell, Mem.links_ensure]
    rw [Exec.Mem.clsOf_setCell] at hx hy
    split_ifs at hx hy <;> first | cases hx | cases hy | exact h.conn x y k hx hy hk
  reads := by simp [h.reads]

/-- A write to a cell of a link class with no value: `spread` writes the class. -/
theorem put_pending {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) {c k : Nat}
    (hk : sm.clsOf c = some k) (hv : (sm.vals[k]?).join = none) (v : E) :
    ∃ rm', rm.put c v = .ok rm' ∧ MemRel rm' ((sm.ensure c).setVal k (some v)) ∧ rm'.g = rm.g := by
  have hcu : c < rm.used := h.lt_of_clsOf hk
  have hgc : sm.get c = none := by rw [Exec.Mem.get_of_clsOf hk, hv]
  have hsc : (rm.cells c).state = .linked := by
    rw [h.state, sstate_of_get_none hgc, hk]; rfl
  set m0 := rm.setCell c { rm.cells c with word := v, state := .written } with hm0
  have hput : rm.put c v = m0.spread c v := by
    rw [put_eq, store_eq, ite_eq_right (by rw [hsc]; simp), Mem.ensure_of_lt hcu]
    simp [hsc, hm0]
  let P : Nat → Bool := fun x ↦ decide (sm.clsOf x = some k)
  have hS : Spread.Start m0 P v c := {
    pc := by simp [P, hk],
    wc := by simp [hm0, Spread.W],
    linked := fun x hx hxc ↦ by
      simp only [hm0, Mem.cells_setCell, ite_eq_right hxc]
      have hx' : sm.clsOf x = some k := by simpa [P] using hx
      rw [h.state, sstate_of_get_none (by rw [Exec.Mem.get_of_clsOf hx', hv]), hx']; rfl,
    lt := fun x hx ↦ h.lt_of_clsOf (by simpa [P] using hx),
    closed := fun x y hx hy ↦ by
      have := (h.links x y hy).2
      simp only [P, decide_eq_true_eq] at hx ⊢
      rw [this, hx],
    conn := fun y hy ↦ h.conn c y k hk (by simpa [P] using hy) hv }
  obtain ⟨mf, hmf, hf⟩ := Spread.spread_eq hS
  have hkv : k < sm.vals.size := (h.wf.cls c k hk).1
  have hcls : ∀ x, P x = false → sm.clsOf x ≠ some k := fun x hx ↦ by simpa [P] using hx
  refine ⟨mf, hput.trans hmf, ?_, hf.frame.2.2.2.2⟩
  have hfu : mf.used = rm.used := hf.frame.1
  -- The statement's memory after the write.
  have hget : ∀ x, ((sm.ensure c).setVal k (some v)).get x =
      if P x then some v else sm.get x := by
    intro x
    rw [Exec.Mem.setVal_get]
    simp only [P, Exec.Mem.clsOf_ensure, Exec.Mem.ensure_vals, decide_eq_true_eq]
    by_cases hx : sm.clsOf x = some k
    · simp [hx, hkv]
    · simp [hx, Exec.Mem.get_ensure]
  exact {
    used := by
      have hcs : c < sm.used := h.used ▸ hcu
      rw [hfu, Exec.Mem.setVal_used, Exec.Mem.ensure_used, h.used]; omega
    pages := by rw [hfu, hf.frame.2.1]; exact h.pages
    wf := (h.wf.ensure c).setVal k (some v)
    state := fun x ↦ by
      unfold sstate
      rw [hget, Exec.Mem.setVal_clsOf, Exec.Mem.clsOf_ensure]
      by_cases hx : P x
      · rw [hf.cellsIn x hx, ite_eq_left hx]; rfl
      · rw [Bool.not_eq_true] at hx
        rw [hf.cellsOut x hx, ite_eq_right (by simp [hx])]
        have hxc : x ≠ c := fun e ↦ by rw [e] at hx; simp [P, hk] at hx
        simp only [hm0, Mem.cells_setCell, ite_eq_right hxc]
        rw [h.state]; rfl
    word := fun x ↦ by
      rw [Exec.Mem.peek_eq, hget]
      by_cases hx : P x
      · rw [hf.cellsIn x hx, ite_eq_left hx]; rfl
      · rw [Bool.not_eq_true] at hx
        rw [hf.cellsOut x hx, ite_eq_right (by simp [hx])]
        have hxc : x ≠ c := fun e ↦ by rw [e] at hx; simp [P, hk] at hx
        simp only [hm0, Mem.cells_setCell, ite_eq_right hxc]
        rw [h.word]; rfl
    above := fun x hx ↦ by
      rw [Exec.Mem.setVal_used, Exec.Mem.ensure_used] at hx
      have := h.above x (by omega)
      rw [hget, Exec.Mem.setVal_clsOf, Exec.Mem.clsOf_ensure,
        ite_eq_right (by simp [P, this.2])]
      exact this
    links := fun x y hy ↦ by
      by_cases hx : P x
      · rw [hf.linksIn x hx] at hy; cases hy
      · rw [Bool.not_eq_true] at hx
        rw [hf.linksOut x hx] at hy
        obtain ⟨⟨j, hj, hjv⟩, hxy⟩ := h.links x y hy
        have hjk : j ≠ k := fun e ↦ hcls x hx (e ▸ hj)
        refine ⟨⟨j, by rw [Exec.Mem.setVal_clsOf]; exact hj, ?_⟩, hxy⟩
        rw [Exec.Mem.setVal_vals_getElem?, ite_eq_right (fun e ↦ hjk e.1.symm)]; exact hjv
    conn := fun x y j hx hy hj ↦ by
      rw [Exec.Mem.setVal_clsOf] at hx hy
      rw [Exec.Mem.setVal_vals_getElem?] at hj
      have hjk : j ≠ k := fun e ↦ by
        subst e; rw [ite_eq_left ⟨rfl, hkv⟩] at hj; cases hj
      rw [ite_eq_right (fun e ↦ hjk e.1.symm)] at hj
      have hP : ∀ z, sm.clsOf z = some j → P z = false := fun z hz ↦ by
        simp [P, hz, hjk]
      have hpath := h.conn x y j hx hy hj
      have key : ∀ z, ReflTransGen (fun a b ↦ b ∈ rm.links a) x z →
          sm.clsOf z = some j ∧ ReflTransGen (fun a b ↦ b ∈ mf.links a) x z := by
        intro z hz
        induction hz with
        | refl => exact ⟨hx, .refl⟩
        | @tail a b _ hab ih =>
          obtain ⟨ha, hpa⟩ := ih
          have hb : sm.clsOf b = some j := (h.links a b hab).2.trans ha
          refine ⟨hb, hpa.tail ?_⟩
          have : mf.links a = m0.links a := hf.linksOut a (hP a ha)
          rw [this]; exact hab
      exact (key y hpath).2
    reads := by rw [hf.frame.2.2.2.1]; simp [hm0, h.reads] }

theorem put_rel {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm) (c : Nat) (v : E) :
    Sim (fun _ ↦ False) (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (rm.put c v) (sm.put c v) := by
  rcases hg : sm.get c with _ | w
  · rcases hc : sm.clsOf c with _ | k
    · rw [Exec.Mem.put_of_free (Exec.Mem.cellD_of_none hg hc)]
      have hs : (rm.cells c).state = .unwritten := by
        rw [h.state, sstate_of_get_none hg, hc]; rfl
      rw [put_eq, store_eq, ite_eq_right (by rw [hs]; simp)]
      simp only [hs]
      exact ⟨_, rfl, put_free h hg hc v, by simp⟩
    · have hv : (sm.vals[k]?).join = none := by rw [← Exec.Mem.get_of_clsOf hc, hg]
      rw [Exec.Mem.put_of_pending hc hv]
      obtain ⟨rm', he, hr, hgr⟩ := put_pending h hc hv v
      exact ⟨rm', he, hr, hgr⟩
  · obtain ⟨hs, hw⟩ := h.state_of_get_some hg
    rw [Exec.Mem.put_of_get_some' hg]
    by_cases hwv : w = v
    · subst hwv
      rw [ite_eq_left rfl]
      refine ⟨rm.ensure c, ?_, h.ensure c, by simp⟩
      have hset : (rm.ensure c).setCell c { rm.cells c with word := w, state := .written } =
          rm.ensure c := by
        have := Spread.setCell_self (rm.ensure c) c
        rw [Mem.cells_ensure] at this
        rw [← hw, ← hs]; exact this
      rw [put_eq, store_eq, ite_eq_right (by rw [hw]; simp), hset, hs]
      rfl
    · rw [ite_eq_right hwv]
      refine .inl ⟨.conflict c ((rm.ensure c).word c) v, ?_⟩
      rw [put_eq, store_eq, ite_eq_left ⟨hs, by rw [hw]; exact hwv⟩]

end

end ProverAsm.Model.Execute
