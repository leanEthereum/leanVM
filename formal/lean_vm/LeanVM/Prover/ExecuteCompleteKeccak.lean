module

public import LeanVM.Prover.ExecuteCompleteOp
import Mathlib.Data.List.Forall2

/-!
# The executor's `KECCAK` is complete

`keccak_complete`: a `KECCAK` meeting `KeccakModed` (its message cells written, its hinted value
taken, its previous state found, its input formed, its writes `M`'s and free of tokens, its token
cell fresh) succeeds and moves to the next instruction (`keccak_eq`, the converse of `keccak_ok`).
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

theorem exMapM_eq {ε α β : Type} {f : α → Except ε β} {h : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = .ok (h x)) → l.mapM f = .ok (l.map h)
  | [], _ => rfl
  | x :: l, H => by
    rw [List.mapM_cons, H x (List.mem_cons_self ..), ok_bind,
      exMapM_eq l fun y hy ↦ H y (List.mem_cons_of_mem _ hy), ok_bind]
    rfl

/-! ## Writes to other cells -/

/-- A `put` leaves a cell's cell kind, unless it writes that cell as a literal. -/
theorem Mem.put_cellOf {m m' : Mem} {c d : ℕ} {v : E} (e : m.put c v = .ok m') :
    m'.cellOf d = m.cellOf d ∨ (d = c ∧ m'.cellOf d = .lit v) := by
  have h1 : (m.ensure c).cellOf d = m.cellOf d := rfl
  simp only [Mem.put] at e
  generalize m.ensure c = m1 at e h1
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e
  split at e
  · split_ifs at e
    simp only [pure_ok] at e; subst e; exact Or.inl h1
  · split at e
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact Or.inl h1
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact Or.inl h1
  · simp only [pure_ok] at e; subst e
    rw [Mem.cellOf_setCell]
    split_ifs with hdc
    · exact Or.inr ⟨hdc, rfl⟩
    · exact Or.inl h1

/-- A `put` leaves the value of a cell outside the written cell's class. -/
theorem Mem.put_get_other {m m' : Mem} {c d : ℕ} {v : E} (e : m.put c v = .ok m') (hdc : d ≠ c)
    (hs : ¬ SameCls m c d) : m'.get d = m.get d := by
  have h1 : (m.ensure c).get d = m.get d := rfl
  have hs1 : ¬ SameCls (m.ensure c) c d := hs
  simp only [Mem.put] at e
  generalize m.ensure c = m1 at e h1 hs1
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e
  split at e
  · split_ifs at e
    simp only [pure_ok] at e; subst e; exact h1
  · rename_i k hk
    split at e
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact h1
    · split_ifs at e
      simp only [pure_ok] at e; subst e
      rw [← h1, Mem.get_eq, Mem.get_eq, Mem.cellOf_mk, Mem.cellOf_mk]
      generalize hx : cells[d]?.getD .free = x
      cases x with
      | cls k' =>
        have hkk : k ≠ k' := fun h ↦ hs1 ⟨k, by rw [Mem.cellOf_mk, hk]; rfl,
          by rw [Mem.cellOf_mk, hx, h]⟩
        simp only [cval, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hkk]
      | _ => rfl
  · simp only [pure_ok] at e; subst e
    rw [← h1, Mem.get_eq, Mem.get_eq, Mem.cellOf_setCell, ite_eq_right hdc]
    rfl

theorem Mem.put_sameCls {m m' : Mem} {c x d : ℕ} {v : E} (e : m.put c v = .ok m')
    (h : SameCls m' x d) : SameCls m x d := by
  obtain ⟨k, hx, hd⟩ := h
  refine ⟨k, ?_, ?_⟩
  · rcases Mem.put_cellOf (d := x) e with h | ⟨-, h⟩
    · rw [← h, hx]
    · rw [hx] at h; cases h
  · rcases Mem.put_cellOf (d := d) e with h | ⟨-, h⟩
    · rw [← h, hd]
    · rw [hd] at h; cases h

/-- Writes agreeing with `M` to cells holding no token succeed; they leave a cell outside the
written cells' classes unwritten, and a cell without a token without one. -/
theorem Agree.putList {M : ℕ → E} :
    ∀ (l : List (ℕ × E)) (m : Mem), Agree m M →
      (∀ x ∈ l, x.1 < maxCells ∧ M x.1 = x.2 ∧ m.tokenOf x.1 = none) →
      ∃ m', l.foldlM (fun m x ↦ m.put x.1 x.2) m = .ok m' ∧ Agree m' M ∧ m ≤ m' ∧
        (∀ d, m.tokenOf d = none → m'.tokenOf d = none) ∧
        ∀ d, (∀ x ∈ l, d ≠ x.1 ∧ ¬ SameCls m x.1 d) → m'.get d = m.get d
  | [], m, h, _ => ⟨m, rfl, h, Mem.le_refl m, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  | x :: l, m, h, hl => by
    obtain ⟨hc, hv, ht⟩ := hl x (List.mem_cons_self ..)
    obtain ⟨m1, e1, h1, le1, -⟩ := h.put hv hc fun _ ↦ ht
    obtain ⟨m2, e2, h2, le2, ht2, hg2⟩ := Agree.putList l m1 h1 fun y hy ↦ by
      obtain ⟨a, b, c⟩ := hl y (List.mem_cons_of_mem _ hy)
      exact ⟨a, b, Mem.put_tokenOf e1 c⟩
    refine ⟨m2, by rw [List.foldlM_cons, e1, ok_bind]; exact e2, h2, Mem.le_trans le1 le2,
      fun d hd ↦ ht2 d (Mem.put_tokenOf e1 hd), fun d hd ↦ ?_⟩
    obtain ⟨hdx, hsx⟩ := hd x (List.mem_cons_self ..)
    rw [hg2 d fun y hy ↦ ?_, Mem.put_get_other e1 hdx hsx]
    obtain ⟨a, b⟩ := hd y (List.mem_cons_of_mem _ hy)
    exact ⟨a, fun h ↦ b (Mem.put_sameCls e1 h)⟩

/-! ## `KECCAK` -/

/-- A `KECCAK`'s memory step: its writes, its token, then its cells covered. -/
theorem withMem_keccak {s : St} {W : List (ℕ × E)} {Mo L : List ℕ} {j : ℕ} {m1 m2 : Mem}
    (h1 : W.foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1)
    (h2 : Mo.foldlM (fun m c ↦ m.putToken c j) m1 = .ok m2) :
    s.withMem (fun m ↦ do
      let m ← W.foldlM (fun m x ↦ m.put x.1 x.2) m
      let m ← Mo.foldlM (fun m c ↦ m.putToken c j) m
      pure (L.foldl Mem.ensure m)) = .ok { s with mem := L.foldl Mem.ensure m2 } := by
  apply St.withMem_eq
  rw [h1, ok_bind, h2, ok_bind]
  rfl

/-- **A `KECCAK` step succeeds** from its parts: the converse of `keccak_ok`. -/
theorem keccak_eq {C : Ctx} {s : St} {ins : Array ℕ} {tok out : ℕ} {imm : K} {f : KeccakFlags}
    {cells : Fin 9 → E} {prev : KeccakState} {continues : Option ℕ} {tokCells : List ℕ}
    {output : KeccakState} {m1 m2 : Mem}
    (hcu : ∀ c, f.skips c = false → kCell s.fp ins c < maxCells)
    (hget : ∀ c, f.skips c = false → s.mem.get (kCell s.fp ins c) = some (cells c))
    (hskip : ∀ c, f.skips c = true → cells c = 0)
    (hfree : f.free = true → (kHint f s.free).isSome = true)
    (hprev : KPrev s tok f.linked prev continues tokCells)
    (hout : kOutput cells imm f prev (kFree f s.free) = some output)
    (hsw0 : f.sw.isSome = true → (cells 0).limb 0 = 0)
    (hall : ∀ c ∈ (kWrites s.mem s.fp out f output).map (·.1) ++ kMore s.fp out f, c < maxCells)
    (hbase : s.fp + out < maxCells)
    (hm1 : (kWrites s.mem s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1)
    (hm2 : (kMore s.fp out f).foldlM (fun m c ↦ m.putToken c s.keccak.size) m1 = .ok m2) :
    runOp C s (.keccak ins tok out imm f) = .ok { s with
        mem := (kReads s.fp ins f ++ tokCells ++ (kWrites s.mem s.fp out f output).map (·.1) ++
          kMore s.fp out f).foldl Mem.ensure m2
        pc := s.pc + 1
        keccak := s.keccak.push ⟨s.pc, s.fp, continues, f.more, kFree f s.free⟩
        live := let live := match (generalizing := false) continues with
            | some w => s.live.erase w
            | none => s.live
          if f.more then live.insert s.keccak.size output else live
        free := if f.free then none else s.free } := by
  have hin : (List.finRange 9).mapM (fun c ↦
      if f.skips c then pure (0, 0) else do
        let cell ← cellAt s.fp (ins.getD c.val 0)
        pure (cell, ← s.mem.read cell)) =
      .ok ((List.finRange 9).map fun c ↦ if f.skips c then (0, 0) else (kCell s.fp ins c, cells c)) :=
    exMapM_eq _ fun c _ ↦ by
      cases hs : f.skips c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [cellAt_eq (hcu c hs), ok_bind]
        have h := hget c hs
        unfold kCell at h
        unfold Mem.read; rw [h]; rfl
      · rfl
  have hcell : ∀ c : Fin 9, (if f.skips c then ((0 : ℕ), (0 : E)) else (kCell s.fp ins c, cells c)).2 =
      cells c := fun c ↦ by
    split
    · rename_i h; exact (hskip c h).symm
    · rfl
  have hcf : (fun c : Fin 9 ↦ (((List.finRange 9).map fun c ↦
      if f.skips c then ((0 : ℕ), (0 : E)) else (kCell s.fp ins c, cells c)).getD c.val (0, 0)).2) =
      cells := funext fun c ↦ by simpa [List.getD_eq_getElem?_getD] using hcell c
  have hno : ∀ c : Fin 9, f.skips c = false → (((List.finRange 9).map fun c ↦
      if f.skips c then ((0 : ℕ), (0 : E)) else (kCell s.fp ins c, cells c)).getD c.val (0, 0)).1 =
      kCell s.fp ins c := fun c hc ↦ by simp [List.getD_eq_getElem?_getD, hc]
  obtain ⟨inp, hinp, rfl⟩ : ∃ inp, keccakInput f cells imm prev (kFree f s.free).toList = some inp ∧
      keccakF1600 inp = output := by simpa [kOutput] using hout
  have hc0 : (((List.finRange 9).map fun c ↦
      if f.skips c then ((0 : ℕ), (0 : E)) else (kCell s.fp ins c, cells c)).getD 0 (0, 0)).2 =
      cells 0 := by simpa using hcell 0
  have hn1 : f.sw.isSome = true ∨ f.w1 = true → cellAt s.fp (out + 1) = .ok (s.fp + (out + 1)) :=
    fun h ↦ cellAt_eq (hall _ (List.mem_append_left _ (by
      unfold kWrites
      rcases hsw : f.sw with _ | c
      · simp only [hsw, Option.isSome_none, Bool.false_eq_true, false_or] at h
        simp [h]
      · simp)))
  have hn2 : f.more = true → cellAt s.fp (out + 2) = .ok (s.fp + (out + 2)) :=
    fun h ↦ cellAt_eq (hall _ (List.mem_append_right _ (by simp [kMore, h])))
  obtain ⟨a, b, v, hv1, hv2, hv4, hv3⟩ : ∃ a b v, kFree f s.free = v ∧
      (f.free = true → s.free = some (a, b)) ∧
      (f.free = true → hintedValue a b (if f.enc then 4 else 18) = some v) ∧
      (f.free = false → v = Vector.replicate 18 0) := by
    cases h : f.free
    · exact ⟨0, 0, _, rfl, by simp, by simp, fun _ ↦ by simp [kFree, h]⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hfree h)
      obtain ⟨⟨a, b⟩, hab, hv⟩ := Option.bind_eq_some_iff.mp hw
      exact ⟨a, b, w, by simp [kFree, h, hw], fun _ ↦ hab, fun _ ↦ hv, by simp⟩
  rw [hv1] at hinp ⊢
  have hsw0' : ∀ c, f.sw = some c → (cells 0).limb 0 = 0 := fun c h ↦ hsw0 (by simp [h])
  rcases hprev with ⟨hl, htu, w, htw, hlive, rfl, rfl⟩ | ⟨hl, rfl, rfl, rfl⟩
  all_goals
    cases hf : f.free <;> cases hm : f.more <;> rcases hsw : f.sw with _ | c <;> cases h1 : f.w1 <;>
    simp only [kWrites, kMore, hsw, h1, hm, Bool.false_eq_true, ↓reduceIte] at hm1 hm2
  all_goals try rw [hv3 hf] at hinp
  all_goals
    simp only [runOp, hf, hl, hm, hsw, h1, Bool.false_eq_true, ↓reduceIte, ok_bind, hin, hcf,
      hc0, Fin.val_zero, hv2, hv4, hv3, pure_bind', cellAt_eq hbase, hn1, hn2, Option.isSome_some,
      true_or, or_true, hinp]
  all_goals
    try simp only [cellAt_eq htu, ok_bind, htw, hlive, hinp]
  all_goals
    try simp only [hsw0 (by simp [hsw]), ne_eq, not_true_eq_false, ↓reduceIte]
  all_goals
    rw [withMem_keccak ?_ hm2, ok_bind]
    · simp only [kReads_eq hno, kWrites, kMore, hsw, h1, hm, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      rfl
    · exact hm1

theorem Agree.written_lt {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (hw : m.written c = true) :
    c < maxCells :=
  lt_of_lt_of_le (h.wf.get_lt (Mem.get_of_written hw).choose_spec) h.used

/-- **A `KECCAK` completes** where `KeccakModed` holds. -/
theorem keccak_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {om : Vector K 6} {orun ob8 otok oout : K} {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {f : KeccakFlags} (hs : Fine M s) (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30)
    (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.keccak om orun ob8 otok oout imm f) = some r')
    (hmo : OpModed M s (.keccak ins tok out imm f)) :
    ∃ s', runOp C s (.keccak ins tok out imm f) = .ok s' ∧ OpDone C M s s' r' := by
  have hr : r' = (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K).next := by
    simp only [executeWith, pure, Option.some.injEq] at hex; exact hex.symm
  simp only [OpModed, KeccakModed] at hmo
  obtain ⟨hw, hfree, hbase, prev, continues, tokCells, O, hprev, hout, hsw0, hwr, hmore⟩ := hmo
  have hget : ∀ c, f.skips c = false → s.mem.get (kCell s.fp ins c) = some (kCells M s.fp ins f c) :=
    fun c hc ↦ by
      simp only [kCells, hc, Bool.false_eq_true, ↓reduceIte]
      exact Mem.read_ok (hs.agree.read (hw c hc))
  have hcu : ∀ c, f.skips c = false → kCell s.fp ins c < maxCells := fun c hc ↦
    hs.agree.written_lt (hw c hc)
  have hskip : ∀ c, f.skips c = true → kCells M s.fp ins f c = 0 := fun c hc ↦ by
    simp [kCells, hc]
  obtain ⟨m1, e1, h1, le1, ht1, hg1⟩ := hs.agree.putList _ s.mem hwr
  have htu : ∀ c ∈ tokCells, c < maxCells := by
    rcases hprev with ⟨-, htu, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · simpa using htu
    · simp
  obtain ⟨m2, e2, h2, le2⟩ : ∃ m2, (kMore s.fp out f).foldlM
      (fun m c ↦ m.putToken c s.keccak.size) m1 = .ok m2 ∧ Agree m2 M ∧ m1 ≤ m2 := by
    unfold kMore at hmore ⊢
    cases hm : f.more
    · exact ⟨m1, rfl, h1, Mem.le_refl _⟩
    · simp only [hm, ↓reduceIte, List.mem_singleton, forall_eq] at hmore
      obtain ⟨hdu, hdg, hdt, hds⟩ := hmore
      have hne : ∀ x ∈ kWrites s.mem s.fp out f O, s.fp + (out + 2) ≠ x.1 := fun x hx ↦ by
        rcases kWrites_fst hx with h | h <;> rw [h] <;> omega
      obtain ⟨m2, e2, h2, le2, -⟩ := h1.putToken hdu
        (by rw [hg1 _ fun x hx ↦ ⟨hne x hx, hds x hx⟩]; exact hdg) (ht1 _ hdt) (j := s.keccak.size)
      exact ⟨m2, by simp only [↓reduceIte, List.foldlM_cons, List.foldlM_nil, e2, ok_bind]; rfl,
        h2, le2⟩
  have hall : ∀ c ∈ kReads s.fp ins f ++ tokCells ++ (kWrites s.mem s.fp out f O).map (·.1) ++
      kMore s.fp out f, c < maxCells := by
    intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with ((hc | hc) | ⟨x, hx, rfl⟩) | hc
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact hcu d (by simpa using (List.mem_filter.mp hd).2)
    · exact htu c hc
    · exact (hwr x hx).1
    · exact (hmore c hc).1
  have h3 := h2.foldl_ensure _ m2 hall
  obtain ⟨le3, -⟩ := Mem.foldl_ensure (kReads s.fp ins f ++ tokCells ++
    (kWrites s.mem s.fp out f O).map (·.1) ++ kMore s.fp out f) m2 h2.wf
  refine ⟨_, keccak_eq hcu hget hskip hfree hprev hout hsw0 (fun c hc ↦ hall c (by
      simp only [List.mem_append] at hc ⊢; tauto)) hbase e1 e2,
    next_done ⟨h3, hs.dl, hs.small, hs.fp⟩ (Mem.le_trans le1 (Mem.le_trans le2 le3)) rfl rfl rfl
      hr hnext hpc hsz⟩

end

end LeanVM.Prover.Exec
