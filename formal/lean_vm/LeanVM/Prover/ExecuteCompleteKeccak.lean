module

public import LeanVM.Prover.ExecuteCompleteOp
import Mathlib.Data.List.Forall2

/-!
# The executor's `KECCAK` is complete

`keccak_complete`: a `KECCAK` meeting `KeccakModed` (the cells it reads written, its hinted value
taken, its input formed, its writes `M`'s) succeeds and moves to the next instruction
(`keccak_eq`, the converse of `keccak_ok`).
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

/-- Writes agreeing with `M` succeed. -/
theorem Agree.putList {M : ℕ → E} :
    ∀ (l : List (ℕ × E)) (m : Mem), Agree m M → (∀ x ∈ l, x.1 < maxCells ∧ M x.1 = x.2) →
      ∃ m', l.foldlM (fun m x ↦ m.put x.1 x.2) m = .ok m' ∧ Agree m' M ∧ m ≤ m'
  | [], m, h, _ => ⟨m, rfl, h, Mem.le_refl m⟩
  | x :: l, m, h, hl => by
    obtain ⟨hc, hv⟩ := hl x (List.mem_cons_self ..)
    obtain ⟨m1, e1, h1, le1, -⟩ := h.put hv hc
    obtain ⟨m2, e2, h2, le2⟩ := Agree.putList l m1 h1 fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    exact ⟨m2, by rw [List.foldlM_cons, e1, ok_bind]; exact e2, h2, Mem.le_trans le1 le2⟩

/-! ## `KECCAK` -/

/-- A `KECCAK`'s memory step: its writes, then its cells covered. -/
theorem withMem_keccak {s : St} {m0 : Mem} {W : List (ℕ × E)} {L : List ℕ} {m1 : Mem}
    (h0 : s.mem = m0) (h1 : W.foldlM (fun m x ↦ m.put x.1 x.2) m0 = .ok m1) :
    s.withMem (fun m ↦ do
      let m ← W.foldlM (fun m x ↦ m.put x.1 x.2) m
      pure (L.foldl Mem.ensure m)) = .ok { s with mem := L.foldl Mem.ensure m1 } := by
  apply St.withMem_eq
  rw [h0, h1, ok_bind]
  rfl

/-- **A `KECCAK` step succeeds** from its parts: the converse of `keccak_ok`. -/
theorem keccak_eq {C : Ctx} {s : St} {ins : Array ℕ} {out : ℕ} {imm : K} {f : KeccakFlags}
    {cells : Fin 13 → E} {output : KeccakState} {m1 : Mem}
    (hcu : ∀ c, f.unread c = false → kCell s.fp ins c < maxCells)
    (hget : ∀ c, f.unread c = false → s.mem.get (kCell s.fp ins c) = some (cells c))
    (hskip : ∀ c, f.unread c = true → cells c = 0)
    (hfree : f.free = true → (kHint f s.free).isSome = true)
    (hout : kOutput cells imm f (kFree f s.free) = some output)
    (hall : ∀ c ∈ (kWrites s.mem s.fp out f output).map (·.1), c < maxCells)
    (hbase : s.fp + out < maxCells)
    (hm1 : (kWrites s.mem s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1) :
    runOp C s (.keccak ins out imm f) = .ok { s with
        mem := (kReads s.fp ins f ++ (kWrites s.mem s.fp out f output).map (·.1)).foldl Mem.ensure m1
        pc := s.pc + 1
        keccakFree := if f.free then s.keccakFree.push (s.pc, s.fp, kFree f s.free) else s.keccakFree
        free := if f.free then none else s.free } := by
  have hin : (List.finRange 13).mapM (fun c ↦
      if f.unread c then pure (0, 0) else do
        let cell ← cellAt s.fp (ins.getD c.val 0)
        pure (cell, ← s.mem.read cell)) =
      .ok ((List.finRange 13).map fun c ↦
        if f.unread c then (0, 0) else (kCell s.fp ins c, cells c)) :=
    exMapM_eq _ fun c _ ↦ by
      cases hs : f.unread c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [cellAt_eq (hcu c hs), ok_bind]
        have h := hget c hs
        unfold kCell at h
        unfold Mem.read; rw [h]; rfl
      · rfl
  have hcell : ∀ c : Fin 13,
      (if f.unread c then ((0 : ℕ), (0 : E)) else (kCell s.fp ins c, cells c)).2 = cells c :=
    fun c ↦ by
      split
      · rename_i h; exact (hskip c h).symm
      · rfl
  have hcf : (fun c : Fin 13 ↦ (((List.finRange 13).map fun c ↦
      if f.unread c then ((0 : ℕ), (0 : E)) else (kCell s.fp ins c, cells c)).getD c.val
        (0, 0)).2) = cells := funext fun c ↦ by simpa [List.getD_eq_getElem?_getD] using hcell c
  have hno : ∀ c : Fin 13, f.unread c = false → (((List.finRange 13).map fun c ↦
      if f.unread c then ((0 : ℕ), (0 : E)) else (kCell s.fp ins c, cells c)).getD c.val
        (0, 0)).1 = kCell s.fp ins c := fun c hc ↦ by simp [List.getD_eq_getElem?_getD, hc]
  obtain ⟨inp, hinp, rfl⟩ : ∃ inp, keccakInput f cells imm (kFree f s.free).toList = some inp ∧
      keccakF1600 inp = output := by simpa [kOutput] using hout
  have hn1 : f.st = false → f.sw.isSome = true ∨ f.w1 = true →
      cellAt s.fp (out + 1) = .ok (s.fp + (out + 1)) :=
    fun hst h ↦ cellAt_eq (hall _ (by
      unfold kWrites
      rcases hsw : f.sw with _ | c
      · simp only [hsw, Option.isSome_none, Bool.false_eq_true, false_or] at h
        simp [hst, h]
      · simp [hst]))
  have hstw : f.st = true → (List.finRange 13).mapM (fun c ↦ do
      pure (← cellAt s.fp (out + c.val), cellsOfState (keccakF1600 inp) f.outOdd c)) =
      .ok ((List.finRange 13).map fun c ↦
        (s.fp + (out + c.val), cellsOfState (keccakF1600 inp) f.outOdd c)) :=
    fun hst ↦ exMapM_eq _ fun c _ ↦ by
      rw [cellAt_eq (hall _ (by simp [kWrites, hst])), ok_bind]
      rfl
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
  cases hf : f.free <;> cases hst : f.st <;> rcases hsw : f.sw with _ | c <;> cases h1 : f.w1 <;>
    simp only [kWrites, hst, hsw, h1, Bool.false_eq_true, ↓reduceIte] at hm1
  all_goals try rw [hv3 hf] at hinp
  all_goals
    simp only [runOp, hf, hst, hsw, h1, Bool.false_eq_true, ↓reduceIte, ok_bind, hin, hcf,
      hv2, hv4, pure_bind', cellAt_eq hbase, hn1, hstw, Option.isSome_some, true_or, or_true,
      hinp]
  all_goals
    first
      | erw [withMem_keccak (s := s) rfl hm1, ok_bind]
      | erw [withMem_keccak (s := { s with free := none }) rfl hm1, ok_bind]
    simp only [kReads_eq hno, kWrites, hst, hsw, h1, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    rfl

theorem Agree.written_lt {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (hw : m.written c = true) :
    c < maxCells :=
  lt_of_lt_of_le (h.wf.get_lt (Mem.get_of_written hw).choose_spec) h.used

/-- **A `KECCAK` completes** where `KeccakModed` holds. -/
theorem keccak_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E}
    {fr : Registers K → Vector UInt8 18} {r' : Registers K}
    {om : Vector K 6} {orun ob8 ocap oout : K} {ins : Array ℕ} {out : ℕ} {imm : K}
    {f : KeccakFlags} (hs : Fine M s) (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30)
    (hnext : NextOk C r')
    (hex : executeWith rd fr ⟨g ^ s.pc, g ^ s.fp⟩ (.keccak om orun ob8 ocap oout imm f) = some r')
    (hmo : OpModed M s (.keccak ins out imm f)) :
    ∃ s', runOp C s (.keccak ins out imm f) = .ok s' ∧ OpDone C M s s' r' := by
  have hr := executeWith_keccak_next hex
  simp only [OpModed, KeccakModed] at hmo
  obtain ⟨hw, hfree, hbase, O, hout, hwr⟩ := hmo
  have hget : ∀ c, f.unread c = false →
      s.mem.get (kCell s.fp ins c) = some (kCells M s.fp ins f c) := fun c hc ↦ by
    simp only [kCells, hc, Bool.false_eq_true, ↓reduceIte]
    exact Mem.read_ok (hs.agree.read (hw c hc))
  have hcu : ∀ c, f.unread c = false → kCell s.fp ins c < maxCells := fun c hc ↦
    hs.agree.written_lt (hw c hc)
  have hskip : ∀ c, f.unread c = true → kCells M s.fp ins f c = 0 := fun c hc ↦ by
    simp [kCells, hc]
  obtain ⟨m1, e1, h1, le1⟩ := hs.agree.putList _ s.mem hwr
  have hall : ∀ c ∈ kReads s.fp ins f ++ (kWrites s.mem s.fp out f O).map (·.1), c < maxCells := by
    intro c hc
    simp only [List.mem_append, List.mem_map] at hc
    rcases hc with hc | ⟨x, hx, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact hcu d (by simpa using (List.mem_filter.mp hd).2)
    · exact (hwr x hx).1
  have h3 := h1.foldl_ensure _ m1 hall
  obtain ⟨le3, -⟩ := Mem.foldl_ensure (kReads s.fp ins f ++
    (kWrites s.mem s.fp out f O).map (·.1)) m1 h1.wf
  refine ⟨_, keccak_eq hcu hget hskip hfree hout (fun c hc ↦ hall c (List.mem_append_right _ hc))
      hbase e1,
    next_done ⟨h3, hs.dl, hs.small, hs.fp⟩ (Mem.le_trans le1 le3) rfl rfl rfl hr hnext hpc hsz⟩

end

end LeanVM.Prover.Exec
