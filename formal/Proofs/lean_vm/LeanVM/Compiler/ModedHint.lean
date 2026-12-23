/-
  LeanVM.Compiler.ModedHint

  What the modedness check knows after a core hint fires, placed as its core hint (`hintForB`):
  the cells of every value the core hint names written, and the heap slots of its heap run.
-/

module

public import LeanVM.Compiler.ModedSound

/-!
# A core hint, moded

When the modedness check accepts a hint placed as its core hint, the cells and heap slots the core hint writes are
known written after it.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

theorem cellIs_vcell {locs : VMap Loc} {v : V} {c : Cell} (h : cellIs locs v c = true) :
    vcell locs v = some c := by
  unfold cellIs at h
  unfold vcell
  split at h
  · next m hm => rw [hm]; simp only [beq_iff_eq] at h; rw [h]
  · cases h

theorem vcell_cellIs {locs : VMap Loc} {v : V} {c d : Cell} (h : cellIs locs v c = true)
    (hd : vcell locs v = some d) : d = c := by
  rw [cellIs_vcell h] at hd; exact (Option.some.inj hd).symm

theorem runIs_cell {locs : VMap Loc} {vs : List V} {base : ℕ} (h : runIs locs vs base = true)
    {v : V} (hv : v ∈ vs) {c : ℕ} (hc : vcell locs v = some c) : base ≤ c ∧ c < base + vs.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  unfold runIs at h
  rw [List.all_eq_true] at h
  have hm : (vs[i], i) ∈ vs.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  have h2 : c = base + i := by simpa using vcell_cellIs (h _ hm) hc
  subst h2
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩

theorem destIn_mono {st st' : MSt} {d : BitsDest} {pos len : ℕ} (h : destIn st d pos len = some st')
    {c : Cell} (hc : st.has c = true) : st'.has c = true := by
  cases d with
  | stack base => cases h; exact MSt.has_addRun.mpr (Or.inr hc)
  | heap ptr =>
      simp only [destIn] at h
      split at h
      · cases h; simpa [MSt.has] using hc
      · cases h

theorem destIn_has_ptr {st st' : MSt} {ptr pos len : ℕ} (h : destIn st (.heap ptr) pos len = some st') :
    st.has ptr = true := by
  simp only [destIn] at h
  split at h
  · assumption
  · cases h

/-- The cells of a destination's values written by `destIn`. -/
theorem destIn_uses {locs : VMap Loc} {st st' : MSt} {d : Dest} {b : BitsDest} {len : ℕ}
    (hd : destIs locs d b len = true) (h : destIn st b 0 len = some st') :
    ∀ v ∈ destUses d, ∀ c : ℕ, vcell locs v = some c → st'.has c = true := by
  intro v hv c hc
  cases d with
  | stack vs =>
      cases b with
      | stack base =>
          simp only [destIs, Bool.and_eq_true, beq_iff_eq] at hd
          cases h
          obtain ⟨h1, h2⟩ := runIs_cell hd.2 hv hc
          have h3 := hd.1
          exact MSt.has_addRun.mpr (Or.inl ⟨by omega, by omega⟩)
      | heap => simp [destIs] at hd
  | heap p off len' =>
      cases b with
      | stack => simp [destIs] at hd
      | heap ptr =>
          simp only [destIs, Bool.and_eq_true, beq_iff_eq] at hd
          simp only [destUses, List.mem_singleton] at hv
          subst hv
          rw [vcell_cellIs hd.2 hc]
          exact destIn_mono h (destIn_has_ptr h)

theorem destIs_heap {locs : VMap Loc} {p : V} {off len' len : ℕ} {b : BitsDest}
    (hd : destIs locs (.heap p off len') b len = true) :
    ∃ ptr, b = .heap ptr ∧ off = 0 ∧ len' = len ∧ cellIs locs p ptr = true := by
  cases b with
  | stack => simp [destIs] at hd
  | heap ptr =>
      simp only [destIs, Bool.and_eq_true, beq_iff_eq] at hd
      exact ⟨ptr, rfl, hd.1.1, hd.1.2, hd.2⟩

theorem slotOf_cell {cx : MCx} {p : V} {off : ℕ} {ptr : Cell} (h : cellIs cx.locs p ptr = true) :
    slotOf cx p off = some (ptr, off) := by
  have := cellIs_vcell h
  unfold vcell at this
  unfold slotOf
  split at this
  · next n hn => rw [hn]; cases this; rfl
  · cases this

theorem has_need {b : Bool} {st st' : MSt} (h : need b st = some st') : b = true ∧ st' = st :=
  need_some h

set_option linter.unusedSimpArgs false in
/-- **After a core hint fires**, placed as its core hint, every value it names held in a cell has
that cell written. -/
theorem hint_names {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {ch : Core.Hint} {rh : RHint}
    (hf : hintForB cx.locs ch rh = true) (hr : lhintIn cx fired st (.resolved rh) = some st') :
    ∀ v ∈ hintUses ch, ∀ c : ℕ, vcell cx.locs v = some c → st'.has c = true := by
  intro v hv c hc
  simp only [lhintIn] at hr
  cases ch with
  | witness s d =>
      cases d with
      | stack vs =>
          cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hf
          next s' base len =>
          cases hr
          have := runIs_cell hf.2 hv hc
          exact MSt.has_addRun.mpr (Or.inl ⟨by omega, by omega⟩)
      | heap p off len =>
          cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hf
          next s' ptr lo len' =>
          obtain ⟨hb, rfl⟩ := need_some hr
          simp only [hintUses, destUses, List.mem_singleton] at hv
          subst hv
          have hs := hf.2
          unfold slotIs at hs
          unfold vcell at hc
          split at hs
          · next n hn =>
              rw [hn] at hc; cases hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hs
              rw [hs.1]; simpa [MSt.has] using hb
          · next n ex hn => rw [hn] at hc; cases hc
          · cases hs
  | bits v' start nbits d =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next cv b nb =>
      simp only [rhintIn] at hr
      split at hr
      · next hval =>
          simp only [hintUses, List.mem_cons] at hv
          rcases hv with rfl | hv
          · rw [vcell_cellIs hf.1.2 hc]; exact destIn_mono hr hval
          · exact destIn_uses (len := nbits) hf.2 (by rw [hf.1.1.1.2]; exact hr) v hv c hc
      · cases hr
  | bitsExp v' nbits d =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next cv b nb =>
      simp only [rhintIn] at hr
      split at hr
      · next hval =>
          simp only [hintUses, List.mem_cons] at hv
          rcases hv with rfl | hv
          · rw [vcell_cellIs hf.1.2 hc]; exact destIn_mono hr hval
          · exact destIn_uses (len := nbits) hf.2 (by rw [hf.1.1.1.1]; exact hr) v hv c hc
      · cases hr
  | digitsExp v' nbits nd db st0 sc d =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next cv b nbits' nd' db' st0' sc' =>
      simp only [rhintIn] at hr
      split at hr
      · next hval =>
          simp only [Bool.and_eq_true, Option.all_eq_true] at hval
          simp only [hintUses, List.mem_cons, List.mem_append, Option.mem_toList] at hv
          rcases hv with (rfl | hv) | hv
          · rw [vcell_cellIs hf.1.1.2 hc]; exact destIn_mono hr hval.1
          · obtain ⟨-, hsc⟩ := hf.1
            cases sc with
            | none => simp at hv
            | some x =>
                simp only [Option.mem_def, Option.some.injEq] at hv
                subst hv
                cases sc' with
                | none => simp at hsc
                | some y =>
                    rw [vcell_cellIs hsc hc]
                    exact destIn_mono hr (hval.2 y rfl)
          · have hnd : nd = nd' := hf.1.1.1.1.1.1.1.2
            exact destIn_uses (len := nd) hf.2 (by rw [hnd]; exact hr) v hv c hc
      · cases hr
  | windowsExp v' start width count d =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next cv b skip start' width' count' =>
      simp only [rhintIn] at hr
      split at hr
      · next hval =>
          simp only [hintUses, List.mem_cons] at hv
          rcases hv with rfl | hv
          · rw [vcell_cellIs hf.1.2 hc]; exact destIn_mono hr hval
          · have hd := hf.2
            cases d with
            | stack vs =>
                cases b with
                | stack base =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hd
                    cases hr
                    have := runIs_cell hd.2 hv hc
                    exact MSt.has_addRun.mpr (Or.inl ⟨by omega, by omega⟩)
                | heap => simp at hd
            | heap p off len =>
                cases b with
                | stack => simp at hd
                | heap ptr =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hd
                    simp only [destUses, List.mem_singleton] at hv
                    subst hv
                    rw [vcell_cellIs hd.2 hc]
                    exact destIn_mono hr (destIn_has_ptr hr)
      · cases hr
  | limbs v' ds =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next cv base len =>
      obtain ⟨hb, rfl⟩ := need_some hr
      simp only [hintUses, List.mem_cons] at hv
      rcases hv with rfl | hv
      · rw [vcell_cellIs hf.1.2 hc]; exact MSt.has_addRun.mpr (Or.inr hb)
      · have := runIs_cell hf.2 hv hc
        exact MSt.has_addRun.mpr (Or.inl ⟨by omega, by omega⟩)
  | log2Ceil bits nbits floor dst =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next b cdst nb fl =>
      obtain ⟨hb, rfl⟩ := need_some hr
      simp only [hintUses, List.mem_cons] at hv
      rcases hv with rfl | hv
      · rw [vcell_cellIs hf.1.2 hc]; exact MSt.has_add.mpr (Or.inl rfl)
      · refine MSt.has_add.mpr (Or.inr ?_)
        have hd := hf.2
        cases bits with
        | stack vs =>
            cases b with
            | stack base =>
                simp only [destIs, Bool.and_eq_true, beq_iff_eq] at hd
                obtain ⟨h1, h2⟩ := runIs_cell hd.2 hv hc
                have h3 := hd.1
                have h4 := hf.1.1.1.1
                have hr' := MSt.hasRun_iff.mp hb (c - base) (by omega)
                rwa [Nat.add_sub_cancel' h1] at hr'
            | heap => simp [destIs] at hd
        | heap p off len =>
            obtain ⟨ptr, rfl, -, -, hcp⟩ := destIs_heap hd
            simp only [destUses, List.mem_singleton] at hv
            subst hv
            rw [vcell_cellIs hcp hc]
            simp only [Bool.and_eq_true] at hb
            exact hb.1
  | inverse x dst =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next cv cd =>
      obtain ⟨hb, rfl⟩ := need_some hr
      simp only [hintUses, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rw [vcell_cellIs hf.1 hc]; exact MSt.has_add.mpr (Or.inr hb)
      · rw [vcell_cellIs hf.2 hc]; exact MSt.has_add.mpr (Or.inl rfl)
  | alloc d size =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next ptr size' =>
      cases hr
      simp only [hintUses, List.mem_singleton] at hv
      subst hv
      rw [vcell_cellIs hf.2 hc]; exact MSt.has_add.mpr (Or.inl rfl)
  | allocDyn d s =>
      cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.false_eq_true] at hf
      next ptr cs =>
      obtain ⟨hb, rfl⟩ := need_some hr
      simp only [hintUses, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rw [vcell_cellIs hf.1 hc]; exact MSt.has_add.mpr (Or.inl rfl)
      · rw [vcell_cellIs hf.2 hc]; exact MSt.has_add.mpr (Or.inr hb)

theorem slotOf_of_slotIs {cx : MCx} {p : V} {off ptr lo : ℕ} (h : slotIs cx.locs p off ptr lo = true) :
    slotOf cx p off = some (ptr, lo) := by
  unfold slotIs at h
  unfold slotOf
  split at h
  · next n hn => rw [hn]; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · next n ex hn => rw [hn]; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h

theorem destIn_heapH {st st' : MSt} {ptr pos len : ℕ} (h : destIn st (.heap ptr) pos len = some st') :
    ∀ k < len, st'.hasH ptr (pos + k) = true := by
  simp only [destIn] at h
  split at h
  · cases h; intro k hk; exact MSt.hasH_addHRun.mpr (Or.inl ⟨rfl, by omega, by omega⟩)
  · cases h

set_option linter.unusedSimpArgs false in
/-- **After a heap hint fires**, placed as its core hint, the slots of its run are written. -/
theorem hint_heap {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {ch : Core.Hint} {rh : RHint}
    (hf : hintForB cx.locs ch rh = true) (hr : lhintIn cx fired st (.resolved rh) = some st')
    {p : V} {off len : ℕ} (hd : Memory.Hint.heapDest ch = some (p, off, len)) :
    ∃ x, slotOf cx p off = some x ∧ ∀ k < len, st'.hasH x.1 (x.2 + k) = true := by
  simp only [lhintIn] at hr
  cases ch with
  | witness s d =>
      cases d with
      | stack => simp [Memory.Hint.heapDest] at hd
      | heap p' off' len' =>
          simp only [Memory.Hint.heapDest, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hf
          next s' ptr lo len2 =>
          obtain ⟨-, rfl⟩ := need_some hr
          refine ⟨(ptr, lo), slotOf_of_slotIs hf.2, fun k hk => ?_⟩
          exact MSt.hasH_addHRun.mpr (Or.inl ⟨rfl, by omega, by omega⟩)
  | bits v start nbits d =>
      cases d with
      | stack => simp [Memory.Hint.heapDest] at hd
      | heap p' off' len' =>
          simp only [Memory.Hint.heapDest, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hf
          next cv b nb =>
          obtain ⟨ptr, rfl, rfl, -, hcp⟩ := destIs_heap hf.2
          simp only [rhintIn] at hr
          split at hr
          · refine ⟨(ptr, 0), slotOf_cell hcp, fun k hk => ?_⟩
            exact destIn_heapH hr k (by have := hf.1.1.1.2; omega)
          · cases hr
  | bitsExp v nbits d =>
      cases d with
      | stack => simp [Memory.Hint.heapDest] at hd
      | heap p' off' len' =>
          simp only [Memory.Hint.heapDest, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hf
          next cv b nb =>
          obtain ⟨ptr, rfl, rfl, -, hcp⟩ := destIs_heap hf.2
          simp only [rhintIn] at hr
          split at hr
          · refine ⟨(ptr, 0), slotOf_cell hcp, fun k hk => ?_⟩
            exact destIn_heapH hr k (by have := hf.1.1.1.1; omega)
          · cases hr
  | digitsExp v nbits nd db st0 sc d =>
      cases d with
      | stack => simp [Memory.Hint.heapDest] at hd
      | heap p' off' len' =>
          simp only [Memory.Hint.heapDest, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hf
          next cv b nbits' nd' db' st0' sc' =>
          obtain ⟨ptr, rfl, rfl, -, hcp⟩ := destIs_heap hf.2
          simp only [rhintIn] at hr
          split at hr
          · refine ⟨(ptr, 0), slotOf_cell hcp, fun k hk => ?_⟩
            exact destIn_heapH hr k (by have := hf.1.1.1.1.1.1.1.2; omega)
          · cases hr
  | windowsExp v start width count d =>
      cases d with
      | stack => simp [Memory.Hint.heapDest] at hd
      | heap p' off' len' =>
          simp only [Memory.Hint.heapDest, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.false_eq_true] at hf
          next cv b skip start' width' count' =>
          cases b with
          | stack => simp at hf
          | heap ptr =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hf
              simp only [rhintIn] at hr
              split at hr
              · refine ⟨(ptr, off'), slotOf_cell hf.2.2, fun k hk => ?_⟩
                have h1 := hf.2.1.1
                have h2 := hf.1.1.1.1.2
                rw [h1]
                exact destIn_heapH hr k (by omega)
              · cases hr
  | _ => simp [Memory.Hint.heapDest] at hd

/-- **After a `HeapBuf` hint fires**, placed as its core atom (`bufForB`), the pointer's cell is
written. -/
theorem bufDst_written {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {ch : Core.Hint}
    {rh : RHint} {pk : V → ℕ → Bool} (hf : bufForB cx.locs pk ch rh = true)
    (hb : bufHint? (.resolved rh) = some rh) (hr : lhintIn cx fired st (.resolved rh) = some st')
    {c : ℕ} (hc : vcell cx.locs (bufDst ch) = some c) : st'.has c = true := by
  rcases bufForB_cases hf with hf | ⟨d, s, c', k, rfl, rfl, hc', -, -⟩
  · refine hint_names hf hr _ ?_ c hc
    cases rh <;> simp only [bufHint?, reduceCtorEq] at hb <;> cases ch <;>
      simp_all [hintForB, bufDst, hintUses]
  · simp only [lhintIn, rhintIn] at hr
    cases hr
    have h1 := cellIs_vcell hc'
    simp only [bufDst] at hc
    rw [hc] at h1
    cases h1
    exact MSt.has_add.mpr (Or.inl rfl)

end
end LeanVM.Compiler
