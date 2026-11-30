module

public import X86.Pilot.LayoutBuildDefs

/-!
# `cpu::layout::build`: distinct columns' windows in `q` are apart

`split_stack` carves in a strict order (`carvedBefore`, transitive and total on the carved columns), so a column carved
before another ends where the other may start (`wpos0_lt`). `q_keccak`'s committed states and its spare runs lie in
its own carved window, one after the other. Hence `win_disj`: two distinct columns' windows in `q` share no word.
-/

namespace X86.Pilot.LayoutBuild

@[expose] public section

theorem cb_iff {nv : Nat → Nat} {c c' : Nat} :
    carvedBefore nv c c' = true ↔ (nv c' ≤ maxStackedLog ∧ (nv c < nv c' ∨ (nv c' = nv c ∧ c' < c))) := by
  simp [carvedBefore]

theorem sum_le_sum {l : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum + 0 ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    omega

/-- A sum over a list pointwise above another, and above it by `g y - f y` at a member `y`. -/
theorem sum_add_le {l : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ l, f x ≤ g x) {y : Nat} (hy : y ∈ l) :
    (l.map f).sum + (g y - f y) ≤ (l.map g).sum := by
  induction l with
  | nil => exact absurd hy (by simp)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hl := sum_le_sum (l := l) (f := f) (g := g) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hy
      omega

/-- **A column carved before `c` ends at or before `c`'s start.** -/
theorem wpos0_lt {nv : Nat → Nat} {n c c' : Nat} (hc' : c' < n) (hb : carvedBefore nv c c' = true) :
    wpos0 nv n c' + wlen0 nv c' ≤ wpos0 nv n c := by
  have hb' := cb_iff.mp hb
  unfold wpos0
  have hw : wlen0 nv c' = 2 ^ nv c' := by unfold wlen0; simp [hb'.1]
  rw [hw]
  have hle := sum_add_le (l := List.range n) (f := fun x => if carvedBefore nv c' x then 2 ^ nv x else 0)
    (g := fun x => if carvedBefore nv c x then 2 ^ nv x else 0) (fun x _ => by
      by_cases h1 : carvedBefore nv c' x = true
      · have h2 : carvedBefore nv c x = true := by
          have := cb_iff.mp h1
          exact cb_iff.mpr ⟨this.1, by omega⟩
        simp [h1, h2]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _) (List.mem_range.mpr hc')
  have h0 : carvedBefore nv c' c' = false := by
    rcases h : carvedBefore nv c' c' with _ | _
    · rfl
    · have := cb_iff.mp h
      omega
  simp only [h0, hb, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hle
  exact hle

/-- Two carved columns' split windows are apart. -/
theorem wpos0_disj {nv : Nat → Nat} {n c c' j : Nat} (hc : c < n) (hc' : c' < n) (hne : c ≠ c')
    (h1 : wpos0 nv n c ≤ j ∧ j < wpos0 nv n c + wlen0 nv c) :
    ¬(wpos0 nv n c' ≤ j ∧ j < wpos0 nv n c' + wlen0 nv c') := by
  rintro ⟨h2, h3⟩
  have n1 : nv c ≤ maxStackedLog := by
    rcases Nat.lt_or_ge maxStackedLog (nv c) with hn | hn
    · have : wlen0 nv c = 0 := by unfold wlen0; simp [Nat.not_le.mpr hn]
      omega
    · exact hn
  have n2 : nv c' ≤ maxStackedLog := by
    rcases Nat.lt_or_ge maxStackedLog (nv c') with hn | hn
    · have : wlen0 nv c' = 0 := by unfold wlen0; simp [Nat.not_le.mpr hn]
      omega
    · exact hn
  by_cases hb : carvedBefore nv c c' = true
  · have := wpos0_lt hc' hb
    omega
  · have hb2 : carvedBefore nv c' c = true := by
      refine cb_iff.mpr ⟨n1, ?_⟩
      have := mt cb_iff.mpr hb
      omega
    have := wpos0_lt hc hb2
    omega

theorem spareLocal_inj {k k' : Nat} (h : kBase + spareLocal k = kBase + spareLocal k') : k = k' := by
  unfold spareLocal at h
  split at h <;> split at h <;> omega

/-- A column's window in `q`: `q_keccak`'s committed states, a spare run, or its split window. -/
theorem winQ_cases {nv : Nat → Nat} {ncol steps c pos n : Nat} (hw : win nv ncol steps c = .q pos n) :
    (c = 4 ∧ pos = wpos0 nv ncol 4 ∧ n = slots * steps) ∨
    (∃ k, k < nSpare nv steps ∧ c = kBase + spareLocal k ∧ pos = wpos0 nv ncol 4 + slots * steps + k * steps ∧
      n = steps) ∨
    (c ≠ 4 ∧ pos = wpos0 nv ncol c ∧ n = wlen0 nv c) := by
  unfold win at hw
  split at hw
  · exact absurd hw (by simp)
  · split at hw
    · rename_i hs
      simp only [Win.q.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have := Classical.choose_spec hs
      exact .inr (.inl ⟨_, this.1, this.2, rfl, rfl⟩)
    · split at hw
      · simp only [Win.q.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rename_i h4
        exact .inl ⟨h4, rfl, rfl⟩
      · simp only [Win.q.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rename_i h4
        exact .inr (.inr ⟨h4, rfl, rfl⟩)

/-- A spare run ends within `q_keccak`'s carved window. -/
theorem spare_end {nv : Nat → Nat} {steps k : Nat} (hk : k < nSpare nv steps) :
    slots * steps + k * steps + steps ≤ wlen0 nv 4 := by
  unfold nSpare at hk
  have e1 := Nat.mul_le_mul_right steps (Nat.succ_le_of_lt hk)
  have e2 := Nat.div_mul_le_self (wlen0 nv 4 - slots * steps) steps
  rw [Nat.succ_mul] at e1
  have : slots * steps ≤ wlen0 nv 4 := by
    rcases Nat.lt_or_ge (wlen0 nv 4) (slots * steps) with hn | hn
    · rw [show wlen0 nv 4 - slots * steps = 0 by omega, Nat.zero_div] at hk
      omega
    · exact hn
  have e3 := Nat.le_trans e1 e2
  omega

/-- **Distinct columns' windows in `q` share no word**, given `q_keccak` carved and holding the committed states. -/
theorem win_disj {nv : Nat → Nat} {ncol sp c c' pos n pos' n' j : Nat} (h4 : 4 < ncol)
    (hk4 : nv 4 ≤ maxStackedLog ∧ slots * sp ≤ wlen0 nv 4) (hc : c < ncol) (hc' : c' < ncol) (hne : c ≠ c')
    (hw : win nv ncol sp c = .q pos n) (hw' : win nv ncol sp c' = .q pos' n') (h1 : pos ≤ j ∧ j < pos + n) :
    ¬(pos' ≤ j ∧ j < pos' + n') := by
  have hk42 := hk4.2
  rintro ⟨h2, h3⟩
  rcases winQ_cases hw with ⟨rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, hn⟩ | ⟨hc4, rfl, rfl⟩ <;>
    rcases winQ_cases hw' with ⟨rfl, rfl, rfl⟩ | ⟨k', hk', rfl, rfl, hn'⟩ | ⟨hc4', rfl, rfl⟩
  · exact hne rfl
  · -- the committed states before every spare run
    omega
  · exact wpos0_disj h4 hc' (Ne.symm hc4') ⟨h1.1, by omega⟩ ⟨h2, h3⟩
  · omega
  · have hkk : k ≠ k' := fun e => hne (by rw [e])
    rcases Nat.lt_or_gt_of_ne hkk with hl | hl
    · have := Nat.mul_le_mul_right sp (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right sp (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
  · have := spare_end hk
    exact wpos0_disj h4 hc' (Ne.symm hc4') ⟨by omega, by omega⟩ ⟨h2, h3⟩
  · exact wpos0_disj hc h4 hc4 ⟨h1.1, h1.2⟩ ⟨h2, by omega⟩
  · have := spare_end hk'
    exact wpos0_disj hc h4 hc4 ⟨h1.1, h1.2⟩ ⟨by omega, by omega⟩
  · exact wpos0_disj hc hc' hne h1 ⟨h2, h3⟩

end

end X86.Pilot.LayoutBuild
