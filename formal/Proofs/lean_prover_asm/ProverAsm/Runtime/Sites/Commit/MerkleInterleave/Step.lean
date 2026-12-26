module

public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Inv

/-!
# A held group's steps keep the invariant

The two steps of a task that holds a group of stage `s` (`Inv`): its climb (`Inv.climb`), which
writes the group's band and, at the top, finishes; and its arrival (`Inv.arrive`), the unit's
`fetch_add`, which counts the group into its unit and, when the unit is full, holds the unit as a
group of stage `s + 1`.
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

namespace Ctx

variable {cx : Ctx}

/-! ## The shape's numbers in the builder -/

theorem width_eq {st : Builder} (h : st.numLeaves = 2 ^ cx.sh.h) (l : Nat) :
    st.width l = 2 ^ cx.sh.h >>> l := by
  rw [width, h]

theorem top_iff {s : Nat} (hs : cx.sh.IsStage s) :
    2 ^ cx.sh.K s = 2 ^ cx.sh.h >>> cx.sh.L s ↔ cx.sh.Top s := by
  have hle := Shape.le_h hs
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
  unfold Shape.Top
  constructor
  · intro h
    rcases Nat.lt_trichotomy (cx.sh.K s) (cx.sh.h - cx.sh.L s) with hl | hl | hl
    · exact absurd h (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hl))
    · omega
    · exact absurd h (Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) hl))
  · intro h; congr 1; omega

theorem bandH_le (s : Nat) : cx.sh.bandH s ≤ cx.sh.K s := by
  unfold Shape.bandH; split
  · exact Nat.le_refl _
  · exact (Shape.H_le s).1

theorem G_top_zero {s g : Nat} (ht : cx.sh.Top s) (hg : g < cx.sh.G s) : g = 0 := by
  rw [Shape.G_top ht] at hg; omega

/-- A held group's step: its climb, then the end at the top, or its arrival. -/
theorem absorbStep_node (st : Builder) (hn : st.numLeaves = 2 ^ cx.sh.h)
    (hl : st.lanes = cx.sh.lanes) {s g : Nat} (hs : cx.sh.IsStage s) (hg : g < cx.sh.G s) :
    absorbStep cx.π (.node (64 - s) (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s)) st =
      (st.climb cx.π (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) (cx.sh.bandH s),
        if cx.sh.Top s then .done
        else .arrive (64 - (s + 1)) (cx.sh.L s + cx.sh.H s) (g * 2 ^ (cx.sh.K s - cx.sh.H s))
          (2 ^ (cx.sh.K s - cx.sh.H s))) := by
  have h63 := Shape.IsStage.le hs
  rw [show 64 - s = (63 - s) + 1 by omega]
  have hw : 2 ^ cx.sh.K s = st.width (cx.sh.L s) ↔ cx.sh.Top s := by
    rw [width_eq hn]; exact top_iff hs
  by_cases ht : cx.sh.Top s
  · obtain rfl := G_top_zero ht hg
    simp only [absorbStep, ite_eq_left (hw.mpr ht), ite_eq_left ht, Nat.zero_mul,
      Nat.log2_two_pow, Shape.bandH_top ht]
  · have hH := (Shape.H_le (sh := cx.sh) s).1
    simp only [absorbStep, ite_eq_right (fun h ↦ ht (hw.mp h)), ite_eq_right ht,
      Shape.bandH_not_top ht]
    have e1 : Nat.log2 (max (2 ^ cx.sh.K s / st.lanes) 1) = cx.sh.H s := by rw [hl]; rfl
    rw [e1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_mul_div_pow hH,
      Nat.pow_div hH (by decide), show 63 - s = 64 - (s + 1) by omega]

/-! ## The climb -/

/-- **A held group's climb keeps the invariant**: the group is climbed (or, at the top, arrived),
its band written, and its task about to arrive (or done). -/
theorem Inv.climb {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) {s g t : Nat} (hh : φ s g = .held t) :
    cx.Inv (cx.advStep t x) B (setφ φ s g (if cx.sh.Top s then .arr else .climbed t)) J := by
  have hne : φ s g ≠ .pend := by rw [hh]; exact GS.noConfusion
  obtain ⟨hs, hg, hav⟩ := hI.rng s g hne
  have hpc := hI.held s g t hh
  have hstep := absorbStep_node (cx := cx) x.1 hI.numLeaves hI.lanes hs hg
  have hband := bandH_le (cx := cx) s
  have hdiv1 : 2 ^ cx.sh.bandH s ∣ g * 2 ^ cx.sh.K s :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hband) _
  have hdiv2 : 2 ^ cx.sh.bandH s ∣ 2 ^ cx.sh.K s := Nat.pow_dvd_pow 2 hband
  have hex := climb_exact (π := cx.π) (cx.sh.bandH s) (cx.sh.L s) (g * 2 ^ cx.sh.K s)
    (2 ^ cx.sh.K s) x.1 hdiv1 hdiv2 (hI.base s g hne)
  have hx1 : (cx.advStep t x).1 =
      x.1.climb cx.π (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) (cx.sh.bandH s) := by
    show (absorbStep cx.π (x.2 t) x.1).1 = _; rw [hpc, hstep]
  have hx2t : (cx.advStep t x).2 t = if cx.sh.Top s then .done
      else .arrive (64 - (s + 1)) (cx.sh.L s + cx.sh.H s) (g * 2 ^ (cx.sh.K s - cx.sh.H s))
        (2 ^ (cx.sh.K s - cx.sh.H s)) := by
    show upd x.2 t (absorbStep cx.π (x.2 t) x.1).2 t = _
    simp only [upd, ite_true]; rw [hpc, hstep]
  have hx2 : ∀ t', t' ≠ t → (cx.advStep t x).2 t' = x.2 t' := fun t' h ↦ by
    show upd x.2 t _ t' = _; simp [upd, h]
  have hW : ∀ j i, (cx.advStep t x).1.Written j i ↔ x.1.Written j i ∨ cx.inBand s g j i := by
    intro j i; rw [hx1, hex]; rfl
  have hun : (cx.advStep t x).1.units = x.1.units := by rw [hx1, climb_units]
  -- Statuses.
  obtain ⟨v, hv⟩ : ∃ v : GS, v = if cx.sh.Top s then .arr else .climbed t := ⟨_, rfl⟩
  rw [← hv]
  have hφ : ∀ s' g', ¬ (s' = s ∧ g' = g) → setφ φ s g v s' g' = φ s' g' := fun _ _ h ↦ setφ_other _ h
  -- No group of the next stage is anything but pending at the top.
  have hnext : cx.sh.Top s → ∀ g', φ (s + 1) g' = .pend := by
    intro ht g'
    refine Decidable.byContradiction fun h ↦ ?_
    exact (Shape.isStage_succ.mp (hI.rng (s + 1) g' h).1).2 ht
  have havail : ∀ s' g', cx.sh.IsStage s' →
      (cx.avail B (setφ φ s g v) s' g' ↔ cx.avail B φ s' g') := by
    intro s' g' hs'
    cases s' with
    | zero => rfl
    | succ s' =>
      simp only [avail]
      by_cases hss : s' = s
      · subst s'
        have ht : ¬ cx.sh.Top s := (Shape.isStage_succ.mp hs').2
        have : ∀ g'', setφ φ s g v s g'' = .arr ↔ φ s g'' = .arr := by
          intro g''
          by_cases hgg : g'' = g
          · subst g''; rw [setφ_same, hv, ite_eq_right ht, hh]; simp
          · rw [hφ _ _ (fun h ↦ hgg h.2)]
        simp only [this]
      · simp only [hφ _ _ (fun h ↦ hss h.1)]
  have hcnt : ∀ s' u, ¬ cx.sh.Top s' → cx.cnt (setφ φ s g v) s' u = cx.cnt φ s' u := by
    intro s' u ht'
    unfold cnt
    congr 1; funext g'
    by_cases h : s' = s ∧ u * cx.sh.R s' + g' = g
    · obtain ⟨hE1, hg'⟩ := h; subst s'
      rw [hg', setφ_same, hh, hv, ite_eq_right ht']; rfl
    · rw [hφ _ _ h]
  have hclimbed : ∀ s' g', (setφ φ s g v s' g').Climbed ↔ (φ s' g').Climbed ∨ (s' = s ∧ g' = g) := by
    intro s' g'
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'
      rw [setφ_same, hh, hv]
      by_cases ht : cx.sh.Top s <;> simp [ht, GS.Climbed]
    · rw [hφ _ _ h]; simp [h]
  have hnot : ∀ s' g', ¬ (s' = s ∧ g' = g) → ¬ (φ s' g').Holds t := by
    intro s' g' h hh'
    have := hI.inj s g s' g' t (by rw [hh]; rfl) hh'
    exact h ⟨this.1.symm, this.2.symm⟩
  refine {
    numLeaves := ?_, lanes := ?_, cut := ?_, leaves := ?_, good := ?_, blocks := hI.blocks,
    rng := ?_, top := ?_, live := ?_, base := ?_, held := ?_, climbed := ?_, inj := ?_,
    task := ?_, done := ?_, count := ?_, count0 := ?_, nodes := ?_ }
  · rw [hx1, climb_numLeaves]; exact hI.numLeaves
  · rw [hx1, climb_lanes]; exact hI.lanes
  · rw [hx1, climb_cut]; exact hI.cut
  · rw [hx1, climb_leaves]; exact hI.leaves
  · rw [hx1]; exact good_climb hI.good _ _ _ _
  · intro s' g' h'
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'; exact ⟨hs, hg, (havail _ _ hs).mpr hav⟩
    · rw [hφ _ _ h] at h'
      obtain ⟨h1, h2, h3⟩ := hI.rng s' g' h'
      exact ⟨h1, h2, (havail _ _ h1).mpr h3⟩
  · intro s' g' t' hc
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'
      rw [setφ_same, hv] at hc
      split at hc
      · cases hc
      · assumption
    · rw [hφ _ _ h] at hc; exact hI.top s' g' t' hc
  · intro s' g' h1 h2 h3
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'; rw [setφ_same, hv]; split <;> exact GS.noConfusion
    · rw [hφ _ _ h]; exact hI.live s' g' h1 h2 ((havail _ _ h1).mp h3)
  · intro s' g' h' i h1 h2
    have hgr : Grows x.1 (cx.advStep t x).1 := fun j i h ↦ (hW j i).mpr (.inl h)
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'; exact hgr _ _ (hI.base s g hne i h1 h2)
    · rw [hφ _ _ h] at h'; exact hgr _ _ (hI.base s' g' h' i h1 h2)
  · intro s' g' t' hh'
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'; rw [setφ_same, hv] at hh'; split at hh' <;> cases hh'
    · rw [hφ _ _ h] at hh'
      have ht' : t' ≠ t := fun e ↦ hnot s' g' h (by rw [hh', e]; rfl)
      rw [hx2 t' ht']; exact hI.held s' g' t' hh'
  · intro s' g' t' hc
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'
      rw [setφ_same, hv] at hc
      split at hc
      · cases hc
      · rename_i ht
        cases hc
        rw [hx2t, ite_eq_right ht]
    · rw [hφ _ _ h] at hc
      have ht' : t' ≠ t := fun e ↦ hnot s' g' h (by rw [hc, e]; rfl)
      rw [hx2 t' ht']; exact hI.climbed s' g' t' hc
  · intro s1 g1 s2 g2 t' h1 h2
    have key : ∀ s' g', (setφ φ s g v s' g').Holds t' →
        (s' = s ∧ g' = g ∧ t' = t) ∨ (¬ (s' = s ∧ g' = g) ∧ (φ s' g').Holds t') := by
      intro s' g' h'
      by_cases h : s' = s ∧ g' = g
      · obtain ⟨hE1, hE2⟩ := h; subst s' g'
        rw [setφ_same, hv] at h'
        split at h'
        · exact absurd h' id
        · exact .inl ⟨rfl, rfl, h'.symm⟩
      · rw [hφ _ _ h] at h'; exact .inr ⟨h, h'⟩
    rcases key _ _ h1 with ⟨a1, a2, a3⟩ | ⟨ha, h1⟩ <;>
      rcases key _ _ h2 with ⟨b1, b2, b3⟩ | ⟨hb, h2⟩
    · exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
    · exact absurd (a3 ▸ h2) (hnot _ _ hb)
    · exact absurd (b3 ▸ h1) (hnot _ _ ha)
    · exact hI.inj _ _ _ _ _ h1 h2
  · intro s' g' t' hh'
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'
      rw [setφ_same, hv] at hh'
      split at hh'
      · exact absurd hh' id
      · cases hh'; exact hI.task s g t (by rw [hh]; rfl)
    · rw [hφ _ _ h] at hh'; exact hI.task s' g' t' hh'
  · intro t' hJ hB
    by_cases ht' : t' = t
    · subst ht'
      by_cases ht : cx.sh.Top s
      · exact .inr (by rw [hx2t, ite_eq_left ht])
      · exact .inl ⟨s, g, by rw [setφ_same, hv, ite_eq_right ht]; rfl⟩
    · rcases hI.done t' hJ hB with ⟨s', g', hh'⟩ | hd
      · have h : ¬ (s' = s ∧ g' = g) := fun ⟨e1, e2⟩ ↦ by
          subst e1; subst e2; rw [hh] at hh'; exact ht' hh'.symm
        exact .inl ⟨s', g', by rw [hφ _ _ h]; exact hh'⟩
      · exact .inr (by rw [hx2 t' ht']; exact hd)
  · intro s' u h1 h2; rw [hun, hcnt s' u h2]; exact hI.count s' u h1 h2
  · intro l u h; rw [hun]; exact hI.count0 l u h
  · intro j i
    rw [hW, hI.nodes]
    simp only [hclimbed]
    constructor
    · rintro ((h | ⟨s', g', h1, h2⟩) | h)
      · exact .inl h
      · exact .inr ⟨s', g', .inl h1, h2⟩
      · exact .inr ⟨s, g, .inr ⟨rfl, rfl⟩, h⟩
    · rintro (h | ⟨s', g', h1 | ⟨rfl, rfl⟩, h2⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨s', g', h1, h2⟩)
      · exact .inr h2

/-! ## The arrival -/

/-- A group of stage `s` lies in unit `g / R s` of stage `s + 1`, at place `g % R s`. -/
theorem unit_split (R g : Nat) : g = g / R * R + g % R := by
  rw [Nat.mul_comm]; exact (Nat.div_add_mod g R).symm

theorem countP_bump : ∀ {l : List Nat}, l.Nodup → ∀ {m : Nat}, m ∈ l → ∀ {p q : Nat → Bool},
    (∀ j ∈ l, j ≠ m → q j = p j) → q m = true → p m = false → l.countP q = l.countP p + 1
  | [], _, _, hm, _, _, _, _, _ => absurd hm List.not_mem_nil
  | a :: l, hl, m, hm, p, q, hpq, hq, hp => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.countP_cons, List.countP_cons]
    by_cases ham : a = m
    · subst ham
      rw [List.countP_congr fun j hj ↦ by
        rw [hpq j (List.mem_cons_of_mem _ hj) (fun e ↦ ha (e ▸ hj))]]
      simp [hq, hp]
    · have hm' : m ∈ l := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm ham
        · exact h
      rw [countP_bump hl hm' (fun j hj hjm ↦ hpq j (List.mem_cons_of_mem _ hj) hjm) hq hp,
        hpq a List.mem_cons_self ham]
      omega

theorem cnt_set_arr {φ : Nat → Nat → GS} {s g : Nat} (hR : 0 < cx.sh.R s) (hg : φ s g ≠ .arr) :
    cx.cnt (setφ φ s g .arr) s (g / cx.sh.R s) = cx.cnt φ s (g / cx.sh.R s) + 1 := by
  unfold cnt
  have hm := Nat.mod_lt g hR
  have hsplit : g / cx.sh.R s * cx.sh.R s + g % cx.sh.R s = g := (unit_split _ g).symm
  refine countP_bump List.nodup_range (List.mem_range.mpr hm) (fun j hj hjm ↦ ?_) ?_ ?_
  · rw [setφ_other _ (fun ⟨_, e⟩ ↦ hjm (by have := List.mem_range.mp hj; omega))]
  · simp [hsplit, setφ_same]
  · simpa [hsplit] using hg

theorem cnt_set_other {φ : Nat → Nat → GS} {s g s' u : Nat} (v : GS)
    (h : ¬ (s' = s ∧ g / cx.sh.R s = u)) :
    cx.cnt (setφ φ s g v) s' u = cx.cnt φ s' u := by
  unfold cnt
  refine List.countP_congr fun j hj ↦ ?_
  have hj := List.mem_range.mp hj
  have hdiv : (u * cx.sh.R s' + j) / cx.sh.R s' = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  rw [setφ_other _ (fun ⟨e1, e2⟩ ↦ h ⟨e1, by rw [← e2, ← e1]; exact hdiv⟩)]

theorem cnt_set_held {φ : Nat → Nat → GS} {s g s' u : Nat} (t : Nat) (hg : φ s g ≠ .arr) :
    cx.cnt (setφ φ s g (.held t)) s' u = cx.cnt φ s' u := by
  unfold cnt
  refine List.countP_congr fun j _ ↦ ?_
  by_cases h : s' = s ∧ u * cx.sh.R s' + j = g
  · obtain ⟨rfl, hj⟩ := h
    rw [hj, setφ_same]
    simp only [beq_iff_eq]
    exact ⟨fun h ↦ GS.noConfusion h, fun h ↦ absurd h hg⟩
  · rw [setφ_other _ h]

theorem cnt_full {φ : Nat → Nat → GS} {s u : Nat} :
    cx.cnt φ s u = cx.sh.R s ↔ ∀ g' < cx.sh.R s, φ s (u * cx.sh.R s + g') = .arr := by
  unfold cnt
  have h := List.countP_eq_length (p := fun g' ↦ φ s (u * cx.sh.R s + g') == .arr)
    (l := List.range (cx.sh.R s))
  rw [List.length_range] at h
  rw [h]
  simp [List.mem_range]

theorem cnt_le (φ : Nat → Nat → GS) (s u : Nat) : cx.cnt φ s u ≤ cx.sh.R s := by
  unfold cnt
  exact Nat.le_trans List.countP_le_length (by simp)

/-- The arrival's step: count the group into its unit; the unit's last arrival holds it. -/
theorem absorbStep_arrive (st : Builder) (hn : st.numLeaves = 2 ^ cx.sh.h) {s g : Nat}
    (hs : cx.sh.IsStage s) (ht : ¬ cx.sh.Top s) :
    absorbStep cx.π (.arrive (64 - (s + 1)) (cx.sh.L s + cx.sh.H s)
        (g * 2 ^ (cx.sh.K s - cx.sh.H s)) (2 ^ (cx.sh.K s - cx.sh.H s))) st =
      let u := g / cx.sh.R s
      let count := st.units (cx.sh.L s + cx.sh.H s) u + 2 ^ (cx.sh.K s - cx.sh.H s)
      ({ st with units := fun l u' ↦ if l = cx.sh.L s + cx.sh.H s ∧ u' = u then count else st.units l u' },
        if count = 2 ^ cx.sh.K (s + 1) then
          .node (64 - (s + 1)) (cx.sh.L (s + 1)) (u * 2 ^ cx.sh.K (s + 1)) (2 ^ cx.sh.K (s + 1))
        else .done) := by
  have hunit : min unitNodes (st.width (cx.sh.L s + cx.sh.H s)) = 2 ^ cx.sh.K (s + 1) := by
    rw [width_eq hn]; exact Shape.unit_eq hs ht
  have hu := Shape.arrive_unit hs ht g
  have hfirst : g * 2 ^ (cx.sh.K s - cx.sh.H s) - g * 2 ^ (cx.sh.K s - cx.sh.H s) % 2 ^ cx.sh.K (s + 1) =
      g / cx.sh.R s * 2 ^ cx.sh.K (s + 1) := by
    have := Nat.div_add_mod (g * 2 ^ (cx.sh.K s - cx.sh.H s)) (2 ^ cx.sh.K (s + 1))
    rw [hu] at this
    rw [Nat.mul_comm (g / cx.sh.R s)]
    omega
  simp only [absorbStep, hunit, hu, hfirst, Shape.L_succ]

/-- The nodes a stage's group leaves for the next stage: its arrival's nodes, written once it is
climbed. -/
theorem Inv.arrival_written {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) {s g : Nat} (ht : ¬ cx.sh.Top s) (hc : (φ s g).Climbed) {i : Nat}
    (h1 : g * 2 ^ (cx.sh.K s - cx.sh.H s) ≤ i) (h2 : i < (g + 1) * 2 ^ (cx.sh.K s - cx.sh.H s)) :
    x.1.Written (cx.sh.L s + cx.sh.H s) i := by
  have hH := (Shape.H_le (sh := cx.sh) s).1
  by_cases h0 : cx.sh.H s = 0
  · rw [h0, Nat.add_zero]
    rw [h0, Nat.sub_zero] at h1 h2
    have hne : φ s g ≠ .pend := fun h ↦ by rw [h] at hc; exact hc
    exact hI.base s g hne i h1 (by rw [Nat.succ_mul] at h2; exact h2)
  · refine (hI.nodes _ _).mpr (.inr ⟨s, g, hc, cx.sh.H s, by omega,
      by rw [Shape.bandH_not_top ht]; exact Nat.le_refl _, rfl, ?_, ?_⟩)
    · rw [pow_mul_div_pow hH]; exact h1
    · rw [show g * 2 ^ cx.sh.K s + 2 ^ cx.sh.K s = (g + 1) * 2 ^ cx.sh.K s by rw [Nat.succ_mul],
        pow_mul_div_pow hH]
      exact h2

/-- **A climbed group's arrival keeps the invariant**: the group arrives, its unit's count grows by
its nodes, and the unit's last arrival holds the unit at the next stage. -/
theorem Inv.arrive {x : MerkleConf} {B : Nat → Bool} {φ : Nat → Nat → GS} {J : Nat → Bool}
    (hI : cx.Inv x B φ J) {s g t : Nat} (hc : φ s g = .climbed t) :
    cx.Inv (cx.advStep t x) B (if cx.cnt φ s (g / cx.sh.R s) + 1 = cx.sh.R s then
      setφ (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) (.held t) else setφ φ s g .arr) J := by
  have hne : φ s g ≠ .pend := by rw [hc]; exact GS.noConfusion
  obtain ⟨hs, hg, hav⟩ := hI.rng s g hne
  have ht := hI.top s g t hc
  have hpc := hI.climbed s g t hc
  have hstep := absorbStep_arrive (cx := cx) (g := g) x.1 hI.numLeaves hs ht
  have hR := cx.sh.R_pos s
  have hcount : x.1.units (cx.sh.L s + cx.sh.H s) (g / cx.sh.R s) = 2 ^ (cx.sh.K s - cx.sh.H s) * cx.cnt φ s (g / cx.sh.R s) := hI.count s (g / cx.sh.R s) hs ht
  have hK1 : 2 ^ cx.sh.K (s + 1) = cx.sh.R s * 2 ^ (cx.sh.K s - cx.sh.H s) := by
    unfold Shape.R; rw [← Nat.pow_add]; congr 1; have := Shape.K_succ_ge hs ht; omega
  have hfull : 2 ^ (cx.sh.K s - cx.sh.H s) * cx.cnt φ s (g / cx.sh.R s) + 2 ^ (cx.sh.K s - cx.sh.H s) = 2 ^ cx.sh.K (s + 1) ↔ cx.cnt φ s (g / cx.sh.R s) + 1 = cx.sh.R s := by
    rw [hK1, ← Nat.mul_succ, Nat.mul_comm (cx.sh.R s)]
    exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (cx.sh.K s - cx.sh.H s)) h,
      fun h ↦ congrArg (2 ^ (cx.sh.K s - cx.sh.H s) * ·) h⟩
  have hφ1 := cnt_set_arr (cx := cx) (φ := φ) hR (by rw [hc]; exact GS.noConfusion)
  have hφne : ∀ s' g', ¬ (s' = s ∧ g' = g) → setφ φ s g .arr s' g' = φ s' g' :=
    fun _ _ h ↦ setφ_other _ h
  have hnot : ∀ s' g', ¬ (s' = s ∧ g' = g) → ¬ (φ s' g').Holds t := by
    intro s' g' h hh'
    have := hI.inj s g s' g' t (by rw [hc]; rfl) hh'
    exact h ⟨this.1.symm, this.2.symm⟩
  have hx2 : ∀ t', t' ≠ t → (cx.advStep t x).2 t' = x.2 t' := fun t' h ↦ by
    show upd x.2 t _ t' = _; simp [upd, h]
  have hunits : ∀ l u', (cx.advStep t x).1.units l u' =
      if l = cx.sh.L s + cx.sh.H s ∧ u' = (g / cx.sh.R s) then 2 ^ (cx.sh.K s - cx.sh.H s) * cx.cnt φ s (g / cx.sh.R s) + 2 ^ (cx.sh.K s - cx.sh.H s) else x.1.units l u' := by
    intro l u'
    show (absorbStep cx.π (x.2 t) x.1).1.units l u' = _
    rw [hpc, hstep]
    simp only
    rw [hcount]
  obtain ⟨us, hx1⟩ : ∃ us, (cx.advStep t x).1 = { x.1 with units := us } :=
    ⟨_, by show (absorbStep cx.π (x.2 t) x.1).1 = _; rw [hpc, hstep]⟩
  have hnodes : (cx.advStep t x).1.nodes = x.1.nodes := by rw [hx1]
  have hW : ∀ j i, (cx.advStep t x).1.Written j i ↔ x.1.Written j i := by
    intro j i; simp only [Written, hnodes]
  have hfields : (cx.advStep t x).1.numLeaves = x.1.numLeaves ∧ (cx.advStep t x).1.lanes = x.1.lanes ∧
      (cx.advStep t x).1.cut = x.1.cut ∧ (cx.advStep t x).1.leaves = x.1.leaves := by
    rw [hx1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hgood : Good cx.π cx.word (cx.advStep t x).1 := fun j q v h ↦
    hI.good j q v (by rw [← hnodes]; exact h)
  have hs1 : cx.sh.IsStage (s + 1) := Shape.isStage_succ.mpr ⟨hs, ht⟩
  -- The other stages count where they did.
  have hcount_other : ∀ s', cx.sh.IsStage s' → ¬ cx.sh.Top s' → s' ≠ s → ∀ u',
      (cx.advStep t x).1.units (cx.sh.L s' + cx.sh.H s') u' = x.1.units (cx.sh.L s' + cx.sh.H s') u' := by
    intro s' h1 h2 hss u'
    rw [hunits, ite_eq_right (fun h ↦ Shape.arrival_ne h1 h2 hs ht hss h.1)]
  have hcount0 : ∀ l u', (∀ s', cx.sh.IsStage s' → ¬ cx.sh.Top s' → l ≠ cx.sh.L s' + cx.sh.H s') →
      (cx.advStep t x).1.units l u' = 0 := by
    intro l u' h
    rw [hunits, ite_eq_right (fun h' ↦ h s hs ht h'.1)]
    exact hI.count0 l u' h
  have hgu : g / cx.sh.R s < cx.sh.G (s + 1) := by
    rw [Shape.G_succ hs ht] at hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  -- The unit, at the next stage, was pending: one of its groups had not arrived.
  have hpend1 : φ (s + 1) (g / cx.sh.R s) = .pend := by
    refine Decidable.byContradiction fun h ↦ ?_
    have := (hI.rng (s + 1) (g / cx.sh.R s) h).2.2
    simp only [avail] at this
    have hg' := this (g % cx.sh.R s) (Nat.mod_lt g hR)
    rw [← unit_split] at hg'
    rw [hc] at hg'; cases hg'
  -- The base of the next stage's group: every group of the unit climbed.
  have hcases : (cx.cnt φ s (g / cx.sh.R s) + 1 = cx.sh.R s ∧ (cx.advStep t x).2 t =
        .node (64 - (s + 1)) (cx.sh.L (s + 1)) ((g / cx.sh.R s) * 2 ^ cx.sh.K (s + 1)) (2 ^ cx.sh.K (s + 1))) ∨
      (cx.cnt φ s (g / cx.sh.R s) + 1 ≠ cx.sh.R s ∧ (cx.advStep t x).2 t = .done) := by
    have h2t : (cx.advStep t x).2 t = (absorbStep cx.π (x.2 t) x.1).2 := by
      show upd x.2 t _ t = _; simp [upd]
    rw [h2t, hpc, hstep]
    simp only
    rw [hcount]
    by_cases hf : cx.cnt φ s (g / cx.sh.R s) + 1 = cx.sh.R s
    · exact .inl ⟨hf, by rw [ite_eq_left (hfull.mpr hf)]⟩
    · exact .inr ⟨hf, by rw [ite_eq_right (fun h ↦ hf (hfull.mp h))]⟩
  -- Statuses after the arrival, before the next stage.
  have hcnt1 : ∀ s' u', ¬ (s' = s ∧ u' = (g / cx.sh.R s)) → cx.cnt (setφ φ s g .arr) s' u' = cx.cnt φ s' u' := by
    intro s' u' h
    exact cnt_set_other _ (fun ⟨e1, e2⟩ ↦ h ⟨e1, e2.symm⟩)
  have hclimbed1 : ∀ s' g', ((setφ φ s g .arr) s' g').Climbed ↔ (φ s' g').Climbed := by
    intro s' g'
    by_cases h : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h; subst s' g'; rw [setφ_same, hc]; simp [GS.Climbed]
    · rw [hφne _ _ h]
  have hholds1 : ∀ s' g' t', ((setφ φ s g .arr) s' g').Holds t' → (φ s' g').Holds t' ∧ ¬ (s' = s ∧ g' = g) := by
    intro s' g' t' h
    by_cases h' : s' = s ∧ g' = g
    · obtain ⟨hE1, hE2⟩ := h'; subst s' g'; rw [setφ_same] at h; exact absurd h id
    · rw [hφne _ _ h'] at h; exact ⟨h, h'⟩
  -- Availability under `(setφ φ s g .arr)`: only the unit can have become available.
  have havail1 : ∀ s' g', cx.avail B (setφ φ s g .arr) s' g' ↔ cx.avail B φ s' g' ∨
      (s' = s + 1 ∧ g' = (g / cx.sh.R s) ∧ cx.cnt φ s (g / cx.sh.R s) + 1 = cx.sh.R s) := by
    intro s' g'
    cases s' with
    | zero => simp [avail]
    | succ s' =>
      by_cases hss : s' = s
      · subst s'
        by_cases hgu' : g' = (g / cx.sh.R s)
        · subst hgu'
          have hfull1 : cx.avail B (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) ↔ cx.cnt φ s (g / cx.sh.R s) + 1 = cx.sh.R s := by
            show (∀ g'' < cx.sh.R s, (setφ φ s g .arr) s (g / cx.sh.R s * cx.sh.R s + g'') = .arr) ↔ _
            rw [← cnt_full, hφ1]
          have hnotold : ¬ cx.avail B φ (s + 1) (g / cx.sh.R s) := by
            intro h
            have hg' := h (g % cx.sh.R s) (Nat.mod_lt g hR)
            rw [← unit_split, hc] at hg'; cases hg'
          rw [hfull1]
          simp [hnotold]
        · have : ∀ g'' < cx.sh.R s, (setφ φ s g .arr) s (g' * cx.sh.R s + g'') = φ s (g' * cx.sh.R s + g'') := by
            intro g'' hg''
            refine hφne _ _ (fun ⟨_, e2⟩ ↦ hgu' ?_)
            rw [← e2, Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hg'', Nat.zero_add]
          simp only [avail]
          constructor
          · intro h; exact .inl fun g'' hg'' ↦ (this g'' hg'') ▸ h g'' hg''
          · rintro (h | ⟨-, h, -⟩)
            · exact fun g'' hg'' ↦ (this g'' hg'').symm ▸ h g'' hg''
            · exact absurd h hgu'
      · simp only [avail]
        have : ∀ g'', (setφ φ s g .arr) s' g'' = φ s' g'' := fun g'' ↦ hφne _ _ (fun h ↦ hss h.1)
        simp only [this]
        constructor
        · exact .inl
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact absurd (Nat.succ.inj h) hss
  rcases hcases with ⟨hf, hpct⟩ | ⟨hf, hpct⟩
  · -- The unit's last arrival: it holds the unit at the next stage.
    rw [ite_eq_left hf]
    have hφ2 : ∀ s' g', ¬ (s' = s + 1 ∧ g' = (g / cx.sh.R s)) → setφ (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) (.held t) s' g' = (setφ φ s g .arr) s' g' :=
      fun _ _ h ↦ setφ_other _ h
    have hpend1' : (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) = .pend := by
      rw [hφne _ _ (fun h ↦ by omega)]; exact hpend1
    have havail2 : ∀ s' g', cx.avail B (setφ (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) (.held t)) s' g' ↔ cx.avail B (setφ φ s g .arr) s' g' := by
      intro s' g'
      cases s' with
      | zero => rfl
      | succ s' =>
        simp only [avail]
        by_cases hss : s' = s + 1
        · subst hss
          have : ∀ g'', setφ (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) (.held t) (s + 1) g'' = .arr ↔ (setφ φ s g .arr) (s + 1) g'' = .arr := by
            intro g''
            by_cases hg'' : g'' = (g / cx.sh.R s)
            · subst hg''; rw [setφ_same, hpend1']; simp
            · rw [hφ2 _ _ (fun h ↦ hg'' h.2)]
          simp only [this]
        · simp only [hφ2 _ _ (fun h ↦ hss h.1)]
    refine {
      numLeaves := hfields.1.trans hI.numLeaves, lanes := hfields.2.1.trans hI.lanes,
      cut := hfields.2.2.1.trans hI.cut, leaves := hfields.2.2.2.trans hI.leaves, good := hgood,
      blocks := hI.blocks, rng := ?_, top := ?_, live := ?_, base := ?_, held := ?_,
      climbed := ?_, inj := ?_, task := ?_, done := ?_, count := ?_, count0 := hcount0,
      nodes := ?_ }
    · intro s' g' h'
      rw [havail2]
      by_cases h2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
      · obtain ⟨hE1, hE2⟩ := h2; subst s' g'
        exact ⟨hs1, hgu, (havail1 _ _).mpr (.inr ⟨rfl, rfl, hf⟩)⟩
      · rw [hφ2 _ _ h2] at h'
        by_cases h1 : s' = s ∧ g' = g
        · obtain ⟨hE1, hE2⟩ := h1; subst s' g'; exact ⟨hs, hg, (havail1 _ _).mpr (.inl hav)⟩
        · rw [hφne _ _ h1] at h'
          obtain ⟨r1, r2, r3⟩ := hI.rng s' g' h'
          exact ⟨r1, r2, (havail1 _ _).mpr (.inl r3)⟩
    · intro s' g' t' h'
      by_cases h2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
      · obtain ⟨hE1, hE2⟩ := h2; subst s' g'; rw [setφ_same] at h'; cases h'
      · rw [hφ2 _ _ h2] at h'
        by_cases h1 : s' = s ∧ g' = g
        · obtain ⟨hE1, hE2⟩ := h1; subst s' g'; rw [setφ_same] at h'; cases h'
        · rw [hφne _ _ h1] at h'; exact hI.top s' g' t' h'
    · intro s' g' h1 h2 h3
      rw [havail2, havail1] at h3
      by_cases hu2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
      · obtain ⟨hE1, hE2⟩ := hu2; subst s' g'; rw [setφ_same]; exact GS.noConfusion
      · rw [hφ2 _ _ hu2]
        by_cases h1' : s' = s ∧ g' = g
        · obtain ⟨hE1, hE2⟩ := h1'; subst s' g'; rw [setφ_same]; exact GS.noConfusion
        · rw [hφne _ _ h1']
          rcases h3 with h3 | ⟨e1, e2, -⟩
          · exact hI.live s' g' h1 h2 h3
          · exact absurd ⟨e1, e2⟩ hu2
    · intro s' g' h' i h1 h2
      by_cases h2' : s' = s + 1 ∧ g' = (g / cx.sh.R s)
      · obtain ⟨hE1, hE2⟩ := h2'; subst s' g'
        rw [hW, Shape.L_succ]
        -- Node `i` arrives with group `i / 2^e` of the unit.
        have he0 : 0 < 2 ^ (cx.sh.K s - cx.sh.H s) := Nat.two_pow_pos (cx.sh.K s - cx.sh.H s)
        rw [hK1] at h1 h2
        have hq1 : (g / cx.sh.R s) * cx.sh.R s ≤ i / 2 ^ (cx.sh.K s - cx.sh.H s) := by
          rw [Nat.le_div_iff_mul_le he0, Nat.mul_assoc]; exact h1
        have hq2 : i / 2 ^ (cx.sh.K s - cx.sh.H s) < (g / cx.sh.R s) * cx.sh.R s + cx.sh.R s := by
          rw [Nat.div_lt_iff_lt_mul he0, Nat.add_mul, Nat.mul_assoc]; exact h2
        have hall := (cnt_full (cx := cx) (φ := (setφ φ s g .arr)) (s := s) (u := g / cx.sh.R s)).mp (by rw [hφ1, hf])
        have harr := hall (i / 2 ^ (cx.sh.K s - cx.sh.H s) - (g / cx.sh.R s) * cx.sh.R s) (by omega)
        rw [show (g / cx.sh.R s) * cx.sh.R s + (i / 2 ^ (cx.sh.K s - cx.sh.H s) - (g / cx.sh.R s) * cx.sh.R s) = i / 2 ^ (cx.sh.K s - cx.sh.H s) by omega] at harr
        refine hI.arrival_written ht ((hclimbed1 _ _).mp (by rw [harr]; trivial)) ?_ ?_
        · exact Nat.div_mul_le_self i _
        · rw [Nat.succ_mul]
          have := Nat.lt_div_mul_add (a := i) he0
          omega
      · rw [hφ2 _ _ h2'] at h'
        by_cases h1' : s' = s ∧ g' = g
        · obtain ⟨hE1, hE2⟩ := h1'; subst s' g'; exact (hW _ _).mpr (hI.base s g hne i h1 h2)
        · rw [hφne _ _ h1'] at h'; exact (hW _ _).mpr (hI.base s' g' h' i h1 h2)
    · intro s' g' t' hh'
      by_cases h2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
      · obtain ⟨hE1, hE2⟩ := h2; subst s' g'; rw [setφ_same] at hh'; cases hh'; exact hpct
      · rw [hφ2 _ _ h2] at hh'
        have hh1 := hholds1 s' g' t' (by rw [hh']; rfl)
        have ht' : t' ≠ t := fun e ↦ hnot s' g' hh1.2 (e ▸ hh1.1)
        rw [hx2 t' ht']
        rw [hφne _ _ hh1.2] at hh'
        exact hI.held s' g' t' hh'
    · intro s' g' t' hh'
      by_cases h2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
      · obtain ⟨hE1, hE2⟩ := h2; subst s' g'; rw [setφ_same] at hh'; cases hh'
      · rw [hφ2 _ _ h2] at hh'
        have hh1 := hholds1 s' g' t' (by rw [hh']; rfl)
        have ht' : t' ≠ t := fun e ↦ hnot s' g' hh1.2 (e ▸ hh1.1)
        rw [hx2 t' ht']
        rw [hφne _ _ hh1.2] at hh'
        exact hI.climbed s' g' t' hh'
    · have key : ∀ s' g' t', (setφ (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) (.held t) s' g').Holds t' →
          (s' = s + 1 ∧ g' = (g / cx.sh.R s) ∧ t' = t) ∨ ((φ s' g').Holds t' ∧ ¬ (s' = s ∧ g' = g)) := by
        intro s' g' t' h
        by_cases h2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
        · obtain ⟨hE1, hE2⟩ := h2; subst s' g'; rw [setφ_same] at h; exact .inl ⟨rfl, rfl, h.symm⟩
        · rw [hφ2 _ _ h2] at h; exact .inr (hholds1 _ _ _ h)
      intro s1 g1 s2 g2 t' h1 h2
      rcases key _ _ _ h1 with ⟨a1, a2, a3⟩ | ⟨h1, n1⟩ <;>
        rcases key _ _ _ h2 with ⟨b1, b2, b3⟩ | ⟨h2, n2⟩
      · exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
      · exact absurd (a3 ▸ h2) (hnot _ _ n2)
      · exact absurd (b3 ▸ h1) (hnot _ _ n1)
      · exact hI.inj _ _ _ _ _ h1 h2
    · intro s' g' t' hh'
      by_cases h2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
      · obtain ⟨hE1, hE2⟩ := h2; subst s' g'; rw [setφ_same] at hh'; cases hh'
        exact hI.task s g t (by rw [hc]; rfl)
      · rw [hφ2 _ _ h2] at hh'; exact hI.task s' g' t' (hholds1 _ _ _ hh').1
    · intro t' hJ hB
      by_cases ht' : t' = t
      · subst ht'; exact .inl ⟨s + 1, (g / cx.sh.R s), by rw [setφ_same]; rfl⟩
      · rcases hI.done t' hJ hB with ⟨s', g', hh'⟩ | hd
        · have h1 : ¬ (s' = s ∧ g' = g) := fun ⟨e1, e2⟩ ↦ by
            subst e1; subst e2; rw [hc] at hh'; exact ht' hh'.symm
          have h2 : ¬ (s' = s + 1 ∧ g' = (g / cx.sh.R s)) := fun ⟨e1, e2⟩ ↦ by
            subst e1; subst e2; rw [hpend1] at hh'; exact hh'
          exact .inl ⟨s', g', by rw [hφ2 _ _ h2, hφne _ _ h1]; exact hh'⟩
        · exact .inr (by rw [hx2 t' ht']; exact hd)
    · intro s' u' h1 h2
      have hc2 : cx.cnt (setφ (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) (.held t)) s' u' = cx.cnt (setφ φ s g .arr) s' u' :=
        cnt_set_held t (by rw [hpend1']; exact GS.noConfusion)
      rw [hc2]
      by_cases hss : s' = s
      · subst s'
        by_cases huu : u' = (g / cx.sh.R s)
        · subst huu
          rw [hunits, ite_eq_left ⟨rfl, rfl⟩, hφ1, Nat.mul_succ]
        · rw [hunits, ite_eq_right (fun h ↦ huu h.2), hcnt1 _ _ (fun h ↦ huu h.2)]
          exact hI.count s u' h1 h2
      · rw [hcount_other s' h1 h2 hss, hcnt1 _ _ (fun h ↦ hss h.1)]
        exact hI.count s' u' h1 h2
    · intro j i
      rw [hW, hI.nodes]
      have : ∀ s' g', (setφ (setφ φ s g .arr) (s + 1) (g / cx.sh.R s) (.held t) s' g').Climbed ↔ (φ s' g').Climbed := by
        intro s' g'
        by_cases h2 : s' = s + 1 ∧ g' = (g / cx.sh.R s)
        · obtain ⟨hE1, hE2⟩ := h2; subst s' g'; rw [setφ_same, hpend1]; simp [GS.Climbed]
        · rw [hφ2 _ _ h2, hclimbed1]
      simp only [this]
  · -- Not the last: the task is done.
    rw [ite_eq_right hf]
    refine {
      numLeaves := hfields.1.trans hI.numLeaves, lanes := hfields.2.1.trans hI.lanes,
      cut := hfields.2.2.1.trans hI.cut, leaves := hfields.2.2.2.trans hI.leaves, good := hgood,
      blocks := hI.blocks, rng := ?_, top := ?_, live := ?_, base := ?_, held := ?_,
      climbed := ?_, inj := ?_, task := ?_, done := ?_, count := ?_, count0 := hcount0,
      nodes := ?_ }
    · intro s' g' h'
      by_cases h1 : s' = s ∧ g' = g
      · obtain ⟨hE1, hE2⟩ := h1; subst s' g'; exact ⟨hs, hg, (havail1 _ _).mpr (.inl hav)⟩
      · rw [hφne _ _ h1] at h'
        obtain ⟨r1, r2, r3⟩ := hI.rng s' g' h'
        exact ⟨r1, r2, (havail1 _ _).mpr (.inl r3)⟩
    · intro s' g' t' h'
      by_cases h1 : s' = s ∧ g' = g
      · obtain ⟨hE1, hE2⟩ := h1; subst s' g'; rw [setφ_same] at h'; cases h'
      · rw [hφne _ _ h1] at h'; exact hI.top s' g' t' h'
    · intro s' g' h1 h2 h3
      rw [havail1] at h3
      by_cases h1' : s' = s ∧ g' = g
      · obtain ⟨hE1, hE2⟩ := h1'; subst s' g'; rw [setφ_same]; exact GS.noConfusion
      · rw [hφne _ _ h1']
        rcases h3 with h3 | ⟨-, -, h3⟩
        · exact hI.live s' g' h1 h2 h3
        · exact absurd h3 hf
    · intro s' g' h' i h1 h2
      by_cases h1' : s' = s ∧ g' = g
      · obtain ⟨hE1, hE2⟩ := h1'; subst s' g'; exact (hW _ _).mpr (hI.base s g hne i h1 h2)
      · rw [hφne _ _ h1'] at h'; exact (hW _ _).mpr (hI.base s' g' h' i h1 h2)
    · intro s' g' t' hh'
      have hh1 := hholds1 s' g' t' (by rw [hh']; rfl)
      have ht' : t' ≠ t := fun e ↦ hnot s' g' hh1.2 (e ▸ hh1.1)
      rw [hx2 t' ht']
      rw [hφne _ _ hh1.2] at hh'
      exact hI.held s' g' t' hh'
    · intro s' g' t' hh'
      have hh1 := hholds1 s' g' t' (by rw [hh']; rfl)
      have ht' : t' ≠ t := fun e ↦ hnot s' g' hh1.2 (e ▸ hh1.1)
      rw [hx2 t' ht']
      rw [hφne _ _ hh1.2] at hh'
      exact hI.climbed s' g' t' hh'
    · intro s1 g1 s2 g2 t' h1 h2
      exact hI.inj _ _ _ _ _ (hholds1 _ _ _ h1).1 (hholds1 _ _ _ h2).1
    · intro s' g' t' hh'; exact hI.task s' g' t' (hholds1 _ _ _ hh').1
    · intro t' hJ hB
      by_cases ht' : t' = t
      · subst ht'; exact .inr hpct
      · rcases hI.done t' hJ hB with ⟨s', g', hh'⟩ | hd
        · have h1 : ¬ (s' = s ∧ g' = g) := fun ⟨e1, e2⟩ ↦ by
            subst e1; subst e2; rw [hc] at hh'; exact ht' hh'.symm
          exact .inl ⟨s', g', by rw [hφne _ _ h1]; exact hh'⟩
        · exact .inr (by rw [hx2 t' ht']; exact hd)
    · intro s' u' h1 h2
      by_cases hss : s' = s
      · subst s'
        by_cases huu : u' = (g / cx.sh.R s)
        · subst huu
          rw [hunits, ite_eq_left ⟨rfl, rfl⟩, hφ1, Nat.mul_succ]
        · rw [hunits, ite_eq_right (fun h ↦ huu h.2), hcnt1 _ _ (fun h ↦ huu h.2)]
          exact hI.count s u' h1 h2
      · rw [hcount_other s' h1 h2 hss, hcnt1 _ _ (fun h ↦ hss h.1)]
        exact hI.count s' u' h1 h2
    · intro j i
      rw [hW, hI.nodes]
      simp only [hclimbed1]

end Ctx

end

end ProverAsm.Runtime
