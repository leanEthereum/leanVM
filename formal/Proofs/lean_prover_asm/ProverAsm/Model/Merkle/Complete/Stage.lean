module

public import ProverAsm.Model.Merkle.Complete.Written

/-!
# The units' counts, and what they guarantee

`complete` climbs the nodes of a group (a block at the cut, then a unit) a few levels, then counts
them into their unit at the level they arrive at; the arrival that fills the unit climbs the unit in
turn. `Stage N lanes fuel level n done st` says what a store holds when the groups of `n` nodes of
`level` for which `done` holds, and only those, have arrived: each done group's climb is written,
each unit's count is its done groups' arrivals, and the units above are in the same `Stage`, a unit
done when all its groups are. `complete_stage` proves that one more group's `complete` keeps it,
whatever the order of the groups: the count of its unit reaches the unit exactly when the group is
its last, as `Progress::arrive` returns true for exactly one arrival per unit; and that the group's
`complete` is safe (`CompleteOk`, `complete`'s precondition): its groups written, its counts at most a unit.

The tree has `N = 2^h` leaves and the groups are powers of two; the batch width `lanes` is at most
`512`, so a unit of `UNIT` nodes climbs at least one level before it arrives and a count is never
shared by two stages. Fuel `0` is `False`: a `Stage` also says `complete`'s fuel reaches the root.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle.Builder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

variable {π : KeccakState → KeccakState}

/-! ## Powers of two -/

theorem shiftRight_two_pow {N h level : Nat} (hN : N = 2 ^ h) (hl : level ≤ h) :
    N >>> level = 2 ^ (h - level) := by
  rw [hN, Nat.shiftRight_eq_div_pow, Nat.pow_div hl (by decide)]

theorem two_pow_mul_div {x a b : Nat} (h : b ≤ a) : x * 2 ^ a / 2 ^ b = x * 2 ^ (a - b) := by
  rw [Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 h), Nat.pow_div h (by decide)]

theorem two_pow_mul_div' {x a b : Nat} (h : a ≤ b) : x * 2 ^ a / 2 ^ b = x / 2 ^ (b - a) := by
  rw [show 2 ^ b = 2 ^ (b - a) * 2 ^ a by rw [← Nat.pow_add, Nat.sub_add_cancel h]]
  exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos a)

/-- A group of `2^k` nodes climbs at most its own height, and arrives as at most `2^9` nodes. -/
theorem climbHeight_bounds {lanes : Nat} (hl0 : 0 < lanes) (hl : lanes ≤ 512) (k : Nat) :
    climbHeight lanes (2 ^ k) ≤ k ∧ k ≤ climbHeight lanes (2 ^ k) + 9 := by
  unfold climbHeight
  have hx : max (2 ^ k / lanes) 1 ≠ 0 := by omega
  have h1 := Nat.log2_self_le hx
  have h2 := @Nat.lt_log2_self (max (2 ^ k / lanes) 1)
  generalize (max (2 ^ k / lanes) 1).log2 = H at h1 h2
  constructor
  · have : max (2 ^ k / lanes) 1 ≤ 2 ^ k := Nat.max_le.mpr ⟨Nat.div_le_self _ _, Nat.one_le_two_pow⟩
    exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_trans h1 this)
  · have h4 : 2 ^ k / lanes + 1 ≤ 2 ^ (H + 1) := by omega
    have h5 : 2 ^ k < 2 ^ (H + 10) :=
      calc 2 ^ k < lanes * (2 ^ k / lanes + 1) := Nat.lt_mul_div_succ _ hl0
        _ ≤ 512 * 2 ^ (H + 1) := Nat.mul_le_mul hl h4
        _ = 2 ^ 9 * 2 ^ (H + 1) := rfl
        _ = 2 ^ (H + 10) := by rw [← Nat.pow_add]; congr 1; omega
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp h5
    omega

/-! ## Units -/

/-- `n >>> climbHeight lanes n`: the nodes a group of `n` arrives as. -/
def arrive (lanes n : Nat) : Nat := n / 2 ^ climbHeight lanes n

/-- `UNIT.min(width)` at the level a group of `n` nodes of `level` arrives at. -/
def unitAt (N lanes level n : Nat) : Nat := min unitNodes (N >>> (level + climbHeight lanes n))

/-- The done groups among unit `u`'s `r`. -/
def unitCount (r : Nat) (done : Nat → Bool) (u : Nat) : Nat :=
  (List.range r).countP fun t ↦ done (u * r + t)

/-- Every one of unit `u`'s `r` groups is done. -/
def unitDone (r : Nat) (done : Nat → Bool) (u : Nat) : Bool :=
  (List.range r).all fun t ↦ done (u * r + t)

theorem unitDone_iff {r : Nat} {done : Nat → Bool} {u : Nat} :
    unitDone r done u = true ↔ unitCount r done u = r := by
  have := @List.countP_eq_length _ (List.range r) (fun t ↦ done (u * r + t))
  rw [List.length_range] at this
  rw [unitDone, unitCount, List.all_eq_true, this]

theorem countP_range_or (p : Nat → Bool) : ∀ (r t0 : Nat), t0 < r → p t0 = false →
    (List.range r).countP (fun t ↦ p t || t == t0) = (List.range r).countP p + 1
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | r + 1, t0, h, hp => by
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases ht : t0 = r
    · subst ht
      have : (List.range t0).countP (fun t ↦ p t || t == t0) = (List.range t0).countP p :=
        List.countP_congr fun t ht ↦ by
          rw [List.mem_range] at ht
          simp [Nat.ne_of_lt ht]
      simp [this, hp]
    · rw [countP_range_or p r t0 (by omega) hp]
      simp [Ne.symm ht]
      omega

/-- The arrival of group `g` counts one more done group in its unit. -/
theorem unitCount_or {r : Nat} {done : Nat → Bool} {g : Nat} (hr : 0 < r) (hg : done g = false) :
    unitCount r (fun x ↦ done x || x == g) (g / r) = unitCount r done (g / r) + 1 := by
  have hdm := Nat.div_add_mod' g r
  unfold unitCount
  rw [← countP_range_or (fun t ↦ done (g / r * r + t)) r (g % r) (Nat.mod_lt _ hr) (by rw [hdm]; exact hg)]
  refine List.countP_congr fun t _ ↦ ?_
  have : (g / r * r + t == g) = (t == g % r) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
  show (done (g / r * r + t) || (g / r * r + t == g)) = true ↔ _
  rw [this]

theorem ne_of_unit_ne {r u g t : Nat} (hr : 0 < r) (ht : t < r) (hu : u ≠ g / r) : u * r + t ≠ g := by
  intro he
  apply hu
  rw [← he, Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt ht, Nat.zero_add]

/-- Another unit's count is unchanged. -/
theorem unitCount_or_ne {r : Nat} {done : Nat → Bool} {g u : Nat} (hr : 0 < r) (hu : u ≠ g / r) :
    unitCount r (fun x ↦ done x || x == g) u = unitCount r done u :=
  List.countP_congr fun t ht ↦ by
    rw [List.mem_range] at ht
    simp [ne_of_unit_ne hr ht hu]

theorem unitDone_or_ne {r : Nat} {done : Nat → Bool} {g u : Nat} (hr : 0 < r) (hu : u ≠ g / r) :
    unitDone r (fun x ↦ done x || x == g) u = unitDone r done u := by
  rw [Bool.eq_iff_iff, unitDone_iff, unitDone_iff, unitCount_or_ne hr hu]

/-- The unit of a group not done is not done. -/
theorem unitDone_false {r : Nat} {done : Nat → Bool} {g : Nat} (hr : 0 < r) (hg : done g = false) :
    unitDone r done (g / r) = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [unitDone, List.all_eq_true] at h
  have := h (g % r) (List.mem_range.mpr (Nat.mod_lt _ hr))
  rw [Nat.div_add_mod'] at this
  rw [hg] at this
  exact Bool.false_ne_true this

theorem unitCount_le (r : Nat) (done : Nat → Bool) (u : Nat) : unitCount r done u ≤ r :=
  Nat.le_trans List.countP_le_length (by simp)

/-! ## Stages -/

/-- What the store holds when the groups of `n` nodes of `level` with `done` have arrived, and only
those: see the module docstring. -/
def Stage (N lanes : Nat) : Nat → Nat → Nat → (Nat → Bool) → Builder → Prop
  | 0, _, _, _, _ => False
  | fuel + 1, level, n, done, st =>
    if n = N >>> level then
      done 0 = true → ∀ d ≤ Nat.log2 n, ∀ i < n / 2 ^ d, st.Written (level + d) i
    else
      (∀ g, done g = true → ∀ d ≤ climbHeight lanes n, ∀ i, g * n / 2 ^ d ≤ i →
        i < (g + 1) * n / 2 ^ d → st.Written (level + d) i) ∧
      (∀ u, st.units (level + climbHeight lanes n) u =
        arrive lanes n * unitCount (unitAt N lanes level n / arrive lanes n) done u) ∧
      Stage N lanes fuel (level + climbHeight lanes n) (unitAt N lanes level n)
        (unitDone (unitAt N lanes level n / arrive lanes n) done) st

/-- A `Stage` holds of a store with more nodes written and the same counts from its first arrival
level up. -/
theorem Stage.mono {N lanes : Nat} : ∀ {fuel level n : Nat} {done : Nat → Bool} {st st' : Builder},
    Stage N lanes fuel level n done st → Grows st st' →
    (∀ j, level + climbHeight lanes n ≤ j → n ≠ N >>> level → st'.units j = st.units j) →
    Stage N lanes fuel level n done st'
  | 0, _, _, _, _, _, hS, _, _ => hS
  | fuel + 1, level, n, done, st, st', hS, hg, hu => by
    unfold Stage at hS ⊢
    split
    · rename_i hn
      rw [ite_eq_left hn] at hS
      exact fun h0 d hd i hi ↦ hg _ _ (hS h0 d hd i hi)
    · rename_i hn
      rw [ite_eq_right hn] at hS
      obtain ⟨h1, h2, h3⟩ := hS
      refine ⟨fun g hd d hd' i hi hi' ↦ hg _ _ (h1 g hd d hd' i hi hi'), fun u ↦ ?_, ?_⟩
      · rw [hu _ (Nat.le_refl _) hn]; exact h2 u
      · exact Stage.mono h3 hg fun j hj _ ↦ hu j (by omega) hn

/-- The numbers `complete` computes for a group of `2^k` nodes below the whole level, as powers of
two: it climbs `climbHeight` levels, arrives as `2^(k - climbHeight)` nodes, into units of `2^m`. -/
theorem unit_shape {N h lanes level k : Nat} (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (hlt : level + k < h) :
    ∃ m, climbHeight lanes (2 ^ k) ≤ k ∧ k ≤ climbHeight lanes (2 ^ k) + 9 ∧
      (m = 10 ∨ m = h - level - climbHeight lanes (2 ^ k)) ∧ m ≤ h - level - climbHeight lanes (2 ^ k) ∧
      k - climbHeight lanes (2 ^ k) ≤ m ∧ arrive lanes (2 ^ k) = 2 ^ (k - climbHeight lanes (2 ^ k)) ∧
      min unitNodes (N >>> (level + climbHeight lanes (2 ^ k))) = 2 ^ m ∧ unitAt N lanes level (2 ^ k) = 2 ^ m := by
  obtain ⟨hHk, hkH⟩ := climbHeight_bounds hl0 hl k
  generalize hH : climbHeight lanes (2 ^ k) = H at hHk hkH ⊢
  have hm' : min 10 (h - level - H) = 10 ∨ min 10 (h - level - H) = h - level - H := by omega
  have hunit' : min unitNodes (N >>> (level + H)) = 2 ^ min 10 (h - level - H) := by
    rw [shiftRight_two_pow hN (by omega), show h - (level + H) = h - level - H by omega]
    show min (2 ^ 10) _ = _
    rcases hm' with hm' | hm'
    · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (by omega)), hm']
    · rw [Nat.min_eq_right (Nat.pow_le_pow_right (by decide) (by omega)), hm']
  refine ⟨min 10 (h - level - H), hHk, hkH, hm', by omega, by omega, ?_, hunit', ?_⟩
  · rw [arrive, hH, Nat.pow_div hHk (by decide)]
  · rw [unitAt, hH, hunit']

/-- The unfolding of `complete` below the whole level. -/
theorem complete_succ_ne {fuel : Nat} {st : Builder} {level first n : Nat} (hw : n ≠ st.width level) :
    complete π (fuel + 1) st level first n =
      let H := climbHeight st.lanes n
      let st1 := st.climb π level first n H
      let unit := min unitNodes (st1.width (level + H))
      let count := st1.units (level + H) ((first >>> H) / unit) + (n >>> H)
      let st2 : Builder := { st1 with units := fun l u ↦
        if l = level + H ∧ u = (first >>> H) / unit then count else st1.units l u }
      if count = unit then complete π fuel st2 (level + H) ((first >>> H) - (first >>> H) % unit) unit
      else st2 := by
  rw [complete, ite_eq_right hw]; rfl

/-- The unfolding of `CompleteOk` below the whole level. -/
theorem completeOk_succ_ne {fuel : Nat} {st : Builder} {level first n : Nat} (hw : n ≠ st.width level) :
    CompleteOk π (fuel + 1) st level first n ↔
      (∀ i, first ≤ i → i < first + n → (st.nodes level i).isSome) ∧
      let H := climbHeight st.lanes n
      let st1 := st.climb π level first n H
      let unit := min unitNodes (st1.width (level + H))
      let count := st1.units (level + H) ((first >>> H) / unit) + (n >>> H)
      let st2 : Builder := { st1 with units := fun l u ↦
        if l = level + H ∧ u = (first >>> H) / unit then count else st1.units l u }
      count < 2 ^ 64 ∧ (count = unit → CompleteOk π fuel st2 (level + H) ((first >>> H) - (first >>> H) % unit) unit) := by
  rw [CompleteOk, ite_eq_right hw]; rfl

/-- **One more group's `complete` keeps the `Stage`**, in any order of the groups: group `g` of
`2^k` nodes of `level`, written and not done yet, completes into the `Stage` with `g` done, and
nothing written is unwritten; and that `complete` is safe (`CompleteOk`: every group it climbs written, every
count it adds into below `2^64`, at most a unit). -/
theorem complete_stage {N h lanes : Nat} (hN : N = 2 ^ h) (hl0 : 0 < lanes) (hl : lanes ≤ 512) :
    ∀ (fuel level k : Nat) (done : Nat → Bool) (st : Builder) (g : Nat),
      st.numLeaves = N → st.lanes = lanes → level + k ≤ h →
      Stage N lanes fuel level (2 ^ k) done st → done g = false → g < 2 ^ (h - level - k) →
      (∀ i, g * 2 ^ k ≤ i → i < (g + 1) * 2 ^ k → st.Written level i) →
      Grows st (complete π fuel st level (g * 2 ^ k) (2 ^ k)) ∧
        Stage N lanes fuel level (2 ^ k) (fun x ↦ done x || x == g)
          (complete π fuel st level (g * 2 ^ k) (2 ^ k)) ∧
        CompleteOk π fuel st level (g * 2 ^ k) (2 ^ k)
  | 0, _, _, _, _, _, _, _, _, hS, _, _, _ => hS.elim
  | fuel + 1, level, k, done, st, g, hst, hlanes, hk, hS, hg, hgr, hw => by
    have hwidth : st.width level = N >>> level := by rw [width, hst]
    have hlev : N >>> level = 2 ^ (h - level) := shiftRight_two_pow hN (by omega)
    by_cases hwh : level + k = h
    · -- The whole level: one group, which climbs to the root.
      have hg0 : g = 0 := by
        rw [show h - level - k = 0 by omega, Nat.pow_zero] at hgr; omega
      subst hg0
      have hn : 2 ^ k = N >>> level := by rw [hlev]; congr 1; omega
      have hc : complete π (fuel + 1) st level (0 * 2 ^ k) (2 ^ k) = st.climb π level 0 (2 ^ k) k := by
        rw [complete, ite_eq_left (hn.trans hwidth.symm), Nat.log2_two_pow]
      have hcl := climb_written (π := π) k level 0 (2 ^ k) st (Nat.dvd_zero _) (Nat.dvd_refl _)
        (fun i _ h2 ↦ hw i (by omega) (by omega))
      have hok : CompleteOk π (fuel + 1) st level (0 * 2 ^ k) (2 ^ k) := by
        rw [CompleteOk, ite_eq_left (hn.trans hwidth.symm)]
        exact ⟨fun i h1 h2 ↦ hw i (by omega) (by omega), trivial⟩
      rw [hc]
      refine ⟨hcl.1, ?_, hok⟩
      rw [Stage, ite_eq_left hn]
      intro _ d hd i hi
      rw [Nat.log2_two_pow] at hd
      exact hcl.2 d hd i (by simp) (by simpa using hi)
    · have hnw : 2 ^ k ≠ N >>> level := by
        rw [hlev]; exact Nat.ne_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega))
      have hS' := hS
      rw [Stage, ite_eq_right hnw] at hS'
      obtain ⟨hS1, hS2, hS3⟩ := hS'
      -- The numbers `complete` computes, as powers of two: it climbs `H` levels, arrives as `2^a`
      -- nodes into units of `2^m`, `2^s` groups each.
      obtain ⟨m, hHk, hkH, hm', hmle, ham, harr, hunit', hunit⟩ := unit_shape hN hl0 hl (by omega : level + k < h)
      generalize hH : climbHeight lanes (2 ^ k) = H at hS1 hS2 hS3 hHk hkH hm' hmle ham harr hunit'
      have hr : 2 ^ m / 2 ^ (k - H) = 2 ^ (m - (k - H)) := Nat.pow_div ham (by decide)
      rw [harr, hunit, hr] at hS2 hS3
      generalize hs : m - (k - H) = s at hS2 hS3 hr
      have hs0 : 0 < 2 ^ s := Nat.two_pow_pos s
      have hsm : 2 ^ m = 2 ^ s * 2 ^ (k - H) := by rw [← Nat.pow_add]; congr 1; omega
      -- `complete`'s first step: climb, then count.
      have hnw' : 2 ^ k ≠ st.width level := hwidth ▸ hnw
      have hf1 : (g * 2 ^ k) >>> H = g * 2 ^ (k - H) := by
        rw [Nat.shiftRight_eq_div_pow, two_pow_mul_div hHk]
      have hf2 : 2 ^ k >>> H = 2 ^ (k - H) := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_div hHk (by decide)]
      have hu : g * 2 ^ (k - H) / 2 ^ m = g / 2 ^ s := by rw [two_pow_mul_div' ham, hs]
      have hfirst : g * 2 ^ (k - H) - g * 2 ^ (k - H) % 2 ^ m = g / 2 ^ s * 2 ^ m := by
        have := Nat.div_add_mod' (g * 2 ^ (k - H)) (2 ^ m)
        rw [hu] at this; omega
      have hcl := climb_written (π := π) H level (g * 2 ^ k) (2 ^ k) st
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 hHk) (Nat.dvd_mul_left _ _)) (Nat.pow_dvd_pow 2 hHk)
        (fun i h1 h2 ↦ hw i h1 (by rw [Nat.succ_mul]; exact h2))
      have hcu := climb_units (π := π) st level (g * 2 ^ k) (2 ^ k) H
      have hcn := climb_numLeaves (π := π) st level (g * 2 ^ k) (2 ^ k) H
      have hcla := climb_lanes (π := π) st level (g * 2 ^ k) (2 ^ k) H
      have hwc : (st.climb π level (g * 2 ^ k) (2 ^ k) H).width (level + H) = N >>> (level + H) := by
        rw [width, hcn, hst]
      rw [complete_succ_ne hnw', completeOk_succ_ne hnw']
      simp only [hlanes, hH, hwc, hunit', hf1, hf2, hu, hfirst]
      generalize st.climb π level (g * 2 ^ k) (2 ^ k) H = st1 at hcl hcu hcn hcla ⊢
      -- The count: the done groups of `g`'s unit, `g` now among them.
      have hcount : st1.units (level + H) (g / 2 ^ s) + 2 ^ (k - H) =
          2 ^ (k - H) * unitCount (2 ^ s) (fun x ↦ done x || x == g) (g / 2 ^ s) := by
        rw [hcu, hS2, unitCount_or hs0 hg, Nat.mul_succ]
      rw [hcount]
      generalize hcv : 2 ^ (k - H) * unitCount (2 ^ s) (fun x ↦ done x || x == g) (g / 2 ^ s) = cv
      generalize hst2 : ({ st1 with
        units := fun l u ↦ if l = level + H ∧ u = g / 2 ^ s then cv else st1.units l u } : Builder) = st2
      have hn2 : st2.nodes = st1.nodes := by rw [← hst2]
      have hg2 : Grows st st2 := fun j i h ↦ by
        show (st2.nodes j i).isSome; rw [hn2]; exact hcl.1 j i h
      have hu2 : ∀ j, j ≠ level + H → st2.units j = st.units j := by
        intro j hj; rw [← hst2, ← hcu]; funext u; simp [hj]
      -- The new stage's climbs and counts, at `st2`.
      have hnew1 : ∀ g', (done g' || g' == g) = true → ∀ d ≤ H, ∀ i, g' * 2 ^ k / 2 ^ d ≤ i →
          i < (g' + 1) * 2 ^ k / 2 ^ d → st2.Written (level + d) i := by
        intro g' hd d hd' i hi hi'
        show (st2.nodes _ _).isSome
        rw [hn2]
        rcases Bool.or_eq_true_iff.mp hd with hd | hd
        · exact hcl.1 _ _ (hS1 g' hd d hd' i hi hi')
        · obtain rfl : g' = g := by simpa using hd
          exact hcl.2 d hd' i hi (by rwa [Nat.succ_mul] at hi')
      have hnew2 : ∀ u, st2.units (level + H) u =
          2 ^ (k - H) * unitCount (2 ^ s) (fun x ↦ done x || x == g) u := by
        intro u
        rw [← hst2]
        by_cases hug : u = g / 2 ^ s
        · subst hug; simp [hcv]
        · simp only [hug, and_false, ↓reduceIte]
          rw [hcu, hS2, unitCount_or_ne hs0 hug]
      -- The units above, as `st2` leaves them.
      have hmono : Stage N lanes fuel (level + H) (2 ^ m) (unitDone (2 ^ s) done) st2 := by
        rw [← hunit, ← hH] at hS3 ⊢
        refine Stage.mono hS3 hg2 fun j hj hj' ↦ hu2 j ?_
        rw [hunit] at hj hj'
        have hm10 : m = 10 := by
          rcases hm' with hm' | hm'
          · exact hm'
          · exact absurd (by rw [shiftRight_two_pow hN (by omega)]; congr 1; omega) hj'
        have := (climbHeight_bounds hl0 hl m).2
        omega
      have hstage : ∀ (st3 : Builder) (done' : Nat → Bool), Grows st2 st3 →
          st3.units (level + H) = st2.units (level + H) →
          done' = unitDone (2 ^ s) (fun x ↦ done x || x == g) →
          Stage N lanes fuel (level + H) (2 ^ m) done' st3 →
          Stage N lanes (fuel + 1) level (2 ^ k) (fun x ↦ done x || x == g) st3 := by
        intro st3 done' h23 hu23 hd' hS'
        rw [Stage, ite_eq_right hnw, harr, hunit, hr, hH]
        refine ⟨fun g' hd d hd' i hi hi' ↦ h23 _ _ (hnew1 g' hd d hd' i hi hi'), fun u ↦ ?_, ?_⟩
        · rw [hu23, hnew2]
        · rw [← hd']; exact hS'
      -- The group is written; its count is at most a unit.
      have hwOk : ∀ i, g * 2 ^ k ≤ i → i < g * 2 ^ k + 2 ^ k → (st.nodes level i).isSome :=
        fun i h1 h2 ↦ hw i h1 (by rw [Nat.succ_mul]; exact h2)
      have hcvlt : cv < 2 ^ 64 := by
        have h1 := unitCount_le (2 ^ s) (fun x ↦ done x || x == g) (g / 2 ^ s)
        have h2 : 2 ^ m ≤ unitNodes := hunit' ▸ Nat.min_le_left _ _
        have h3 : cv ≤ 2 ^ m := by rw [← hcv, hsm, Nat.mul_comm (2 ^ s)]; exact Nat.mul_le_mul_left _ h1
        have : unitNodes = 1024 := rfl
        omega
      by_cases hfull : cv = 2 ^ m
      · -- The last group of its unit: the unit completes in turn.
        rw [ite_eq_left hfull]
        have hcnt : unitCount (2 ^ s) (fun x ↦ done x || x == g) (g / 2 ^ s) = 2 ^ s := by
          rw [← hcv, hsm, Nat.mul_comm (2 ^ s)] at hfull
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hfull
        have hdone' : unitDone (2 ^ s) (fun x ↦ done x || x == g) =
            fun u ↦ unitDone (2 ^ s) done u || u == g / 2 ^ s := by
          funext u
          by_cases hug : u = g / 2 ^ s
          · subst hug; simp [unitDone_iff.mpr hcnt]
          · simp [unitDone_or_ne hs0 hug, hug]
        have hall := unitDone_iff.mpr hcnt
        rw [unitDone, List.all_eq_true] at hall
        have hst2n : st2.numLeaves = N := by rw [← hst2]; exact hcn.trans hst
        have hst2l : st2.lanes = lanes := by rw [← hst2]; exact hcla.trans hlanes
        have ih := complete_stage hN hl0 hl fuel (level + H) m (unitDone (2 ^ s) done) st2 (g / 2 ^ s)
          hst2n hst2l (by omega) hmono (unitDone_false hs0 hg)
          (by
            rw [Nat.div_lt_iff_lt_mul hs0, ← Nat.pow_add]
            exact Nat.lt_of_lt_of_le hgr (Nat.pow_le_pow_right (by decide) (by omega)))
          (by
            intro i h1 h2
            -- Node `i` is in group `i / 2^a` of the unit, which is done.
            have ha0 : 0 < 2 ^ (k - H) := Nat.two_pow_pos _
            have hq1 : g / 2 ^ s * 2 ^ s ≤ i / 2 ^ (k - H) := by
              rw [Nat.le_div_iff_mul_le ha0, Nat.mul_assoc, ← hsm]; exact h1
            have hq2 : i / 2 ^ (k - H) < (g / 2 ^ s + 1) * 2 ^ s := by
              rw [Nat.div_lt_iff_lt_mul ha0, Nat.mul_assoc, ← hsm]; exact h2
            have hd := hall (i / 2 ^ (k - H) - g / 2 ^ s * 2 ^ s) (List.mem_range.mpr (by
              rw [Nat.succ_mul] at hq2; omega))
            rw [show g / 2 ^ s * 2 ^ s + (i / 2 ^ (k - H) - g / 2 ^ s * 2 ^ s) = i / 2 ^ (k - H) by omega] at hd
            have := Nat.div_add_mod' i (2 ^ (k - H))
            have := Nat.mod_lt i ha0
            exact hnew1 _ hd H (Nat.le_refl _) i
              (by rw [two_pow_mul_div hHk]; exact Nat.div_mul_le_self _ _)
              (by rw [two_pow_mul_div hHk, Nat.succ_mul]; omega))
        refine ⟨Grows.trans hg2 ih.1, hstage _ _ ih.1 ?_ hdone'.symm ih.2.1, hwOk, hcvlt, fun _ ↦ ih.2.2⟩
        refine complete_units _ _ _ _ _ _ ?_
        rcases hm' with hm' | hm'
        · left
          have := (climbHeight_bounds hl0 hl m).2
          rw [hst2l]; omega
        · right
          rw [width, hst2n, shiftRight_two_pow hN (by omega)]; congr 1; omega
      · -- Not the last: the units above are unchanged.
        rw [ite_eq_right hfull]
        refine ⟨hg2, hstage st2 _ (Grows.refl _) rfl ?_ hmono, hwOk, hcvlt, fun h ↦ absurd h hfull⟩
        funext u
        by_cases hug : u = g / 2 ^ s
        · subst hug
          rw [unitDone_false hs0 hg, eq_comm, Bool.eq_false_iff]
          intro h
          exact hfull (by rw [← hcv, unitDone_iff.mp h, hsm, Nat.mul_comm])
        · exact (unitDone_or_ne hs0 hug).symm

end ProverAsm.Model.Merkle.Builder

end
