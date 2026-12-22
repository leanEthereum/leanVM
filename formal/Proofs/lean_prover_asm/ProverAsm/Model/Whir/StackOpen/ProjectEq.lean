module

public import ProverAsm.Model.Whir.StackOpen.ProjectFinish
public import ProverAsm.Model.Whir.StackOpen.LiftEq
public import ProverAsm.Model.Whir.StackOpen.OpenEq

/-!
# What `Terms::project` computes

`project_spec`: for every thread count, row `l` of the projection, term `t`, is
`Σ_x lane(l, x)·K_t(x)`, given what a range's projection computes (`FeedFinishSpec`). A lane's
blocks are cut into ranges of `per ≥ 1` blocks, which cover them end to end (`sum_ranges`); a
range's words are the lane's words from its first block on; its repeat tags meet `RepOk`, tags of
`equal_blocks` or none (`repOk_range`); and the tasks' loop adds each range's row into its lane's
(`accum_getD`).

`initialBasis_sweepOk`: the terms `initial_basis` builds meet `SweepOk`. `basisOf_projectSpec`:
on the opening's bases, the projection is `ProjectSpec`.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier Finset

/-- **What `Terms::project` computes**: row `l` of the stack's lanes, term `t`, is
`Σ_x lane(l, x)·K_t(x)`. -/
def ProjectSpec (T : Terms) (threads : Nat) (stack : Array K) : Prop :=
  (T.project threads stack).size = stack.size / 2 ^ T.laneVars * T.nTerms ∧
  ∀ l < stack.size / 2 ^ T.laneVars, ∀ t < T.nTerms,
    (T.project threads stack).getD (l * T.nTerms + t) 0 =
      sumRange (2 ^ T.laneVars) fun x ↦ ofK (stack.getD (l * 2 ^ T.laneVars + x) 0) * T.kernel t x

/-! ## Arrays -/

theorem getD_extract' {α : Type} (a : Array α) (s e i : Nat) (d : α) :
    (a.extract s e).getD i d = if i < min e a.size - s then a.getD (s + i) d else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split_ifs <;> simp_all

theorem array_ext_getD' {α : Type} (a b : Array α) (d : α) (hs : a.size = b.size)
    (h : ∀ i < a.size, a.getD i d = b.getD i d) : a = b :=
  Array.ext hs fun i h1 h2 ↦ by
    have := h i h1
    simpa [Array.getD_eq_getD_getElem?, h1, h2] using this

/-! ## The ranges -/

/-- **The ranges** of `per` blocks of `B` words, the last cut at `n` blocks, cover the first `n`
blocks' words. -/
theorem sum_ranges (f : Nat → E) (per n B : Nat) (hper : 0 < per) :
    ∑ k ∈ range ((n + per - 1) / per), ∑ x ∈ range ((min ((k + 1) * per) n - k * per) * B),
      f (k * per * B + x) = ∑ x ∈ range (n * B), f x := by
  have key : ∀ m, ∑ k ∈ range m, ∑ x ∈ range ((min ((k + 1) * per) n - k * per) * B),
      f (k * per * B + x) = ∑ x ∈ range (min (m * per) n * B), f x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.succ_mul m per]
      by_cases hm : m * per ≤ n
      · rw [min_eq_left hm, show min (m * per + per) n * B =
            m * per * B + (min (m * per + per) n - m * per) * B by
          rw [← Nat.add_mul]; congr 1; omega, sum_range_add]
      · rw [min_eq_right (by omega : n ≤ m * per + per), min_eq_right (by omega : n ≤ m * per),
          Nat.sub_eq_zero_of_le (by omega : n ≤ m * per), Nat.zero_mul, sum_range_zero, add_zero]
  rw [key, min_eq_right]
  have h1 := Nat.div_add_mod (n + per - 1) per
  have h2 := Nat.mod_lt (n + per - 1) hper
  rw [Nat.mul_comm]
  omega

/-! ## The tasks' loop -/

/-- A row added at `o`. -/
theorem modify_loop (o : Nat) (f : Nat → E) (A : Array E) : ∀ nT,
    ((List.range nT).foldl (fun acc j ↦ acc.modify (o + j) (· + f j)) A).size = A.size ∧
    ∀ p, ((List.range nT).foldl (fun acc j ↦ acc.modify (o + j) (· + f j)) A).getD p 0 =
      A.getD p 0 + if o ≤ p ∧ p < o + nT ∧ p < A.size then f (p - o) else 0
  | 0 => ⟨rfl, fun p ↦ by rw [ite_eq_right (by omega)]; simp⟩
  | nT + 1 => by
    obtain ⟨hs, hg⟩ := modify_loop o f A nT
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_modify, hs, true_and]
    intro p
    rw [getD_modify', hs, hg]
    by_cases hp : p = o + nT
    · subst hp
      by_cases hA : o + nT < A.size
      · rw [ite_eq_left ⟨rfl, hA⟩, ite_eq_right (by omega), ite_eq_left (by omega),
          Nat.add_sub_cancel_left, add_zero]
      · rw [ite_eq_right (fun h ↦ hA h.2), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (fun h ↦ hp h.1.symm)]
      congr 1
      split_ifs <;> first | rfl | omega

theorem mul_add_iff (a l nT j : Nat) (hj : j < nT) :
    (a * nT ≤ l * nT + j ∧ l * nT + j < a * nT + nT) ↔ a = l := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy a l with h | h | h
    · have : (a + 1) * nT ≤ l * nT := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this; omega
    · exact h
    · have : (l + 1) * nT ≤ a * nT := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this; omega
  · rintro rfl; omega

/-- **The tasks' loop**: task `t`'s row added into row `t / nR`; lane `l`'s row is the sum of its
`nR` ranges' rows. -/
theorem accum_getD (nL nR nT : Nat) (part : Nat → Array E) :
    (((List.range (nL * nR)).map part).zipIdx.foldl (fun rowsAcc pt ↦
      let (p, t) := pt
      (List.range nT).foldl (fun rowsAcc j ↦
        rowsAcc.modify (t / nR * nT + j) (· + p.getD j 0)) rowsAcc)
      (Array.replicate (nL * nT) 0)).size = nL * nT ∧
    ∀ l < nL, ∀ j < nT, (((List.range (nL * nR)).map part).zipIdx.foldl (fun rowsAcc pt ↦
      let (p, t) := pt
      (List.range nT).foldl (fun rowsAcc j ↦
        rowsAcc.modify (t / nR * nT + j) (· + p.getD j 0)) rowsAcc)
      (Array.replicate (nL * nT) 0)).getD (l * nT + j) 0 =
        ∑ k ∈ range nR, (part (l * nR + k)).getD j 0 := by
  have hI := foldl_zipIdx_inv ((List.range (nL * nR)).map part)
    (fun m (acc : Array E) ↦ acc.size = nL * nT ∧ ∀ l < nL, ∀ j < nT,
      acc.getD (l * nT + j) 0 =
        ∑ k ∈ range nR, if l * nR + k < m then (part (l * nR + k)).getD j 0 else 0)
    (fun rowsAcc pt ↦
      let (p, t) := pt
      (List.range nT).foldl (fun rowsAcc j ↦
        rowsAcc.modify (t / nR * nT + j) (· + p.getD j 0)) rowsAcc)
    (fun m hm acc ⟨hs, hg⟩ ↦ by
      simp only [List.length_map, List.length_range] at hm
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨h1, h2⟩ := modify_loop (m / nR * nT) (fun j ↦ (part m).getD j 0) acc nT
      refine ⟨by rw [h1, hs], fun l hl j hj ↦ ?_⟩
      have hlt : l * nT + j < acc.size := by
        rw [hs]
        have : (l + 1) * nT ≤ nL * nT := Nat.mul_le_mul_right _ hl
        rw [Nat.succ_mul] at this; omega
      have hnR : 0 < nR := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
      rw [h2, hg l hl j hj]
      by_cases hml : m / nR = l
      · have hd := Nat.div_add_mod m nR
        rw [hml] at hd
        have hk0 := Nat.mod_lt m hnR
        rw [ite_eq_left ⟨by rw [hml]; omega, by rw [hml]; omega, hlt⟩, hml,
          show l * nT + j - l * nT = j by omega,
          show (part m).getD j 0 = ∑ k ∈ range nR,
            if k = m % nR then (part (l * nR + k)).getD j 0 else 0 by
            rw [sum_ite_eq' (range nR) (m % nR), ite_eq_left (mem_range.2 hk0)]
            congr 2; rw [Nat.mul_comm]; omega,
          ← sum_add_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [Nat.mul_comm nR l] at hd
        split_ifs <;> first | rfl | (exfalso; omega) | simp
      · rw [ite_eq_right fun h ↦ hml ((mul_add_iff _ _ _ _ hj).1 ⟨h.1, h.2.1⟩), add_zero]
        refine sum_congr rfl fun k hk ↦ ?_
        have hne : l * nR + k ≠ m := by
          rintro rfl
          exact hml (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
            (by rw [Nat.succ_mul, Nat.mul_comm]; have := mem_range.1 hk; omega))
        split_ifs <;> first | rfl | omega)
    (Array.replicate (nL * nT) 0) ⟨by simp, fun l _ j _ ↦ by rw [getD_replicate]; simp⟩
  simp only [List.length_map, List.length_range] at hI
  refine ⟨hI.1, fun l hl j hj ↦ ?_⟩
  rw [hI.2 l hl j hj]
  refine sum_congr rfl fun k hk ↦ ?_
  have : (l + 1) * nR ≤ nL * nR := Nat.mul_le_mul_right _ hl
  rw [Nat.succ_mul] at this
  rw [ite_eq_left (by have := mem_range.1 hk; omega)]

/-! ## The repeat tags -/

/-- The repeat tags `initial_basis` passes: `equal_blocks`'s, at blocks of `2^10` words, or none. -/
def RepeatsOk (T : Terms) (stack : Array K) : Prop :=
  T.repeats = #[] ∨ (T.lowVars = lowVarsMax ∧ T.repeats = equalBlocks stack)

theorem equalBlocks_true (stack : Array K) (b : Nat) (h : (equalBlocks stack).getD b false = true) :
    0 < b ∧ ∀ x < 2 ^ lowVarsMax,
      stack.getD (b * 2 ^ lowVarsMax + x) 0 = stack.getD ((b - 1) * 2 ^ lowVarsMax + x) 0 := by
  unfold equalBlocks at h
  by_cases hb : b < stack.size / 2 ^ lowVarsMax
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hb, dite_true, Option.getD_some,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact ⟨h.1, fun x hx ↦ by simpa [Array.getD_eq_getD_getElem?] using h.2 x hx⟩
  · simp [Array.getD_eq_getD_getElem?, hb] at h

/-- **A range's repeat tags** meet `RepOk` on its words. -/
theorem repOk_range (T : Terms) (stack : Array K) (hrep : RepeatsOk T stack)
    (hbl : T.nBlocks * 2 ^ T.lowVars = 2 ^ T.laneVars) (l start bEnd : Nat) (hse : start ≤ bEnd)
    (hend : bEnd ≤ T.nBlocks) (hl : (l + 1) * 2 ^ T.laneVars ≤ stack.size) :
    RepOk T (stack.extract (l * 2 ^ T.laneVars + (start <<< T.lowVars))
        (l * 2 ^ T.laneVars + (bEnd <<< T.lowVars)))
      (fun h ↦ (if l * T.nBlocks + bEnd ≤ T.repeats.size then
        T.repeats.extract (l * T.nBlocks + start) (l * T.nBlocks + bEnd) else #[]).getD h false)
      (bEnd - start) := by
  intro h h0 hlt hr
  simp only [Nat.shiftLeft_eq] at hr ⊢
  rcases hrep with hE | ⟨hlow, hE⟩
  · split at hr <;> simp [hE] at hr
  split at hr
  case isFalse => simp at hr
  rw [getD_extract', ite_eq_left (by omega), hE] at hr
  obtain ⟨-, heq⟩ := equalBlocks_true stack _ hr
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  set B := 2 ^ T.lowVars with hB
  have hB10 : B = 2 ^ lowVarsMax := by rw [hB, hlow]
  have hBpos : 0 < B := Nat.two_pow_pos _
  set w := stack.extract (l * 2 ^ T.laneVars + start * B) (l * 2 ^ T.laneVars + bEnd * B)
  have hle : (bEnd - start) * B ≤ bEnd * B - start * B := by rw [Nat.sub_mul]
  have hEnd : l * 2 ^ T.laneVars + bEnd * B ≤ stack.size := by
    have : bEnd * B ≤ 2 ^ T.laneVars := by rw [← hbl]; exact Nat.mul_le_mul_right _ hend
    rw [Nat.succ_mul] at hl; omega
  have hws : w.size = (bEnd - start) * B := by
    simp only [w, Array.size_extract, Nat.min_eq_left hEnd, Nat.sub_mul]; omega
  have hlast : (h' + 1 + 1) * B ≤ w.size := by
    rw [hws]; exact Nat.mul_le_mul_right _ (by omega)
  have hblkx : ∀ g, g ≤ h' + 1 → ∀ x < B, (blk T w g).getD x 0 =
      stack.getD ((l * T.nBlocks + start + g) * B + x) 0 := by
    intro g hg x hxB
    have hgB : (g + 1) * B ≤ w.size := le_trans (Nat.mul_le_mul_right _ (by omega)) hlast
    have hgB' := hgB
    rw [Nat.succ_mul] at hgB'
    have hw' : w.getD (g * B + x) 0 = stack.getD ((l * T.nBlocks + start + g) * B + x) 0 := by
      simp only [w]
      rw [getD_extract', ite_eq_left (by rw [Nat.min_eq_left hEnd]; omega), ← hbl]
      congr 1
      ring
    simp only [blk, blockOf, ← hB]
    rw [getD_extract', ite_eq_left (by rw [Nat.min_eq_left hgB, Nat.succ_mul]; omega), hw']
  have hbs : ∀ g, g ≤ h' + 1 → (blk T w g).size = B := by
    intro g hg
    have hgB : (g + 1) * B ≤ w.size := le_trans (Nat.mul_le_mul_right _ (by omega)) hlast
    simp only [blk, blockOf, Array.size_extract, ← hB]
    rw [Nat.min_eq_left hgB, Nat.succ_mul]
    omega
  rw [Nat.add_sub_cancel]
  apply array_ext_getD' _ _ 0 (by rw [hbs _ le_rfl, hbs _ (by omega)])
  intro x hx
  rw [hbs _ le_rfl] at hx
  rw [hblkx _ le_rfl x hx, hblkx _ (by omega) x hx]
  rw [hB10] at hx ⊢
  have := heq x hx
  rwa [show l * T.nBlocks + start + (h' + 1) - 1 = l * T.nBlocks + start + h' by omega] at this

/-! ## `Terms::project` -/

/-- **`Terms::project` computes its meaning** for every thread count, given what a range's
projection computes, on whole blocks and with the repeat tags `initial_basis` passes. -/
theorem project_spec (T : Terms) (threads : Nat) (stack : Array K) (hlow : T.lowVars ≤ T.laneVars)
    (hrep : RepeatsOk T stack) (hff : FeedFinishSpec T) : ProjectSpec T threads stack := by
  have hbl : T.nBlocks * 2 ^ T.lowVars = 2 ^ T.laneVars := by
    rw [Terms.nBlocks, ← pow_add, Nat.sub_add_cancel hlow]
  have hnB : 0 < T.nBlocks := Nat.two_pow_pos _
  unfold ProjectSpec Terms.project
  dsimp only
  generalize hper : max (T.nBlocks / ((8 * threads + max (stack.size / 2 ^ T.laneVars) 1 - 1) /
    max (stack.size / 2 ^ T.laneVars) 1).nextPowerOfTwo) (min sweep T.nBlocks) = per
  have hper0 : 0 < per := by
    rw [← hper]; exact lt_of_lt_of_le (lt_min (by decide) hnB) (le_max_right _ _)
  generalize hnL : stack.size / 2 ^ T.laneVars = nL
  obtain ⟨hsz, hget⟩ := accum_getD nL ((T.nBlocks + per - 1) / per) T.nTerms _
  refine ⟨hsz, fun l hl t ht ↦ ?_⟩
  rw [hget l hl t ht]
  have hlS : (l + 1) * 2 ^ T.laneVars ≤ stack.size := by
    rw [← Nat.le_div_iff_mul_le (Nat.two_pow_pos _), hnL]; exact hl
  have hsplit := sum_ranges (fun x ↦ ofK (stack.getD (l * 2 ^ T.laneVars + x) 0) * T.kernel t x)
    per T.nBlocks (2 ^ T.lowVars) hper0
  rw [hbl] at hsplit
  rw [sumRange_eq_sum, ← hsplit]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkR := mem_range.1 hk
  have hkper : k * per ≤ T.nBlocks := by
    have := (Nat.le_div_iff_mul_le hper0).1 (Nat.succ_le_of_lt hkR)
    rw [Nat.succ_mul] at this; omega
  have hR : 0 < (T.nBlocks + per - 1) / per := by omega
  have hq : (l * ((T.nBlocks + per - 1) / per) + k) / ((T.nBlocks + per - 1) / per) = l := by
    rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hkR, add_zero]
  have hm : (l * ((T.nBlocks + per - 1) / per) + k) % ((T.nBlocks + per - 1) / per) = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkR]
  simp only [hq, hm]
  have hse : k * per ≤ min ((k + 1) * per) T.nBlocks :=
    le_min (Nat.mul_le_mul_right _ (Nat.le_succ k)) hkper
  have hend : min ((k + 1) * per) T.nBlocks ≤ T.nBlocks := min_le_right _ _
  have hEnd : l * 2 ^ T.laneVars + min ((k + 1) * per) T.nBlocks * 2 ^ T.lowVars ≤ stack.size := by
    have : min ((k + 1) * per) T.nBlocks * 2 ^ T.lowVars ≤ 2 ^ T.laneVars := by
      rw [← hbl]; exact Nat.mul_le_mul_right _ hend
    rw [Nat.succ_mul] at hlS; omega
  have hws : (stack.extract (l * 2 ^ T.laneVars + ((k * per) <<< T.lowVars))
      (l * 2 ^ T.laneVars + (min ((k + 1) * per) T.nBlocks <<< T.lowVars))).size =
      (min ((k + 1) * per) T.nBlocks - k * per) * 2 ^ T.lowVars := by
    simp only [Array.size_extract, Nat.shiftLeft_eq, Nat.min_eq_left hEnd, Nat.sub_mul]; omega
  rw [(hff (k * per) _ (by omega) _ hws _
    (repOk_range T stack hrep hbl l _ _ hse hend hlS)).2 t ht, sumRange_eq_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := mem_range.1 hx
  rw [getD_extract', ite_eq_left (by rw [← Array.size_extract, hws]; exact hx'), Nat.shiftLeft_eq]
  congr 3
  ring

/-! ## The terms `initial_basis` builds -/

theorem find?_range_le (q : Nat → Bool) (h : Nat) (hq : q h = true) : ∀ n, h < n →
    ∃ a, (List.range n).find? q = some a ∧ a ≤ h
  | 0, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, hn => by
    rw [List.range_succ, List.find?_append]
    by_cases hlt : h < n
    · obtain ⟨a, ha, hah⟩ := find?_range_le q h hq n hlt
      exact ⟨a, by rw [ha]; rfl, hah⟩
    · obtain rfl : h = n := by omega
      cases hf : (List.range h).find? q with
      | some a =>
        have := List.mem_range.1 (List.mem_of_find?_eq_some hf)
        exact ⟨a, rfl, by omega⟩
      | none => exact ⟨h, by simp [hq], le_rfl⟩

theorem find?_range_reverse_ge (q : Nat → Bool) (h : Nat) (hq : q h = true) : ∀ n, h < n →
    ∃ a, (List.range n).reverse.find? q = some a ∧ h ≤ a
  | 0, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, hn => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.find?_cons]
    cases hn' : q n with
    | true => exact ⟨n, rfl, by omega⟩
    | false =>
      have hlt : h < n := by
        rcases Nat.lt_or_ge h n with h1 | h1
        · exact h1
        · obtain rfl : h = n := by omega
          rw [hq] at hn'; cases hn'
      exact find?_range_reverse_ge q h hq n hlt

/-- A claim's range holds every block where its `γ` is nonzero. -/
theorem rangeOf_cover (gamma : Array E) (nB c h : Nat) (hh : h < nB)
    (hg : gamma.getD (c * nB + h) 0 ≠ 0) :
    (rangeOf gamma nB c).1 ≤ h ∧ h < (rangeOf gamma nB c).2 := by
  have hq : (fun h ↦ gamma.getD (c * nB + h) 0 != 0) h = true := by simpa using hg
  obtain ⟨a, ha, hah⟩ := find?_range_le (fun h ↦ gamma.getD (c * nB + h) 0 != 0) h hq nB hh
  obtain ⟨b, hb, hbh⟩ := find?_range_reverse_ge (fun h ↦ gamma.getD (c * nB + h) 0 != 0) h hq nB hh
  simp only [rangeOf, ha, hb, Option.getD_some, Option.map_some]
  exact ⟨by omega, lt_min (by omega) hh⟩

/-- **The terms `initial_basis` builds meet `SweepOk`.** -/
theorem initialBasis_sweepOk (stack : Array K) (logN laneVars : Nat) (claims : List PointClaim)
    (lambdas : List E) (offset : Nat) (weights : List RingWeight) (hlv : laneVars ≤ logN)
    (hlam : lambdas.length = claims.length) :
    SweepOk (initialBasis stack logN laneVars claims lambdas offset weights).terms := by
  simp only [initialBasis]
  set lowVars := min laneVars lowVarsMax with hlowVars
  have hlow : lowVars ≤ laneVars := Nat.min_le_left _ _
  have hC := claimsLoop logN laneVars lowVars (List.zip claims lambdas) hlow hlv
  set cl := (List.zip claims lambdas).zipIdx.foldl (claimStep logN laneVars lowVars) (#[], #[], [])
    with hcl
  have hflen : (List.zip claims lambdas).length = claims.length := by simp [hlam]
  rw [hflen] at hC
  have hR := ringsLoop logN laneVars lowVars claims.length offset cl.2.1 weights hlow hlv
    hC.lanes_size
  set rg := weights.zipIdx.foldl (ringStep logN laneVars lowVars claims.length offset) ([], cl.2.1)
    with hrg
  refine { perm := ?_, low := ?_, active := ?_, range := ?_, first := ?_ }
  · have h := hC.claims_perm
    simp only [List.length_map, List.length_range] at h ⊢
    rwa [List.flatMap_map]
  · intro p hp c hc
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    simp only [Terms.lowOf]
    obtain ⟨hck, hfac⟩ := hC.pat_claims p0 hp0 c hc
    refine (lowOf_find cl.2.2 _ (fun _ ↦ ?_) c p0.factors (hC.covered c hck) hC.pat_low ?_).symm ▸
      hC.pat_low p0 hp0
    · exact ⟨rfl, rfl⟩
    · intro p1 hp1 hcp1
      rw [← (hC.pat_claims p1 hp1 c hcp1).2, hfac]
  · intro p hp c hc h hh hg
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    simp only [Terms.nBlocks, Terms.gammaAt] at hh hg hc ⊢
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hh, dite_true, Option.getD_some,
      List.any_eq_true, bne_iff_ne, ne_eq]
    exact ⟨c, hc, by simpa [Array.getD_eq_getD_getElem?] using hg⟩
  · intro c hc h hh hg
    simp only [List.length_map, List.length_range, Terms.nBlocks, Terms.gammaAt] at hc hh hg ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
      Option.getD_some]
    exact rangeOf_cover _ _ c h hh hg
  · intro i hi
    have hr := hR.rings_eq
    simp only [List.length_map, List.length_range] at hi ⊢
    rw [hr] at hi ⊢
    simp only [List.length_map, List.length_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    rfl

/-- **On the opening's bases, `Terms::project` computes its meaning**, for every thread count,
given what a range's projection computes on terms that meet `SweepOk`. -/
theorem basisOf_projectSpec (hff : ∀ T, SweepOk T → FeedFinishSpec T) (stack : Array K) (μ : Nat)
    (layout : Layout) (point : List E) (rest : List ClaimDesc) (B : InitialBasis)
    (hB : BasisOf stack μ layout point rest B) (threads : Nat) :
    ProjectSpec B.terms threads stack := by
  obtain ⟨lambdas, weights, rfl, hlam, -, -⟩ := hB
  refine project_spec _ threads stack (by simp [initialBasis]) ?_
    (hff _ (initialBasis_sweepOk stack μ (μ - 6) _ lambdas _ weights (Nat.sub_le _ _)
      (by simp [hlam])))
  unfold RepeatsOk
  simp only [initialBasis]
  split
  · exact Or.inr ⟨by assumption, rfl⟩
  · exact Or.inl rfl

end ProverAsm.Model.Whir.StackOpen

end
