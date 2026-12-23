module

public import ProverAsm.Model.KeccakGkr.Layer.Pack

/-!
# The table's passes

The rounds after the bit-level ones work on a table of rows (`Rows`): per segment the first
`live` of `m` rows, and a padding row every later one equals. `TableRepr T L src pads` says the
table stands for the rows `T`: row `r` of segment `seg` is `T (r + m·seg)` at every position. In
order:

* `quadSums_congr`, `foldl_addQuad`: a quad's sums read only the positions, and a loop of them is
  their sum;
* `passSums_eq`: a pass's sums are the sums over the groups of rows of `T` at the equality weights,
  the padding groups included;
* `pass_table`: a pass's table stands for the rows it writes.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The table laid out as `L` stands for the rows `T`. -/
structure TableRepr (T : ℕ → ℕ → E) (L : Rows) (src pads : Array Row) : Prop where
  live_le : L.live ≤ L.m
  get : ∀ seg < L.segments, ∀ r < L.m, ∀ j < 1600, (L.row src pads seg r).getD j 0 = T (r + L.m * seg) j

/-- A row of the positions of `f`. -/
def rowArr (f : ℕ → E) : Row := Array.ofFn (n := 1600) fun j ↦ f j.val

theorem getD_rowArr (f : ℕ → E) {j : ℕ} (hj : j < 1600) : (rowArr f).getD j 0 = f j :=
  getD_ofFn_lt _ hj 0

/-! ## A quad's sums -/

theorem quadSums_congr (rd : RoundData) {t u : Fin 4 → Row}
    (h : ∀ i, ∀ j < 1600, (t i).getD j 0 = (u i).getD j 0) : quadSums rd t = quadSums rd u := by
  funext k
  simp only [quadSums, sumRange_eq, show keccakBits = 1600 from rfl]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  simp only [h _ _ (along_lt' hj 1), h _ _ (along_lt' hj 2)]

theorem foldl_addQuad (rd : RoundData) (R : ℕ → Fin 4 → Row) (e : ℕ → E) :
    ∀ (n : ℕ) (init : Sums), (List.range n).foldl (fun sums task ↦ addQuad rd sums (R task) (e task))
      init = fun k ↦ init k + ∑ task ∈ Finset.range n, e task * quadSums rd (R task) k
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, foldl_addQuad rd R e n init, List.foldl_cons,
      List.foldl_nil]
    funext k
    simp only [addQuad, Finset.sum_range_succ, add_assoc]

/-! ## A pass -/

/-- The quads of rows of `T` a pass groups by `grp`: row `i` of group `G` is `T (grp·G + i % grp)`. -/
def groupRows (T : ℕ → ℕ → E) (grp G : ℕ) : Fin 4 → Row := fun i ↦ rowArr (T (grp * G + i.val % grp))

/-- **A pass's sums**: over the groups of rows of `T`, at the equality weights of the coordinates
after the ones the groups bind, when the written rows and the padding rows stand for `T`. -/
theorem passSums_eq (rd : RoundData) (T : ℕ → ℕ → E) {L : Rows} {pads : Array Row}
    (point : List E) (write : ℕ → ℕ → Row) (hm : L.m = 2 ∨ (4 ≤ L.m ∧ L.m % 4 = 0))
    (hlive : L.live ≤ L.m)
    (hw : ∀ seg < L.segments, ∀ r < L.live, ∀ j < 1600, (write seg r).getD j 0 = T (r + L.m * seg) j)
    (hp : ∀ seg < L.segments, ∀ r, L.live ≤ r → r < L.m → ∀ j < 1600,
      (pads.getD seg #[]).getD j 0 = T (r + L.m * seg) j) :
    passSums rd L pads point write = fun k ↦
      ∑ G ∈ Finset.range (L.segments * (L.m / min L.m 4)),
        (eqTable (if min L.m 4 = 4 then point.drop 1 else point)).getD G 0 *
          quadSums rd (groupRows T (min L.m 4) G) k := by
  set grp := min L.m 4 with hgrp
  set e := eqTable (if grp = 4 then point.drop 1 else point)
  set tasks := (L.live + grp - 1) / grp with htasks
  set groups := L.m / grp with hgroups
  have hgrp_pos : 0 < grp := by rcases hm with h | h <;> omega
  have hmg : grp * groups = L.m := by
    rcases hm with h | h
    · rw [hgroups, hgrp, h]; rfl
    · rw [hgroups, hgrp, Nat.min_eq_right h.1]; omega
  have htg : tasks ≤ groups := by
    have h1 : L.live + grp - 1 < (groups + 1) * grp := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, hmg]; omega
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hgrp_pos).2 h1)
  have hlt : L.live ≤ grp * tasks := by
    have h1 := Nat.div_add_mod (L.live + grp - 1) grp
    have h2 := Nat.mod_lt (L.live + grp - 1) hgrp_pos
    rw [← htasks] at h1
    omega
  -- Each group's rows stand for `T`'s, written or padding.
  have hrows (seg t : ℕ) (hseg : seg < L.segments) (ht : t < groups) (R : Fin 4 → Row)
      (hR : ∀ i : Fin 4, ∀ j < 1600, grp * t + i.val % grp < L.live →
        (R i).getD j 0 = (write seg (grp * t + i.val % grp)).getD j 0)
      (hP : ∀ i : Fin 4, ∀ j < 1600, L.live ≤ grp * t + i.val % grp →
        (R i).getD j 0 = (pads.getD seg #[]).getD j 0) :
      quadSums rd R = quadSums rd (groupRows T grp (groups * seg + t)) := by
    refine quadSums_congr rd fun i j hj ↦ ?_
    have hi : i.val % grp < grp := Nat.mod_lt _ hgrp_pos
    have hidx : grp * t + i.val % grp < L.m := by
      calc grp * t + i.val % grp < grp * t + grp := by omega
        _ = grp * (t + 1) := by ring
        _ ≤ grp * groups := Nat.mul_le_mul_left _ ht
        _ = L.m := hmg
    rw [groupRows, getD_rowArr _ hj,
      show grp * (groups * seg + t) + i.val % grp = grp * t + i.val % grp + L.m * seg by
        rw [← hmg]; ring]
    by_cases hl : grp * t + i.val % grp < L.live
    · rw [hR i j hj hl, hw seg hseg _ hl j hj]
    · rw [hP i j hj (by omega), hp seg hseg _ (by omega) hidx j hj]
  -- The rows a task reads.
  have htask (k : Fin 8) : ∑ task ∈ Finset.range (L.segments * tasks),
      e.getD (groups * (task / tasks) + task % tasks) 0 *
        quadSums rd (fun i ↦ if i.val % grp < min (L.live - grp * (task % tasks)) grp then
          write (task / tasks) (grp * (task % tasks) + i.val % grp)
          else pads.getD (task / tasks) #[]) k =
      ∑ seg ∈ Finset.range L.segments, ∑ t ∈ Finset.range tasks,
        e.getD (groups * seg + t) 0 * quadSums rd (groupRows T grp (groups * seg + t)) k := by
    rw [sum_range_mul]
    refine Finset.sum_congr rfl fun seg hseg ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    have ht := Finset.mem_range.1 ht
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := seg) ht
    rw [h1, h2, hrows seg t (Finset.mem_range.1 hseg) (by omega) _
      (fun i j _ hl ↦ by rw [ite_eq_left (by have := Nat.mod_lt i.val hgrp_pos; omega)])
      (fun i j _ hl ↦ by rw [ite_eq_right (by omega)])]
  -- The groups of padding rows alone.
  have hpad (k : Fin 8) : ∑ seg ∈ Finset.range L.segments,
      sumRange (groups - tasks) (fun k' ↦ e.getD (groups * seg + tasks + k') 0) *
        quadSums rd (fun _ ↦ pads.getD seg #[]) k =
      ∑ seg ∈ Finset.range L.segments, ∑ k' ∈ Finset.range (groups - tasks),
        e.getD (groups * seg + (tasks + k')) 0 *
          quadSums rd (groupRows T grp (groups * seg + (tasks + k'))) k := by
    refine Finset.sum_congr rfl fun seg hseg ↦ ?_
    rw [sumRange_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rw [hrows seg (tasks + k') (Finset.mem_range.1 hseg)
      (by have := Finset.mem_range.1 hk'; omega) _ (fun i j _ hl ↦ by
        have : grp * tasks ≤ grp * (tasks + k') := Nat.mul_le_mul_left _ (by omega)
        omega)
      (fun i j _ _ ↦ rfl), Nat.add_assoc]
  -- The groups of each segment, written then padding.
  have hrhs (k : Fin 8) : ∑ G ∈ Finset.range (L.segments * groups),
      e.getD G 0 * quadSums rd (groupRows T grp G) k =
      ∑ seg ∈ Finset.range L.segments, (∑ t ∈ Finset.range tasks,
        e.getD (groups * seg + t) 0 * quadSums rd (groupRows T grp (groups * seg + t)) k +
        ∑ k' ∈ Finset.range (groups - tasks), e.getD (groups * seg + (tasks + k')) 0 *
          quadSums rd (groupRows T grp (groups * seg + (tasks + k'))) k) := by
    rw [sum_range_mul]
    refine Finset.sum_congr rfl fun seg _ ↦ ?_
    have := Finset.sum_range_add
      (fun t ↦ e.getD (groups * seg + t) 0 * quadSums rd (groupRows T grp (groups * seg + t)) k)
      tasks (groups - tasks)
    rw [Nat.add_sub_cancel' htg] at this
    exact this
  unfold passSums
  simp only [← hgrp, ← htasks, ← hgroups]
  funext k
  by_cases hlt' : tasks < groups
  · rw [ite_eq_left hlt', foldl_addQuad, foldl_addQuad]
    simp only [zero_add]
    rw [htask, hpad, hrhs, Finset.sum_add_distrib]
  · rw [ite_eq_right hlt', foldl_addQuad]
    simp only [zero_add]
    rw [htask, hrhs]
    refine Finset.sum_congr rfl fun seg _ ↦ ?_
    rw [show groups - tasks = 0 by omega, Finset.sum_range_zero, add_zero]

/-- **A pass's table stands for the rows it writes.** -/
theorem pass_table (rd : RoundData) (T : ℕ → ℕ → E) {L : Rows} {pads : Array Row}
    (point : List E) (write : ℕ → ℕ → Row) (hlive : L.live ≤ L.m)
    (hw : ∀ seg < L.segments, ∀ r < L.live, ∀ j < 1600, (write seg r).getD j 0 = T (r + L.m * seg) j)
    (hp : ∀ seg < L.segments, ∀ r, L.live ≤ r → r < L.m → ∀ j < 1600,
      (pads.getD seg #[]).getD j 0 = T (r + L.m * seg) j) :
    TableRepr T L (pass rd L pads point write).1 pads where
  live_le := hlive
  get seg hseg r hr j hj := by
    unfold Rows.row
    split
    · rename_i hrl
      have hidx : L.live * seg + r < L.len := by
        rw [Rows.len]
        calc L.live * seg + r < L.live * seg + L.live := by omega
          _ = L.live * (seg + 1) := by ring
          _ ≤ L.live * L.segments := Nat.mul_le_mul_left _ hseg
          _ = L.segments * L.live := Nat.mul_comm _ _
      obtain ⟨h1, h2⟩ := mul_add_div_mod (q := seg) hrl
      simp only [pass]
      split <;>
      · rw [getD_ofFn_lt _ hidx]
        simp only
        rw [h1, h2, hw seg hseg r hrl j hj]
    · rename_i hrl
      exact hp seg hseg r (by omega) hr j hj

/-! ## A pass's values -/

/-- A row of the positions of `f`, read: `F` and `Q` of `f`. -/
theorem fRow_rowArr (rd : RoundData) (f : ℕ → E) :
    fRow rd (rowFn (rowArr f)) = chiSum rd.kappa rd.weights f := by
  rw [fRow_eq_chiSum]
  refine chiSum_congr (t := rowFn (rowArr f)) (u := f) _ _ fun j hj ↦ ?_
  rw [rowFn, getD_rowArr f hj]

theorem qRow_rowArr (rd : RoundData) (f : ℕ → E) :
    qRow rd (rowFn (rowArr f)) = quadSum rd.weights f := by
  rw [qRow_eq_quadSum]
  refine quadSum_congr (t := rowFn (rowArr f)) (u := f) _ fun j hj ↦ ?_
  rw [rowFn, getD_rowArr f hj]

theorem fRow_of (rd : RoundData) {t u : ℕ → E} (h : ∀ j < 1600, t j = u j) :
    fRow rd t = chiSum rd.kappa rd.weights u := by
  rw [fRow_eq_chiSum]; exact chiSum_congr _ _ h

theorem qRow_of (rd : RoundData) {t u : ℕ → E} (h : ∀ j < 1600, t j = u j) :
    qRow rd t = quadSum rd.weights u := by
  rw [qRow_eq_quadSum]; exact quadSum_congr _ h

/-- **A quad of rows' sums**: `F` and `Q` on the quad's rows `T (4G + i)` and their sums. -/
theorem quadSums_groupRows_four (rd : RoundData) (T : ℕ → ℕ → E) (G : ℕ) :
    let F := chiSum rd.kappa rd.weights
    let Q := quadSum rd.weights
    let R (i : ℕ) := T (4 * G + i)
    quadSums rd (groupRows T 4 G) 0 = F (R 0) ∧
    quadSums rd (groupRows T 4 G) 1 = Q (fun j ↦ R 0 j + R 1 j) ∧
    quadSums rd (groupRows T 4 G) 2 = F (R 2) ∧
    quadSums rd (groupRows T 4 G) 3 = Q (fun j ↦ R 2 j + R 3 j) ∧
    quadSums rd (groupRows T 4 G) 4 = F (R 1) ∧
    quadSums rd (groupRows T 4 G) 5 = Q (fun j ↦ R 0 j + R 2 j) ∧
    quadSums rd (groupRows T 4 G) 6 = Q (fun j ↦ R 1 j + R 3 j) ∧
    quadSums rd (groupRows T 4 G) 7 = Q (fun j ↦ R 0 j + R 2 j + (R 1 j + R 3 j)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := quadSums_eq rd (groupRows T 4 G)
  have hr (i : Fin 4) {j : ℕ} (hj : j < 1600) : rowFn (groupRows T 4 G i) j = T (4 * G + i.val) j := by
    rw [rowFn, groupRows, getD_rowArr _ hj, Nat.mod_eq_of_lt i.isLt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact fRow_of rd fun j hj ↦ hr 0 hj
  · rw [h1]; exact qRow_of rd fun j hj ↦ by rw [hr 0 hj, hr 1 hj]; rfl
  · rw [h2]; exact fRow_of rd fun j hj ↦ hr 2 hj
  · rw [h3]; exact qRow_of rd fun j hj ↦ by rw [hr 2 hj, hr 3 hj]; rfl
  · rw [h4]; exact fRow_of rd fun j hj ↦ hr 1 hj
  · rw [h5]; exact qRow_of rd fun j hj ↦ by rw [hr 0 hj, hr 2 hj]; rfl
  · rw [h6]; exact qRow_of rd fun j hj ↦ by rw [hr 1 hj, hr 3 hj]; rfl
  · rw [h7]; exact qRow_of rd fun j hj ↦ by rw [hr 0 hj, hr 1 hj, hr 2 hj, hr 3 hj]; rfl

/-- A pair of rows' sums, as a quad of the pair twice. -/
theorem quadSums_groupRows_two (rd : RoundData) (T : ℕ → ℕ → E) (G : ℕ) :
    quadSums rd (groupRows T 2 G) 0 = chiSum rd.kappa rd.weights (T (2 * G)) ∧
    quadSums rd (groupRows T 2 G) 1 =
      quadSum rd.weights (fun j ↦ T (2 * G) j + T (2 * G + 1) j) := by
  obtain ⟨h0, h1, -⟩ := quadSums_eq rd (groupRows T 2 G)
  have hr (i : Fin 4) {j : ℕ} (hj : j < 1600) :
      rowFn (groupRows T 2 G i) j = T (2 * G + i.val % 2) j := by
    rw [rowFn, groupRows, getD_rowArr _ hj]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact fRow_of rd fun j hj ↦ hr 0 hj
  · rw [h1]; exact qRow_of rd fun j hj ↦ by rw [hr 0 hj, hr 1 hj]; rfl

/-- **A pass's values on pairs** (`m = 2`): the next round's values at `0` and infinity. -/
theorem pass_values_two (rd : RoundData) (T : ℕ → ℕ → E) {L : Rows} {pads : Array Row}
    (point : List E) (write : ℕ → ℕ → Row) (hm : L.m = 2) (hlive : L.live ≤ L.m)
    (hw : ∀ seg < L.segments, ∀ r < L.live, ∀ j < 1600, (write seg r).getD j 0 = T (r + L.m * seg) j)
    (hp : ∀ seg < L.segments, ∀ r, L.live ≤ r → r < L.m → ∀ j < 1600,
      (pads.getD seg #[]).getD j 0 = T (r + L.m * seg) j) :
    (pass rd L pads point write).2 =
      ((∑ G ∈ Finset.range L.segments, (eqTable point).getD G 0 *
          chiSum rd.kappa rd.weights (T (2 * G)),
        ∑ G ∈ Finset.range L.segments, (eqTable point).getD G 0 *
          quadSum rd.weights (fun j ↦ T (2 * G) j + T (2 * G + 1) j)), none) := by
  have hs := passSums_eq rd T point write (Or.inl hm) hlive hw hp
  have hg : min L.m 4 = 2 := by rw [hm]; rfl
  rw [hg, show L.m / 2 = 1 by rw [hm], Nat.mul_one, ite_eq_right (by decide)] at hs
  unfold pass
  rw [hg, ite_eq_left (by decide), hs]
  simp only [(quadSums_groupRows_two rd T _).1, (quadSums_groupRows_two rd T _).2]

end

end ProverAsm.Model.KeccakGkr.Layer
