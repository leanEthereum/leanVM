module

public import ProverAsm.Model.Ntt.Drivers.Run

/-!
# `run_layers`' driver: the model's loop on the buffer's rows

The machine's buffer is the model's only on its rows `2^(logD - outer)` and lanes `n`. `runLayersLoop_congr`:
the model's loop reads nothing else. `runLayersLoop_next`: a sweep of the loop, fuel to spare. With `live`
(`liveRuns`), the loop visits the blocks of the sorted live rows run by run: `liveBlocks_take` says which
blocks the runs before row `i` swept.
-/

namespace ProverAsm.Model.Ntt

@[expose] public section

/-- A row `q` in the block of `p`, blocks of `2^k` rows, `p` among the first `2^(k + a)` rows, is too. -/
theorem lt_of_sameBlock {k a p q : Nat} (h : SameBlock k p q) (hp : p < 2 ^ (k + a)) : q < 2 ^ (k + a) := by
  unfold SameBlock at h
  have hk := Nat.two_pow_pos k
  have h1 : p / 2 ^ k < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul hk, ← Nat.pow_add, Nat.add_comm]; exact hp
  have h2 : q / 2 ^ k < 2 ^ a := h ▸ h1
  rw [Nat.div_lt_iff_lt_mul hk, ← Nat.pow_add, Nat.add_comm] at h2
  exact h2

/-- **The model's loop reads only the buffer's rows and lanes**: inputs that agree on the first
`2^(logD - outer)` rows and the lanes below `n` give the same rows there. -/
theorem runLayersLoop_congr (dim logD outer sub : Nat) (hdim : logD ≤ dim) (live : Option (List Nat))
    (n : Nat) :
    ∀ (fuel layer : Nat) (inp old inp' old' : Buf), outer ≤ layer →
      (∀ q < 2 ^ (logD - outer), ∀ l < n, inp q l = inp' q l ∧ old q l = old' q l) →
      ∀ p < 2 ^ (logD - outer), ∀ l < n,
        runLayersLoop (AdditiveNtt.standard dim) logD outer sub live fuel layer inp old p l =
          runLayersLoop (AdditiveNtt.standard dim) logD outer sub live fuel layer inp' old' p l
  | 0, layer, inp, old, inp', old', _, h, p, hp, l, hl => by
    simp only [runLayersLoop]
    exact (h p hp l hl).1
  | fuel + 1, layer, inp, old, inp', old', ho, h, p, hp, l, hl => by
    simp only [runLayersLoop]
    split_ifs with hlt
    · refine runLayersLoop_congr dim logD outer sub hdim live n fuel _ _ _ _ _
        (by have := radixLayers_le (logD - layer); omega) (fun q hq l' hl' ↦ ?_) p hp l hl
      have e : liveMask live (logD - layer) (sweep (AdditiveNtt.standard dim) logD outer sub layer inp) old q l' =
          liveMask live (logD - layer) (sweep (AdditiveNtt.standard dim) logD outer sub layer inp') old' q l' := by
        unfold liveMask
        split
        · refine sweep_congr dim logD outer sub layer hdim ho hlt _ _ q l' fun q' hq' ↦ (h q' ?_ l' hl').1
          have hR : logD - outer = (logD - layer) + (layer - outer) := by omega
          rw [hR] at hq ⊢
          exact lt_of_sameBlock hq' hq
        · exact (h q hq l' hl').2
      exact ⟨e, e⟩
    · exact (h p hp l hl).1

/-- **A sweep of the loop**: from layer `layer < logD`, fuel to spare, the loop is the loop from the next
sweep's layer on the sweep's buffer, fuel to spare. -/
theorem runLayersLoop_next (t : AdditiveNtt) (logD outer sub : Nat) (live : Option (List Nat)) {fuel layer : Nat}
    (hl : layer < logD) (hf : logD - layer ≤ fuel) (inp old : Buf) :
    ∃ f, logD - (layer + radixLayers (logD - layer)) ≤ f ∧
      runLayersLoop t logD outer sub live fuel layer inp old =
        runLayersLoop t logD outer sub live f (layer + radixLayers (logD - layer))
          (liveMask live (logD - layer) (sweep t logD outer sub layer inp) old)
          (liveMask live (logD - layer) (sweep t logD outer sub layer inp) old) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have := radixLayers_pos (logD - layer) (by omega)
  refine ⟨f, by omega, ?_⟩
  simp only [runLayersLoop, hl, ↓reduceIte]

/-! ## The live rows' runs -/

/-- The blocks of `2^k` rows the first `i` live rows fall in. -/
def liveDone (rs : List Nat) (k i : Nat) (x : Nat) : Bool := (rs.take i).any fun q ↦ q / 2 ^ k == x

/-- Row `i` starts a run: the first, or in another block than the row before. -/
def RunStart (rs : List Nat) (k i : Nat) : Prop :=
  ∀ h : 0 < i, ∀ hi : i < rs.length, rs[i - 1]'(by omega) / 2 ^ k ≠ rs[i] / 2 ^ k

/-- **A run's first row's block is not yet swept**: the live rows sorted. -/
theorem liveDone_start {rs : List Nat} (hs : rs.Pairwise (· ≤ ·)) {k i : Nat} (hi : i < rs.length)
    (h : RunStart rs k i) : liveDone rs k i (rs[i] / 2 ^ k) = false := by
  unfold liveDone
  rw [Bool.eq_false_iff]
  intro hany
  simp only [List.any_eq_true, beq_iff_eq] at hany
  obtain ⟨q, hq, he⟩ := hany
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hq
  rw [List.length_take] at ht
  rw [List.getElem_take] at he
  have hi0 : 0 < i := by omega
  have hle1 : rs[t] ≤ rs[i - 1] := by
    rcases Nat.lt_or_ge t (i - 1) with htl | htl
    · exact List.pairwise_iff_getElem.mp hs t (i - 1) (by omega) (by omega) htl
    · obtain rfl : t = i - 1 := by omega
      exact le_rfl
  have hle2 : rs[i - 1] ≤ rs[i] := List.pairwise_iff_getElem.mp hs (i - 1) i (by omega) hi (by omega)
  have d1 := Nat.div_le_div_right (c := 2 ^ k) hle1
  have d2 := Nat.div_le_div_right (c := 2 ^ k) hle2
  exact h hi0 hi (by omega)

/-- **A run's rows swept**: the run `i … i + j - 1` in one block, the blocks of the rows before `i + j`
are those before `i` and the run's. -/
theorem liveDone_run {rs : List Nat} {k i j : Nat} (hij : i + j ≤ rs.length) (hi : i < rs.length)
    (hrun : ∀ t < j, ∀ h : i + t < rs.length, rs[i + t] / 2 ^ k = rs[i] / 2 ^ k) (hj : 0 < j) (x : Nat) :
    liveDone rs k (i + j) x = (liveDone rs k i x || x == rs[i] / 2 ^ k) := by
  unfold liveDone
  rw [← List.take_append_drop i (rs.take (i + j)), List.take_take, Nat.min_eq_left (by omega),
    List.any_append, List.drop_take]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_take, List.length_drop] at ht
    rw [List.getElem_take, List.getElem_drop]
    exact hrun t (by omega) (by omega)
  · rintro rfl
    refine ⟨rs[i], ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨0, by simp only [List.length_take, List.length_drop]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]

/-- **The next run starts where this one ends**. -/
theorem runStart_next {rs : List Nat} {k i j : Nat} (hi : i < rs.length) (hj : 0 < j)
    (hrun : ∀ t < j, ∀ h : i + t < rs.length, rs[i + t] / 2 ^ k = rs[i] / 2 ^ k)
    (hend : ∀ h : i + j < rs.length, rs[i + j] / 2 ^ k ≠ rs[i] / 2 ^ k) : RunStart rs k (i + j) := by
  intro h0 hlt
  have e := hrun (j - 1) (by omega) (by omega)
  have e2 : rs[i + j - 1] = rs[i + (j - 1)] := by congr 1; omega
  rw [e2, e]
  exact (hend hlt).symm

/-- **Every live row's block swept** is `liveMask`'s blocks. -/
theorem liveDone_all (rs : List Nat) (k x : Nat) :
    liveDone rs k rs.length x = rs.any fun q ↦ q / 2 ^ k == x := by
  rw [liveDone, List.take_length]

/-- **The loop's end**: no layer left, the loop's input. -/
theorem runLayersLoop_stop (t : AdditiveNtt) (logD outer sub : Nat) (live : Option (List Nat)) {layer : Nat}
    (hl : logD ≤ layer) (fuel : Nat) (inp old : Buf) :
    runLayersLoop t logD outer sub live fuel layer inp old = inp := by
  cases fuel with
  | zero => rfl
  | succ f => simp only [runLayersLoop, show ¬layer < logD by omega, ↓reduceIte]

end

end ProverAsm.Model.Ntt
