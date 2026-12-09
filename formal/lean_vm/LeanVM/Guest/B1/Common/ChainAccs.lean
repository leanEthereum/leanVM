/-
  LeanVM.Guest.B1.Common.ChainAccs

  A chain of round records' token accesses: record `0` stored, each round reading one record and storing the next,
  the last record read; they agree and read each cell once.
-/

module

public import LeanVM.Guest.Memory.RetokScope

/-!
# A chain of records' accesses

A sumcheck whose rounds pass the sponge's token through round records `a 0`, ..., `a n`: its owner stores record
`0`, round `i` reads record `i` and stores record `i + 1` (`rndAccs`), the owner reads record `n` (`chainAccs`).
`chainAccs_ok`: on distinct records, the accesses agree (`AccsOk`) and read each cell at most once.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters

@[expose] public section

/-- **Rounds `j` to `j + m - 1`**: each reads record `i` and stores record `i + 1`. -/
def rndAccs (a : ℕ → K) (j : ℕ) : ℕ → List TokAcc
  | 0 => []
  | m + 1 => (false, a j) :: (true, a (j + 1)) :: rndAccs a (j + 1) m

theorem rndAccs_succ (a : ℕ → K) (j m : ℕ) :
    rndAccs a j (m + 1) = (false, a j) :: (true, a (j + 1)) :: rndAccs a (j + 1) m := rfl

/-- **A chain of `n` rounds' accesses**: record `0` stored, the rounds, record `n` read. -/
def chainAccs (a : ℕ → K) (n : ℕ) : List TokAcc := (true, a 0) :: (rndAccs a 0 n ++ [(false, a n)])

/-- Rounds `j` to `j + m - 1`, then the next `n`. -/
theorem rndAccs_append (a : ℕ → K) : ∀ (m n j : ℕ), rndAccs a j m ++ rndAccs a (j + m) n = rndAccs a j (m + n)
  | 0, n, j => by rw [Nat.add_zero, Nat.zero_add]; rfl
  | m + 1, n, j => by
    rw [rndAccs_succ, show m + 1 + n = m + n + 1 by omega, rndAccs_succ, List.cons_append, List.cons_append,
      show j + (m + 1) = j + 1 + m by omega, rndAccs_append a m n (j + 1)]

/-- Records numbered from `b`. -/
theorem rndAccs_shift (a : ℕ → K) (b : ℕ) : ∀ (m j : ℕ), rndAccs (fun i => a (b + i)) j m = rndAccs a (b + j) m
  | 0, _ => rfl
  | m + 1, j => by
    rw [rndAccs_succ, rndAccs_succ, rndAccs_shift a b m (j + 1), show b + (j + 1) = b + j + 1 by omega]

variable {a : ℕ → K} {n : ℕ}

theorem rnd_ok (hinj : ∀ i ≤ n, ∀ i' ≤ n, a i = a i' → i = i') :
    ∀ (m j : ℕ) (L0 : List TokAcc), j + m = n → (true, a j) ∈ L0 → (∀ i, j < i → i ≤ n → (true, a i) ∉ L0) →
      AccsOk L0 (rndAccs a j m ++ [(false, a n)])
  | 0, j, L0, hm, hj, _ => by
    obtain rfl : j = n := by omega
    simp only [rndAccs, List.nil_append, AccsOk, Bool.false_eq_true, ↓reduceIte, and_true]
    exact hj
  | m + 1, j, L0, hm, hj, hs => by
    simp only [rndAccs, List.cons_append, AccsOk, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hj, fun h => ?_, rnd_ok hinj m (j + 1) _ (by omega) (by simp) fun i hi hin h => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact hs (j + 1) (by omega) (by omega) h
      · simp at h
    · simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
        Prod.mk.injEq, Bool.true_eq_false, false_and, List.not_mem_nil, or_false, true_and, false_or] at h
      rcases h with h | h
      · exact hs i (by omega) hin h
      · exact absurd (hinj i hin (j + 1) (by omega) h) (by omega)

theorem readAddrs_true (A : K) (L : List TokAcc) : readAddrs ((true, A) :: L) = readAddrs L := by
  simp [readAddrs]

theorem readAddrs_false (A : K) (L : List TokAcc) : readAddrs ((false, A) :: L) = A :: readAddrs L := by
  simp [readAddrs]

theorem readAddrs_rnd : ∀ (m j : ℕ) (L : List TokAcc),
    readAddrs (rndAccs a j m ++ L) = (List.range' j m).map a ++ readAddrs L
  | 0, _, _ => rfl
  | m + 1, j, L => by
    rw [rndAccs_succ, List.cons_append, List.cons_append, readAddrs_false, readAddrs_true, readAddrs_rnd m (j + 1) L,
      List.range'_succ, List.map_cons, List.cons_append]

/-- **A chain's accesses agree and read each cell at most once**, its records distinct. -/
theorem chainAccs_ok (hinj : ∀ i ≤ n, ∀ i' ≤ n, a i = a i' → i = i') :
    AccsOk [] (chainAccs a n) ∧ (readAddrs (chainAccs a n)).Nodup := by
  refine ⟨?_, ?_⟩
  · simp only [chainAccs, AccsOk, ↓reduceIte, List.not_mem_nil, not_false_eq_true, true_and, List.nil_append]
    refine rnd_ok hinj n 0 _ (by omega) (by simp) fun i hi hin h => ?_
    simp only [List.mem_singleton, Prod.mk.injEq, true_and] at h
    exact absurd (hinj i hin 0 (by omega) h) (by omega)
  · have e : readAddrs (chainAccs a n) = (List.range (n + 1)).map a := by
      rw [chainAccs, readAddrs_true, readAddrs_rnd, readAddrs_false, List.range_succ, List.map_append,
        List.range_eq_range']
      rfl
    rw [e]
    refine List.Nodup.map_on (fun i hi i' hi' h => hinj i ?_ i' ?_ h) List.nodup_range
    · simp only [List.mem_range] at hi; omega
    · simp only [List.mem_range] at hi'; omega

/-- **A chain's accesses are at its records.** -/
theorem chainAccs_addr {x : TokAcc} (h : x ∈ chainAccs a n) : ∃ i ≤ n, x.2 = a i := by
  have hr : ∀ m j, x ∈ rndAccs a j m → ∃ i, j ≤ i ∧ i ≤ j + m ∧ x.2 = a i := by
    intro m
    induction m with
    | zero => intro j h; simp [rndAccs] at h
    | succ m ih =>
      intro j h
      simp only [rndAccs, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact ⟨j, le_rfl, by omega, rfl⟩
      · exact ⟨j + 1, by omega, by omega, rfl⟩
      · obtain ⟨i, h1, h2, e⟩ := ih (j + 1) h
        exact ⟨i, by omega, by omega, e⟩
  simp only [chainAccs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with rfl | h | rfl
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · obtain ⟨i, -, h2, e⟩ := hr n 0 h
    exact ⟨i, by omega, e⟩
  · exact ⟨n, le_rfl, rfl⟩

theorem rndAccs_read : ∀ (m j i : ℕ), j ≤ i → i < j + m → (false, a i) ∈ rndAccs a j m
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | m + 1, j, i, h1, h2 => by
    rw [rndAccs_succ]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (rndAccs_read m (j + 1) i (by omega) (by omega)))

/-- **A chain reads each of its records.** -/
theorem chainAccs_read {j n : ℕ} (hj : j ≤ n) : (false, a j) ∈ chainAccs a n := by
  rcases Nat.eq_or_lt_of_le hj with rfl | h
  · simp [chainAccs]
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (rndAccs_read n 0 j (by omega) (by omega)))

end

end LeanVM.Guest.Memory
