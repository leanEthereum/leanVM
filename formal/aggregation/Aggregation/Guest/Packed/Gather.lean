/-
  Aggregation.Guest.Packed.Gather

  A gather of table rows by key: readers carry a key and the data they claim; a network sorts
  them with the table's rows, and a lane check says each reader's data is its key's row's.
-/

module

public import Aggregation.Guest.Packed.Join
public import Aggregation.Guest.Packed.Chunks

/-!
# Gathers by sorting

A family's lane often reads a row of a table by a key it computes (an atom by its position, a
block by its index). The lane carries the key and the row's data it claims (a **reader**), and
the table's rows sit at the column's first `T` lanes, after which the readers follow
(`cat`). A generator's network sorts every row by key, the table's rows before the readers of the
same key; one lane check on the sorted columns (`LExp.gatherE`) says: the key does not decrease,
under the same key the data agree, and a lane whose key differs from the previous one's is a
table row, as is the first (the flag column `ones w T`, moved by the same network). `gather_spec`:
each row's key and data are then those of a table row, since every run of equal keys in the
sorted order starts at a table row (`gather_run`). The tables' rows are tied to their sources
apart (a walk over the table's chunks), readers never.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- `a`'s first `T` lanes of `w` bits, then `b`'s lanes. -/
def cat (w T a b : ℕ) : ℕ := Nat.lor a (Nat.shiftLeft b (Nat.mul w T))

/-- The chunks of `c` lanes of `w` bits, one after the other, as one column. -/
def catL (w c : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: cs => cat w c a (catL w c cs)

namespace LExp

/-- The gather's check of a lane of key `k` and data `d`, its next lane's `kn`, `dn` and flag `fn`
(`1` for a table row), when `nl` (the next lane exists) is odd: the key does not decrease, under
the same key the data agree, and a new key starts at a table row. -/
def gatherE (k d kn dn fn nl : LExp) : LExp :=
  ite nl (and (le k kn) (ite (eqE k kn) (eqE d dn) fn)) (cst 1)

theorem gatherE_spec {w : ℕ} {x : ℕ → ℕ} {k d kn dn fn nl : LExp} (h : evalLane w x (gatherE k d kn dn fn nl) = 1)
    (hn : evalLane w x nl % 2 = 1) :
    (evalLane w x k % 2 ^ (w - 1) = evalLane w x kn % 2 ^ (w - 1) →
        evalLane w x d % 2 ^ (w - 1) = evalLane w x dn % 2 ^ (w - 1)) ∧
      (evalLane w x k % 2 ^ (w - 1) ≠ evalLane w x kn % 2 ^ (w - 1) → evalLane w x fn % 2 = 1) := by
  simp only [gatherE, evalLane, hn, ↓reduceIte, evalLane_eqE] at h
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · split_ifs at h with c1 c2 c3 <;> simp_all
  · split_ifs at h with c1 c2 <;> simp_all [Nat.one_and_eq_mod_two]

end LExp

/-- The gather's check on sorted keys `K'`, data `D'` and flags `F'`. -/
def gatherSorted (w n : ℕ) (K' D' F' : ℕ) : Bool :=
  Nat.beq (Nat.mod F' (Nat.pow 2 w)) 1 &&
  allOne w n (fun k ↦ [K', D', K' >>> w, D' >>> w, F' >>> w, ones w (n - 1)].getD k 0)
    (LExp.gatherE (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

/-- **Gathered by a network**: the network `st` (swaps) sorts the columns, the first `T` lanes the
table's rows, and the gather's check holds on the sorted columns. -/
def gatherOk (w n T : ℕ) (st : List Stage) (K D : ℕ) : Bool :=
  Net.ok w n st && gatherSorted w n (Net.run w n st K) (Net.run w n st D) (Net.run w n st (ones w T))

variable {w n T : ℕ}

theorem lane_cat {a : ℕ} (ha : a < 2 ^ (w * T)) (b i : ℕ) :
    lane (cat w T a b) w i = if i < T then lane a w i else lane b w (i - T) := by
  have hor : lane (cat w T a b) w i = lane a w i ||| lane (b <<< (w * T)) w i := by
    rw [cat, show Nat.shiftLeft b (Nat.mul w T) = b <<< (w * T) from rfl]
    exact lane_lor _ _ _ _
  rw [hor, lane_shiftLeft]
  by_cases hi : i < T
  · simp [hi, show ¬ T ≤ i by omega]
  · rw [lane_eq_zero_of_lt ha (by omega)]
    simp [hi, show T ≤ i by omega]

theorem cat_lt {a b m : ℕ} (ha : a < 2 ^ (w * T)) (hb : b < 2 ^ (w * m)) : cat w T a b < 2 ^ (w * (T + m)) := by
  unfold cat
  apply Nat.or_lt_two_pow
  · exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega)))
  · rw [show Nat.shiftLeft b (Nat.mul w T) = b <<< (w * T) from rfl, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add,
      Nat.mul_comm (2 ^ (w * T))]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)

/-- Lane `i` of chunks joined is lane `i % c` of chunk `i / c`. -/
theorem lane_catL {c : ℕ} (hc : 0 < c) : ∀ {cs : List ℕ}, (∀ a ∈ cs, a < 2 ^ (w * c)) →
    ∀ i, lane (catL w c cs) w i = Chunks.lane cs w c i
  | [], _, i => by simp [catL, Chunks.lane]
  | a :: cs, h, i => by
    rw [catL, lane_cat (h a List.mem_cons_self), lane_catL hc (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]
    unfold Chunks.lane
    by_cases hi : i < c
    · simp [hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · obtain ⟨k, rfl⟩ : ∃ k, i = c + k := ⟨i - c, by omega⟩
      have hd : (c + k) / c = k / c + 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ hc]
      simp [hi, hd, Nat.add_mod_left]

theorem catL_lt {c : ℕ} : ∀ {cs : List ℕ}, (∀ a ∈ cs, a < 2 ^ (w * c)) → catL w c cs < 2 ^ (w * (c * cs.length))
  | [], _ => by simp [catL]
  | a :: cs, h => by
    rw [catL, List.length_cons, Nat.mul_succ, Nat.add_comm (c * cs.length)]
    exact cat_lt (h a List.mem_cons_self) (catL_lt fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- Every run of equal keys of a sorted column starts at a flagged row, which carries the run's
data. -/
theorem gather_run {g E f : ℕ → ℕ} (h0 : f 0 = 1)
    (hstep : ∀ i, i + 1 < n → (g i = g (i + 1) → E i = E (i + 1)) ∧ (g i ≠ g (i + 1) → f (i + 1) = 1)) :
    ∀ i < n, ∃ i₀ ≤ i, f i₀ = 1 ∧ g i₀ = g i ∧ E i₀ = E i := by
  intro i hi
  induction i with
  | zero => exact ⟨0, le_rfl, h0, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨i₀, hle, hf, hg, hE⟩ := ih (by omega)
    obtain ⟨hs, hn⟩ := hstep i hi
    by_cases he : g i = g (i + 1)
    · exact ⟨i₀, by omega, hf, hg.trans he, hE.trans (hs he)⟩
    · exact ⟨i + 1, le_rfl, hn he, rfl, rfl⟩

/-- **A gather**: when the network sorts and the gather's check holds, every row's key and data
are those of one of the first `T` rows (keys and data below `2^(w-1)`, `T ≤ n`). -/
theorem gather_spec (hw : 2 ≤ w) (hT : T ≤ n) {st : List Stage} (hs : ∀ g ∈ st, g.s < w)
    (hsw : ∀ g ∈ st, g.swap = true) {K D : ℕ} (hK : K < 2 ^ (w * n)) (hD : D < 2 ^ (w * n))
    (hk : ∀ a < n, lane K w a < 2 ^ (w - 1)) (hd : ∀ a < n, lane D w a < 2 ^ (w - 1))
    (h : gatherOk w n T st K D = true) :
    ∀ a < n, ∃ b < T, lane K w b = lane K w a ∧ lane D w b = lane D w a := by
  have hw0 : 0 < w := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact fun a ha ↦ absurd ha (Nat.not_lt_zero a)
  simp only [gatherOk, gatherSorted, Bool.and_eq_true, Nat.beq_eq] at h
  have hnet := h.1
  have hf0 := h.2.1
  have hc := allOne_spec hw h.2.2
  obtain ⟨σ, hin, hon, hrun⟩ := Net.run_spec hw0 st hs hnet
  obtain ⟨-, rK⟩ := hrun K hK
  obtain ⟨-, rD⟩ := hrun D hD
  have hF : ones w T < 2 ^ (w * n) :=
    Nat.lt_of_lt_of_le (ones_lt hw0) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hT))
  obtain ⟨-, rF⟩ := hrun _ hF
  have lF : ∀ j < n, lane (ones w T) w j = if j < T then 1 else 0 := fun j _ ↦ by
    split_ifs with hj
    · exact lane_ones hw0 hj
    · exact lane_eq_zero_of_lt (ones_lt hw0) (by omega)
  set g := fun i ↦ lane K w (σ i)
  set E := fun i ↦ lane D w (σ i)
  set f := fun i ↦ lane (ones w T) w (σ i)
  have hmod : ∀ {x : ℕ}, x < 2 ^ (w - 1) → x % 2 ^ (w - 1) = x := fun hx ↦ Nat.mod_eq_of_lt hx
  have hfl : ∀ i < n, f i < 2 := fun i hi ↦ by
    simp only [f, lF _ (hin i hi)]; split_ifs <;> omega
  have lm : ∀ v j, lane v w j % 2 ^ w = lane v w j := fun v j ↦ Nat.mod_eq_of_lt (lane_lt _ _ _)
  have step : ∀ i, i + 1 < n → (g i = g (i + 1) → E i = E (i + 1)) ∧ (g i ≠ g (i + 1) → f (i + 1) = 1) := by
    intro i hi
    have hl := hc i (by omega)
    obtain ⟨h2, h3⟩ := LExp.gatherE_spec hl (by
      simp [LExp.evalLane, hw0, lane_ones hw0 (show i < n - 1 by omega)])
    simp only [LExp.evalLane, lm, List.getD_cons_zero, List.getD_cons_succ, lane_shiftRight, rK i (by omega),
      rD i (by omega), rK (i + 1) hi, rD (i + 1) hi, rF (i + 1) hi] at h2 h3
    rw [hmod (hk _ (hin i (by omega))), hmod (hk _ (hin (i + 1) hi)), hmod (hd _ (hin i (by omega))),
      hmod (hd _ (hin (i + 1) hi))] at h2
    rw [hmod (hk _ (hin i (by omega))), hmod (hk _ (hin (i + 1) hi))] at h3
    refine ⟨h2, fun he ↦ ?_⟩
    have h4 := h3 he
    have hf1 := hfl (i + 1) hi
    simp only [f] at hf1 ⊢
    omega
  have h0 : f 0 = 1 := by
    have hf0' : Net.run w n st (ones w T) % 2 ^ w = 1 := hf0
    have := rF 0 (by omega)
    rw [lane_zero_right, hf0'] at this
    exact this.symm
  have run := gather_run (n := n) (g := g) (E := E) (f := f) h0 step
  intro a ha
  obtain ⟨i, hi, rfl⟩ := hon hsw a ha
  obtain ⟨i₀, hle, hf, hg, hE⟩ := run i hi
  refine ⟨σ i₀, ?_, hg, hE⟩
  have := lF _ (hin i₀ (by omega))
  simp only [f] at hf
  rw [this] at hf
  by_contra hT'
  simp [hT'] at hf

end
end LeanVM.Guest.Packed
