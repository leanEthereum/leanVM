module

public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave

/-!
# The nodes an absorb's steps write, exactly

`Complete/Written.lean` gives the nodes a step writes from below (`climb_written`,
`hashLeaves_written`). The linearization of the concurrent absorbs needs them exactly: a step writes
those nodes and no others (`climb_frame`, `hashLeaves_frame`, `scratch_frame`), so a climb from
written nodes writes exactly its band (`climb_exact`), and an absorb's step once claimed exactly its block's
levels up to the cut (`start_exact`).
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

variable {π : KeccakState → KeccakState}

theorem setNode_frame (st : Builder) (j q : Nat) (v : Option Digest256) {j' q' : Nat}
    (h : (st.setNode j q v).Written j' q') : st.Written j' q' ∨ (j' = j ∧ q' = q) := by
  by_cases hc : j' = j ∧ q' = q
  · exact .inr hc
  · left
    simpa [Written, setNode, hc] using h

theorem climbLevel_frame (st : Builder) (j first n : Nat) {j' i : Nat}
    (h : (st.climbLevel π j first n).Written j' i) :
    st.Written j' i ∨ (j' = j + 1 ∧ first / 2 ≤ i ∧ i < first / 2 + n / 2) := by
  rw [climbLevel_eq] at h
  have key : ∀ (ts : List Nat) (st' : Builder), (∀ t ∈ ts, t < n / 2) →
      (ts.foldl (climbStep π j first) st').Written j' i →
      st'.Written j' i ∨ (j' = j + 1 ∧ first / 2 ≤ i ∧ i < first / 2 + n / 2) := by
    intro ts
    induction ts with
    | nil => intro st' _ h; exact .inl h
    | cons t ts ih =>
      intro st' hts h
      rw [List.foldl_cons] at h
      rcases ih _ (fun t' h' ↦ hts t' (List.mem_cons_of_mem _ h')) h with h | h
      · rcases setNode_frame st' (j + 1) (first / 2 + t) _ h with h | ⟨rfl, rfl⟩
        · exact .inl h
        · have := hts t List.mem_cons_self
          exact .inr ⟨rfl, by omega, by omega⟩
      · exact .inr h
  exact key _ st (fun t ht ↦ List.mem_range.mp ht) h

theorem two_mul_div_two_pow_succ (a d : Nat) : 2 * a / 2 ^ (d + 1) = a / 2 ^ d := by
  rw [Nat.pow_succ', Nat.mul_div_mul_left _ _ (by decide)]

/-- **A climb writes only its band**: the parents `first / 2^d .. (first + n) / 2^d` of levels
`level + 1 .. level + height`. -/
theorem climb_frame : ∀ (height level first n : Nat) (st : Builder), 2 ^ height ∣ first →
    2 ^ height ∣ n → ∀ {j i : Nat}, (st.climb π level first n height).Written j i →
      st.Written j i ∨ ∃ d, 1 ≤ d ∧ d ≤ height ∧ j = level + d ∧ first / 2 ^ d ≤ i ∧
        i < (first + n) / 2 ^ d
  | 0, _, _, _, _, _, _, _, _, h => .inl h
  | height + 1, level, first, n, st, hf, hn, j, i, h => by
    have h2 : 2 ∣ 2 ^ (height + 1) := ⟨2 ^ height, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    obtain ⟨a, rfl⟩ : 2 ∣ first := Nat.dvd_trans h2 hf
    obtain ⟨b, rfl⟩ : 2 ∣ n := Nat.dvd_trans h2 hn
    have ha : 2 * a / 2 = a := by omega
    have hb : 2 * b / 2 = b := by omega
    have hf' : 2 ^ height ∣ a := by
      rw [Nat.pow_succ, Nat.mul_comm] at hf; exact Nat.dvd_of_mul_dvd_mul_left (by omega) hf
    have hn' : 2 ^ height ∣ b := by
      rw [Nat.pow_succ, Nat.mul_comm] at hn; exact Nat.dvd_of_mul_dvd_mul_left (by omega) hn
    have hc : st.climb π level (2 * a) (2 * b) (height + 1) =
        (st.climbLevel π level (2 * a) (2 * b)).climb π (level + 1) a b height := by
      simp only [Builder.climb, ha, hb]
    rw [hc] at h
    rcases climb_frame height (level + 1) a b _ hf' hn' h with h | ⟨d, h1, h2, h3, h4, h5⟩
    · rcases climbLevel_frame _ _ _ _ h with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · simp only [ha, hb] at h2 h3
        refine .inr ⟨1, Nat.le_refl _, by omega, h1, ?_, ?_⟩
        · rw [Nat.pow_one, ha]; exact h2
        · rw [Nat.pow_one, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]; exact h3
    · refine .inr ⟨d + 1, by omega, by omega, by omega, ?_, ?_⟩
      · rw [two_mul_div_two_pow_succ]; exact h4
      · rw [← Nat.mul_add, two_mul_div_two_pow_succ]; exact h5

/-- **A climb from written nodes writes exactly its band.** -/
theorem climb_exact (height level first n : Nat) (st : Builder) (hf : 2 ^ height ∣ first)
    (hn : 2 ^ height ∣ n) (hw : ∀ i, first ≤ i → i < first + n → st.Written level i) (j i : Nat) :
    (st.climb π level first n height).Written j i ↔
      st.Written j i ∨ ∃ d, 1 ≤ d ∧ d ≤ height ∧ j = level + d ∧ first / 2 ^ d ≤ i ∧
        i < (first + n) / 2 ^ d := by
  have hw' := climb_written (π := π) height level first n st hf hn hw
  refine ⟨climb_frame height level first n st hf hn, ?_⟩
  rintro (h | ⟨d, -, hd, rfl, h1, h2⟩)
  · exact hw'.1 _ _ h
  · exact hw'.2 d hd i h1 h2

theorem hashLeaves_frame (st : Builder) (first : Nat) (rows : List (List UInt8)) {j i : Nat}
    (h : (st.hashLeaves π first rows).Written j i) :
    st.Written j i ∨ (j = 0 ∧ first ≤ i ∧ i < first + rows.length) := by
  rw [hashLeaves_eq] at h
  have key : ∀ (ts : List Nat) (st' : Builder), (∀ t ∈ ts, t < rows.length) →
      (ts.foldl (leafStep π first rows) st').Written j i →
      st'.Written j i ∨ (j = 0 ∧ first ≤ i ∧ i < first + rows.length) := by
    intro ts
    induction ts with
    | nil => intro st' _ h; exact .inl h
    | cons t ts ih =>
      intro st' hts h
      rw [List.foldl_cons] at h
      rcases ih _ (fun t' h' ↦ hts t' (List.mem_cons_of_mem _ h')) h with h | h
      · rcases setNode_frame st' 0 (first + t) _ h with h | ⟨rfl, rfl⟩
        · exact .inl h
        · have := hts t List.mem_cons_self
          exact .inr ⟨rfl, by omega, by omega⟩
      · exact .inr h
  exact key _ st (fun t ht ↦ List.mem_range.mp ht) h

/-! ## A cut block's chunks -/

theorem scratch_cut (first chunk : Nat) (ks : List Nat) (st : Builder) :
    (ks.foldl (scratchStep π first chunk) st).cut = st.cut := by
  rw [scratch_with]

/-- The chunks of `2^q` leaves climb to the cut `c`, every level of them. -/
theorem scratch_written_all (c q first : Nat) (hcq : c ≤ q) (hf : 2 ^ q ∣ first) :
    ∀ (ks : List Nat) (st : Builder), st.cut = c →
      (∀ k ∈ ks, ∀ i, first + k * 2 ^ q ≤ i → i < first + k * 2 ^ q + 2 ^ q → st.Written 0 i) →
      Grows st (ks.foldl (scratchStep π first (2 ^ q)) st) ∧
        ∀ k ∈ ks, ∀ d ≤ c, ∀ i, (first + k * 2 ^ q) / 2 ^ d ≤ i →
          i < (first + k * 2 ^ q + 2 ^ q) / 2 ^ d → (ks.foldl (scratchStep π first (2 ^ q)) st).Written d i
  | [], _, _, _ => ⟨Grows.refl _, by simp⟩
  | k :: ks, st, hc, hw => by
    have hdq : 2 ^ c ∣ 2 ^ q := Nat.pow_dvd_pow 2 hcq
    have hcl := climb_written (π := π) c 0 (first + k * 2 ^ q) (2 ^ q) st
      (Nat.dvd_add (Nat.dvd_trans hdq hf) (Nat.dvd_trans hdq (Nat.dvd_mul_left _ _))) hdq
      (hw k List.mem_cons_self)
    have hstep : scratchStep π first (2 ^ q) st k = st.climb π 0 (first + k * 2 ^ q) (2 ^ q) c := by
      rw [scratchStep, hc]
    have ih := scratch_written_all c q first hcq hf ks (scratchStep π first (2 ^ q) st k)
      (by rw [hstep, climb_cut, hc])
      (fun k' hk' i h1 h2 ↦ by
        rw [hstep]; exact hcl.1 _ _ (hw k' (List.mem_cons_of_mem _ hk') i h1 h2))
    rw [List.foldl_cons]
    refine ⟨Grows.trans (hstep ▸ hcl.1) ih.1, fun k' hk' d hd i h1 h2 ↦ ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · have := hcl.2 d hd i h1 h2
      rw [Nat.zero_add] at this
      exact ih.1 _ _ (hstep ▸ this)
    · exact ih.2 k' hk' d hd i h1 h2

/-- The chunks write only their levels up to the cut. -/
theorem scratch_frame (c q first : Nat) (hcq : c ≤ q) (hf : 2 ^ q ∣ first) :
    ∀ (ks : List Nat) (st : Builder), st.cut = c → ∀ {j i : Nat},
      (ks.foldl (scratchStep π first (2 ^ q)) st).Written j i →
      st.Written j i ∨ ∃ k ∈ ks, ∃ d, 1 ≤ d ∧ d ≤ c ∧ j = d ∧ (first + k * 2 ^ q) / 2 ^ d ≤ i ∧
        i < (first + k * 2 ^ q + 2 ^ q) / 2 ^ d
  | [], _, _, _, _, h => .inl h
  | k :: ks, st, hc, j, i, h => by
    have hdq : 2 ^ c ∣ 2 ^ q := Nat.pow_dvd_pow 2 hcq
    have hstep : scratchStep π first (2 ^ q) st k = st.climb π 0 (first + k * 2 ^ q) (2 ^ q) c := by
      rw [scratchStep, hc]
    rw [List.foldl_cons] at h
    rcases scratch_frame c q first hcq hf ks _ (by rw [hstep, climb_cut, hc]) h with h | ⟨k', hk', h'⟩
    · rw [hstep] at h
      rcases climb_frame c 0 (first + k * 2 ^ q) (2 ^ q) st
          (Nat.dvd_add (Nat.dvd_trans hdq hf) (Nat.dvd_trans hdq (Nat.dvd_mul_left _ _))) hdq h with
        h | ⟨d, h1, h2, h3, h4, h5⟩
      · exact .inl h
      · exact .inr ⟨k, List.mem_cons_self, d, h1, h2, by omega, h4, h5⟩
    · exact .inr ⟨k', List.mem_cons_of_mem _ hk', h'⟩

/-! ## An absorb's step once claimed -/

theorem add_div_of_dvd {a b c : Nat} (hc : 0 < c) (h : c ∣ a) : (a + b) / c = a / c + b / c := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_add_div hc, Nat.mul_div_cancel_left _ hc]

theorem pow_mul_div_pow {x a d : Nat} (hd : d ≤ a) : x * 2 ^ a / 2 ^ d = x * 2 ^ (a - d) := by
  rw [show a = (a - d) + d by omega, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos d), show a - d + d - d = a - d by omega]

/-- The chunks of a block cover its levels up to the cut: node `i` of level `d ≤ c` of the block of
`2^b` leaves at `β·2^b` lies in chunk `k` of `2^q` leaves. -/
theorem chunk_cover {β b q d i : Nat} (hqb : q ≤ b) (hdq : d ≤ q)
    (h1 : β * 2 ^ b / 2 ^ d ≤ i) (h2 : i < (β * 2 ^ b + 2 ^ b) / 2 ^ d) :
    ∃ k < 2 ^ (b - q), (β * 2 ^ b + k * 2 ^ q) / 2 ^ d ≤ i ∧
      i < (β * 2 ^ b + k * 2 ^ q + 2 ^ q) / 2 ^ d := by
  have e1 : ∀ k, (β * 2 ^ b + k * 2 ^ q) / 2 ^ d = β * 2 ^ (b - d) + k * 2 ^ (q - d) := by
    intro k
    rw [add_div_of_dvd (Nat.two_pow_pos d) (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _),
      pow_mul_div_pow (by omega), pow_mul_div_pow hdq]
  have e2 : ∀ k, (β * 2 ^ b + k * 2 ^ q + 2 ^ q) / 2 ^ d =
      β * 2 ^ (b - d) + k * 2 ^ (q - d) + 2 ^ (q - d) := by
    intro k
    rw [show β * 2 ^ b + k * 2 ^ q + 2 ^ q = β * 2 ^ b + (k + 1) * 2 ^ q by rw [Nat.succ_mul]; omega,
      e1, Nat.succ_mul]
    omega
  rw [pow_mul_div_pow (by omega)] at h1
  rw [show β * 2 ^ b + 2 ^ b = (β + 1) * 2 ^ b by rw [Nat.succ_mul], pow_mul_div_pow (by omega),
    Nat.succ_mul] at h2
  have hbq : 2 ^ (b - d) = 2 ^ (b - q) * 2 ^ (q - d) := by rw [← Nat.pow_add]; congr 1; omega
  have hp : 0 < 2 ^ (q - d) := Nat.two_pow_pos _
  refine ⟨(i - β * 2 ^ (b - d)) / 2 ^ (q - d), ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hp, ← hbq]; omega
  · rw [e1, e2]
    have := Nat.div_mul_le_self (i - β * 2 ^ (b - d)) (2 ^ (q - d))
    have := Nat.lt_div_mul_add (a := i - β * 2 ^ (b - d)) hp
    constructor <;> omega

/-- A chunk lies in its block. -/
theorem chunk_in_block {β b q d k i : Nat} (hqb : q ≤ b) (hk : k < 2 ^ (b - q))
    (h1 : (β * 2 ^ b + k * 2 ^ q) / 2 ^ d ≤ i) (h2 : i < (β * 2 ^ b + k * 2 ^ q + 2 ^ q) / 2 ^ d) :
    β * 2 ^ b / 2 ^ d ≤ i ∧ i < (β * 2 ^ b + 2 ^ b) / 2 ^ d := by
  have hk' : (k + 1) * 2 ^ q ≤ 2 ^ b := by
    calc (k + 1) * 2 ^ q ≤ 2 ^ (b - q) * 2 ^ q := Nat.mul_le_mul_right _ hk
      _ = 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
  constructor
  · exact Nat.le_trans (Nat.div_le_div_right (by omega)) h1
  · refine Nat.lt_of_lt_of_le h2 (Nat.div_le_div_right ?_)
    rw [Nat.succ_mul] at hk'
    omega

/-- **An absorb's step once claimed**: the block `β` of `2^b` leaves at `β·2^b`, a cut `c ≤ b` and
`c ≤ 8`: it writes exactly the block's nodes of levels `0 .. c`, changes nothing else, and stands
before `complete` at the cut. -/
theorem start_exact (st : Builder) {β b c : Nat} (rows : List (List UInt8))
    (hlen : rows.length = 2 ^ b) (hc : st.cut = c) (hcb : c ≤ b) (hc8 : c ≤ 8) :
    (absorbStep π (.claimed (β * 2 ^ b) rows) st).2 = .node 64 c (β * 2 ^ (b - c)) (2 ^ (b - c)) ∧
      (absorbStep π (.claimed (β * 2 ^ b) rows) st).1 =
        { st with nodes := (absorbStep π (.claimed (β * 2 ^ b) rows) st).1.nodes } ∧
      ∀ j i, (absorbStep π (.claimed (β * 2 ^ b) rows) st).1.Written j i ↔
        st.Written j i ∨ (j ≤ c ∧ β * 2 ^ b / 2 ^ j ≤ i ∧ i < (β * 2 ^ b + 2 ^ b) / 2 ^ j) := by
  have hl := hashLeaves_written (π := π) st (β * 2 ^ b) rows
  by_cases hc0 : c = 0
  · subst hc0
    have hs : absorbStep π (.claimed (β * 2 ^ b) rows) st =
        (st.hashLeaves π (β * 2 ^ b) rows, .node 64 0 (β * 2 ^ b) rows.length) := by
      simp only [absorbStep, hashLeaves_cut, hc, ↓reduceIte]
    rw [hs, hlen]
    dsimp only
    refine ⟨by simp, hashLeaves_with _ _ _, fun j i ↦ ⟨fun h ↦ ?_, ?_⟩⟩
    · rcases hashLeaves_frame _ _ _ h with h | ⟨rfl, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨Nat.le_refl _, by simpa using h1, by simpa [hlen] using h2⟩
    · rintro (h | ⟨hj, h1, h2⟩)
      · exact hl.1 _ _ h
      · obtain rfl : j = 0 := by omega
        exact hl.2 i (by simpa using h1) (by simpa [hlen] using h2)
  · -- A cut block: chunks of `2^q` leaves, `q = min b 8`.
    have hq : min rows.length scratchLeaves = 2 ^ min b 8 := by
      rw [hlen]
      show min (2 ^ b) (2 ^ 8) = _
      rcases Nat.le_total b 8 with h | h
      · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h), Nat.min_eq_left h]
      · rw [Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h), Nat.min_eq_right h]
    have hnq : rows.length / min rows.length scratchLeaves = 2 ^ (b - min b 8) := by
      rw [hq, hlen, Nat.pow_div (by omega) (by decide)]
    have hfold : (fun st k ↦ st.climb π 0 (β * 2 ^ b + k * min rows.length scratchLeaves)
        (min rows.length scratchLeaves) st.cut) = scratchStep π (β * 2 ^ b) (2 ^ min b 8) := by
      rw [hq]; rfl
    have hs : absorbStep π (.claimed (β * 2 ^ b) rows) st =
        ((List.range (2 ^ (b - min b 8))).foldl (scratchStep π (β * 2 ^ b) (2 ^ min b 8))
            (st.hashLeaves π (β * 2 ^ b) rows),
          .node 64 c ((β * 2 ^ b) >>> c) (rows.length >>> c)) := by
      simp only [absorbStep, hashLeaves_cut, hc, hc0, ↓reduceIte]
      rw [hfold, hnq, scratch_cut, hashLeaves_cut, hc]
    have hdivq : 2 ^ min b 8 ∣ β * 2 ^ b :=
      Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
    have hcut1 : (st.hashLeaves π (β * 2 ^ b) rows).cut = c := by rw [hashLeaves_cut, hc]
    have hsw := scratch_written_all (π := π) c (min b 8) (β * 2 ^ b) (by omega) hdivq
      (List.range (2 ^ (b - min b 8))) _ hcut1 (fun k hk i h1 h2 ↦ hl.2 i (by omega) (by
        have hk' := List.mem_range.mp hk
        have : (k + 1) * 2 ^ min b 8 ≤ 2 ^ b := by
          calc (k + 1) * 2 ^ min b 8 ≤ 2 ^ (b - min b 8) * 2 ^ min b 8 := Nat.mul_le_mul_right _ hk'
            _ = 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.succ_mul] at this
        rw [hlen]; omega))
    rw [hs]
    dsimp only
    refine ⟨?_, ?_, fun j i ↦ ⟨fun h ↦ ?_, ?_⟩⟩
    · rw [hlen, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_mul_div_pow hcb,
        Nat.pow_div hcb (by decide)]
    · rw [scratch_with, hashLeaves_with]
    · rcases scratch_frame (π := π) c (min b 8) (β * 2 ^ b) (by omega) hdivq _ _ hcut1 h with
        h | ⟨k, hk, d, h1, h2, rfl, h4, h5⟩
      · rcases hashLeaves_frame _ _ _ h with h | ⟨rfl, h1, h2⟩
        · exact .inl h
        · exact .inr ⟨Nat.zero_le _, by simpa using h1, by simpa [hlen] using h2⟩
      · exact .inr ⟨h2, chunk_in_block (by omega) (List.mem_range.mp hk) h4 h5⟩
    · rintro (h | ⟨hj, h1, h2⟩)
      · exact hsw.1 _ _ (hl.1 _ _ h)
      · obtain ⟨k, hk, hk1, hk2⟩ := chunk_cover (q := min b 8) (by omega) (by omega) h1 h2
        exact hsw.2 k (List.mem_range.mpr hk) j hj i hk1 hk2

end

end ProverAsm.Runtime
