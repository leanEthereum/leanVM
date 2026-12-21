module

public import ProverAsm.Model.Segments.Model

/-!
# The segments' bounds and their own cells

The arithmetic of a dispatch (`segments.rs:220-246`). The segments split the iterations
`firstIter..n-1` in order (`bound_zero`, `bound_last`, `bound_mono`), each of at least
`minIterations` of them (`minIterations_le_gap`), one per thread at most
(`segmentCount_le_threads`). Once `qualifies` held (`qualifies_eq_true`), the cells two segments
own are disjoint (`owns_disjoint`): every frame lies below every heap, which is what the raw
`SendPtr` writes of `cell_ptr` (`segments.rs:273`) need. A segment's seeds written in place are its
own cells (`seed_owned`), the next segment's first frame is that segment's (`next_owned`), and no
predicted frame or heap passes the bounds the test checked (`start_fp_add_stride_le`,
`start_nextFree_le_reach`), so the Rust's `u32` arithmetic does not wrap.
-/

namespace ProverAsm.Model.Segments

@[expose] public section

variable {A : Type}

theorem bound_zero (n segs : Nat) : bound n segs 0 = firstIter := by
  simp only [bound, Nat.zero_mul, Nat.zero_div, Nat.add_zero]

/-- The last segment ends at iteration `n-1`. -/
theorem bound_last {n segs : Nat} (hs : 0 < segs) (hn : firstIter < n) :
    bound n segs segs = n - 1 := by
  simp only [bound, Nat.mul_div_cancel_left _ hs]
  omega

theorem bound_mono (n segs : Nat) {c d : Nat} (h : c ≤ d) : bound n segs c ≤ bound n segs d :=
  Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)) _

/-- There is at most one segment per thread. -/
theorem segmentCount_le_threads (n threads : Nat) : segmentCount n threads ≤ threads :=
  Nat.min_le_right _ _

theorem segmentCount_le (n threads : Nat) :
    segmentCount n threads ≤ (n - 1 - firstIter) / minIterations :=
  Nat.min_le_left _ _

/-- Each segment runs at least `minIterations` iterations. -/
theorem minIterations_le_gap {n segs c : Nat} (hs : segs ≤ (n - 1 - firstIter) / minIterations)
    (hc : c < segs) : minIterations ≤ bound n segs (c + 1) - bound n segs c := by
  have hpos : 0 < segs := by omega
  have h8 : segs * minIterations ≤ n - 1 - firstIter :=
    (Nat.le_div_iff_mul_le (by decide)).mp hs
  have key : c * (n - 1 - firstIter) / segs + minIterations ≤
      (c + 1) * (n - 1 - firstIter) / segs := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_mul_le_self (c * (n - 1 - firstIter)) segs
    rw [Nat.mul_comm] at h8
    omega
  unfold bound
  omega

/-- What `qualifies` tests. -/
theorem qualifies_eq_true {p : Prediction A} {n nf0 heap0 segs maxCells : Nat} :
    qualifies p n nf0 heap0 segs maxCells = true ↔
      2 ≤ segs ∧ Reserved p n nf0 ∧ p.dnf = heap0 ∧ reach p n < maxCells := by
  simp only [qualifies, Reserved, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq, and_assoc]

namespace Prediction

theorem start_fp_mono (p : Prediction A) {k k' : Nat} (h : k ≤ k') :
    (p.start k).fp ≤ (p.start k').fp :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 2)) _

theorem start_nextFree_mono (p : Prediction A) {k k' : Nat} (h : k ≤ k') :
    (p.start k).nextFree ≤ (p.start k').nextFree :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 2)) _

/-- Iteration `k + 1` starts a stride after iteration `k`. -/
theorem start_fp_succ (p : Prediction A) {k : Nat} (hk : 2 ≤ k) :
    (p.start (k + 1)).fp = (p.start k).fp + p.stride := by
  simp only [start, show k + 1 - 2 = k - 2 + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- Every predicted frame up to iteration `n` lies below `nf0`. -/
theorem start_fp_le {p : Prediction A} {n nf0 k : Nat} (hres : Reserved p n nf0) (hn : 3 ≤ n)
    (hk : k ≤ n) : (p.start k).fp ≤ nf0 := by
  have h := p.start_fp_mono hk
  have hn' : (p.start n).fp = p.at2.fp + (n - 3 + 1) * p.stride := by
    simp only [start, show n - 2 = n - 3 + 1 by omega]
  unfold Reserved at hres
  omega

/-- Every predicted heap starts at or above `nf0`. -/
theorem le_start_nextFree {p : Prediction A} {nf0 : Nat} (hnf : nf0 ≤ p.at2.nextFree) (k : Nat) :
    nf0 ≤ (p.start k).nextFree :=
  Nat.le_trans hnf (Nat.le_add_right _ _)

/-- The next segment's first frame, up to iteration `n-1`'s, lies below `nf0`. -/
theorem start_fp_add_stride_le {p : Prediction A} {n nf0 k : Nat} (hres : Reserved p n nf0)
    (hk2 : 2 ≤ k) (hk : k + 1 ≤ n) : (p.start k).fp + p.stride ≤ nf0 := by
  rw [← p.start_fp_succ hk2]
  exact start_fp_le hres (by omega) hk

/-- Every predicted heap up to iteration `n-1`'s lies below `reach`. -/
theorem start_nextFree_le_reach (p : Prediction A) {n k : Nat} (hk : k + 1 ≤ n) :
    (p.start k).nextFree ≤ reach p n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- **The segments' own cells are disjoint**: iterations `a..b` and `c..d`, with `b ≤ c` and
`c ≤ d ≤ n`, own no common cell, as every frame lies below `nf0`, the heap's start when the loop
started, and every heap above. -/
theorem owns_disjoint {p : Prediction A} {n nf0 a b c d x : Nat} (hres : Reserved p n nf0)
    (hnf : nf0 ≤ p.at2.nextFree) (hn : 3 ≤ n) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ n)
    (h1 : p.Owns a b x) (h2 : p.Owns c d x) : False := by
  have fb := p.start_fp_mono hbc
  have nb := p.start_nextFree_mono hbc
  have fbn := start_fp_le hres hn (by omega : b ≤ n)
  have fdn := start_fp_le hres hn hd
  have na := le_start_nextFree hnf a
  have nc := le_start_nextFree hnf c
  unfold Owns at h1 h2
  omega

/-- A seed at offset `o` of segment `a..b`'s first frame, at or above `low`, is the segment's
own: `dispatch` writes it in place (`segments.rs:305`). -/
theorem seed_owned (p : Prediction A) {a b o : Nat} (ha : 2 ≤ a) (hab : a < b) (ho : o < p.stride)
    (hlow : low ≤ (p.start a).fp + o) : p.Owns a b ((p.start a).fp + o) := by
  have h := p.start_fp_mono (Nat.succ_le_of_lt hab)
  rw [p.start_fp_succ ha] at h
  unfold Owns
  omega

/-- The next segment's first frame, which the segment ending at `b` reaches through its overlay,
is owned by the next segment, which runs `b..b'`. -/
theorem next_owned (p : Prediction A) {b b' x : Nat} (hb : 2 ≤ b) (hbb : b < b')
    (h : p.InNext b x) : p.Owns b b' x := by
  have h' := p.start_fp_mono (Nat.succ_le_of_lt hbb)
  rw [p.start_fp_succ hb] at h'
  unfold InNext at h
  unfold Owns
  omega

end Prediction

end

end ProverAsm.Model.Segments
