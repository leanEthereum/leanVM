module

public import ProverAsm.Model.Whir.StackOpen.ProjectSweep
public import ProverAsm.Model.Whir.StackOpen.Transpose
public import ProverAsm.Model.Whir.StackOpen.LiftEq

/-!
# A range's row

`feedFinish_spec`: the row `finish` returns after the sweeps over the blocks `start..start+len` of
a lane is, per term `t`, `Σ_x word_x·K_t(start·2^lowVars + x)` over the range's words. `finish`
adds into the row a sum per claim and `192` per ring (`finish_row`). A claim's (`claimPart_eq`) is
`Σ_h γ_c(h)·Q(h)` over its range, which holds every block where `γ_c` is nonzero, `Q(h)` the dot of
block `h` with the claim's table (`PatI`). A ring's `σ` after `flush` is
`Σ_x bit_i(word_x)·e(x)` (`RingI`, `flush_sigmas`), and `transposeSHat_sum` turns it into the
ring's terms (`ringPart_eq`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- **What a range's projection computes**: the row `finish` returns after the sweeps over the
blocks `start..start+len` of a lane, whose words are `words`, is `Σ_x word_x·K_t(start·2^lowVars + x)`
at term `t`. -/
def FeedFinishSpec (T : Terms) : Prop :=
  ∀ (start len : Nat), start + len ≤ T.nBlocks → ∀ (words : Array K),
    words.size = len * 2 ^ T.lowVars → ∀ (repeats : Array Bool),
    RepOk T words (fun h ↦ repeats.getD h false) len →
    (((Projection.new T start len).feed T words repeats).finish T
        (Array.replicate T.nTerms 0)).size = T.nTerms ∧
    ∀ t < T.nTerms, (((Projection.new T start len).feed T words repeats).finish T
        (Array.replicate T.nTerms 0)).getD t 0 =
      sumRange (len * 2 ^ T.lowVars) fun x ↦
        ofK (words.getD x 0) * T.kernel t (start * 2 ^ T.lowVars + x)

/-! ## Adding into a row -/

/-- A loop whose step adds `d a j` into entry `j` of the row. -/
theorem foldl_add_row {α : Type} (L : List α) (g : Array E → α → Array E) (d : α → Nat → E)
    (hg : ∀ row a, (g row a).size = row.size ∧
      ∀ j < row.size, (g row a).getD j 0 = row.getD j 0 + d a j)
    (row : Array E) :
    (L.foldl g row).size = row.size ∧
      ∀ j < row.size, (L.foldl g row).getD j 0 = row.getD j 0 + (L.map fun a ↦ d a j).sum := by
  induction L generalizing row with
  | nil => exact ⟨rfl, fun j _ ↦ by simp⟩
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := hg row a
    obtain ⟨i1, i2⟩ := ih (g row a)
    refine ⟨by rw [List.foldl_cons, i1, h1], fun j hj ↦ ?_⟩
    rw [List.foldl_cons, i2 j (by rw [h1]; exact hj), h2 j hj, List.map_cons, List.sum_cons,
      add_assoc]

/-- `foldl_add_row` from a row that is already a sum. -/
theorem foldl_add_row' {α : Type} (L : List α) (g : Array E → α → Array E) (d : α → Nat → E)
    (hg : ∀ row a, (g row a).size = row.size ∧
      ∀ j < row.size, (g row a).getD j 0 = row.getD j 0 + d a j)
    (row row0 : Array E) (D : Nat → E)
    (h0 : row.size = row0.size ∧ ∀ j < row0.size, row.getD j 0 = row0.getD j 0 + D j) :
    (L.foldl g row).size = row0.size ∧ ∀ j < row0.size,
      (L.foldl g row).getD j 0 = row0.getD j 0 + D j + (L.map fun a ↦ d a j).sum := by
  obtain ⟨i1, i2⟩ := foldl_add_row L g d hg row
  refine ⟨i1.trans h0.1, fun j hj ↦ ?_⟩
  rw [i2 j (by rw [h0.1]; exact hj), h0.2 j hj]

theorem modify_add_row (row : Array E) (i : Nat) (v : E) :
    (row.modify i (· + v)).size = row.size ∧
      ∀ j < row.size, (row.modify i (· + v)).getD j 0 = row.getD j 0 + if i = j then v else 0 := by
  refine ⟨Array.size_modify .., fun j hj ↦ ?_⟩
  rw [getD_modify']
  by_cases h : i = j
  · subst h; simp [hj]
  · simp [h]

theorem ite_modify_row (b : Prop) [Decidable b] (row : Array E) (i : Nat) (v : E) :
    (if b then row.modify i (· + v) else row).size = row.size ∧
      ∀ j < row.size, (if b then row.modify i (· + v) else row).getD j 0 =
        row.getD j 0 + if i = j then (if b then v else 0) else 0 := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte]; exact modify_add_row row i v
  · simp [hb]

/-! ## `finish` -/

/-- Claim `c`'s sum, of pattern `p`, in `finish`. -/
def claimPart (T : Terms) (P : Projection) (p c : Nat) : E :=
  let rc := T.ranges.getD c (0, 0)
  let lo := max rc.1 P.start
  let hi := min rc.2 (P.start + P.len)
  if lo < hi then
    rangeSum ((T.gamma.extract (c * T.nBlocks) ((c + 1) * T.nBlocks)).extract lo hi)
      (P.q.extract (p * P.len + (lo - P.start)) (p * P.len + (hi - P.start)))
  else 0

/-- Ring `k`'s term `w` in `finish`. -/
def ringPart (P : Projection) (k w : Nat) : E :=
  ofK ((transposeSHat (P.sigmas.extract (k * rows) ((k + 1) * rows))).getD w 0)

/-- **`finish`** adds into each entry of the row the claims' sums and the rings' terms there. -/
theorem finish_row (T : Terms) (P : Projection) (row : Array E) :
    (P.finish T row).size = row.size ∧ ∀ j < row.size, (P.finish T row).getD j 0 =
      row.getD j 0 + (T.patterns.zipIdx.map fun pp ↦ (pp.1.claims.map fun c ↦
          if c = j then claimPart T P.flush pp.2 c else 0).sum).sum +
        (T.rings.zipIdx.map fun rk ↦ ((List.range degreeE).map fun w ↦
          if rk.1.first + w = j then ringPart P.flush rk.2 w else 0).sum).sum := by
  unfold Projection.finish
  dsimp only
  refine foldl_add_row' _ _ _ (fun row rk ↦ ?_) _ _ _ (foldl_add_row _ _ _ (fun row pp ↦ ?_) row)
  · obtain ⟨ring, k⟩ := rk
    exact foldl_add_row (List.range degreeE) _
      (fun w j ↦ if ring.first + w = j then ringPart P.flush k w else 0)
      (fun row w ↦ by exact modify_add_row row _ _) row
  · obtain ⟨pattern, p⟩ := pp
    exact foldl_add_row pattern.claims _
      (fun c j ↦ if c = j then claimPart T P.flush p c else 0)
      (fun row c ↦ by exact ite_modify_row _ row _ _) row

/-! ## Sums -/

theorem foldl_range'_add (f : Nat → E) : ∀ (n s : Nat) (a : E),
    (List.range' s n).foldl (fun acc i ↦ acc + f i) a = a + ∑ i ∈ Finset.range n, f (s + i)
  | 0, _, _ => by simp
  | n + 1, s, a => by
    rw [List.range'_succ, List.foldl_cons, foldl_range'_add f n (s + 1), Finset.sum_range_succ',
      Nat.add_zero, add_assoc, add_comm (f s)]
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]

/-- `rangeSum` is the sum over the claim's blocks. -/
theorem rangeSum_eq (gamma q : Array E) :
    rangeSum gamma q = ∑ i ∈ Finset.range gamma.size, gamma.getD i 0 * q.getD i 0 := by
  unfold rangeSum
  dsimp only
  rw [foldl_range'_add, sumRange_eq_sum]
  simp only [sumRange_eq_sum]
  rw [← sum_range_blocks (fun i ↦ gamma.getD i 0 * q.getD i 0) 8 (gamma.size / 8),
    ← Finset.sum_range_add, Nat.add_sub_cancel' (Nat.mul_div_le _ _)]

theorem sum_ite_perm (L : List Nat) (n : Nat) (hL : L.Perm (List.range n)) (f : Nat → E) (j : Nat) :
    (L.map fun c ↦ if c = j then f c else 0).sum = if j < n then f j else 0 := by
  rw [(hL.map _).sum_eq, list_sum_range, Finset.sum_ite_eq']
  simp

theorem sum_zipIdx_snd {α : Type} (L : List α) (G : Nat → E) :
    (L.zipIdx.map fun a ↦ G a.2).sum = ∑ k ∈ Finset.range L.length, G k := by
  rw [show (L.zipIdx.map fun a ↦ G a.2) = (L.zipIdx.map Prod.snd).map G from (List.map_map ..).symm,
    List.zipIdx_map_snd, ← List.range_eq_range',
    list_sum_range]

theorem sum_zipIdx_fst {α : Type} (L : List α) (G : α → E) :
    (L.zipIdx.map fun a ↦ G a.1).sum = (L.map G).sum := by
  rw [show (L.zipIdx.map fun a ↦ G a.1) = (L.zipIdx.map Prod.fst).map G from (List.map_map ..).symm,
    List.zipIdx_map_fst]

theorem sum_range_blocks' (f : Nat → E) (m n : Nat) :
    ∑ t ∈ Finset.range (n * m), f t = ∑ i ∈ Finset.range n, ∑ w ∈ Finset.range m, f (m * i + w) := by
  rw [Nat.mul_comm]; exact sum_range_blocks f m n

/-! ## Blocks -/

section Range

variable (T : Terms) (words : Array K) (start len : Nat)

theorem blk_spec (hw : words.size = len * 2 ^ T.lowVars) (h : Nat) (hh : h < len) :
    (blk T words h).size = 2 ^ T.lowVars ∧
      ∀ x < 2 ^ T.lowVars, (blk T words h).getD x 0 = words.getD (h * 2 ^ T.lowVars + x) 0 := by
  have hle : (h + 1) * 2 ^ T.lowVars ≤ words.size := by
    rw [hw]; exact Nat.mul_le_mul_right _ hh
  rw [Nat.succ_mul] at hle
  refine ⟨by simp only [blk, blockOf, Array.size_extract, Nat.succ_mul, Nat.min_eq_left hle,
    Nat.add_sub_cancel_left], fun x hx ↦ ?_⟩
  simp only [blk, blockOf, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Nat.succ_mul,
    Nat.min_eq_left hle, Nat.add_sub_cancel_left, hx, ↓reduceIte]

/-- Claim `c`'s part of the range's row: `Σ_h γ_c(h)·(block h · π_c)`. -/
def claimTarget (c : Nat) : E :=
  ∑ h ∈ Finset.range len, T.gammaAt c (start + h) * lowDot (T.lowOf c) (blk T words h)

theorem claimTarget_eq (hw : words.size = len * 2 ^ T.lowVars) (c : Nat) (hc : c < T.ranges.length) :
    sumRange (len * 2 ^ T.lowVars) (fun x ↦
        ofK (words.getD x 0) * T.kernel c (start * 2 ^ T.lowVars + x)) =
      claimTarget T words start len c := by
  have hB : 0 < 2 ^ T.lowVars := Nat.two_pow_pos _
  rw [sumRange_eq_sum, Nat.mul_comm, sum_range_blocks, claimTarget]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' := Finset.mem_range.1 hh
  obtain ⟨hsz, hget⟩ := blk_spec T words len hw h hh'
  rw [lowDot, hsz, sumRange_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_range.1 hx
  have hy : start * 2 ^ T.lowVars + (2 ^ T.lowVars * h + x) = x + (start + h) * 2 ^ T.lowVars := by
    rw [Nat.add_mul]; ring
  rw [kernel_claim T c _ hc, hy, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx',
    Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hx', Nat.zero_add, hget x hx',
    Nat.mul_comm (2 ^ T.lowVars) h]
  ring

/-! ## A claim's sum -/

theorem gamma_window (c lo hi : Nat) (hhi : hi ≤ T.nBlocks) (i : Nat) (hi' : i < hi - lo) :
    ((T.gamma.extract (c * T.nBlocks) ((c + 1) * T.nBlocks)).extract lo hi).getD i 0 =
      T.gammaAt c (lo + i) := by
  rw [getD_extract, getD_extract, Terms.gammaAt]
  simp only [Array.size_extract, Nat.succ_mul]
  have hz : ∀ n, T.gamma.size ≤ n → T.gamma.getD n 0 = 0 := by
    intro n hn; simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hn]
  split_ifs with h1 h2
  · rfl
  · rw [hz]; omega
  · rw [hz]; omega

/-- **Claim `c`'s sum** in `finish` is its part of the range's row. -/
theorem claimPart_eq (hT : SweepOk T) (hrange : start + len ≤ T.nBlocks) (P : Projection)
    (hS : Shape T P start len) (p : Nat) (hp : p < T.patterns.length)
    (hI : PatI T words P p len) (c : Nat) (hcp : c ∈ (patAt T p).claims)
    (hc : c < T.ranges.length) :
    claimPart T P.flush p c = claimTarget T words start len c := by
  obtain ⟨hs, hl, hq, -⟩ := flush_fields P
  have hpm : patAt T p ∈ T.patterns := getD_mem _ _ hp
  set F := fun h ↦ T.gammaAt c (start + h) * lowDot (T.lowOf c) (blk T words h) with hFdef
  -- the blocks where `γ_c` is nonzero
  have hin : ∀ h < len, T.gammaAt c (start + h) ≠ 0 →
      (T.ranges.getD c (0, 0)).1 ≤ start + h ∧ start + h < (T.ranges.getD c (0, 0)).2 :=
    fun h hh hne ↦ hT.range c hc (start + h) (by omega) hne
  have hF : ∀ h < len, T.gammaAt c (start + h) *
      (if h < len ∧ (patAt T p).active.getD (start + h) false = true then
        lowDot (patAt T p).low (blk T words h) else 0) = F h := by
    intro h hh
    by_cases hg : T.gammaAt c (start + h) = 0
    · simp [hFdef, hg]
    · rw [ite_eq_left ⟨hh, hT.active _ hpm c hcp (start + h) (by omega) hg⟩, hT.low _ hpm c hcp]
  have hIq : ∀ h < len, P.q.getD (p * len + h) 0 =
      if h < len ∧ (patAt T p).active.getD (start + h) false = true then
        lowDot (patAt T p).low (blk T words h) else 0 := by
    intro h hh
    have := hI.q h (by rw [hS.hlen]; exact hh)
    rwa [hS.hlen, hS.hstart] at this
  unfold claimPart
  simp only [hs, hl, hq, hS.hstart, hS.hlen]
  rw [claimTarget]
  set lo := max (T.ranges.getD c (0, 0)).1 start with hlo
  set hi := min (T.ranges.getD c (0, 0)).2 (start + len) with hhi
  clear_value lo hi
  split
  · rename_i hlh
    rw [rangeSum_eq]
    have hgsz : ((T.gamma.extract (c * T.nBlocks) ((c + 1) * T.nBlocks)).extract lo hi).size ≤
        hi - lo := by simp only [Array.size_extract]; omega
    rw [Finset.sum_subset (Finset.range_subset_range.2 hgsz) (fun i hi1 hi2 ↦ by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using hi2)]; simp)]
    have hqsz : P.q.size = len * T.patterns.length := hS.q
    have hlen : len = (lo - start) + (hi - lo) + (start + len - hi) := by omega
    have hsplit : ∑ h ∈ Finset.range ((lo - start) + (hi - lo) + (start + len - hi)), F h =
        ∑ i ∈ Finset.range (hi - lo), F (lo - start + i) := by
      rw [Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_eq_zero (s := Finset.range (lo - start)) (fun h hh ↦ ?_),
        Finset.sum_eq_zero (s := Finset.range (start + len - hi)) (fun h hh ↦ ?_), zero_add, add_zero]
      · have hh' := Finset.mem_range.1 hh
        by_contra hne
        have hg : T.gammaAt c (start + (lo - start + (hi - lo) + h)) ≠ 0 := fun hg ↦
          hne (by rw [hFdef]; dsimp only; rw [hg, zero_mul])
        have := hin (lo - start + (hi - lo) + h) (by omega) hg
        omega
      · have hh' := Finset.mem_range.1 hh
        by_contra hne
        have hg : T.gammaAt c (start + h) ≠ 0 := fun hg ↦ hne (by rw [hFdef]; dsimp only; rw [hg, zero_mul])
        have := hin h (by omega) hg
        omega
    rw [← hlen] at hsplit
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro i hi1
    have hi1' := Finset.mem_range.1 hi1
    rw [gamma_window T c lo hi (by omega) i hi1', getD_extract, ite_eq_left (by
        rw [hqsz]
        have : (p + 1) * len ≤ T.patterns.length * len := Nat.mul_le_mul_right _ hp
        rw [Nat.succ_mul] at this; rw [Nat.mul_comm len]; omega),
      Nat.add_assoc, hIq _ (by omega),
      show lo + i = start + (lo - start + i) by omega]
    exact hF _ (by omega)
  · rename_i hlh
    refine (Finset.sum_eq_zero fun h hh ↦ ?_).symm
    have hh' := Finset.mem_range.1 hh
    by_cases hg : T.gammaAt c (start + h) = 0
    · rw [hg, zero_mul]
    · have := hin h hh' hg; omega

/-! ## A ring's terms -/

/-- **Ring `i`'s term `w`** in `finish` is its kernel's sum over the range. -/
theorem ringPart_eq (hw : words.size = len * 2 ^ T.lowVars) (P : Projection)
    (hS : Shape T P start len) (i : Nat) (hi : i < T.rings.length) (hI : RingI T words P i len)
    (w : Nat) (hwd : w < degreeE) :
    ringPart P.flush i w = sumRange (len * 2 ^ T.lowVars) fun x ↦
      ofK (words.getD x 0) * T.kernel (T.ranges.length + (degreeE * i + w)) (start * 2 ^ T.lowVars + x) := by
  have hB : 0 < 2 ^ T.lowVars := Nat.two_pow_pos _
  obtain ⟨e, he⟩ : ∃ e : Nat → E, e = fun x ↦ (ringAt' T i).fold.getD (x % 2 ^ T.lowVars) 0 *
      (ringAt' T i).eHi.getD (start + x / 2 ^ T.lowVars) 0 := ⟨_, rfl⟩
  have hsz : P.flush.sigmas.size = rows * T.rings.length := by
    rw [(flush_fields P).2.2.2.2.1, hS.sigmas]
  have hlt : (i + 1) * rows ≤ rows * T.rings.length := by
    rw [Nat.mul_comm rows]; exact Nat.mul_le_mul_right _ hi
  have hQs : ∀ r < rows, P.flush.sigmas.getD (i * rows + r) 0 = ∑ h ∈ Finset.range len,
      (ringAt' T i).eHi.getD (start + h) 0 * (rowFold (ringAt' T i).fold (blk T words h)).getD r 0 := by
    intro r hr
    rw [flush_sigmas P T.rings.length hS.sigmas hS.folds i r hi hr, hI.sum r hr, hS.hstart]
  rw [ringPart]
  generalize P.flush = Q at hsz hQs ⊢
  have hsig : Q.sigmas.extract (i * rows) ((i + 1) * rows) = Array.ofFn (n := rows) fun r ↦
      ∑ x ∈ Finset.range (len * 2 ^ T.lowVars),
        if (words.getD x 0).lane.toNat.testBit r.val then e x else 0 := by
    apply Array.ext
    · rw [Array.size_extract, Array.size_ofFn, hsz, Nat.min_eq_left hlt, Nat.succ_mul,
        Nat.add_sub_cancel_left]
    intro r h1 h2
    have hr : r < rows := by rw [Array.size_ofFn] at h2; exact h2
    rw [Array.getElem_extract, Array.getElem_ofFn]
    have hb : i * rows + r < Q.sigmas.size := by
      rw [hsz]; rw [Nat.succ_mul] at hlt; omega
    have hget : Q.sigmas[i * rows + r]'hb = Q.sigmas.getD (i * rows + r) 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some]
    rw [hget, hQs r hr, sum_range_blocks']
    apply Finset.sum_congr rfl
    intro h hh
    have hh' := Finset.mem_range.1 hh
    obtain ⟨hbs, hbg⟩ := blk_spec T words len hw h hh'
    rw [rowFold, getD_ofFn _ _ _ hr, hbs, sumRange_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_range.1 hx
    have hm : (2 ^ T.lowVars * h + x) % 2 ^ T.lowVars = x := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx'
    have hd : (2 ^ T.lowVars * h + x) / 2 ^ T.lowVars = h := by
      rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hx', Nat.add_zero]
    simp only [hbg x hx', he, hm, hd, Nat.mul_comm h (2 ^ T.lowVars)]
    split <;> simp [mul_comm]
  rw [hsig, transposeSHat_sum _ _ e w hwd, sumRange_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hring : ringAt' T i = T.rings[i] := by simp [ringAt', List.getD_eq_getElem?_getD, hi]
  have hy : start * 2 ^ T.lowVars + x = x + start * 2 ^ T.lowVars := by ring
  rw [kernel_ring T i w _ hi hwd, he, hring, hy, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ hB, Nat.add_comm (x / _)]

end Range

/-! ## The range's row -/

/-- **A range's row**: `finish` after the sweeps over the blocks `start..start+len` gives, at term
`t`, `Σ_x word_x·K_t(start·2^lowVars + x)`. -/
theorem feedFinish_spec (T : Terms) (hT : SweepOk T) : FeedFinishSpec T := by
  intro start len hrange words hw repeats hrep
  obtain ⟨hS, hP, hR⟩ := feed_spec T words start len repeats hw hrep
  generalize (Projection.new T start len).feed T words repeats = P at hS hP hR ⊢
  obtain ⟨hsz, hget⟩ := finish_row T P (Array.replicate T.nTerms 0)
  rw [Array.size_replicate] at hsz hget
  refine ⟨hsz, fun t ht ↦ ?_⟩
  rw [hget t ht]
  have h0 : (Array.replicate T.nTerms (0 : E)).getD t 0 = 0 := by
    simp [Array.getD_eq_getD_getElem?, ht]
  -- the claims' sums
  have hC : (T.patterns.zipIdx.map fun pp ↦ (pp.1.claims.map fun c ↦
      if c = t then claimPart T P.flush pp.2 c else 0).sum).sum =
      if t < T.ranges.length then claimTarget T words start len t else 0 := by
    rw [List.map_congr_left (g := fun pp ↦ (pp.1.claims.map fun c ↦
        if c = t then claimTarget T words start len c else 0).sum) (fun pp hpp ↦ ?_),
      sum_zipIdx_fst T.patterns (fun pat : Pattern ↦ (pat.claims.map fun c ↦
        if c = t then claimTarget T words start len c else 0).sum),
      ← sum_flatMap_claims, sum_ite_perm _ _ hT.perm]
    obtain ⟨pat, p⟩ := pp
    obtain ⟨hp, hpat⟩ := List.mem_zipIdx' hpp
    have hpat' : pat = patAt T p := by rw [hpat]; simp [patAt, List.getD_eq_getElem?_getD, hp]
    subst hpat'
    refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
    have hcn : c < T.ranges.length := List.mem_range.1 (hT.perm.subset
      (List.mem_flatMap.2 ⟨_, getD_mem _ _ hp, hc⟩))
    rw [claimPart_eq T words start len hT hrange P hS p hp (hP p hp) c hc hcn]
  -- the rings' terms
  have hR' : (T.rings.zipIdx.map fun rk ↦ ((List.range degreeE).map fun w ↦
      if rk.1.first + w = t then ringPart P.flush rk.2 w else 0).sum).sum =
      ∑ k ∈ Finset.range T.rings.length, ∑ w ∈ Finset.range degreeE,
        if T.ranges.length + degreeE * k + w = t then ringPart P.flush k w else 0 := by
    rw [List.map_congr_left (g := fun rk ↦ ∑ w ∈ Finset.range degreeE,
        if T.ranges.length + degreeE * rk.2 + w = t then ringPart P.flush rk.2 w else 0)
        (fun rk hrk ↦ ?_), sum_zipIdx_snd T.rings (fun k ↦ ∑ w ∈ Finset.range degreeE,
        if T.ranges.length + degreeE * k + w = t then ringPart P.flush k w else 0)]
    obtain ⟨ring, k⟩ := rk
    obtain ⟨hk, hring⟩ := List.mem_zipIdx' hrk
    have hf : ring.first = T.ranges.length + degreeE * k := by
      rw [hring, ← hT.first k hk]; simp [List.getD_eq_getElem?_getD, hk]
    simp only [hf]
    rw [list_sum_range]
  rw [h0, zero_add, hC, hR']
  by_cases htc : t < T.ranges.length
  · rw [ite_eq_left htc, Finset.sum_eq_zero (fun k _ ↦ Finset.sum_eq_zero fun w _ ↦ by
      rw [ite_eq_right (by omega)]), add_zero, claimTarget_eq T words start len hw t htc]
  · have hnT : T.nTerms = T.ranges.length + degreeE * T.rings.length := rfl
    obtain ⟨i, w, hi, hwd, rfl⟩ : ∃ i w, i < T.rings.length ∧ w < degreeE ∧
        t = T.ranges.length + (degreeE * i + w) :=
      ⟨(t - T.ranges.length) / degreeE, (t - T.ranges.length) % degreeE, by
        rw [Nat.div_lt_iff_lt_mul (by unfold degreeE; omega)]; rw [hnT] at ht
        rw [Nat.mul_comm] at ht; omega, Nat.mod_lt _ (by unfold degreeE; omega), by
        rw [Nat.div_add_mod]; omega⟩
    rw [ite_eq_right htc, zero_add, Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun w' hw' ↦ by
        have := Finset.mem_range.1 hw'
        rw [ite_eq_right]
        intro hc
        rcases Nat.lt_or_gt_of_ne hk with hl | hl
        · have : degreeE * (k + 1) ≤ degreeE * i := Nat.mul_le_mul_left _ hl
          rw [Nat.mul_succ] at this; omega
        · have : degreeE * (i + 1) ≤ degreeE * k := Nat.mul_le_mul_left _ hl
          rw [Nat.mul_succ] at this; omega)
        (fun h ↦ absurd (Finset.mem_range.2 hi) h),
      Finset.sum_eq_single w (fun w' _ hw' ↦ by rw [ite_eq_right (by omega)])
        (fun h ↦ absurd (Finset.mem_range.2 hwd) h),
      ite_eq_left (by omega)]
    exact ringPart_eq T words start len hw P hS i hi (hR i hi) w hwd

end ProverAsm.Model.Whir.StackOpen

end
