module

public import ProverAsm.Model.Whir.Induce.Sparse
public import ProverAsm.Model.Whir.Induce.Steps

/-!
# A window of the sparse induction

`transposeWindow_getD`: on a window of `2^lw` positions at `offset = w·2^lw` holding the nonzeros
`S`, `transpose_window` leaves the values of step `lw`, `partialT S lw (offset + x)` at `x`. The
scatter gives step `0` (`scatter_getD`); a sparse step butterflies the blocks of the nonzeros'
local positions, sorted and deduplicated, so each once (`nodup_dedupSorted`), and the blocks it
skips hold no nonzero; a dense step butterflies every block.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt

/-! ## `Vec::dedup` on a sorted list -/

theorem mem_dedupSorted : ∀ (l : List Nat) (x : Nat), x ∈ dedupSorted l ↔ x ∈ l
  | [], _ => by simp [dedupSorted]
  | [a], _ => by simp [dedupSorted]
  | a :: b :: l, x => by
    rw [dedupSorted]
    split
    · rename_i h; subst h
      rw [mem_dedupSorted (a :: l)]; simp
    · rw [List.mem_cons, mem_dedupSorted (b :: l)]; simp

theorem pairwise_dedupSorted : ∀ (l : List Nat), l.Pairwise (· ≤ ·) → (dedupSorted l).Pairwise (· < ·)
  | [], _ => by simp [dedupSorted]
  | [a], _ => by simp [dedupSorted]
  | a :: b :: l, h => by
    rw [dedupSorted]
    have hbl : (b :: l).Pairwise (· ≤ ·) := (List.pairwise_cons.mp h).2
    split
    · exact pairwise_dedupSorted (b :: l) hbl
    · rename_i hab
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, pairwise_dedupSorted (b :: l) hbl⟩
      have hab' : a ≤ b := (List.pairwise_cons.mp h).1 b (List.mem_cons_self ..)
      rcases List.mem_cons.mp ((mem_dedupSorted _ y).mp hy) with rfl | hy'
      · omega
      · have := (List.pairwise_cons.mp hbl).1 y hy'
        omega

/-- The blocks of a sparse step are distinct. -/
theorem nodup_dedupSorted (l : List Nat) : (dedupSorted l.mergeSort).Nodup := by
  have hs : (l.mergeSort).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat ↦ decide (a ≤ b))
      (fun a b c h1 h2 ↦ by simp at *; omega) (fun a b ↦ by simp; omega) l
    simpa using this
  exact (pairwise_dedupSorted _ hs).imp (fun h ↦ Nat.ne_of_lt h)

theorem mem_dedupSorted_mergeSort (l : List Nat) (x : Nat) : x ∈ dedupSorted l.mergeSort ↔ x ∈ l := by
  rw [mem_dedupSorted, List.mem_mergeSort]

/-! ## The window's invariant -/

/-- A window at `offset` of `2^lw` positions holds the values of step `s`. -/
def WinInv (S : List (Nat × E)) (lw offset s : Nat) (data : Array E) : Prop :=
  data.size = 2 ^ lw ∧ ∀ x < 2 ^ lw, data.getD x 0 = partialT S s (offset + x)

/-- The scatter: entry `x` gains the values of the nonzeros at local position `x`. -/
theorem scatter_getD (offset : Nat) : ∀ (S : List (Nat × E)) (d : Array E) (x : Nat),
    (∀ pv ∈ S, pv.1 - offset < d.size) →
    (S.foldl (fun d pv ↦ d.set! (pv.1 - offset) (d.getD (pv.1 - offset) 0 + pv.2)) d).getD x 0 =
      d.getD x 0 + (S.map fun pv ↦ if pv.1 - offset = x then pv.2 else 0).sum
  | [], d, x, _ => by simp
  | pv :: S, d, x, hS => by
    rw [List.foldl_cons, scatter_getD offset S _ x (fun pv' h ↦ by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hS pv' (List.mem_cons_of_mem _ h)),
      getD_setBang_E, List.map_cons, List.sum_cons]
    have hp := hS pv (List.mem_cons_self ..)
    by_cases hx : pv.1 - offset = x
    · subst hx; rw [ite_of_pos ⟨rfl, hp⟩, ite_of_pos rfl]; ring
    · rw [ite_of_neg (fun h ↦ hx h.1), ite_of_neg hx, zero_add]

/-- `(W·P + y) / P = W + y / P`. -/
theorem aligned_div (W P y : Nat) (hP : 0 < P) : (W * P + y) / P = W + y / P := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hP, Nat.add_comm]

theorem two_pow_split (s lw : Nat) (hs : s < lw) : 2 ^ lw = 2 ^ (lw - (s + 1)) * 2 ^ (s + 1) := by
  rw [← pow_add]; congr 1; omega

/-- **One step of a window**: the butterflies of the blocks `bs`, which include every block of
`2^(s+1)` local positions holding a nonzero, each with its block's twiddle, take a window from
step `s` to step `s + 1`. -/
theorem winInv_layer (S : List (Nat × E)) (lw W s : Nat) (hs : s < lw) (hlw : lw < 64)
    (hS : ∀ pv ∈ S, W * 2 ^ lw ≤ pv.1 ∧ pv.1 < W * 2 ^ lw + 2 ^ lw) (data : Array E)
    (hinv : WinInv S lw (W * 2 ^ lw) s data) (bs : List Nat) (hnd : bs.Nodup)
    (hbs : ∀ b ∈ bs, b < 2 ^ (lw - (s + 1)))
    (hcover : ∀ pv ∈ S, (pv.1 - W * 2 ^ lw) >>> (s + 1) ∈ bs) (tw : Nat → K)
    (htw : ∀ b ∈ bs, tw b = hatAt s ((W * 2 ^ (lw - (s + 1)) + b) * 2 ^ (s + 1))) :
    WinInv S lw (W * 2 ^ lw) (s + 1)
      (bs.foldl (fun d b ↦ transposeButterflyExt (tw b) d (b * (2 * 2 ^ s)) (2 ^ s)) data) := by
  have hP : 0 < 2 ^ (s + 1) := Nat.two_pow_pos _
  have h2 : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ, Nat.mul_comm]
  have hwin : 2 ^ lw = 2 ^ (lw - (s + 1)) * 2 ^ (s + 1) := two_pow_split s lw hs
  have hoff : W * 2 ^ lw = W * 2 ^ (lw - (s + 1)) * 2 ^ (s + 1) := by rw [hwin, Nat.mul_assoc]
  obtain ⟨hsize, hval⟩ := hinv
  refine ⟨by rw [size_foldl_E _ (fun d b ↦ size_transposeButterflyExt _ _ _ _), hsize], fun x hx ↦ ?_⟩
  have hlt : ∀ x, x / (2 * 2 ^ s) ∈ bs → x < 2 ^ lw := fun x hx' ↦ by
    rw [h2] at hx'
    have hx2 : x / 2 ^ (s + 1) + 1 ≤ 2 ^ (lw - (s + 1)) := hbs _ hx'
    rw [hwin]
    calc x < (x / 2 ^ (s + 1) + 1) * 2 ^ (s + 1) := by
          rw [Nat.succ_mul]; have := Nat.lt_div_mul_add (a := x) hP; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hx2
  have hlayer := layer_partialT S s (by omega) (2 ^ s) (Nat.two_pow_pos s) (fun x ↦ W * 2 ^ lw + x)
    (fun b ↦ W * 2 ^ (lw - (s + 1)) + b) tw bs data hnd
    (fun b hb ↦ by
      rw [h2, hsize, hwin]
      exact Nat.mul_le_mul_right _ (hbs b hb))
    htw
    (fun b hb u hu ↦ ⟨u, hu, by rw [h2, hoff]; ring, by rw [h2, hoff, pow_succ]; ring⟩)
    (fun x hx' ↦ hval x (hlt x hx')) x
  rw [hlayer]
  split
  · rfl
  · rename_i hn
    rw [hval x hx]
    have hU : (W * 2 ^ lw + x) % 2 ^ (s + 1) < 2 ^ (s + 1) := Nat.mod_lt _ hP
    have hBU : (W * 2 ^ lw + x) / 2 ^ (s + 1) * 2 ^ (s + 1) + (W * 2 ^ lw + x) % 2 ^ (s + 1) =
        W * 2 ^ lw + x := Nat.div_add_mod' _ _
    have hz := partialT_block_zero S s ((W * 2 ^ lw + x) / 2 ^ (s + 1)) _ hU (fun qw hqw he ↦ by
      apply hn
      rw [Nat.shiftRight_eq_div_pow] at he
      obtain ⟨h1, h3⟩ := hS qw hqw
      have e1 : qw.1 / 2 ^ (s + 1) = W * 2 ^ (lw - (s + 1)) + (qw.1 - W * 2 ^ lw) / 2 ^ (s + 1) := by
        rw [← aligned_div _ _ _ hP, ← hoff]; congr 1; omega
      have e2 : (W * 2 ^ lw + x) / 2 ^ (s + 1) = W * 2 ^ (lw - (s + 1)) + x / 2 ^ (s + 1) := by
        rw [← aligned_div _ _ _ hP, ← hoff]
      rw [e1, e2] at he
      have := hcover qw hqw
      rw [Nat.shiftRight_eq_div_pow] at this
      rw [h2, show x / 2 ^ (s + 1) = (qw.1 - W * 2 ^ lw) / 2 ^ (s + 1) by omega]
      exact this)
    rw [hBU] at hz
    rw [hz.1, hz.2]

/-! ## The window's steps -/

/-- The twiddle of block `b` of step `s` of window `W`: `Ŵ_s` at the block's first position. -/
theorem twiddle_window (logD lw W s b : Nat) (hD : logD ≤ 63) (hs : s < lw) (hlw : lw ≤ logD)
    (hW : (W + 1) * 2 ^ lw ≤ 2 ^ logD) (hb : b < 2 ^ (lw - (s + 1))) :
    (AdditiveNtt.standard logD).twiddle (logD - 1 - s) (W * 2 ^ (lw - (s + 1)) + b) =
      hatAt s ((W * 2 ^ (lw - (s + 1)) + b) * 2 ^ (s + 1)) := by
  have hblk : W * 2 ^ (lw - (s + 1)) + b < 2 ^ (logD - 1 - s) := by
    have h1 : 2 ^ lw = 2 ^ (lw - (s + 1)) * 2 ^ (s + 1) := two_pow_split s lw hs
    have h2 : 2 ^ logD = 2 ^ (logD - 1 - s) * 2 ^ (s + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, h2, ← Nat.mul_assoc] at hW
    have := Nat.le_of_mul_le_mul_right hW (Nat.two_pow_pos _)
    rw [Nat.succ_mul] at this
    omega
  rw [twiddle_eq logD (logD - 1 - s) _ hD (by omega) hblk, show logD - (logD - 1 - s) - 1 = s by omega]

/-- The context of a window: the domain of `2^logD` positions, the window `W` of `2^lw`. -/
structure WinCtx (logD lw W : Nat) : Prop where
  hD : logD ≤ 63
  hlw : lw ≤ logD
  hW : (W + 1) * 2 ^ lw ≤ 2 ^ logD

theorem windowSparse_spec (S : List (Nat × E)) (logD lw W : Nat) (ctx : WinCtx logD lw W)
    (hS : ∀ pv ∈ S, W * 2 ^ lw ≤ pv.1 ∧ pv.1 < W * 2 ^ lw + 2 ^ lw) :
    ∀ fuel s data, s ≤ lw → WinInv S lw (W * 2 ^ lw) s data →
      (windowSparse (AdditiveNtt.standard logD) (S.map fun pv ↦ pv.1 - W * 2 ^ lw) (W * 2 ^ lw) logD lw
        fuel s data).2 ≤ lw ∧
      WinInv S lw (W * 2 ^ lw) (windowSparse (AdditiveNtt.standard logD)
        (S.map fun pv ↦ pv.1 - W * 2 ^ lw) (W * 2 ^ lw) logD lw fuel s data).2
        (windowSparse (AdditiveNtt.standard logD) (S.map fun pv ↦ pv.1 - W * 2 ^ lw) (W * 2 ^ lw) logD lw
          fuel s data).1
  | 0, s, data, hs, h => by simp only [windowSparse]; exact ⟨hs, h⟩
  | fuel + 1, s, data, hs, h => by
    simp only [windowSparse]
    split
    · rename_i hslw
      split
      · exact ⟨hs, h⟩
      · set blocks := dedupSorted (((S.map fun pv ↦ pv.1 - W * 2 ^ lw).map (· >>> (s + 1))).mergeSort)
        have hfun : (fun d b ↦ transposeButterflyExt ((AdditiveNtt.standard logD).twiddle (logD - 1 - s)
            ((W * 2 ^ lw) >>> (s + 1) + b)) d (2 * b * 2 ^ s) (2 ^ s)) =
            (fun d b ↦ transposeButterflyExt ((AdditiveNtt.standard logD).twiddle (logD - 1 - s)
            (W * 2 ^ (lw - (s + 1)) + b)) d (b * (2 * 2 ^ s)) (2 ^ s)) := by
          funext d b
          rw [show 2 * b * 2 ^ s = b * (2 * 2 ^ s) by ring, Nat.shiftRight_eq_div_pow,
            two_pow_split s lw hslw, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        rw [hfun]
        have hmem : ∀ b, b ∈ blocks ↔ ∃ pv ∈ S, (pv.1 - W * 2 ^ lw) >>> (s + 1) = b := by
          intro b
          rw [mem_dedupSorted_mergeSort, List.map_map]
          simp [Function.comp_def]
        have hbs : ∀ b ∈ blocks, b < 2 ^ (lw - (s + 1)) := fun b hb ↦ by
          obtain ⟨pv, hpv, rfl⟩ := (hmem b).mp hb
          have := hS pv hpv
          rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
            ← two_pow_split s lw hslw]
          omega
        exact windowSparse_spec S logD lw W ctx hS fuel (s + 1) _ hslw
          (winInv_layer S lw W s hslw (by have := ctx.hD; have := ctx.hlw; omega) hS data h blocks
            (nodup_dedupSorted _) hbs (fun pv hpv ↦ (hmem _).mpr ⟨pv, hpv, rfl⟩) _
            (fun b hb ↦ twiddle_window logD lw W s b ctx.hD hslw ctx.hlw ctx.hW (hbs b hb)))
    · exact ⟨hs, h⟩

theorem windowDense_spec (S : List (Nat × E)) (logD lw W : Nat) (ctx : WinCtx logD lw W)
    (hS : ∀ pv ∈ S, W * 2 ^ lw ≤ pv.1 ∧ pv.1 < W * 2 ^ lw + 2 ^ lw) (s : Nat) (hs : s ≤ lw)
    (data : Array E) (h : WinInv S lw (W * 2 ^ lw) s data) :
    WinInv S lw (W * 2 ^ lw) lw (windowDense (AdditiveNtt.standard logD) (W * 2 ^ lw) logD lw s data) := by
  suffices ∀ n, n ≤ lw - s → WinInv S lw (W * 2 ^ lw) (s + n)
      ((List.range n).foldl (fun data i ↦
        let layer := logD - 1 - (s + i)
        let blockSize := 2 ^ (logD - layer)
        (List.range (data.size / blockSize)).foldl (fun data b ↦
          transposeButterflyExt ((AdditiveNtt.standard logD).twiddle layer (W * 2 ^ lw / blockSize + b)) data
            (b * blockSize) (blockSize / 2)) data) data) by
    have := this (lw - s) le_rfl
    rwa [show s + (lw - s) = lw by omega] at this
  intro n
  induction n with
  | zero => intro _; exact h
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hi := ih (by omega)
    generalize (List.range n).foldl _ data = D at hi ⊢
    have ht : s + n < lw := by omega
    have hbs : 2 ^ (logD - (logD - 1 - (s + n))) = 2 * 2 ^ (s + n) := by
      rw [show logD - (logD - 1 - (s + n)) = s + n + 1 by have := ctx.hlw; omega, pow_succ, Nat.mul_comm]
    simp only [hbs]
    have hsplit := two_pow_split (s + n) lw ht
    have hoff : W * 2 ^ lw / (2 * 2 ^ (s + n)) = W * 2 ^ (lw - (s + n + 1)) := by
      rw [hsplit, ← Nat.mul_assoc, show 2 * 2 ^ (s + n) = 2 ^ (s + n + 1) by rw [pow_succ, Nat.mul_comm],
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have hcnt : D.size / (2 * 2 ^ (s + n)) = 2 ^ (lw - (s + n + 1)) := by
      rw [hi.1, hsplit, show 2 * 2 ^ (s + n) = 2 ^ (s + n + 1) by rw [pow_succ, Nat.mul_comm],
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [hoff, hcnt, show 2 * 2 ^ (s + n) / 2 = 2 ^ (s + n) by omega, ← Nat.add_assoc]
    exact winInv_layer S lw W (s + n) ht (by have := ctx.hD; have := ctx.hlw; omega) hS D hi _
      List.nodup_range (fun b hb ↦ List.mem_range.mp hb)
      (fun pv hpv ↦ by
        have := hS pv hpv
        rw [List.mem_range, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
          ← hsplit]
        omega) _
      (fun b hb ↦ twiddle_window logD lw W (s + n) b ctx.hD ht ctx.hlw ctx.hW (List.mem_range.mp hb))

/-- **`transpose_window` gives step `lw`**: on the zeroed window `W` of `2^lw` positions holding
the nonzeros `S`, entry `x` is `partialT S lw (W·2^lw + x)`. -/
theorem transposeWindow_spec (S : List (Nat × E)) (logD lw W : Nat) (ctx : WinCtx logD lw W)
    (hS : ∀ pv ∈ S, W * 2 ^ lw ≤ pv.1 ∧ pv.1 < W * 2 ^ lw + 2 ^ lw) :
    WinInv S lw (W * 2 ^ lw) lw
      (transposeWindow (AdditiveNtt.standard logD) S (Array.replicate (2 ^ lw) 0) (W * 2 ^ lw) logD) := by
  have hscat : WinInv S lw (W * 2 ^ lw) 0
      (S.foldl (fun d pv ↦ d.set! (pv.1 - W * 2 ^ lw) (d.getD (pv.1 - W * 2 ^ lw) 0 + pv.2))
        (Array.replicate (2 ^ lw) 0)) := by
    refine ⟨by rw [size_foldl_E _ (fun d pv ↦ by simp [Array.set!_eq_setIfInBounds]) _ _, Array.size_replicate],
      fun x hx ↦ ?_⟩
    rw [scatter_getD _ S _ x (fun pv hpv ↦ by have := hS pv hpv; simp; omega), partialT]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hx, ite_true, Option.getD_some,
      zero_add]
    congr 1
    apply List.map_congr_left
    intro pv hpv
    have := hS pv hpv
    by_cases he : pv.1 = W * 2 ^ lw + x
    · rw [ite_of_pos (by omega), termT_zero, ite_of_pos he]
    · rw [ite_of_neg (by omega), termT_zero, ite_of_neg he]
  simp only [transposeWindow, Array.size_replicate, Nat.log2_two_pow]
  have hsp := windowSparse_spec S logD lw W ctx hS lw 0 _ (Nat.zero_le _) hscat
  exact windowDense_spec S logD lw W ctx hS _ hsp.1 _ hsp.2

end ProverAsm.Model.Whir.Induce

end
