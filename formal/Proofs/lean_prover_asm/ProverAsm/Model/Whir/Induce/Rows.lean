module

public import ProverAsm.Model.Whir.Induce.Plan

/-!
# Pass 2 on a tile of rows

A tile holds strip `c` of the `2^k` rows (windows) of replica `rep`: entry `x` is column
`c·2^sl + x mod 2^sl` of row `x / 2^sl`, the position `tilePos` of the domain. `transposeRows_spec`:
the steps of a replica's plan take the tile from step `lw` to step `lw + k`; a step `j` pairs rows
`2^j` apart, the positions `2^(lw+j)` apart, and a block it skips holds no nonzero.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt Finset

/-- The position of entry `x` of the tile of strip `c` of replica `rep`. -/
def tilePos (lw k sl rep c x : Nat) : Nat := (rep * 2 ^ k + x / 2 ^ sl) * 2 ^ lw + (c * 2 ^ sl + x % 2 ^ sl)

/-- The tile holds step `lvl`. -/
def TileInv (L : List (Nat × E)) (lw k sl rep c lvl : Nat) (tile : Array E) : Prop :=
  tile.size = 2 ^ k * 2 ^ sl ∧ ∀ x < 2 ^ k * 2 ^ sl, tile.getD x 0 = partialT L lvl (tilePos lw k sl rep c x)

theorem strip_lt (lw sl c x : Nat) (hsl : sl ≤ lw) (hc : c < 2 ^ (lw - sl)) :
    c * 2 ^ sl + x % 2 ^ sl < 2 ^ lw := by
  have := Nat.mod_lt x (Nat.two_pow_pos sl)
  have h := Nat.mul_le_mul_right (2 ^ sl) (show c + 1 ≤ 2 ^ (lw - sl) by omega)
  rw [Nat.succ_mul, ← pow_add, show lw - sl + sl = lw by omega] at h
  omega

theorem tilePos_shift (lw k sl rep c x : Nat) (hsl : sl ≤ lw) (hc : c < 2 ^ (lw - sl)) :
    tilePos lw k sl rep c x >>> lw = rep * 2 ^ k + x / 2 ^ sl := by
  rw [tilePos, Nat.shiftRight_eq_div_pow, aligned_div _ _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (strip_lt lw sl c x hsl hc), Nat.add_zero]

/-- A fold over a block list with its twiddles, as a fold over the blocks. -/
theorem foldl_pairs_eq {α : Type} (f : α → Nat → K → α) (tw : Nat → K) :
    ∀ (pl : List (Nat × K)) (a : α), (∀ bt ∈ pl, bt.2 = tw bt.1) →
      pl.foldl (fun a bt ↦ f a bt.1 bt.2) a = (pl.map Prod.fst).foldl (fun a b ↦ f a b (tw b)) a
  | [], _, _ => rfl
  | bt :: pl, a, h => by
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, h bt (List.mem_cons_self ..),
      foldl_pairs_eq f tw pl _ (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]

/-- **One step of pass 2 on a tile.** -/
theorem rowStep_spec (L : List (Nat × E)) (lw k sl rep c j : Nat) (hsl : sl ≤ lw) (hc : c < 2 ^ (lw - sl))
    (hj : j < k) (hs : lw + j < 64) (pl : List (Nat × K)) (hpl : StepOk L lw k rep j pl) (tile : Array E)
    (h : TileInv L lw k sl rep c (lw + j) tile) :
    TileInv L lw k sl rep c (lw + (j + 1))
      (pl.foldl (fun tile bt ↦ transposeButterflyExt bt.2 tile (bt.1 * (2 * (2 ^ j * 2 ^ sl)))
        (2 ^ j * 2 ^ sl)) tile) := by
  have hk := block_pow k j hj
  have hP : 0 < 2 ^ sl := Nat.two_pow_pos sl
  set tw : Nat → K := fun b ↦ hatAt (lw + j) ((rep * 2 ^ (k - (j + 1)) + b) * 2 ^ (lw + j + 1))
  rw [foldl_pairs_eq (fun tile b t ↦ transposeButterflyExt t tile (b * (2 * (2 ^ j * 2 ^ sl))) (2 ^ j * 2 ^ sl))
    tw pl tile hpl.tw]
  have h2h : 2 * (2 ^ j * 2 ^ sl) = 2 ^ (j + 1) * 2 ^ sl := by rw [pow_succ]; ring
  -- Where the blocks' entries are.
  have hpos : ∀ b u, u < 2 ^ (j + 1) * 2 ^ sl →
      tilePos lw k sl rep c (b * (2 * (2 ^ j * 2 ^ sl)) + u) =
        (rep * 2 ^ (k - (j + 1)) + b) * 2 ^ (lw + j + 1) + tilePos lw 0 sl 0 c u := by
    intro b u hu
    have e1 : (b * (2 * (2 ^ j * 2 ^ sl)) + u) / 2 ^ sl = b * 2 ^ (j + 1) + u / 2 ^ sl := by
      rw [h2h, ← Nat.mul_assoc, aligned_div _ _ _ hP]
    have e2 : (b * (2 * (2 ^ j * 2 ^ sl)) + u) % 2 ^ sl = u % 2 ^ sl := by
      rw [h2h, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    simp only [tilePos, e1, e2, pow_zero, Nat.mul_one, Nat.zero_add]
    rw [hk, show lw + j + 1 = (j + 1) + lw by omega, pow_add]
    ring
  have hU : ∀ u, u < 2 ^ j * 2 ^ sl → tilePos lw 0 sl 0 c u < 2 ^ (lw + j) := by
    intro u hu
    have h1 : u / 2 ^ sl < 2 ^ j := (Nat.div_lt_iff_lt_mul hP).mpr hu
    have h2 := strip_lt lw sl c u hsl hc
    simp only [tilePos, pow_zero, Nat.mul_one, Nat.zero_add]
    have := Nat.mul_le_mul_right (2 ^ lw) (show u / 2 ^ sl + 1 ≤ 2 ^ j by omega)
    rw [Nat.succ_mul, ← pow_add, Nat.add_comm j] at this
    omega
  have hmap : ∀ b ∈ pl.map Prod.fst, BlockMap (tilePos lw k sl rep c) (lw + j) (rep * 2 ^ (k - (j + 1)) + b)
      (b * (2 * (2 ^ j * 2 ^ sl))) (2 ^ j * 2 ^ sl) := by
    intro b _ u hu
    refine ⟨tilePos lw 0 sl 0 c u, hU u hu, hpos b u (by rw [← h2h]; omega), ?_⟩
    rw [Nat.add_assoc, hpos b _ (by rw [← h2h]; omega)]
    have e1 : (2 ^ j * 2 ^ sl + u) / 2 ^ sl = 2 ^ j + u / 2 ^ sl := by
      rw [aligned_div _ _ _ hP]
    have e2 : (2 ^ j * 2 ^ sl + u) % 2 ^ sl = u % 2 ^ sl := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    simp only [tilePos, e1, e2, pow_zero, Nat.mul_one, Nat.zero_add]
    rw [pow_add]
    ring
  obtain ⟨hsize, hval⟩ := h
  have hlayer := layer_partialT L (lw + j) hs (2 ^ j * 2 ^ sl) (Nat.mul_pos (Nat.two_pow_pos _) hP)
    (tilePos lw k sl rep c) (fun b ↦ rep * 2 ^ (k - (j + 1)) + b) tw (pl.map Prod.fst) tile hpl.nodup
    (fun b hb ↦ by
      obtain ⟨bt, hbt, rfl⟩ := List.mem_map.mp hb
      rw [hsize, h2h, hk, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hpl.lt bt hbt)))
    (fun b _ ↦ rfl) hmap
    (fun x hx ↦ by
      obtain ⟨bt, hbt, hb⟩ := List.mem_map.mp hx
      apply hval
      have := hpl.lt bt hbt
      rw [hb, h2h] at this
      have := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.two_pow_pos _) hP)).mp this
      rw [hk]; calc x < _ := this
        _ = _ := by ring)
  refine ⟨by rw [size_foldl_E _ (fun d b ↦ size_transposeButterflyExt _ _ _ _), hsize], fun x hx ↦ ?_⟩
  rw [hlayer x, show lw + (j + 1) = lw + j + 1 by omega]
  split
  · rfl
  · rename_i hn
    rw [hval x hx]
    -- The block of `x` holds no nonzero.
    have hb : x / (2 * (2 ^ j * 2 ^ sl)) < 2 ^ (k - (j + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) hP)), h2h]
      calc x < 2 ^ k * 2 ^ sl := hx
        _ = _ := by rw [hk]; ring
    have hB : tilePos lw k sl rep c x >>> (lw + j + 1) =
        rep * 2 ^ (k - (j + 1)) + x / (2 * (2 ^ j * 2 ^ sl)) := by
      rw [show lw + j + 1 = lw + (j + 1) by omega, Nat.shiftRight_add, tilePos_shift lw k sl rep c x hsl hc,
        rows_shift rep k (j + 1) _ (by omega), Nat.div_div_eq_div_mul, h2h, Nat.mul_comm (2 ^ sl)]
    have hnz : ¬ NZ L (lw + j + 1) (rep * 2 ^ (k - (j + 1)) + x / (2 * (2 ^ j * 2 ^ sl))) :=
      fun hnz ↦ hn (hpl.cover _ hb hnz)
    have hz := partialT_block_zero L (lw + j) (tilePos lw k sl rep c x >>> (lw + j + 1))
      (tilePos lw k sl rep c x % 2 ^ (lw + j + 1)) (Nat.mod_lt _ (Nat.two_pow_pos _))
      (fun qw hqw he ↦ hnz ⟨qw, hqw, by rw [he, hB]⟩)
    rw [Nat.shiftRight_eq_div_pow, Nat.div_add_mod'] at hz
    rw [hz.1, hz.2]

end ProverAsm.Model.Whir.Induce

end
