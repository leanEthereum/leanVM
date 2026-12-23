module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Model.Merkle.Ood.Commit
public import ProverAsm.Contract.Commit.Merkle

/-!
# The rows `transform` hands the Merkle sink are the model's

`transform` hands the sink block `β` of `2^b` rows as `blockRows` (the codeword `codewordAt` of the lanes
`laneMsg`, row by row, `rw` words a row); the Merkle model absorbs block `β` as `commitRows` of the codeword
`encodeBuf` (`keepRows`). `rowsOf_blockRows`: the rows of `8 · rw` bytes of the first are the second, the two
codewords agreeing (`codewordAt_encodeBuf`: the same transform of the same lanes, `laneMsg` and `laneMessage`).
-/

namespace ProverAsm.Commit.X64.Keep

open LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle ProverAsm.Model.Ntt

@[expose] public section

/-- Row `i` of `n` rows of `M` elements each, laid out one after the other. -/
theorem take_drop_flatMap_range {α : Type} (g : Nat → List α) (M : Nat) (hg : ∀ i, (g i).length = M) :
    ∀ n i, i < n → (((List.range n).flatMap g).drop (i * M)).take M = g i := by
  have hlen : ∀ n, ((List.range n).flatMap g).length = n * M := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hg, Nat.succ_mul]
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i n with h | h
    · rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.mul_le_mul_right _ h.le),
        List.take_append_of_le_length (by
          rw [List.length_drop, hlen]
          have : (i + 1) * M ≤ n * M := Nat.mul_le_mul_right _ h
          rw [Nat.succ_mul] at this; omega)]
      exact ih i h
    · obtain rfl : i = n := by omega
      rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero, List.drop_of_length_le (by rw [hlen]),
        List.nil_append, List.flatMap_singleton, List.take_of_length_le (by rw [hg])]

/-- The `rw` words of a block's row `r`, in `blockRows`' order. -/
theorem blockRows_flatten (N start rw b : Nat) (lane : Nat → Array K) (f : Nat) :
    blockRows N start rw b lane f =
      (List.range (2 ^ b)).flatMap fun r ↦ (List.range rw).map fun l ↦ codewordAt N start lane (f + r) l := by
  rcases Nat.eq_zero_or_pos rw with rfl | hrw
  · simp [blockRows]
  refine List.ext_getElem (by
    rw [blockRows, List.length_map, List.length_range, List.length_flatMap]
    simp [List.sum_replicate, Nat.mul_comm]) fun n h1 h2 ↦ ?_
  simp only [blockRows, List.length_map, List.length_range] at h1
  simp only [blockRows, List.getElem_map, List.getElem_range]
  have hq : n / rw < 2 ^ b := (Nat.div_lt_iff_lt_mul hrw).mpr h1
  have key := take_drop_flatMap_range (fun r ↦ (List.range rw).map fun l ↦ codewordAt N start lane (f + r) l) rw
    (by simp) (2 ^ b) (n / rw) hq
  have hmod : n % rw < rw := Nat.mod_lt _ hrw
  have hdiv : n / rw * rw + n % rw = n := Nat.div_add_mod' n rw
  have := congrArg (fun l ↦ l[n % rw]?) key
  simp only [List.getElem?_take, hmod, ↓reduceIte, List.getElem?_drop, hdiv, List.getElem?_map,
    List.getElem?_range hmod, Option.map_some] at this
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at this
  exact this.symm

/-- **The rows of a block `transform` hands the sink**: `rowsOf` of `blockRows` splits it into its `2^b` rows of
`8 · rw` bytes, row `r` the bytes of its `rw` words. -/
theorem rowsOf_blockRows (N start rw b : Nat) (hrw : 0 < rw) (lane : Nat → Array K) (f : Nat) :
    rowsOf (8 * rw) (blockRows N start rw b lane f) =
      (List.range (2 ^ b)).map fun r ↦
        ((List.range rw).map fun l ↦ codewordAt N start lane (f + r) l).flatMap K.toBytes := by
  have hK : ∀ x : K, x.toBytes.length = 8 := fun x ↦ by
    simpa using ProverAsm.Contract.Commit.length_flatMap_toBytes [x]
  have hrow : ∀ r, (((List.range rw).map fun l ↦ codewordAt N start lane (f + r) l).flatMap K.toBytes).length =
      8 * rw := fun r ↦ by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]; simp
  have hb : (blockRows N start rw b lane f).flatMap K.toBytes = (List.range (2 ^ b)).flatMap fun r ↦
      ((List.range rw).map fun l ↦ codewordAt N start lane (f + r) l).flatMap K.toBytes := by
    rw [blockRows_flatten, List.flatMap_assoc]
  unfold rowsOf
  simp only
  rw [hb]
  have hl : ((List.range (2 ^ b)).flatMap fun r ↦
      ((List.range rw).map fun l ↦ codewordAt N start lane (f + r) l).flatMap K.toBytes).length = 2 ^ b * (8 * rw) := by
    rw [List.length_flatMap]; simp [hrow, List.sum_replicate]
  rw [hl, Nat.mul_div_cancel _ (by omega)]
  exact List.map_congr_left fun r hr ↦
    take_drop_flatMap_range _ (8 * rw) hrow (2 ^ b) r (List.mem_range.mp hr)

/-- **The two codewords agree**: `codewordAt` of the lanes `laneMsg` is `encodeBuf` of the lanes `laneMessage` of
the same message, on the `2^(κ + R)` rows. -/
theorem codewordAt_encodeBuf (msg : List K) (κ R nLanes rw : Nat) (hN : κ + R ≤ 63) {p l : Nat}
    (hp : p < 2 ^ (κ + R)) :
    codewordAt (κ + R) R (laneMsg msg nLanes rw (2 ^ κ)) p l =
      encodeBuf (AdditiveNtt.standard (κ + R)) msg.toArray nLanes rw κ R p l := by
  have hc := transformFrom_col κ R hN (laneMessage msg.toArray nLanes rw κ) l
  have hval : encodeBuf (AdditiveNtt.standard (κ + R)) msg.toArray nLanes rw κ R p l =
      (col (κ + R) (encodeBuf (AdditiveNtt.standard (κ + R)) msg.toArray nLanes rw κ R) l).getD p 0 := by
    simp [col, Array.getD_eq_getD_getElem?, hp]
  rw [hval, encodeBuf, hc, codewordAt, Nat.add_sub_cancel]
  congr 2
  refine Array.ext (by simp [laneMsg, laneMessage]) fun v h1 h2 ↦ ?_
  simp [laneMsg, laneMessage, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- **`transform`'s block `β` is the model's**: the rows of `8 · rw` bytes of `blockRows` from row `β · 2^b` are
`commitRows` of `encodeBuf`, block `β`, when the block lies in the `2^(κ + R)` rows. -/
theorem rowsOf_blockRows_commit (msg : List K) (κ R nLanes rw b β : Nat) (hN : κ + R ≤ 63) (hrw : 0 < rw)
    (hβ : (β + 1) * 2 ^ b ≤ 2 ^ (κ + R)) :
    rowsOf (8 * rw) (blockRows (κ + R) R rw b (laneMsg msg nLanes rw (2 ^ κ)) (β * 2 ^ b)) =
      commitRows (encodeBuf (AdditiveNtt.standard (κ + R)) msg.toArray nLanes rw κ R) rw b β := by
  rw [rowsOf_blockRows _ _ _ _ hrw, commitRows]
  refine List.map_congr_left fun r hr ↦ ?_
  have hr' := List.mem_range.mp hr
  congr 1
  refine List.map_congr_left fun l _ ↦ codewordAt_encodeBuf msg κ R nLanes rw hN ?_
  rw [Nat.succ_mul] at hβ
  omega

end

end ProverAsm.Commit.X64.Keep
