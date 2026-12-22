module

public import ProverAsm.Model.RingSwitch.Map
public import ProverAsm.Model.RingSwitch.EqSplit

/-!
# The ring weight's values, as the Rust fills them

`RingWeight::fold` and `RingFold::add_chunk` (`crates/prover/pcs/src/ring_switch.rs`), which the
opening's lift (`stack_open/basis.rs`, `Terms::lift`) calls on each block: `out[j] +=
Φ'(eq(point, start + j))`, `Φ'` the `F_2`-linear map of the weights. The equality table is
factored (`build_eq_split_ext`); `add_chunk` walks the output in runs of one `e_hi`
(`addChunkLoop`), and `fold_products` folds each run's products `e_lo[j]·e_hi` through the
weights 64 rows at a time (`BLOCK`), the first 128 bits of a row by the first 128 weights and the
last 64 by the rest (`BitFold::fold_block_pair`, `foldRow`).

`addChunk_eq` proves the values the specification's: with the coordinate weights scaled by `λ`,
entry `j` gains `λ·Φ(eq(point, start + j))`, entry `start + j` of `addClaim`'s ring values
`(eqTable point).map (ringPhi f g)` times `λ`.
-/

@[expose] public section

namespace ProverAsm.Model.RingSwitch

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover Finset

/-- `BLOCK`: the rows a bit fold takes per call. -/
def block : Nat := 64

/-- `RingFold`: the equality table's two factors and the weights of a product's first 128 bits and
of its last 64. -/
structure RingFold where
  eqLo : Array E
  eqHi : Array E
  head : Array E
  tail : Array E

/-- `RingWeight::fold`: the factored equality table and the weights split at bit 128. -/
def RingWeight.fold (weights : Array E) (point : List E) : RingFold :=
  ⟨(buildEqSplitExt point).1, (buildEqSplitExt point).2, weights.extract 0 128,
    weights.extract 128 192⟩

/-- `BitFold::fold_block_pair` on one row (the bit fold's contract): the head weights of the set
bits of the row's first two limbs, plus the tail weights of those of its last. -/
def foldRow (head tail : Array E) (row : E) : E :=
  (∑ l : Fin 2, ∑ i : Fin 64, if bitE row (Fin.castLE (by omega) l) i then
    head.getD (l * 64 + i) 0 else 0) +
  ∑ i : Fin 64, if bitE row 2 i then tail.getD i 0 else 0

/-- `fold_products(e_lo, e_hi, out)` on `out[done..done + len]` and `e_lo = eq_lo[lo..lo + len]`:
for each chunk of `BLOCK` rows, `out[j] += fold(e_lo[j]·e_hi)`. -/
def foldProducts (rf : RingFold) (lo : Nat) (eHi : E) (len done : Nat) (out : Array E) :
    Array E :=
  (List.range ((len + block - 1) / block)).foldl (fun out c ↦
    (List.range (min block (len - block * c))).foldl (fun out k ↦
      out.modify (done + (block * c + k))
        (· + foldRow rf.head rf.tail (rf.eqLo.getD (lo + (block * c + k)) 0 * eHi))) out) out

/-- `add_chunk`'s loop, from `done`, at most `fuel` runs: each run the entries to the end of the
current block of `eq_lo` or of `out`, with that block's `e_hi`. -/
def addChunkLoop (rf : RingFold) (start : Nat) : Nat → Nat → Array E → Array E
  | 0, _, out => out
  | fuel + 1, done, out =>
    if done < out.size then
      let index := start + done
      let lo := index % rf.eqLo.size
      let len := min (rf.eqLo.size - lo) (out.size - done)
      addChunkLoop rf start fuel (done + len)
        (foldProducts rf lo (rf.eqHi.getD (index / rf.eqLo.size) 0) len done out)
    else out

/-- `RingFold::add_chunk(start, out)`: `out[j] += Φ'(eq(point, start + j))`. -/
def addChunk (rf : RingFold) (start : Nat) (out : Array E) : Array E :=
  addChunkLoop rf start out.size 0 out

theorem ite_of_pos {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_neg {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

/-! ## A row's fold -/

theorem getD_extract (w : Array E) {a b k : Nat} (hk : k < b - a) (hb : b ≤ w.size) :
    (w.extract a b).getD k 0 = w.getD (a + k) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  simp [show k < min b w.size - a by omega]

/-- **The row's fold is `RingWeight::apply`** of the 192 weights. -/
theorem foldRow_eq (w : Array E) (hw : w.size = 192) (row : E) :
    foldRow (w.extract 0 128) (w.extract 128 192) row = RingWeight.apply w row := by
  rw [RingWeight.apply_eq_sum, Fin.sum_univ_three, foldRow, Fin.sum_univ_two]
  have hh : ∀ (l : Fin 2) (i : Fin 64), (w.extract 0 128).getD (l * 64 + i) 0 =
      w.getD (l * 64 + i) 0 := fun l i ↦ by
    rw [getD_extract w (by omega) (by omega), zero_add]
  have ht : ∀ i : Fin 64, (w.extract 128 192).getD i 0 = w.getD (2 * 64 + i) 0 := fun i ↦
    getD_extract w (by omega) (by omega)
  simp only [hh, ht]
  rfl

/-! ## `fold_products` -/

theorem getD_modify (a : Array E) (i w : Nat) (f : E → E) (hw : w < a.size) :
    (a.modify i f).getD w 0 = if i = w then f (a.getD w 0) else a.getD w 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
    Array.getElem?_eq_getElem hw]
  split <;> rfl

/-- Adding `F j` at `done + j` for each `j < len`, in order. -/
theorem getD_foldl_add (F : Nat → E) (done : Nat) :
    ∀ (len : Nat) (out : Array E),
      ((List.range len).foldl (fun out j ↦ out.modify (done + j) (· + F j)) out).size = out.size ∧
      ∀ w < out.size,
        ((List.range len).foldl (fun out j ↦ out.modify (done + j) (· + F j)) out).getD w 0 =
          out.getD w 0 + if done ≤ w ∧ w < done + len then F (w - done) else 0
  | 0, out => ⟨rfl, fun w _ ↦ by simp⟩
  | len + 1, out => by
    obtain ⟨hs, hv⟩ := getD_foldl_add F done len out
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_modify, hs], fun w hw ↦ ?_⟩
    rw [getD_modify _ _ _ _ (by rw [hs]; exact hw), hv w hw]
    by_cases hd : done + len = w
    · subst hd
      rw [ite_of_pos rfl, ite_of_neg (by omega), ite_of_pos (by omega), Nat.add_sub_cancel_left,
        add_zero]
    · rw [ite_of_neg hd]
      congr 2
      exact propext (by omega)

/-- `fold_products`'s chunks visit `0, 1, …, len - 1` in order. -/
theorem chunks_eq_range (len : Nat) :
    ∀ m : Nat, (List.range m).flatMap (fun c ↦
      (List.range (min block (len - block * c))).map (block * c + ·)) =
      List.range (min len (block * m))
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, chunks_eq_range len m, List.flatMap_singleton,
      ← List.range'_eq_map_range, List.range_eq_range', List.range_eq_range']
    by_cases h : block * m < len
    · rw [show min len (block * m) = block * m by omega,
        show List.range' (block * m) (min block (len - block * m)) =
          List.range' (0 + block * m) (min block (len - block * m)) by rw [Nat.zero_add],
        List.range'_append_1]
      congr 1
      unfold block at *
      omega
    · rw [show min block (len - block * m) = 0 by omega, List.range'_zero, List.append_nil]
      congr 1
      unfold block at *
      omega

/-- **`fold_products`** adds `fold(eq_lo[lo + j]·e_hi)` at `done + j` for each `j < len`. -/
theorem foldProducts_eq (rf : RingFold) (lo : Nat) (eHi : E) (len done : Nat) (out : Array E) :
    foldProducts rf lo eHi len done out =
      (List.range len).foldl (fun out j ↦ out.modify (done + j)
        (· + foldRow rf.head rf.tail (rf.eqLo.getD (lo + j) 0 * eHi))) out := by
  have h := chunks_eq_range len ((len + block - 1) / block)
  rw [show min len (block * ((len + block - 1) / block)) = len by unfold block; omega] at h
  rw [← h, List.foldl_flatMap]
  simp only [List.foldl_map]
  rfl

/-! ## `add_chunk` -/

/-- A run inside one block of `eq_lo`: the index's place in its block and its block. -/
theorem mod_div_add {x t B : Nat} (hB : 0 < B) (ht : x % B + t < B) :
    (x + t) % B = x % B + t ∧ (x + t) / B = x / B := by
  have hx := Nat.div_add_mod x B
  have he : x + t = (x % B + t) + B * (x / B) := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt ht, zero_add]
  exact ⟨rfl, rfl⟩

theorem size_addChunkLoop (rf : RingFold) (start : Nat) :
    ∀ (fuel done : Nat) (out : Array E), (addChunkLoop rf start fuel done out).size = out.size
  | 0, _, _ => rfl
  | fuel + 1, done, out => by
    unfold addChunkLoop
    split
    · rw [size_addChunkLoop rf start fuel, foldProducts_eq]
      exact (getD_foldl_add _ _ _ _).1
    · rfl

/-- `add_chunk`'s loop adds `fold(eq_lo[(start + j) mod B]·eq_hi[(start + j) / B])` at every
`j ≥ done`. -/
theorem getD_addChunkLoop (rf : RingFold) (start : Nat) (hB : 0 < rf.eqLo.size) :
    ∀ (fuel done : Nat) (out : Array E), out.size - done ≤ fuel →
      ∀ k < out.size, (addChunkLoop rf start fuel done out).getD k 0 =
        out.getD k 0 + if done ≤ k then
          foldRow rf.head rf.tail (rf.eqLo.getD ((start + k) % rf.eqLo.size) 0 *
            rf.eqHi.getD ((start + k) / rf.eqLo.size) 0) else 0
  | 0, done, out, hf, k, hk => by
    rw [ite_of_neg (by omega), add_zero]
    rfl
  | fuel + 1, done, out, hf, k, hk => by
    rw [addChunkLoop]
    by_cases hd : done < out.size
    · rw [ite_of_pos hd]
      dsimp only
      have hlo : (start + done) % rf.eqLo.size < rf.eqLo.size := Nat.mod_lt _ hB
      generalize hlen : min (rf.eqLo.size - (start + done) % rf.eqLo.size) (out.size - done) = len
      generalize hl : (start + done) % rf.eqLo.size = lo at hlo hlen
      rw [foldProducts_eq]
      obtain ⟨hs, hv⟩ := getD_foldl_add (fun j ↦ foldRow rf.head rf.tail
        (rf.eqLo.getD (lo + j) 0 * rf.eqHi.getD ((start + done) / rf.eqLo.size) 0)) done len out
      rw [getD_addChunkLoop rf start hB fuel (done + len) _ (by rw [hs]; omega) k
        (by rw [hs]; exact hk), hv k hk, add_assoc]
      congr 1
      by_cases h1 : done + len ≤ k
      · rw [ite_of_neg (by omega), zero_add, ite_of_pos h1, ite_of_pos (by omega)]
      · rw [ite_of_neg h1, add_zero]
        by_cases h2 : done ≤ k
        · obtain ⟨hm, hq⟩ := mod_div_add (x := start + done) (t := k - done) hB (by omega)
          rw [ite_of_pos ⟨h2, by omega⟩, ite_of_pos h2, ← hl, ← hm, ← hq,
            show start + done + (k - done) = start + k by omega]
        · rw [ite_of_neg (by omega), ite_of_neg h2]
    · rw [ite_of_neg hd, ite_of_neg (by omega), add_zero]

/-! ## The values -/

/-- **`add_chunk` adds `λ·Φ(eq(point, start + j))`**, entry `start + j` of the ring claim's values
`(eqTable point).map (ringPhi f g)` (`addClaim`) times `λ`, for the coordinate weights scaled by
`λ` and an output inside the table. -/
theorem addChunk_eq (lam : E) (challenges point : List E) (start : Nat) (out : Array E)
    (hfit : start + out.size ≤ 2 ^ point.length) {k : Nat} (hk : k < out.size) :
    (addChunk (RingWeight.fold ((buildCoordinateWeights challenges).map (lam * ·)) point) start
        out).getD k 0 =
      out.getD k 0 + lam * ((eqTable point).map
        (ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth))).getD (start + k) 0 := by
  have hB : 0 < (buildEqSplitExt point).1.size := by
    rw [buildEqSplitExt]; dsimp only; rw [size_eqTable]; exact Nat.two_pow_pos _
  have hsz : ((buildCoordinateWeights challenges).map (lam * ·)).size = 192 := by
    simp [buildCoordinateWeights]
  unfold addChunk
  rw [getD_addChunkLoop _ start hB out.size 0 out (by omega) k hk, ite_of_pos (Nat.zero_le k)]
  simp only [RingWeight.fold]
  rw [foldRow_eq _ hsz, RingWeight.apply_scaled, ← buildEqSplitExt_getD point (by omega)]
  have hy : start + k < (eqTable point).size := by rw [size_eqTable]; omega
  simp [Array.getD, hy]

end ProverAsm.Model.RingSwitch

end
