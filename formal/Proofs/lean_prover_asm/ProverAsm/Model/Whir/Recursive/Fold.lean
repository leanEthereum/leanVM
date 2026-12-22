module

public import ProverAsm.Model.Whir.Recursive.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi

/-!
# The fold rounds' kernels, as the Rust chunks them

The kernels of `crates/prover/pcs/src/whir.rs` that a WHIR level's sumcheck rounds run on the
folded polynomial `f` and the weight `b`, both over `E`:

- `fold_adjacent` (`foldAdjacent`): `out[j] = interp(x[2j], x[2j + 1], r)`, eight outputs at a time
  from sixteen inputs split into their even and odd elements (`deinterleave`, `fold_pairs8_ext`),
  then the remaining pairs one at a time;
- `adjacent_dots` (`adjacentDots`): the round message's two sums `Σ f0·b0` and
  `Σ (f0 + f1)·(b0 + b1)` over the adjacent pairs, sixteen elements at a time (`msg_terms8_ext`),
  then the remaining pairs;
- `round_msg_lsb` (`roundMsgLsb`): `adjacent_dots` over tasks of `ROUND_CHUNK` elements;
- `fold_and_msg_lsb` (`foldAndMsgLsb`): both tables folded and the next message summed in the same
  pass, a task per `ROUND_CHUNK` outputs, in stages of `FOLD_STAGE` outputs;
- `fold_lsb` (`foldLsb`): one table folded, a task per `ROUND_CHUNK` outputs.

The accumulators are `E` values: an `Acc8` holds an unreduced sum of products, combined by XOR, and
`reduce` is linear, so the reduced message is the sum of the reduced products. The tier has no
AVX-512, so an `Acc8` is one sum (`sum::Acc8`) and `msg_terms8_ext` sums its eight products from
zero, in order.

The pool's calls (`parallel::map_reduce` in `round_msg_lsb`, `map_reduce_chunks_mut` in
`accumulate_msg_chunks`, `chunks_mut` in `fold_lsb`) and their sequential paths below
`PAR_THRESHOLD` are the sequential loop over the tasks in order: each task writes its own chunk of
the outputs (disjoint), and the accumulators of the tasks combine by XOR, which is the field's sum,
associative and commutative. That is the pool contract's obligation at each site, not the model's.
`fold_and_msg_lsb` folds an output of at least `STREAM_FOLD_MIN` elements into a stage buffer
on the stack, reads the message from it and copies it out with streaming stores; the values are
the ones the direct path writes, and the model reads them from the output.

`msgSum f b` is the message as one sum over the pairs; `roundMsgLsb_eq`, `foldAndMsgLsb_eq` and
`foldLsb_eq` prove the kernels the specification's `foldPairsA` and that sum, and
`wire_prodRound` the specification's round coefficients (`prodRound`) on the wire that sum.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- `interp(lo, hi, t) = lo + t·(lo + hi)`. -/
def interp (lo hi t : E) : E := lo + t * (lo + hi)

/-- `ROUND_CHUNK`: the elements of a task wherever a round is chunked. -/
def roundChunk : Nat := 2048

/-- `FOLD_STAGE`: the outputs of a stage of `fold_and_msg_lsb`. -/
def foldStage : Nat := 256

/-- `SumcheckMessage`: a round's constant and quadratic coefficients `(u_0, u_2)`. -/
structure SumcheckMessage where
  u0 : E
  u2 : E

/-- The terms of the pair at `o`: `f0·b0` and `(f0 + f1)·(b0 + b1)`. -/
def pairTerms (f b : Array E) (o : Nat) : E × E :=
  let f0 := f.getD o 0
  let f1 := f.getD (o + 1) 0
  let b0 := b.getD o 0
  let b1 := b.getD (o + 1) 0
  (f0 * b0, (f0 + f1) * (b0 + b1))

/-- `deinterleave`: of the sixteen elements from `o`, the eight even ones and the eight odd ones. -/
def deinterleave (x : Array E) (o : Nat) : Array E × Array E :=
  (Array.ofFn (n := 8) fun i ↦ x.getD (o + 2 * i.val) 0,
    Array.ofFn (n := 8) fun i ↦ x.getD (o + 2 * i.val + 1) 0)

/-- `msg_terms8_ext` of `(x0, x1)` against `(y0, y1)`: the eight products `x0·y0`, and the eight
`(x0 + x1)·(y0 + y1)`, each summed from zero in lane order. -/
def msgTerms8 (x y : Array E × Array E) : E × E :=
  ((List.range 8).foldl (fun s j ↦ s + x.1.getD j 0 * y.1.getD j 0) 0,
    (List.range 8).foldl
      (fun s j ↦ s + (x.1.getD j 0 + x.2.getD j 0) * (y.1.getD j 0 + y.2.getD j 0)) 0)

/-- `adjacent_dots` of the slices of `f` and `b` of `len` elements from `off`: the whole sixteens
through `msg_terms8_ext`, then the remaining pairs summed apart and added (a trailing odd element
is no pair). -/
def adjacentDots (f b : Array E) (off len : Nat) : E × E :=
  let u := (List.range (len / 16)).foldl
    (fun u c ↦ u + msgTerms8 (deinterleave f (off + 16 * c)) (deinterleave b (off + 16 * c))) 0
  let r := (List.range (len % 16 / 2)).foldl
    (fun r p ↦ r + pairTerms f b (off + len / 16 * 16 + 2 * p)) 0
  u + r

/-- `round_msg_lsb`: `adjacent_dots` over the tasks of `ROUND_CHUNK` elements, task `c` the
elements from `c·ROUND_CHUNK`, summed in task order. -/
def roundMsgLsb (f b : Array E) : SumcheckMessage :=
  let n := f.size
  let u := (List.range ((n + roundChunk - 1) / roundChunk)).foldl
    (fun u c ↦ u + adjacentDots f b (c * roundChunk) (min roundChunk (n - c * roundChunk))) 0
  ⟨u.1, u.2⟩

/-- `fold_adjacent` of the `2k` elements of `x` from `xo` at `r`: the `k` outputs, output `j` of a
whole eight from `fold_pairs8_ext` of its sixteen inputs' even and odd elements, the rest by
`interp`. -/
def foldAdjacent (x : Array E) (xo k : Nat) (r : E) : Array E :=
  Array.ofFn (n := k) fun j ↦
    if j.val < k / 8 * 8 then
      let eo := deinterleave x (xo + 16 * (j.val / 8))
      let e := eo.1.getD (j.val % 8) 0
      e + r * (e + eo.2.getD (j.val % 8) 0)
    else interp (x.getD (xo + 2 * j.val) 0) (x.getD (xo + 2 * j.val + 1) 0) r

/-- The outputs of a fold of `x` at `r` that tasks of `ROUND_CHUNK` outputs write in stages of
`stage` outputs: output `i` of task `i / ROUND_CHUNK`, of its stage, is that stage's
`fold_adjacent`. -/
def foldStaged (x : Array E) (r : E) (stage : Nat) : Array E :=
  let half := x.size / 2
  Array.ofFn (n := half) fun i ↦
    let base := i.val / roundChunk * roundChunk
    let len := min roundChunk (half - base)
    let s := (i.val - base) / stage * stage
    (foldAdjacent x (2 * (base + s)) (min stage (len - s)) r).getD (i.val - base - s) 0

/-- `fold_and_msg_lsb`: `f` and `b` folded at `r` by tasks of `ROUND_CHUNK` outputs, each in stages
of `FOLD_STAGE` outputs (`foldStaged`), and the next message: each stage's `adjacent_dots` of the
outputs it wrote, summed in stage order within a task and in task order. -/
def foldAndMsgLsb (f b : Array E) (r : E) : Array E × Array E × SumcheckMessage :=
  let half := f.size / 2
  let nf := foldStaged f r foldStage
  let nb := foldStaged b r foldStage
  let task (ci : Nat) : E × E :=
    let base := ci * roundChunk
    let len := min roundChunk (half - base)
    (List.range ((len + foldStage - 1) / foldStage)).foldl (fun acc st ↦
      let s := st * foldStage
      acc + adjacentDots nf nb (base + s) (min foldStage (len - s))) 0
  let u := (List.range ((half + roundChunk - 1) / roundChunk)).foldl (fun u ci ↦ u + task ci) 0
  (nf, nb, ⟨u.1, u.2⟩)

/-- `fold_lsb`: `x` folded at `r`, a task per `ROUND_CHUNK` outputs, each one `fold_adjacent`. -/
def foldLsb (x : Array E) (r : E) : Array E := foldStaged x r roundChunk

/-! ## The kernels are the specification's -/

/-- The message as one sum over the pairs of `f` and `b`. -/
def msgSum (f b : Array E) : SumcheckMessage :=
  let s := ∑ p ∈ Finset.range (f.size / 2), pairTerms f b (2 * p)
  ⟨s.1, s.2⟩

private theorem getD_ofFn {α : Type} {n : Nat} (g : Fin n → α) (i : Nat) (h : i < n) (d : α) :
    (Array.ofFn g).getD i d = g ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- Blocks of `k` consecutive terms summed block by block are their sum. -/
theorem sum_blocks {M : Type} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∀ m, ∑ c ∈ Finset.range m, ∑ j ∈ Finset.range k, g (k * c + j) =
      ∑ p ∈ Finset.range (k * m), g p
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_blocks g k m, Nat.mul_succ, Finset.sum_range_add]

theorem msgTerms8_eq (f b : Array E) (o : Nat) :
    msgTerms8 (deinterleave f o) (deinterleave b o) =
      ∑ j ∈ Finset.range 8, pairTerms f b (o + 2 * j) := by
  have hg : ∀ j ∈ Finset.range 8, ∀ x : Array E,
      (deinterleave x o).1.getD j 0 = x.getD (o + 2 * j) 0 ∧
        (deinterleave x o).2.getD j 0 = x.getD (o + 2 * j + 1) 0 := by
    intro j hj x
    have hj : j < 8 := Finset.mem_range.mp hj
    simp only [deinterleave, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj]
    exact ⟨rfl, rfl⟩
  unfold msgTerms8
  rw [foldl_add, foldl_add, zero_add, zero_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hg j hj f).1, (hg j hj b).1]
    rfl
  · simp only [Prod.snd_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hg j hj f).1, (hg j hj f).2, (hg j hj b).1, (hg j hj b).2]
    rfl

/-- **`adjacent_dots` is the sum of the pairs' terms.** -/
theorem adjacentDots_eq (f b : Array E) (off len : Nat) :
    adjacentDots f b off len = ∑ p ∈ Finset.range (len / 2), pairTerms f b (off + 2 * p) := by
  unfold adjacentDots
  simp only [foldl_add, zero_add, msgTerms8_eq]
  have hsplit : len / 2 = 8 * (len / 16) + len % 16 / 2 := by omega
  rw [hsplit, Finset.sum_range_add, ← sum_blocks (fun p ↦ pairTerms f b (off + 2 * p)) 8]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show off + 16 * c + 2 * j = off + 2 * (8 * c + j) by omega]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show off + len / 16 * 16 + 2 * p = off + 2 * (8 * (len / 16) + p) by omega]

/-- **`round_msg_lsb` is the sum over the pairs.** -/
theorem roundMsgLsb_eq (f b : Array E) : roundMsgLsb f b = msgSum f b := by
  unfold roundMsgLsb msgSum
  simp only [foldl_add, zero_add, adjacentDots_eq]
  have h := sum_windows (fun p ↦ pairTerms f b (2 * p)) roundChunk (by decide) (by decide) f.size 0
  simp only [zero_add] at h
  rw [← h]
  have hs : ∀ c p, c * roundChunk + 2 * p = 2 * (c * (roundChunk / 2) + p) := by
    intro c p; simp only [roundChunk]; omega
  simp only [hs]

/-- Output `j < k` of `fold_adjacent`. -/
theorem foldAdjacent_getD (x : Array E) (xo k : Nat) (r : E) (j : Nat) (hj : j < k) :
    (foldAdjacent x xo k r).getD j 0 = interp (x.getD (xo + 2 * j) 0) (x.getD (xo + 2 * j + 1) 0) r := by
  unfold foldAdjacent
  rw [getD_ofFn _ j hj]
  dsimp only
  split
  · have h8 : j % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [deinterleave, getD_ofFn _ _ h8]
    have h1 : xo + 16 * (j / 8) + 2 * (j % 8) = xo + 2 * j := by omega
    rw [h1]
    rfl
  · rfl

theorem interp_eq (a b r : E) : interp a b r = a * (1 + r) + b * r := by
  unfold interp; ring

/-- Output `i` of the staged fold, for any stage size: the pair `2i` folded. -/
theorem foldStaged_getD (x : Array E) (r : E) (stage : Nat) (hs : 0 < stage) (i : Nat)
    (hi : i < x.size / 2) :
    (foldStaged x r stage).getD i 0 = interp (x.getD (2 * i) 0) (x.getD (2 * i + 1) 0) r := by
  unfold foldStaged
  rw [getD_ofFn _ i hi]
  dsimp only
  have hb : i / roundChunk * roundChunk ≤ i := Nat.div_mul_le_self _ _
  have hrel : i - i / roundChunk * roundChunk < min roundChunk (x.size / 2 - i / roundChunk * roundChunk) := by
    simp only [roundChunk] at *; omega
  have hsl : (i - i / roundChunk * roundChunk) / stage * stage ≤ i - i / roundChunk * roundChunk :=
    Nat.div_mul_le_self _ _
  have hlt : i - i / roundChunk * roundChunk - (i - i / roundChunk * roundChunk) / stage * stage <
      min stage (min roundChunk (x.size / 2 - i / roundChunk * roundChunk) -
        (i - i / roundChunk * roundChunk) / stage * stage) := by
    have := Nat.lt_div_mul_add (a := i - i / roundChunk * roundChunk) hs
    omega
  rw [foldAdjacent_getD _ _ _ _ _ hlt]
  have h2 : 2 * (i / roundChunk * roundChunk + (i - i / roundChunk * roundChunk) / stage * stage) +
      2 * (i - i / roundChunk * roundChunk - (i - i / roundChunk * roundChunk) / stage * stage) =
      2 * i := by omega
  rw [h2]

/-- The staged fold is the specification's `foldPairsA`. -/
theorem foldStaged_eq (x : Array E) (r : E) (stage : Nat) (hs : 0 < stage) :
    foldStaged x r stage = foldPairsA r x := by
  apply Array.ext
  · simp [foldStaged, foldPairsA]
  · intro i h1 h2
    have hi : i < x.size / 2 := by simpa [foldStaged] using h1
    have := foldStaged_getD x r stage hs i hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at this
    rw [this, interp_eq]
    simp only [foldPairsA, Array.getElem_ofFn]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]

/-- **`fold_lsb` is the specification's `foldPairsA`.** -/
theorem foldLsb_eq (x : Array E) (r : E) : foldLsb x r = foldPairsA r x :=
  foldStaged_eq x r roundChunk (by decide)

/-- **`fold_and_msg_lsb`** is both tables folded (`foldPairsA`) and the message of the folded
tables. -/
theorem foldAndMsgLsb_eq (f b : Array E) (r : E) :
    foldAndMsgLsb f b r =
      (foldPairsA r f, foldPairsA r b, msgSum (foldPairsA r f) (foldPairsA r b)) := by
  unfold foldAndMsgLsb msgSum
  simp only [foldStaged_eq _ r foldStage (by decide)]
  have hsz : (foldPairsA r f).size = f.size / 2 := by simp [foldPairsA]
  rw [hsz]
  generalize foldPairsA r f = nf, foldPairsA r b = nb
  simp only [Prod.mk.injEq, true_and, SumcheckMessage.mk.injEq]
  have hsum : ((List.range ((f.size / 2 + roundChunk - 1) / roundChunk)).foldl (fun u ci ↦ u +
      (List.range ((min roundChunk (f.size / 2 - ci * roundChunk) + foldStage - 1) / foldStage)).foldl
        (fun acc st ↦ acc + adjacentDots nf nb (ci * roundChunk + st * foldStage)
          (min foldStage (min roundChunk (f.size / 2 - ci * roundChunk) - st * foldStage))) 0) 0) =
      ∑ p ∈ Finset.range (f.size / 2 / 2), pairTerms nf nb (2 * p) := by
    simp only [foldl_add, zero_add, adjacentDots_eq]
    have h := sum_windows (fun p ↦ pairTerms nf nb (2 * p)) roundChunk (by decide) (by decide)
      (f.size / 2) 0
    simp only [zero_add] at h
    rw [← h]
    refine Finset.sum_congr rfl fun ci _ ↦ ?_
    have h2 := sum_windows (fun p ↦ pairTerms nf nb (2 * p)) foldStage (by decide) (by decide)
      (min roundChunk (f.size / 2 - ci * roundChunk)) (ci * (roundChunk / 2))
    rw [← h2]
    refine Finset.sum_congr rfl fun st _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    simp only [roundChunk, foldStage]
    omega
  rw [hsum]
  exact ⟨rfl, rfl⟩

/-- The specification's round coefficients of `(w, p)` on the wire: `[Σ w0·p0, Σ (w0+w1)·(p0+p1)]`
over the pairs. -/
theorem wire_prodRound (w p : Array E) :
    wire none (prodRound (w, p)) =
      [∑ u ∈ Finset.range (w.size / 2), w.getD (2 * u) 0 * p.getD (2 * u) 0,
        ∑ u ∈ Finset.range (w.size / 2),
          (w.getD (2 * u) 0 + w.getD (2 * u + 1) 0) * (p.getD (2 * u) 0 + p.getD (2 * u + 1) 0)] := by
  have key : ∀ (n : Nat) (a b c : E), (List.range n).foldl (fun acc i ↦ addCoeffs acc
      [w.getD (2 * i) 0 * p.getD (2 * i) 0,
        w.getD (2 * i) 0 * (p.getD (2 * i) 0 + p.getD (2 * i + 1) 0) +
          (w.getD (2 * i) 0 + w.getD (2 * i + 1) 0) * p.getD (2 * i) 0,
        (w.getD (2 * i) 0 + w.getD (2 * i + 1) 0) * (p.getD (2 * i) 0 + p.getD (2 * i + 1) 0)])
      [a, b, c] =
      [a + ∑ u ∈ Finset.range n, w.getD (2 * u) 0 * p.getD (2 * u) 0,
        b + ∑ u ∈ Finset.range n, (w.getD (2 * u) 0 * (p.getD (2 * u) 0 + p.getD (2 * u + 1) 0) +
          (w.getD (2 * u) 0 + w.getD (2 * u + 1) 0) * p.getD (2 * u) 0),
        c + ∑ u ∈ Finset.range n,
          (w.getD (2 * u) 0 + w.getD (2 * u + 1) 0) * (p.getD (2 * u) 0 + p.getD (2 * u + 1) 0)] := by
    intro n
    induction n with
    | zero => intro a b c; simp
    | succ n ih =>
      intro a b c
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, addCoeffs, Finset.sum_range_succ, add_assoc]
  rw [prodRound, sumCoeffs, show List.replicate 3 (0 : E) = [0, 0, 0] from rfl, key]
  simp only [wire, zero_add, List.headD_cons, List.drop_succ_cons,
    List.drop_zero]

end ProverAsm.Model.Whir.Recursive

end
