module

public import ProverAsm.Model.Whir.Induce.Transpose

/-!
# The sparse induction, as the Rust computes it

`transpose_forward_ntt_sparse_ext(ntt, positions, values, log_d, log_inv_rate)`
(`crates/prover/pcs/src/whir_induce.rs`): `F^T` of the queries' weights scattered on the domain of
`2^log_d` positions, keeping the low `2^log_keep` outputs, `log_keep = log_d - log_inv_rate`.

- The nonzeros sorted by position, and the windows of `2^log_window` positions that hold one
  (`occupied`), `log_window = min(WINDOW_LOG, log_keep)`.
- Pass 1 (`pass1`), per occupied window: the steps inside the window (`transposeWindow`: the
  scatter, the sparse steps on the blocks that hold a nonzero while they are few, then every block),
  written to `stage` strip by strip, window `r` of replica `j`, strip `c` at
  `j·2^log_keep + (c·rows + r)·strip`.
- The plan (`planOf`): per replica and step `j` of pass 2, the blocks of `2^(j+1)` rows (windows)
  that hold a live row, a live row one that was occupied or was in a block processed before.
- Pass 2 (`pass2`), per strip of columns: per replica the strip's rows from `stage` (zero for a row
  that was not occupied), the planned steps (`transposeRows`), summed over the replicas into
  `kept`, row `r` strip `c` at `r·2^log_window + c·strip`.

`WINDOW_LOG = 10` and `STRIP = 16 = 2^4` are parameters here (`windowLog`, `stripLog`), so that the
checks run small domains through both passes; the Rust's are `transposeForwardNttSparseExt`'s.
The sort is `sort_unstable_by_key`: its order among equal positions is the sort's, and the result
does not depend on it (the values at one position are summed); the model sorts by `mergeSort`.
`partition_point` on the sorted nonzeros is the length of the prefix that satisfies the predicate.

Parallel sites, each modeled as the loop over its chunks in order (`forEachChunk`, the chunk size a
parameter):
- pass 1's `for_each_chunk` over the windows: window `w` writes only its strips of `stage`
  (disjoint between windows), and its scratch `data` is zeroed before each window;
- pass 2's `for_each_chunk` over the strips: strip `c` writes only its entries of `kept` (disjoint
  between strips), and its scratch `sum` and `tile` are overwritten for each strip.
The plan's `(plan, ends)` vectors are held as the list of each replica's steps' blocks.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt

/-- `parallel::for_each_chunk(n, f)` with chunks of `chunk` tasks, run in order: each chunk starts
from the scratch `scratch` and runs `body` on its tasks in order. -/
def forEachChunk {σ β : Type} (n chunk : Nat) (scratch : σ) (body : σ × β → Nat → σ × β) (out : β) : β :=
  (List.range ((n + chunk - 1) / chunk)).foldl (fun out c ↦
    ((List.range' (c * chunk) (min chunk (n - c * chunk))).foldl body (scratch, out)).2) out

/-- `Vec::dedup`: consecutive duplicates removed. -/
def dedupSorted : List Nat → List Nat
  | a :: b :: l => if a = b then dedupSorted (b :: l) else a :: dedupSorted (b :: l)
  | l => l

/-! ## Pass 1: within a window -/

/-- `transpose_window`'s sparse steps, from step `s`: while `s < log_window`, the blocks of
`2^(s+1)` positions holding a local position, unless they are more than half the window; each block
`b` butterflied with the twiddle `twiddle(log_d - 1 - s, (offset >> (s+1)) + b)`. The data and the
first step left. -/
def windowSparse (ntt : AdditiveNtt) (localPos : List Nat) (offset logD logWindow : Nat) :
    Nat → Nat → Array E → Array E × Nat
  | 0, s, data => (data, s)
  | fuel + 1, s, data =>
    if s < logWindow then
      let blocks := dedupSorted ((localPos.map (· >>> (s + 1))).mergeSort)
      if data.size < 2 * (blocks.length <<< (s + 1)) then (data, s)
      else
        windowSparse ntt localPos offset logD logWindow fuel (s + 1)
          (blocks.foldl (fun d b ↦
            transposeButterflyExt (ntt.twiddle (logD - 1 - s) ((offset >>> (s + 1)) + b)) d
              (2 * b * 2 ^ s) (2 ^ s)) data)
    else (data, s)

/-- `transpose_window`'s dense steps `s ≤ s' < log_window` (the layers `log_d - 1 - s'`, from
`log_d - s - 1` down): every block of `2^(s'+1)` positions. -/
def windowDense (ntt : AdditiveNtt) (offset logD logWindow s : Nat) (data : Array E) : Array E :=
  (List.range (logWindow - s)).foldl (fun data i ↦
    let layer := logD - 1 - (s + i)
    let blockSize := 2 ^ (logD - layer)
    (List.range (data.size / blockSize)).foldl (fun data b ↦
      transposeButterflyExt (ntt.twiddle layer (offset / blockSize + b)) data (b * blockSize)
        (blockSize / 2)) data) data

/-- `transpose_window(ntt, nonzeros, data, offset, log_d)`: the nonzeros added at their local
positions, then the sparse steps and the dense ones. -/
def transposeWindow (ntt : AdditiveNtt) (nonzeros : List (Nat × E)) (data : Array E) (offset logD : Nat) :
    Array E :=
  let logWindow := data.size.log2
  let data := nonzeros.foldl (fun d pv ↦ d.set! (pv.1 - offset) (d.getD (pv.1 - offset) 0 + pv.2)) data
  let localPos := nonzeros.map fun pv ↦ pv.1 - offset
  let r := windowSparse ntt localPos offset logD logWindow logWindow 0 data
  windowDense ntt offset logD logWindow r.2 r.1

/-- `slice::partition_point` on a partitioned list: the length of its prefix satisfying `p`. -/
def partitionPoint {α : Type} (l : List α) (p : α → Bool) : Nat := (l.takeWhile p).length

/-- Pass 1's task `w`: for an occupied window, its nonzeros (a range of the sorted list), the
zeroed scratch transformed, and its strips written to `stage`. -/
def pass1Task (ntt : AdditiveNtt) (nonzeros : List (Nat × E)) (occupied : Array Bool)
    (logD logWindow rows nKeep strip : Nat) (st : Array E × Array E) (w : Nat) : Array E × Array E :=
  if occupied.getD w false then
    let a := partitionPoint nonzeros fun pv ↦ decide (pv.1 < w <<< logWindow)
    let b := partitionPoint nonzeros fun pv ↦ decide (pv.1 < (w + 1) <<< logWindow)
    let data := Array.replicate st.1.size 0
    let data := transposeWindow ntt ((nonzeros.drop a).take (b - a)) data (w <<< logWindow) logD
    let replica := w / rows
    let row := w % rows
    let stage := (List.range (data.size / strip)).foldl (fun stage c ↦
      (List.range strip).foldl (fun stage e ↦
        stage.set! (replica * nKeep + (c * rows + row) * strip + e) (data.getD (c * strip + e) 0)) stage)
      st.2
    (data, stage)
  else st

/-- Pass 1: `stage`, from every occupied window. -/
def pass1 (ntt : AdditiveNtt) (nonzeros : List (Nat × E)) (occupied : Array Bool)
    (logD logWindow rows nKeep strip chunk : Nat) : Array E :=
  forEachChunk occupied.size chunk (Array.replicate (2 ^ logWindow) 0)
    (fun st w ↦ pass1Task ntt nonzeros occupied logD logWindow rows nKeep strip st w)
    (Array.replicate (2 ^ logD) 0)

/-! ## The plan and pass 2 -/

/-- Block `b` of `len` rows in step `j` of a replica's plan: planned, with the twiddle
`twiddle(layer, (replica << (k - 1 - j)) + b)`, if one of its rows is live, and then all its rows
are live. -/
def planBlock (ntt : AdditiveNtt) (layer k replica j len : Nat) (acc : List (Nat × K) × Array Bool)
    (b : Nat) : List (Nat × K) × Array Bool :=
  if (acc.2.extract (b * len) ((b + 1) * len)).contains true then
    let live := (List.range len).foldl (fun live i ↦ live.set! (b * len + i) true) acc.2
    (acc.1 ++ [(b, ntt.twiddle layer ((replica <<< (k - 1 - j)) + b))], live)
  else acc

/-- Step `j` of a replica's plan: the blocks of `2^(j+1)` rows in order, on layer
`log_d - log_window - 1 - j`. -/
def planLayer (ntt : AdditiveNtt) (logD logWindow k rows replica : Nat) (live : Array Bool) (j : Nat) :
    List (Nat × K) × Array Bool :=
  (List.range (rows / (2 <<< j))).foldl (planBlock ntt (logD - logWindow - 1 - j) k replica j (2 <<< j))
    ([], live)

/-- The plan of replica `replica`: per step `j < k`, the blocks `b` of `2^(j+1)` rows with a live
row, with their twiddles; the live rows start as the replica's occupied windows. -/
def replicaPlan (ntt : AdditiveNtt) (occupied : Array Bool) (logD logWindow k rows replica : Nat) :
    List (List (Nat × K)) :=
  ((List.range k).foldl (fun (acc : List (List (Nat × K)) × Array Bool) j ↦
    let r := planLayer ntt logD logWindow k rows replica acc.2 j
    (acc.1 ++ [r.1], r.2)) ([], occupied.extract (replica * rows) ((replica + 1) * rows))).1

/-- `transpose_rows(tile, k, plan)`: step `j` butterflies each planned block `b` of
`len = |tile| >> (k - 1 - j)` entries, its halves `len / 2` apart. -/
def transposeRows (tile : Array E) (k : Nat) (plan : List (List (Nat × K))) : Array E :=
  ((List.range plan.length).zip plan).foldl (fun tile jb ↦
    let len := tile.size >>> (k - 1 - jb.1)
    jb.2.foldl (fun tile bt ↦ transposeButterflyExt bt.2 tile (bt.1 * len) (len / 2)) tile) tile

/-- `run_replica`: the strip `c` of replica `replica`'s rows from `stage` (zero for a row not
occupied), then its planned steps. -/
def runReplica (occupied : Array Bool) (stage : Array E) (plans : List (List (List (Nat × K))))
    (k rows nKeep strip c : Nat) (tile : Array E) (replica : Nat) : Array E :=
  let tile := (List.range rows).foldl (fun tile r ↦
    (List.range strip).foldl (fun tile e ↦
      tile.set! (r * strip + e)
        (if occupied.getD (replica * rows + r) false then
          stage.getD (replica * nKeep + (c * rows + r) * strip + e) 0 else 0)) tile) tile
  transposeRows tile k (plans.getD replica [])

/-- Pass 2's task `c`: replica `0` into `sum`, each other replica into `tile` and added to `sum`,
then `sum`'s rows written to `kept`. -/
def pass2Task (occupied : Array Bool) (stage : Array E) (plans : List (List (List (Nat × K))))
    (k rows nKeep strip window nReplicas : Nat) (st : (Array E × Array E) × Array E) (c : Nat) :
    (Array E × Array E) × Array E :=
  let sum := runReplica occupied stage plans k rows nKeep strip c st.1.1 0
  let r := (List.range' 1 (nReplicas - 1)).foldl (fun (acc : Array E × Array E) replica ↦
      let tile := runReplica occupied stage plans k rows nKeep strip c acc.2 replica
      (Array.zipWith (· + ·) acc.1 tile, tile)) (sum, st.1.2)
  let kept := (List.range rows).foldl (fun kept r' ↦
    (List.range strip).foldl (fun kept e ↦
      kept.set! (r' * window + c * strip + e) (r.1.getD (r' * strip + e) 0)) kept) st.2
  (r, kept)

/-- Pass 2: `kept`, strip by strip. -/
def pass2 (occupied : Array Bool) (stage : Array E) (plans : List (List (List (Nat × K))))
    (k rows nKeep strip window nReplicas chunk : Nat) : Array E :=
  forEachChunk (window / strip) chunk
    (Array.replicate (rows * strip) 0, Array.replicate (rows * strip) 0)
    (fun st c ↦ pass2Task occupied stage plans k rows nKeep strip window nReplicas st c)
    (Array.replicate nKeep 0)

/-! ## The sparse transform and the dispatch -/

/-- `transpose_forward_ntt_sparse_ext` with `WINDOW_LOG = windowLog`, `STRIP = 2^stripLog`, and
pass 1's and pass 2's chunks of `chunk1` and `chunk2` tasks. -/
def transposeForwardNttSparseExtWith (windowLog stripLog chunk1 chunk2 : Nat) (ntt : AdditiveNtt)
    (positions : List Nat) (values : List E) (logD logInvRate : Nat) : Array E :=
  let logKeep := logD - logInvRate
  let logWindow := min windowLog logKeep
  let nKeep := 2 ^ logKeep
  let window := 2 ^ logWindow
  let strip := min (2 ^ stripLog) window
  let k := logKeep - logWindow
  let nReplicas := 2 ^ logInvRate
  let rows := 2 ^ k
  let nonzeros := (positions.zip values).mergeSort fun a b ↦ decide (a.1 ≤ b.1)
  let occupied := nonzeros.foldl (fun occ pv ↦ occ.set! (pv.1 >>> logWindow) true)
    (Array.replicate (2 ^ (logD - logWindow)) false)
  let stage := pass1 ntt nonzeros occupied logD logWindow rows nKeep strip chunk1
  let plans := (List.range nReplicas).map fun replica ↦
    replicaPlan ntt occupied logD logWindow k rows replica
  pass2 occupied stage plans k rows nKeep strip window nReplicas chunk2

/-- `transpose_forward_ntt_sparse_ext`: `WINDOW_LOG = 10`, `STRIP = 16`. -/
def transposeForwardNttSparseExt (chunk1 chunk2 : Nat) (ntt : AdditiveNtt) (positions : List Nat)
    (values : List E) (logD logInvRate : Nat) : Array E :=
  transposeForwardNttSparseExtWith 10 4 chunk1 chunk2 ntt positions values logD logInvRate

/-- `induce_basis_via_ntt(log_msg_cols, log_inv_rate, queries, weights)`. -/
def induceBasisViaNtt (chunk1 chunk2 m logInvRate : Nat) (queries : List Nat) (weights : List E) :
    Array E :=
  transposeForwardNttSparseExt chunk1 chunk2 (AdditiveNtt.standard (m + logInvRate)) queries weights
    (m + logInvRate) logInvRate

/-- `induce_use_ntt_heuristic(log_msg_cols, log_inv_rate, n_queries)`. -/
def induceUseNttHeuristic (m logInvRate nQueries : Nat) : Bool :=
  decide (12 ≤ m) && decide (8 * 2 ^ logInvRate < nQueries)

/-- `induce_basis_auto(log_msg_cols, log_inv_rate, queries, weights)`. -/
def induceBasisAuto (chunk1 chunk2 m logInvRate : Nat) (queries : List Nat) (weights : List E) :
    Array E :=
  if induceUseNttHeuristic m logInvRate queries.length then
    induceBasisViaNtt chunk1 chunk2 m logInvRate queries weights
  else induceBasis m (evalSkAtVks m) queries weights

end ProverAsm.Model.Whir.Induce

end
