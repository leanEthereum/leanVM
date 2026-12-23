module

public import ProverAsm.Model.Merkle.Complete.Finish
public import ProverAsm.Model.Ntt.Layers
public import ProverAsm.Model.Transcript.Prover
public import ProverAsm.Contract.Commit.Layout

/-!
# The level-0 commitment, as `commit_keeping` makes it

`whir::commit_keeping(message, log_n, log_inv_rate, max_keep)` (`crates/prover/pcs/src/whir.rs`),
its commitment only: the message is `n_lanes` lane blocks of `2^(log_n - 6)` words (the stack's
committed lanes), each RS-encoded at the rate `2^-log_inv_rate` into a codeword of
`2^(log_n - 6 + log_inv_rate)` positions; row `p` of the codeword holds, in `row_words =
min(next_multiple_of(n_lanes, 8), 64)` words, `row_words - n_lanes` zero lanes, then the lanes'
entries at `p` in descending block order (`transpose_lane_major`). The encode hands the builder
(`MerkleBuilder::new(n_positions, row_words, n_lanes, 64)`) its rows block by block
(`on_rows = absorb`); `finish` gives the tree, whose root is the commitment.

`encodeBuf` is the codeword as the NTT model computes it: the transposed message, replicated over
the cosets, transformed from layer `log_inv_rate` on (`transformFrom`). `commitKeeping` absorbs its
rows in blocks of `2^b`, in `order`, and finishes. `commitKeeping_root` proves the tree's root, and
its nodes from the cut up, `buildTreeM`'s of the specification's committed word
`stackWordFast log_n log_inv_rate stack`, `stack` the whole stack (the message, zero past it): the
absent lanes' codewords are zero and lead the leaf, which is the row behind `64 - row_words` zero
words. `commitKeeping_addRoot`: the root `add_root` sends (`whir_commit`'s caller, `pcs::commit`)
is the one the prover's run sends at the specification's `commit` (`Transcript.proveFrom`).

Not modeled: the encode's own schedule (`encode_lane_major`'s passes, deep layers, kept codeword,
`Keep`), which the NTT drivers' model equates with `encodeBuf`; the blocks' size and order, which the
encode's plan fixes (`Complete.Plan`) and the thread schedule permutes, are parameters. The kept
codeword and `ProverData` are the opening's.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.KeccakHash ProverAsm.Model.Ntt
open ProverAsm.Contract.Commit (length_flatMap_toBytes)

variable (π : KeccakState → KeccakState)

/-- `INITIAL_FOLDING_FACTOR`: a leaf holds `2^6` lanes. -/
abbrev initialFoldingFactor : Nat := 6

/-- `n_lanes.next_multiple_of(8).min(1 << INITIAL_FOLDING_FACTOR)`. -/
def rowWordsOf (nLanes : Nat) : Nat := min ((nLanes + 7) / 8 * 8) (2 ^ initialFoldingFactor)

/-- Lane `lane` of the transposed message, `2^κ` words: zero padding for the first
`row_words - n_lanes` lanes, then message block `row_words - 1 - lane`. -/
def laneMessage (message : Array K) (nLanes rowWords κ lane : Nat) : Array K :=
  Array.ofFn (n := 2 ^ κ) fun v ↦
    if lane < rowWords - nLanes then 0 else message.getD ((rowWords - 1 - lane) * 2 ^ κ + v.val) 0

/-- The codeword `ntt.encode_lane_major` computes, `ntt` the transform of `2^(κ + R)` positions: the
transposed message's `2^R` replicas, transformed from layer `R` on. -/
def encodeBuf (ntt : AdditiveNtt) (message : Array K) (nLanes rowWords κ R : Nat) : Buf :=
  transformFrom ntt (κ + R) R fun p lane ↦
    (laneMessage message nLanes rowWords κ lane).getD (p % 2 ^ κ) 0

/-- Block `k` of `2^b` rows as the encode hands them to `absorb`: each row's `row_words` words,
little-endian. -/
def commitRows (buf : Buf) (rowWords b k : Nat) : List (List UInt8) :=
  (List.range (2 ^ b)).map fun i ↦ ((List.range rowWords).map fun lane ↦ buf (k * 2 ^ b + i) lane).flatMap K.toBytes

/-- `commit_keeping(message, log_n, log_inv_rate, _)`'s tree: the codeword's rows absorbed in blocks
of `2^b` in `order` by a builder of batch width `lanes`, finished. -/
def commitKeeping (message : Array K) (logN logInvRate lanes b : Nat) (order : List Nat) : Option CutTree :=
  let logRows := logN - initialFoldingFactor
  let nLanes := message.size >>> logRows
  let rowWords := rowWordsOf nLanes
  let ntt := AdditiveNtt.standard (logRows + logInvRate)
  let buf := encodeBuf ntt message nLanes rowWords logRows logInvRate
  (Builder.absorbAll π b (commitRows buf rowWords b) order
    (Builder.new (2 ^ (logRows + logInvRate)) rowWords nLanes (2 ^ initialFoldingFactor) lanes)).finish

/-! ## Zero codewords -/

theorem getD_ofFn_zero {n : Nat} (f : Fin n → K) (hf : ∀ i, f i = 0) (j : Nat) : (Array.ofFn f).getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hj : j < n
  · rw [Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some, hf]
  · rw [Array.getElem?_ofFn, dite_eq_right hj, Option.getD_none]

theorem nttStage_zero (N i : Nat) (tw a : Array K) (ha : ∀ j, a.getD j 0 = 0) (j : Nat) :
    (nttStage N i tw a).getD j 0 = 0 := by
  unfold nttStage nttStage.nttStageAt
  refine getD_ofFn_zero _ (fun p ↦ ?_) j
  simp only [ha, mul_zero]
  rw [getD_ofFn_zero _ fun _ ↦ rfl]
  simp only [add_zero]
  split <;> rfl

/-- **The codeword of a zero message is zero.** -/
theorem ntt_zero (tws : Array (Array K)) (κ R : Nat) (msg : Array K) (hm : ∀ v, msg.getD v 0 = 0) (p : Nat) :
    (ntt tws κ R msg).getD p 0 = 0 := by
  unfold ntt
  have : ∀ (i : Nat) (a : Array K), (∀ j, a.getD j 0 = 0) → ∀ j, (ntt.go tws κ R i a).getD j 0 = 0 := by
    intro i
    induction i with
    | zero => intro a ha; exact ha
    | succ i ih => intro a ha; exact ih _ (nttStage_zero _ _ _ _ ha)
  exact this κ _ (fun j ↦ getD_ofFn_zero _ (fun _ ↦ hm _) j) p

/-! ## The leaf is the specification's -/

theorem getD_stackCodes (μ R : Nat) (stack : Array K) {u : Nat} (hu : u < 64) :
    (stackCodes μ R stack).getD u #[] = ntt (nttTwiddles (μ - 6 + R) (μ - 6)) (μ - 6) R
      (Array.ofFn (n := 2 ^ (μ - 6)) fun v ↦ stack.getD (v.val + 2 ^ (μ - 6) * u) 0) := by
  simp [stackCodes, Array.getD_eq_getD_getElem?, hu]

/-- Lane `u`'s codeword entry at `p`, the absent lanes' zero. -/
def laneCode (μ R nLanes : Nat) (stack : Array K) (u p : Nat) : K :=
  if u < nLanes then ((stackCodes μ R stack).getD u #[]).getD p 0 else 0

section Leaf

variable {message stack : Array K} {μ R nLanes : Nat}

/-- The stack's lanes past `n_lanes` have zero codewords. -/
theorem stackCodes_absent (hsize : message.size = nLanes * 2 ^ (μ - 6))
    (hprefix : ∀ i, stack.getD i 0 = message.getD i 0) {u : Nat} (hu : u < 64) (p : Nat) :
    ((stackCodes μ R stack).getD u #[]).getD p 0 = laneCode μ R nLanes stack u p := by
  unfold laneCode
  split
  · rfl
  rename_i hn
  rw [getD_stackCodes μ R stack hu]
  refine ntt_zero _ _ _ _ (fun v ↦ getD_ofFn_zero _ (fun w ↦ ?_) v) p
  rw [hprefix, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by
    rw [hsize]
    have := w.isLt
    have : nLanes * 2 ^ (μ - 6) ≤ 2 ^ (μ - 6) * u := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega), Option.getD_none]

/-- **The codeword's row `p`**, lane `lane`: zero padding, then the lanes in descending order. -/
theorem encodeBuf_eq
    (hprefix : ∀ i, stack.getD i 0 = message.getD i 0) (hN : μ - 6 + R ≤ 63) {rowWords lane p : Nat}
    (hr : rowWords ≤ 64) (hlane : lane < rowWords) (hp : p < 2 ^ (μ - 6 + R)) :
    encodeBuf (AdditiveNtt.standard (μ - 6 + R)) message nLanes rowWords (μ - 6) R p lane =
      if lane < rowWords - nLanes then 0 else laneCode μ R nLanes stack (rowWords - 1 - lane) p := by
  have hcol := transformFrom_col (μ - 6) R hN (laneMessage message nLanes rowWords (μ - 6)) lane
  have hval : encodeBuf (AdditiveNtt.standard (μ - 6 + R)) message nLanes rowWords (μ - 6) R p lane =
      (col (μ - 6 + R) (encodeBuf (AdditiveNtt.standard (μ - 6 + R)) message nLanes rowWords (μ - 6) R)
        lane).getD p 0 := by
    simp [col, Array.getD_eq_getD_getElem?, hp]
  rw [hval, encodeBuf, hcol]
  split
  · rename_i hpad
    exact ntt_zero _ _ _ _ (fun v ↦ getD_ofFn_zero _ (fun _ ↦ ite_eq_left hpad) v) p
  · rename_i hpad
    have hu : rowWords - 1 - lane < nLanes := by omega
    rw [laneCode, ite_eq_left hu, getD_stackCodes μ R stack (by omega)]
    congr 2
    rw [laneMessage]
    refine Array.ext (by simp) fun v h1 h2 ↦ ?_
    rw [Array.getElem_ofFn, Array.getElem_ofFn, ite_eq_right hpad, hprefix]
    congr 1
    ring

/-- **Leaf `p` of the specification's word** is row `p` of the codeword behind `64 - row_words`
zero words. -/
theorem stackWord_eq (hsize : message.size = nLanes * 2 ^ (μ - 6))
    (hprefix : ∀ i, stack.getD i 0 = message.getD i 0) (hN : μ - 6 + R ≤ 63) {rowWords p : Nat}
    (hn : nLanes ≤ rowWords) (hr : rowWords ≤ 64) (hp : p < 2 ^ (μ - 6 + R)) :
    stackWordFast μ R stack p = List.replicate (64 - rowWords) 0 ++
      (List.range rowWords).map fun lane ↦
        encodeBuf (AdditiveNtt.standard (μ - 6 + R)) message nLanes rowWords (μ - 6) R p lane := by
  show ((List.range 64).map fun u ↦ ((stackCodes μ R stack).getD u #[]).getD p 0).reverse = _
  refine List.ext_getElem (by simp; omega) fun j h1 h2 ↦ ?_
  simp only [List.length_reverse, List.length_map, List.length_range] at h1
  rw [List.getElem_reverse, List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range]
  rw [stackCodes_absent hsize hprefix (by omega) p]
  by_cases hj : j < 64 - rowWords
  · rw [List.getElem_append_left (by simpa using hj), List.getElem_replicate]
    unfold laneCode
    rw [ite_eq_right (by omega)]
  · rw [List.getElem_append_right (by simpa using hj), List.getElem_map, List.getElem_range]
    simp only [List.length_replicate]
    rw [encodeBuf_eq hprefix hN hr (by omega) hp]
    split
    · rename_i hpad
      unfold laneCode
      rw [ite_eq_right (by omega)]
    · congr 1; omega

end Leaf

theorem flatMap_toBytes_replicate_zero (n : Nat) :
    (List.replicate n (0 : K)).flatMap K.toBytes = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add]
    rfl

theorem rowWordsOf_bounds {nLanes : Nat} (h : nLanes ≤ 64) : nLanes ≤ rowWordsOf nLanes ∧ rowWordsOf nLanes ≤ 64 := by
  unfold rowWordsOf
  rw [show 2 ^ initialFoldingFactor = 64 from rfl]
  constructor <;> omega

theorem finish_shape {st : Builder} {t : CutTree} (hf : st.finish = some t) :
    t.numLeaves = st.numLeaves ∧ t.cut = st.cut := by
  unfold Builder.finish at hf
  split at hf
  · simp only [Option.some.injEq] at hf; rw [← hf]; exact ⟨rfl, rfl⟩
  · simp at hf

/-- The tree `commit_keeping` finishes has the codeword's positions as leaves, and the builder's cut. -/
theorem commitKeeping_shape {message : Array K} {logN logInvRate lanes b : Nat} {order : List Nat} {t : CutTree}
    (ht : commitKeeping π message logN logInvRate lanes b order = some t) :
    t.numLeaves = 2 ^ (logN - 6 + logInvRate) ∧
      t.cut = if 2 ^ (logN - 6 + logInvRate) ≥ cutFrom then cutLevels else 0 := by
  simp only [commitKeeping] at ht
  obtain ⟨h1, h2⟩ := finish_shape ht
  rw [(Builder.absorbAll_fields (π := π) _ _ _ _).1] at h1
  rw [(Builder.absorbAll_fields (π := π) _ _ _ _).2.1] at h2
  exact ⟨h1, h2⟩

/-- **Row `k·2^b + i` of `commit_keeping`'s blocks hashes to the specification's leaf**, for a message of
`n_lanes` whole lane blocks (`1 ≤ n_lanes ≤ 64`), `stack` the whole stack (the message, zero past it). -/
theorem commitRows_leaf (message stack : Array K) (logN logInvRate b nLanes : Nat)
    (hsize : message.size = nLanes * 2 ^ (logN - 6)) (hn64 : nLanes ≤ 64)
    (hprefix : ∀ i, stack.getD i 0 = message.getD i 0) (hh : logN - 6 + logInvRate ≤ 62)
    (hb : b ≤ logN - 6 + logInvRate) :
    ∀ k < 2 ^ (logN - 6 + logInvRate - b), ∀ i < 2 ^ b, (LeafHasher.new (8 * rowWordsOf nLanes) (8 * nLanes)
      (8 * 2 ^ initialFoldingFactor)).hash π ((commitRows (encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate))
        message nLanes (rowWordsOf nLanes) (logN - 6) logInvRate) (rowWordsOf nLanes) b k).getD i []) =
        specNode π (stackWordFast logN logInvRate stack) 0 (k * 2 ^ b + i) := by
  obtain ⟨hrw1, hrw2⟩ := rowWordsOf_bounds hn64
  intro k hk i hi
  have hp : k * 2 ^ b + i < 2 ^ (logN - 6 + logInvRate) := by
    have : (k + 1) * 2 ^ b ≤ 2 ^ (logN - 6 + logInvRate - b) * 2 ^ b := Nat.mul_le_mul_right _ hk
    rw [← Nat.pow_add, Nat.sub_add_cancel hb, Nat.succ_mul] at this
    omega
  have hrow : (commitRows (encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate)) message nLanes
      (rowWordsOf nLanes) (logN - 6) logInvRate) (rowWordsOf nLanes) b k).getD i [] =
      ((List.range (rowWordsOf nLanes)).map fun lane ↦ encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate))
        message nLanes (rowWordsOf nLanes) (logN - 6) logInvRate (k * 2 ^ b + i) lane).flatMap K.toBytes := by
    simp [commitRows, List.getD_eq_getElem?_getD, hi]
  have hN : logN - 6 + logInvRate ≤ 63 := by omega
  have hw := stackWord_eq (stack := stack) hsize hprefix hN hrw1 hrw2 hp
  -- The row's first `row_words - n_lanes` words are the padding.
  have hsplit : ((List.range (rowWordsOf nLanes)).map fun lane ↦
      encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate)) message nLanes (rowWordsOf nLanes) (logN - 6)
        logInvRate (k * 2 ^ b + i) lane) =
      List.replicate (rowWordsOf nLanes - nLanes) 0 ++ ((List.range (rowWordsOf nLanes)).map fun lane ↦
        encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate)) message nLanes (rowWordsOf nLanes) (logN - 6)
          logInvRate (k * 2 ^ b + i) lane).drop (rowWordsOf nLanes - nLanes) := by
    conv_lhs => rw [← List.take_append_drop (rowWordsOf nLanes - nLanes) (List.map _ _)]
    congr 1
    refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
    simp only [List.length_take, List.length_map, List.length_range] at h1
    rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_replicate,
      encodeBuf_eq hprefix hN hrw2 (by omega) hp, ite_eq_left (by omega)]
  rw [hrow]
  refine Builder.hash_leaf (π := π) (rowWordsOf nLanes) nLanes (2 ^ initialFoldingFactor) hrw1 hrw2 _
    (by rw [length_flatMap_toBytes]; simp) ?_ _ ?_
  · rw [hsplit, List.flatMap_append, flatMap_toBytes_replicate_zero, ← Nat.mul_sub,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  · rw [hw, List.flatMap_append, flatMap_toBytes_replicate_zero]
    congr 2
    simp [initialFoldingFactor]
    omega

/-- **`commit_keeping`'s tree is the specification's.** For a message of `n_lanes` whole lane blocks
(`1 ≤ n_lanes ≤ 64`), `stack` the whole stack (the message, zero past it), the rows absorbed in
blocks of `2^b` once each, in any order (with the builder's conditions, `Complete.Finish`): `finish`
returns the tree, its root `buildTreeM`'s of `stackWordFast log_n log_inv_rate stack`, and its
nodes from the cut up that tree's. -/
theorem commitKeeping_root (message stack : Array K) (logN logInvRate lanes b : Nat) (order : List Nat)
    (nLanes : Nat) (hsize : message.size = nLanes * 2 ^ (logN - 6)) (_hn1 : 1 ≤ nLanes)
    (hn64 : nLanes ≤ 64) (hprefix : ∀ i, stack.getD i 0 = message.getD i 0)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : logN - 6 + logInvRate ≤ 62) (hb : b ≤ logN - 6 + logInvRate)
    (hcut : cutFrom ≤ 2 ^ (logN - 6 + logInvRate) → cutLevels ≤ b)
    (hperm : order.Perm (List.range (2 ^ (logN - 6 + logInvRate - b)))) :
    ∃ t, commitKeeping π message logN logInvRate lanes b order = some t ∧
      t.root = (Id.run (buildTreeM (m := Id) π (logN - 6 + logInvRate) (stackWordFast logN logInvRate stack))).root ∧
      ∀ j i, t.cut ≤ j → j ≤ logN - 6 + logInvRate → i < 2 ^ (logN - 6 + logInvRate - j) →
        t.node j i = ((Id.run (buildTreeM (m := Id) π (logN - 6 + logInvRate)
          (stackWordFast logN logInvRate stack))).levels.getD j #[]).getD i default := by
  have hlanes : message.size >>> (logN - initialFoldingFactor) = nLanes := by
    rw [hsize, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hrows : ∀ k, (commitRows (encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate)) message nLanes
      (rowWordsOf nLanes) (logN - 6) logInvRate) (rowWordsOf nLanes) b k).length = 2 ^ b :=
    fun k ↦ by simp [commitRows]
  -- Row `k·2^b + i` hashes to the specification's leaf.
  have hleaf := fun k hk ↦ commitRows_leaf π message stack logN logInvRate b nLanes hsize hn64 hprefix hh hb k
    (List.mem_range.mp (hperm.subset hk))
  obtain ⟨t, hf, hroot, hnodes⟩ := Builder.absorbAll_finish (π := π) (lanes := lanes) (h := logN - 6 + logInvRate)
    (rowWordsOf nLanes) nLanes (2 ^ initialFoldingFactor) _ order (stackWordFast logN logInvRate stack) hl0 hl hh hb
    hcut hperm hrows hleaf
  have hc : t.cut = (Builder.new (2 ^ (logN - 6 + logInvRate)) (rowWordsOf nLanes) nLanes
      (2 ^ initialFoldingFactor) lanes).cut := by
    have := (Builder.absorbAll_fields (π := π) b (commitRows (encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate))
      message nLanes (rowWordsOf nLanes) (logN - 6) logInvRate) (rowWordsOf nLanes) b) order
      (Builder.new (2 ^ (logN - 6 + logInvRate)) (rowWordsOf nLanes) nLanes (2 ^ initialFoldingFactor) lanes)).2.1
    unfold Builder.finish at hf
    split at hf
    · simp only [Option.some.injEq] at hf; rw [← hf]; exact this
    · simp at hf
  refine ⟨t, ?_, hroot, fun j i hj ↦ hnodes j i (hc ▸ hj)⟩
  rw [commitKeeping]
  simp only [hlanes]
  exact hf

/-- **The root goes to the transcript as the specification's `commit` sends it**: `add_root` of
`commit_keeping`'s root is `proveFrom`'s step at the commitment of `stackWordFast`. -/
theorem commitKeeping_addRoot (message stack : Array K) (logN logInvRate lanes b : Nat) (order : List Nat)
    (nLanes : Nat) (hsize : message.size = nLanes * 2 ^ (logN - 6)) (hn1 : 1 ≤ nLanes)
    (hn64 : nLanes ≤ 64) (hprefix : ∀ i, stack.getD i 0 = message.getD i 0)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : logN - 6 + logInvRate ≤ 62) (hb : b ≤ logN - 6 + logInvRate)
    (hcut : cutFrom ≤ 2 ^ (logN - 6 + logInvRate) → cutLevels ≤ b)
    (hperm : order.Perm (List.range (2 ^ (logN - 6 + logInvRate - b))))
    {t : CutTree} (ht : commitKeeping π message logN logInvRate lanes b order = some t)
    (ps : Transcript.ProverState) :
    ps.addRoot π t.root = ps.addRoot π
      (Id.run (buildTreeM (m := Id) π (logN - 6 + logInvRate) (stackWordFast logN logInvRate stack))).root := by
  obtain ⟨t', ht', hroot, -⟩ := commitKeeping_root π message stack logN logInvRate lanes b order nLanes hsize hn1
    hn64 hprefix hl0 hl hh hb hcut hperm
  rw [ht] at ht'
  rw [Option.some.inj ht', hroot]

end ProverAsm.Model.Merkle

end
