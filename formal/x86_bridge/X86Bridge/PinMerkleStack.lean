module

public import X86Bridge.PinNttCode
public import X86Bridge.PinMerkle

/-!
# P6a and P6b: `whir::commit`'s tree over the stack is `formal/`'s

At `commit(q, μ, R)` under `Whir.Guard` (the value part of the binary's precondition), with `formal/`'s stack
`padK q μ`:

- `word_eq`: the stack's level-0 word at row `P` (`stackWordFast`, the 64 lanes' codewords, the last lane first) is
  the model's leaf, `zeros(64 - n_lanes) ‖ row P` of the codeword (`codes_lane`);
- `leaves_ok`: the model's leaf digests (`LeafHasher`) are `formal/`'s;
- `root_pin`: **`RootOk (Whir.root q μ R) (stackRoot μ R (padK q μ))`**, the root `Pin.commit_match` takes;
  `rootOk_at` the same at the node's names (`mu = stackLog`, `stack = padK q stackLog`, P3 and P4);
- `path_ok`: the model's Merkle path at a position (`Oracle.path`, `MerkleTree::open`) is `formal/`'s opening of the
  committed tree (`Tree.opening`): its index, its leaf read as `K`, its siblings related (for O1).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Prover
open X86.Model.Pcs.Whir (Guard commitArgs nLanes rowOf)

theorem rowOf_length (a : X86.Pilot.WhirCommit.Args) (q : Nat) : (rowOf a q).length = a.rw := by
  simp [rowOf]

/-- **The stack's level-0 word at row `P`** is the model's leaf: the zero lanes, then the codeword's row. -/
theorem word_eq {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) {P : Nat} (hP : P < 2 ^ (μ - 6 + R)) :
    stackWordFast μ R (padK msg μ) P =
      List.replicate (64 - nLanes msg μ) 0 ++ (rowOf (commitArgs msg μ R) P).map BF64.ofBitVec := by
  obtain ⟨-, -, hn1, hn64, -, -⟩ := id hg
  unfold stackWordFast stackWordFast.stackWordOf
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_map, List.length_range, List.length_append, List.length_replicate,
      rowOf_length]
    show 64 = 64 - nLanes msg μ + nLanes msg μ
    omega
  · intro k h1 h2
    simp only [List.length_reverse, List.length_map, List.length_range] at h1
    rw [List.getElem_reverse]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [codes_lane hg (by omega) hP]
    by_cases hk : k < 64 - nLanes msg μ
    · rw [ite_eq_right (by omega), List.getElem_append_left (by simpa using hk), List.getElem_replicate]
    · rw [ite_eq_left (by omega), List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, rowOf, List.getElem_range, List.length_replicate]
      congr 2
      show P * nLanes msg μ + (nLanes msg μ - 1 - (64 - 1 - k)) = nLanes msg μ * P + (k - (64 - nLanes msg μ))
      rw [Nat.mul_comm]
      omega

theorem flatMap_replicate_zero : ∀ m, (List.replicate m (0 : K)).flatMap K.toBytes = List.replicate (8 * m) 0
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, flatMap_replicate_zero m, show 8 * (m + 1) = 8 + 8 * m by omega,
      ← List.replicate_append_replicate]
    rfl

theorem flatMap_ofBitVec (l : List (BitVec 64)) :
    (l.map BF64.ofBitVec).flatMap K.toBytes = l.flatMap (X86.leBytesOf 8) := by
  rw [List.flatMap_map]
  refine congrArg (List.flatMap · l) (funext fun w => ?_)
  rw [leBytesOf_wordBytes]
  rfl

/-- **The leaf's bytes** at row `P`: `8 (64 - n_lanes)` zeros, then the row's. -/
theorem bytes_eq {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) {P : Nat} (hP : P < 2 ^ (μ - 6 + R)) :
    (stackWordFast μ R (padK msg μ) P).flatMap K.toBytes =
      List.replicate (8 * 64 - 8 * nLanes msg μ) 0 ++ (rowOf (commitArgs msg μ R) P).flatMap (X86.leBytesOf 8) := by
  rw [word_eq hg hP, List.flatMap_append, flatMap_replicate_zero, flatMap_ofBitVec,
    show 8 * (64 - nLanes msg μ) = 8 * 64 - 8 * nLanes msg μ by omega]

/-- **The model's leaves** are `formal/`'s leaf digests of the stack's word. -/
theorem leaves_ok {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) :
    LeavesOk (fun q => X86.Model.Pcs.Merkle.leafHash (nLanes msg μ) 64 (rowOf (commitArgs msg μ R) q)) (μ - 6 + R)
      (stackWordFast μ R (padK msg μ)) := fun t ht => by
  rw [bytes_eq hg ht]
  exact leafHash_ok _ _ _

/-- **P6a and P6b: `whir::commit`'s root is `formal/`'s stack root.** -/
theorem root_pin {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) :
    RootOk (X86.Model.Pcs.Whir.root msg μ R) (stackRoot μ R (padK msg μ)) :=
  root_ok (leaves_ok hg)

/-- `root_pin` at the node's names: the model's `log_n` the announced stack size (P3), `formal/`'s stack the padded
`w.q` (P4). -/
theorem rootOk_at {q : List (BitVec 64)} {mu mu' rate : Nat} {stack : Array K} (hmu : mu = mu')
    (hs : stack = padK q mu') (hg : Guard q mu rate) :
    RootOk (X86.Model.Pcs.Whir.root q mu rate) (stackRoot mu' rate stack) := by
  subst hmu hs
  exact root_pin hg

/-- **A Merkle path of the commitment** (`Oracle.path`) is `formal/`'s opening of the committed tree at a position
below the rows' count: the index, the leaf's words read as `K`, the siblings related. -/
theorem path_ok {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) {q : Nat} (hq : q < 2 ^ (μ - 6 + R)) :
    ((X86.Model.Pcs.Whir.commit msg μ R).path q).index =
        ((treeOf (μ - 6 + R) (stackWordFast μ R (padK msg μ))).opening q).leafIndex ∧
      ((X86.Model.Pcs.Whir.commit msg μ R).path q).leaf.map BF64.ofBitVec =
        ((treeOf (μ - 6 + R) (stackWordFast μ R (padK msg μ))).opening q).leaf ∧
      List.Forall₂ RootOk ((X86.Model.Pcs.Whir.commit msg μ R).path q).siblings
        ((treeOf (μ - 6 + R) (stackWordFast μ R (padK msg μ))).opening q).path := by
  refine ⟨rfl, ?_, siblings_ok (leaves_ok hg) hq⟩
  show (List.replicate (64 - nLanes msg μ) 0 ++ rowOf (commitArgs msg μ R) q).map BF64.ofBitVec =
    stackWordFast μ R (padK msg μ) (q % 2 ^ (μ - 6 + R))
  rw [Nat.mod_eq_of_lt hq, word_eq hg hq, List.map_append, List.map_replicate]
  rfl

end X86Bridge.Pin

end
