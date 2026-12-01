module

public import X86.Pilot.WhirCommitModel
public import X86.Model.Pcs.Merkle

/-!
# `stable_pcs::whir::commit`: the model

`commit(message, log_n, log_inv_rate)` (`crates/stable_prover/pcs/src/whir.rs`) is
`commit_words(message, n_lanes, 64, log_rows + log_inv_rate, log_inv_rate, true)`, `log_rows = log_n - 6`,
`n_lanes = len >> log_rows`. `commit_words`' x86 model is `WhirCommit.Args` (the codeword `cwM`: `encode`, the
transform `TransformCache.tic` under the twiddles `twP` of `AdditiveNttF64::standard`; the leaves `leafSt` and the
tree `node`, as Keccak states); here it is wrapped over values:

- `commitArgs msg logN rate`: `commit_words`' arguments (`Auto.WCommit.argsC` over the message's words);
- `commitWords a`: the `ProverData` as an `Oracle`, row `q` the codeword's `row_words` words from `row_words q`, the
  tree `Merkle.fromLeaves` over `Merkle.leafHash` of the rows;
- `root msg logN rate`: `commit(..).root()`, the model of `Callees.root`.

`Guard` is the value part of `commit`'s precondition (`Auto.WCommit.PreV`: its asserts and `commit_words`' size
bound). The model is total; the pin takes the guard. `nodeW_eq` restates the x86 contract's nodes (`LevelAt.nodes`,
`a.nodeW k t j`) as the model's tree.
-/

namespace X86.Model.Pcs.Whir

open X86.Model.Keccak
open X86.Pilot.WhirCommit (Args)
open X86.Pilot.StackOpenModel (Hash Oracle)

@[expose] public section

/-- `n_lanes = len >> (log_n - INITIAL_FOLDING_FACTOR)`. -/
def nLanes (msg : List (BitVec 64)) (logN : Nat) : Nat := msg.length / 2 ^ (logN - 6)

/-- **`commit`'s guard**: `log_n > 6`, `log_inv_rate >= 1`, the message whole lane blocks of `1..=64` lanes, and
`commit_words`' size bound (`Auto.WCommit.PreV`'s `ln7`, `lir1`, `nl1`, `nl64`, `ml`, `bnd`). -/
abbrev Guard (msg : List (BitVec 64)) (logN rate : Nat) : Prop :=
  7 ≤ logN ∧ 1 ≤ rate ∧ 1 ≤ nLanes msg logN ∧ nLanes msg logN ≤ 64 ∧
    msg.length = nLanes msg logN * 2 ^ (logN - 6) ∧ 64 * 64 * 2 ^ (logN - 6 + rate) < 2 ^ 63

/-- `commit_words`' arguments: `n_lanes` row words, leaves of 64, domain `2^(log_rows + rate)`, lane-major. -/
def commitArgs (msg : List (BitVec 64)) (logN rate : Nat) : Args where
  rw := nLanes msg logN
  lw := 64
  ld := logN - 6 + rate
  lir := rate
  ml := msg.length
  msg := fun i => msg.getD i 0
  lm := true

/-- Row `q` of the codeword: its `row_words` words from `row_words q`. -/
def rowOf (a : Args) (q : Nat) : List (BitVec 64) := (List.range a.rw).map fun c => a.cwM (a.rw * q + c)

/-- **`commit_words`' `ProverData`** as an oracle: the codeword's rows, the tree over their leaf digests. -/
def commitWords (a : Args) : Oracle where
  row := rowOf a
  node := Merkle.fromLeaves (fun q => Merkle.leafHash a.rw a.lw (rowOf a q))
  height := a.ld
  rowWords := a.rw
  leafWords := a.lw
  blockLen := a.cwLen / a.rw

/-- **`whir::commit(message, log_n, log_inv_rate)`**. -/
def commit (msg : List (BitVec 64)) (logN rate : Nat) : Oracle := commitWords (commitArgs msg logN rate)

/-- **`whir::commit(message, log_n, log_inv_rate).root()`**. -/
def root (msg : List (BitVec 64)) (logN rate : Nat) : Hash := (commit msg logN rate).root

/-! ## The x86 model's tree is the model's -/

theorem permN_eq : ∀ n, Args.permN n = Merkle.zeroPrefix n
  | 0 => rfl
  | n + 1 => by rw [Args.permN, Merkle.zeroPrefix, permN_eq n]

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem dig_eq (S : KeccakState) : Args.dig S = Merkle.hashBytes (Merkle.digestOf S) := by
  unfold Args.dig Merkle.hashBytes Merkle.digestOf
  refine flatMap_congr fun j hj => ?_
  have hj' := List.mem_range.mp hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some]
  rfl

theorem rowBytes_eq (a : Args) (q : Nat) : a.rowBytes q = (rowOf a q).flatMap (X86.leBytesOf 8) := by
  unfold Args.rowBytes rowOf
  simp only [List.flatMap_map]
  rfl

/-- The x86 model's leaf is the model's leaf hash of the row. -/
theorem leaf_eq (a : Args) (q : Nat) : Merkle.digestOf (a.leafSt q) = Merkle.leafHash a.rw a.lw (rowOf a q) := by
  unfold Args.leafSt Merkle.leafHash Args.hst
  rw [permN_eq, rowBytes_eq]
  rfl

/-- **The x86 model's nodes are the model's tree.** -/
theorem node_eq (a : Args) : ∀ k t, Merkle.digestOf (a.node k t) = (commitWords a).node k t
  | 0, t => leaf_eq a t
  | k + 1, t => by
    show Merkle.digestOf (X86.Pilot.HashBytesModel.digestL Args.zeroSt (Args.dig (a.node k (2 * t)) ++
      Args.dig (a.node k (2 * t + 1)))) = Merkle.hashPair ((commitWords a).node k (2 * t))
        ((commitWords a).node k (2 * t + 1))
    rw [dig_eq, dig_eq, node_eq a k, node_eq a k]
    rfl

/-- **The x86 contract's node words** (`LevelAt.nodes`) are the model's. -/
theorem nodeW_eq (a : Args) (k t : Nat) {j : Nat} (hj : j < 4) :
    a.nodeW k t j = ((commitWords a).node k t).getD j 0 := by
  rw [← node_eq a k t]
  unfold Args.nodeW Merkle.digestOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

end

end X86.Model.Pcs.Whir
