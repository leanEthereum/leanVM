module

public import ProverAsm.Runtime.Sites.Common
public import ProverAsm.Model.Merkle.Complete.Finish

/-!
# The Merkle builder's absorbs (C5)

`MerkleBuilder` (`crates/prover/pcs/src/merkle.rs`) has no dispatch of its own in the pinned prover
(`absorb_all` is a test's): the encode's deep tasks call its `absorb` through their sink
(`DeepPass::{in_place, with_message}`, `f(task << log_task, rows)`), so the builder's raw `SendPtr`
writes (`Nodes::level_mut`) and its `Progress` counters (`claim`'s `swap`, `arrive`'s `fetch_add`)
run inside the NTT's claims (`ProverAsm/Runtime/Sites-A-sites-c2c5.md`).

Deep task `i` of a dispatch whose window starts at task `first` absorbs block `first + i`. Every
tiling of a dispatch's tasks, in every order that keeps each worker's claims in order, runs each of
its tasks once (`tasks_perm`), so the dispatches of an encode, whose windows cover the blocks once
(one dispatch, or two halves of the cosets in `encode_lane_major`), absorb a permutation of the blocks
(`absorbOrder_perm`). The `Complete` model takes any such order to `buildTreeM`'s tree
(`absorbAll_finish`), so the tree is the same whatever the pool did (`merkleDeep_finish`).

That the interleaved absorbs of concurrent claims are some order of whole absorbs (each unit's
`fetch_add` linearizes its arrivals, and the last arrival reads the nodes the others wrote) is not a
schema of `DrainSpec`: the claims are not race-free, and they commute only up to which arrival
climbs a unit.
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- The tasks a claim runs, in order. -/
def claimTasks (c : Claim) : List Nat := List.range' c.start (c.stop - c.start)

/-- The claims of a tiling from `c` to `n` run the tasks of `[c, n)` in order. -/
theorem Tiles.flatMap_tasks {T c n : Nat} {cs : List Claim} (h : Tiles T c n cs) :
    cs.flatMap claimTasks = List.range' c (n - c) := by
  induction cs generalizing c with
  | nil =>
    have : n - c = 0 := by have : n ≤ c := h; omega
    simp [this]
  | cons k ks ih =>
    obtain ⟨hs, hlt, hle, -, ht⟩ := h
    rw [List.flatMap_cons, ih ht, claimTasks, hs]
    have := List.range'_append (s := c) (m := k.stop - c) (n := n - k.stop) (step := 1)
    rw [show c + 1 * (k.stop - c) = k.stop by omega,
      show k.stop - c + (n - k.stop) = n - c by omega] at this
    exact this

/-- **Every tiling and order runs each task once.** -/
theorem tasks_perm {T n : Nat} {cs ρ : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs ρ) :
    (ρ.flatMap claimTasks).Perm (List.range n) := by
  have := hr.perm.flatMap_right claimTasks
  rw [ht.flatMap_tasks, Nat.sub_zero, ← List.range_eq_range'] at this
  exact this.symm

/-- The blocks absorbed, in the order the tasks ran: dispatch `(first, n, ρ)` runs its claims in the
order `ρ`, and its task `i` absorbs block `first + i`. -/
def absorbOrder (ds : List (Nat × Nat × List Claim)) : List Nat :=
  ds.flatMap fun d ↦ (d.2.2.flatMap claimTasks).map (d.1 + ·)

/-- **The dispatches absorb their windows' blocks once each**, whatever their tilings and orders. -/
theorem absorbOrder_perm : ∀ (ds : List (Nat × Nat × List Claim)),
    (∀ d ∈ ds, ∃ (T : Nat) (cs : List Claim), Tiles T 0 d.2.1 cs ∧ Reorder cs d.2.2) →
      (absorbOrder ds).Perm (ds.flatMap fun d ↦ List.range' d.1 d.2.1)
  | [], _ => by simp [absorbOrder]
  | d :: ds, h => by
    obtain ⟨T, cs, ht, hr⟩ := h d List.mem_cons_self
    show ((d.2.2.flatMap claimTasks).map (d.1 + ·) ++ absorbOrder ds).Perm
      (List.range' d.1 d.2.1 ++ ds.flatMap fun d ↦ List.range' d.1 d.2.1)
    refine List.Perm.append ?_ (absorbOrder_perm ds fun d' hd' ↦ h d' (List.mem_cons_of_mem _ hd'))
    rw [List.range'_eq_map_range]
    exact (tasks_perm ht hr).map _

/-- **The tree is the same whatever the pool did**: the deep tasks of the encode's dispatches `ds`,
whose windows cover the `2^(h - b)` blocks of `2^b` rows once, absorb the blocks in an order for
which `finish` returns `buildTreeM`'s root and nodes, for every tiling and order of each dispatch.
The conditions on the tree and the blocks are `absorbAll_finish`'s. -/
theorem merkleDeep_finish (f : KeccakState → KeccakState) {h b lanes : Nat}
    (rowWords dataWords leafWords : Nat) (rows : Nat → List (List UInt8)) (word : Word)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : h ≤ 62) (hb : b ≤ h)
    (hcut : cutFrom ≤ 2 ^ h → cutLevels ≤ b) (hrows : ∀ k, (rows k).length = 2 ^ b)
    (ds : List (Nat × Nat × List Claim))
    (hds : ∀ d ∈ ds, ∃ (T : Nat) (cs : List Claim), Tiles T 0 d.2.1 cs ∧ Reorder cs d.2.2)
    (hcover : (ds.flatMap fun d ↦ List.range' d.1 d.2.1).Perm (List.range (2 ^ (h - b))))
    (hleaf : ∀ k < 2 ^ (h - b), ∀ i < 2 ^ b,
      (LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords)).hash f ((rows k).getD i []) =
        specNode f word 0 (k * 2 ^ b + i)) :
    ∃ t, (absorbAll f b rows (absorbOrder ds)
        (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)).finish = some t ∧
      t.root = (Id.run (buildTreeM (m := Id) f h word)).root ∧
      ∀ j i, (Builder.new (2 ^ h) rowWords dataWords leafWords lanes).cut ≤ j → j ≤ h →
        i < 2 ^ (h - j) →
        t.node j i = ((Id.run (buildTreeM (m := Id) f h word)).levels.getD j #[]).getD i default := by
  have hperm := (absorbOrder_perm ds hds).trans hcover
  exact absorbAll_finish (π := f) rowWords dataWords leafWords rows (absorbOrder ds) word hl0 hl hh hb
    hcut hperm hrows fun k hk i hi ↦ hleaf k (List.mem_range.mp (hperm.subset hk)) i hi

end

end ProverAsm.Runtime
