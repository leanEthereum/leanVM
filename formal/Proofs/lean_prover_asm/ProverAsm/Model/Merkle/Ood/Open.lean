module

public import ProverAsm.Model.Merkle.Ood.Commit
public import ProverAsm.Model.Merkle.Open.Cut

/-!
# The level-0 commitment's opening

The WHIR query of the level-0 commitment (`whir.rs`, the opening's first level) reads back the rows
of the opened leaf groups (`ntt.rows(.., group)`, here the codeword `encodeBuf`) and opens
`commit_keeping`'s tree with them (`CutTree::open`). `commitKeeping_opening` proves the opening the
specification's pruned opening of the committed word `stackWordFast`, the one `runFrom` puts in the
proof at that query, when `row` gives the last `r` words of each opened leaf.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.KeccakHash ProverAsm.Model.Ntt
open ProverAsm.Contract.Commit (length_flatMap_toBytes)

variable (π : KeccakState → KeccakState)

/-- **The level-0 opening is the specification's.** `commit_keeping`'s tree (`commitKeeping_root`'s
conditions), opened at positions inside the codeword with the codeword's rows of the opened groups,
is `openingBytes` of `buildTreeM`'s tree of `stackWordFast log_n log_inv_rate stack`. -/
theorem commitKeeping_opening (message stack : Array K) (logN logInvRate lanes b : Nat) (order : List Nat)
    (nLanes : Nat) (hsize : message.size = nLanes * 2 ^ (logN - 6)) (hn1 : 1 ≤ nLanes)
    (hn64 : nLanes ≤ 64) (hprefix : ∀ i, stack.getD i 0 = message.getD i 0)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : logN - 6 + logInvRate ≤ 62) (hb : b ≤ logN - 6 + logInvRate)
    (hcut : cutFrom ≤ 2 ^ (logN - 6 + logInvRate) → cutLevels ≤ b)
    (hperm : order.Perm (List.range (2 ^ (logN - 6 + logInvRate - b))))
    {t : CutTree} (ht : commitKeeping π message logN logInvRate lanes b order = some t)
    (positions : List Nat) (hpos : ∀ p ∈ positions, p < 2 ^ (logN - 6 + logInvRate)) (r : Nat)
    (row : Nat → List K) (hrow : ∀ p ∈ positions, row p =
      (stackWordFast logN logInvRate stack p).drop ((stackWordFast logN logInvRate stack p).length - r)) :
    t.opening π positions (rowWordsOf nLanes) (2 ^ initialFoldingFactor)
        ((t.groupPositions positions).map fun q ↦ ((List.range (rowWordsOf nLanes)).map fun lane ↦
          encodeBuf (AdditiveNtt.standard (logN - 6 + logInvRate)) message nLanes (rowWordsOf nLanes) (logN - 6)
            logInvRate q lane).flatMap K.toBytes) row =
      (Id.run (buildTreeM (m := Id) π (logN - 6 + logInvRate) (stackWordFast logN logInvRate stack))).openingBytes
        r positions := by
  obtain ⟨t', ht', -, hnodes⟩ := commitKeeping_root π message stack logN logInvRate lanes b order nLanes hsize hn1
    hn64 hprefix hl0 hl hh hb hcut hperm
  rw [ht] at ht'
  obtain rfl := Option.some.inj ht'
  obtain ⟨hrw1, hrw2⟩ := rowWordsOf_bounds hn64
  obtain ⟨hN, hcutEq⟩ := commitKeeping_shape π ht
  have hc : t.cut ≤ logN - 6 + logInvRate := by
    rw [hcutEq]; split
    · exact Nat.le_trans (hcut (by assumption)) hb
    · exact Nat.zero_le _
  -- Every opened leaf is inside the codeword: its group is a position's.
  have hgp : ∀ q ∈ t.groupPositions positions, q < 2 ^ (logN - 6 + logInvRate) := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := (t.mem_groupPositions positions q).mp hq
    have h1 := hpos p hp
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hqp
    have h2 : p / 2 ^ t.cut < 2 ^ (logN - 6 + logInvRate - t.cut) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hc]; exact h1
    rw [← hqp, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hc] at h2
    exact h2
  have hN63 : logN - 6 + logInvRate ≤ 63 := by omega
  refine opening_eq π t _ _ hN (fun j i hj hj' hi ↦ ?_) positions hpos _ _ r hrw2 _ (by
    rw [List.length_map, CutTree.length_groupPositions]) (fun k hk ↦ ?_) (fun k hk ↦ ?_) row hrow
  · rw [hnodes j i hj hj' hi, buildTreeM_node π _ _ j i hj' hi]
  · rw [List.length_map] at hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.getD_some, length_flatMap_toBytes]
    simp
  · rw [List.length_map] at hk
    have hq := hgp _ (List.getElem_mem hk)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.getD_some]
    rw [stackWord_eq hsize hprefix hN63 hrw1 hrw2 hq, List.flatMap_append, flatMap_toBytes_replicate_zero]
    congr 2
    simp
    omega

end ProverAsm.Model.Merkle

end
