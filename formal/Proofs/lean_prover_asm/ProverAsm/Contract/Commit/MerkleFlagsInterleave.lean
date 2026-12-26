module

public import ProverAsm.Contract.Commit.MerkleFlags
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Linearize

/-!
# The flags after a dispatch's interleaved claims

The deep pass's claims run the Merkle sink's absorbs interleaved, step by step (`modelWorkers`), and
every interleaving leaves the builder of `absorbAll` over the dispatch's blocks in index order
(`Ctx.interleaved_absorbAll`). `transform`'s contract (`TransformPost`) states its sink's calls as
`sinkRun` over some order `bs` of the blocks, a permutation of that index order. So what a dispatch
leaves meets `FlagsAt` of the blocks done, and so does every sequential order of the same claims
(`flagsAt_absorbAll_perm`): the flags `finish` checks (`flagsAt_finish`) are the same whichever order
the pool completed the claims in (`interleaved_flagsAt`).
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Ctx ProverAsm.Statement.Commit
  ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

@[expose] public section

/-- **Every interleaving of a dispatch, and every sequential order of its claims, leaves the same
`FlagsAt`**: from a dispatch's start (`Run`, the blocks `B0` begun) whose blocks `first + i`,
`c ≤ i < n`, are new, with flags `fp` (none, or the tree's `G0` flags) of the blocks `done`,
none of the dispatch's, the builder every interleaving `ι` of the workers' steps leaves, and the
builder of the claims absorbed whole in any order `l'` of the dispatch's blocks, meet `FlagsAt` of
`done` and the dispatch's blocks, in memory `d'` whose flags at `f` are those blocks. -/
theorem interleaved_flagsAt {cx : Ctx} {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs)
    {ι : List (MerkleConf → MerkleConf)} (hι : Interleaving (cx.modelWorkers first T cs) ι)
    {x : MerkleConf} {B0 : Nat → Bool} {φ0 : Nat → Nat → GS} (hR : cx.Run x B0 (fun _ ↦ 0) B0 φ0)
    (hblk : ∀ i, c ≤ i → i < n → first + i < cx.G0 ∧ B0 (first + i) = false)
    {d d' : DataMem} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {f : BitVec 64}
    (hf : FlagsAt d x.1 fp done) (hfp : ∀ f0 n0, fp = some (f0, n0) → n0 = cx.G0)
    (hdone : ∀ i, c ≤ i → i < n → done (first + i) = false)
    (hd' : ∀ g < cx.G0, d'.get? (off f g) =
      some (if done g || decide (g ∈ (List.range' c (n - c)).map (first + ·)) then 1 else 0))
    {l' : List Nat} (hp : l'.Perm ((List.range' c (n - c)).map (first + ·))) :
    FlagsAt d' (runSteps ι x).1 (some (f, cx.G0))
        (fun g ↦ done g || decide (g ∈ (List.range' c (n - c)).map (first + ·))) ∧
      FlagsAt d' (absorbAll cx.π cx.sh.b cx.rows l' x.1) (some (f, cx.G0))
        (fun g ↦ done g || decide (g ∈ (List.range' c (n - c)).map (first + ·))) := by
  have hb : cx.G0 * 2 ^ cx.sh.b = x.1.numLeaves := by
    unfold G0; rw [hR.inv.numLeaves, ← Nat.pow_add, Nat.sub_add_cancel cx.sh.b_le_h]
  have hnew : ∀ k ∈ (List.range' c (n - c)).map (first + ·), k < cx.G0 ∧ done k = false := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    have hi' := List.mem_range'_1.mp hi
    exact ⟨(hblk i hi'.1 (by omega)).1, hdone i hi'.1 (by omega)⟩
  have hl0 : 0 < x.1.lanes := hR.inv.lanes ▸ cx.sh.lanes_pos
  have hl : x.1.lanes ≤ 512 := hR.inv.lanes ▸ cx.sh.lanes_le
  have hcb : x.1.cut ≤ cx.sh.b := hR.inv.cut ▸ cx.sh.c_le_b
  have hnd : ((List.range' c (n - c)).map (first + ·)).Nodup :=
    nodup_map_add first (List.nodup_range' 1 (by decide))
  refine ⟨?_, flagsAt_absorbAll_perm hf hfp hR.inv.numLeaves cx.sh.h_le hl0 hl hb hcb cx.rows_len hnd
    hnew hd' hp⟩
  rw [interleaved_absorbAll ht hι hR hblk]
  exact flagsAt_absorbAll hf hfp hR.inv.numLeaves cx.sh.h_le hl0 hl hb hcb cx.rows_len hnd hnew hd'

end

/-- info: 'ProverAsm.Contract.Commit.Merkle.interleaved_flagsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interleaved_flagsAt

end ProverAsm.Contract.Commit.Merkle
