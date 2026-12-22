module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Sim

/-!
# The Merkle builder in memory

The C5 site's machine instance: where `MerkleBuilder`'s nodes and counters are in data memory, how
memory represents the model's builder, and the reading of memory (`merkleAbs`) that
`DrainPost.ofLinearizable` takes.

The layout is the pinned `x86v3clmul` assembly's (`formal/Bridge/rustc_prover/`), from
`MerkleBuilder::new`, which stores the builder at RDI, and `MerkleBuilder::complete`, which reads it:

- `Nodes::base` (the tree's first node, a `SendPtr`) at `+248`, `Nodes::num_leaves` at `+256`,
  `Nodes::cut` (a byte) at `+264` (`MerkleAt`); the tree's `Vec` at `+224` (capacity, pointer,
  length).
- `Progress::units` (a boxed slice of boxed slices of `AtomicUsize`) at `+272` (pointer) and `+280`
  (length); level `j`'s slice at `units + 16·j` (pointer, then length), unit `u`'s counter the word at
  `8·u` in it (`lock xadd` in `complete`).
- Node `i` of level `j ≥ cut`: 32 bytes at `base + 32·((2N >> cut) - (2N >> j) + i)` (`nodeAddr`,
  `Nodes::level_mut`), `N` the leaves; a digest's four lanes little-endian (`digestBytes`). The levels
  below the cut are a stack scratch of the absorbing task, not memory that other tasks see.
- `lanes()` is the constant `4` of the tier (`shrq $2` in `complete`), not a field.

`RepMem d0 d x` (memory `d` represents the builder of configuration `x`, `d0` the memory at the
dispatch's start): each node from the cut up holds its digest where the model wrote it, and what it
held in `d0` where not; each unit's counter holds the model's count. With the claims' own states
representing the tasks' places (`Loc`, the absorb's machine proof's), `RepL` is the representation
that `Ctx.SimulatesL` asks of each machine step. `merkleAbs` reads the nodes and counters;
`merkleAbs_reads` shows it sees only the represented builder, so it meets `ofLinearizable`'s `habs`
(`ReadsBuilderL.same`) and `hord` (`Ctx.sim_orderL`), and `merkleAbs_node` reads a written node's
digest.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The offsets in `MerkleBuilder` of `Nodes::base`, `Nodes::num_leaves`, `Nodes::cut` and
`Progress::units`. -/
def mbBase : Nat := 248
def mbNumLeaves : Nat := 256
def mbCut : Nat := 264
def mbUnits : Nat := 272

/-- `UNIT`: the nodes one unit's counter counts at most. -/
def unitSize : Nat := 1024

/-- The builder at `p`: its tree's first node `base`, `N` leaves, the cut, and the units' slices at
`units`, level `j`'s counters from `uptr j`. -/
structure MerkleAt (d : DataMem) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) :
    Prop where
  base : WordAt d (p + BitVec.ofNat 64 mbBase) 8 base.toNat
  numLeaves : WordAt d (p + BitVec.ofNat 64 mbNumLeaves) 8 N
  cut : d.get? (p + BitVec.ofNat 64 mbCut) = some (UInt8.ofNat cut)
  unitsAt : WordAt d (p + BitVec.ofNat 64 mbUnits) 8 units.toNat
  levels : ∀ j ≤ Nat.log2 N, WordAt d (units + BitVec.ofNat 64 (16 * j)) 8 (uptr j).toNat

/-- Node `i` of level `j`, from the cut up: `Nodes::level_mut`'s address. -/
def nodeAddr (base : BitVec 64) (N cut j i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (32 * ((2 * N) >>> cut - (2 * N) >>> j + i))

/-- Unit `u`'s counter of level `j`. -/
def unitAddr (uptr : Nat → BitVec 64) (j u : Nat) : BitVec 64 := uptr j + BitVec.ofNat 64 (8 * u)

/-- A digest's 32 bytes: its four lanes, little-endian. -/
def digestBytes (v : Digest256) : List UInt8 :=
  (List.range 32).map fun k ↦ UInt8.ofNat ((v.getD (k / 8) 0).toNat / 256 ^ (k % 8))

/-- A node of the tree that memory holds: from the cut up, inside its level. -/
def InTree (N cut j i : Nat) : Prop := cut ≤ j ∧ j ≤ Nat.log2 N ∧ i < N >>> j

instance (N cut j i : Nat) : Decidable (InTree N cut j i) := inferInstanceAs (Decidable (_ ∧ _))

/-- A counter that memory holds: unit `u` of level `j`. -/
def InUnits (N j u : Nat) : Prop := j ≤ Nat.log2 N ∧ u < (N >>> j + unitSize - 1) / unitSize

instance (N j u : Nat) : Decidable (InUnits N j u) := inferInstanceAs (Decidable (_ ∧ _))

/-- **Memory represents the builder** of a tree of `N` leaves cut at `cut`: from the cut up each
node holds its digest where the model wrote it and what it held at the dispatch's start (`d0`) where
not; each unit's counter holds the model's count. -/
structure RepMem (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 d : DataMem)
    (st : Builder) : Prop where
  numLeaves_eq : st.numLeaves = N
  cut_eq : st.cut = cut
  at_ : MerkleAt d p base units uptr N cut
  nodes_eq : ∀ j i, InTree N cut j i →
    bytesOf d (nodeAddr base N cut j i) 32 =
      match st.nodes j i with
      | some v => digestBytes v
      | none => bytesOf d0 (nodeAddr base N cut j i) 32
  units_eq : ∀ j u, InUnits N j u → wordOf d (unitAddr uptr j u) 8 = st.units j u

/-- Memory and the claims' states represent a configuration: memory its builder, the claims' states
its tasks' places (`Loc`). -/
def RepL {L : Type} (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop) (m : DataMem × (Claim → L)) (x : Conf) : Prop :=
  RepMem p base units uptr N cut d0 m.1 x.1 ∧ Loc m.2 x.2

/-- The reading of memory that the site's model sees: the nodes from the cut up and the counters
of a tree of `N` leaves cut at `cut`. -/
def merkleAbs (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d : DataMem) :
    (Nat → Nat → List UInt8) × (Nat → Nat → Nat) :=
  (fun j i ↦ if InTree N cut j i then bytesOf d (nodeAddr base N cut j i) 32 else [],
    fun j u ↦ if InUnits N j u then wordOf d (unitAddr uptr j u) 8 else 0)

/-- **The reading sees only the represented builder**: two memories that represent configurations
with the same builder read the same. -/
theorem merkleAbs_reads {L : Type} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {d0 : DataMem} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop} :
    Ctx.ReadsBuilderL (RepL p base units uptr N cut d0 Loc) (merkleAbs base uptr N cut) := by
  intro a b la lb x y hx hy he
  have ha := hx.1
  have hb := hy.1
  refine Prod.ext (funext fun j ↦ funext fun i ↦ ?_) (funext fun j ↦ funext fun u ↦ ?_)
  · simp only [merkleAbs]
    split
    · rename_i hin
      rw [ha.nodes_eq j i hin, hb.nodes_eq j i hin, he]
    · exact rfl
  · simp only [merkleAbs]
    split
    · rename_i hin
      rw [ha.units_eq j u hin, hb.units_eq j u hin, he]
    · exact rfl

/-- **A written node reads as its digest.** -/
theorem merkleAbs_node {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {d0 d : DataMem} {st : Builder} (h : RepMem p base units uptr N cut d0 d st) {j i : Nat}
    (hin : InTree N cut j i) {v : Digest256} (hv : st.nodes j i = some v) :
    (merkleAbs base uptr N cut d).1 j i = digestBytes v := by
  simp only [merkleAbs, ite_eq_left hin]
  rw [h.nodes_eq j i hin, hv]

/-- **What the C5 site's machine instance gives the pool's contract**, once each machine step of an
absorb simulates the model's under the representation (`hs`, the absorb's machine proof): its claims
are linearizable from every memory that, with the claims' initial states, represents a dispatch's
start, up to the same represented builder; `merkleAbs` is the same on memories that relation
relates (`DrainPost.ofLinearizable`'s `habs`) and after the claims of a tiling in any order (its
`hord`). -/
theorem merkle_obligations {L : Type} {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {d0 : DataMem} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
    {cstep : Claim → Nat → DataMem × L → DataMem × L}
    (hs : cx.SimulatesL (RepL p base units uptr N cut d0 Loc) cstep) (l0 : Claim → L)
    (first T : Nat) :
    let Rep := RepL p base units uptr N cut d0 Loc
    let eff := fun c d ↦ (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1
    LinearizableL (Ctx.MPreL cx Rep l0) (Ctx.SameBuilderL Rep) (Ctx.mStepsL cstep first) l0 eff T ∧
      (∀ a b, Ctx.SameBuilderL Rep a b → merkleAbs base uptr N cut a = merkleAbs base uptr N cut b) ∧
      ∀ c n (cs π : List Claim) d, Tiles T c n cs → π.Perm cs → Ctx.MPreL cx Rep l0 d →
        merkleAbs base uptr N cut (runClaims eff π d) = merkleAbs base uptr N cut (runClaims eff cs d) :=
  ⟨Ctx.sim_linearizableL hs l0 first T, fun _ _ h ↦ merkleAbs_reads.same h,
    fun _ _ _ _ _ ht hp hd ↦ Ctx.sim_orderL hs merkleAbs_reads ht hp hd⟩

end

end ProverAsm.Runtime
