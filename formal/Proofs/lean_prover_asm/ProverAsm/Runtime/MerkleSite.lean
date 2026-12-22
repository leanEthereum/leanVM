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
held in `d0` where not; each unit's counter holds the model's count. `RepL` adds the rest of memory,
a function `Out` of the tasks' places outside the builder and `Free` (each deep task's rows and
other writes, its own, so tasks' writes there commute), and the claims' own states representing the
tasks' places (`Loc`): the representation that `Ctx.SimulatesL` asks of each machine step, which the
deep pass's machine proof gives. The site's `Same` (`MerkleSame`) is the pool contract's, as B rules
it: the same builder bytes and the same bytes outside the builder (and `Free`, the bytes the site
leaves unstated). Memories that represent one configuration are `MerkleSame` (`merkleSame_of_rep`),
and `merkleView` (the builder's reading `merkleAbs` and the bytes outside) is the same on them, so it
meets `ofLinearizable`'s `habs` and `hord` (`merkle_obligations`); `merkleAbs_node` reads a written
node's digest.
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

/-- The builder's bytes in memory: its nodes from the cut up and its counters. -/
def InBuilder (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (p : BitVec 64) : Prop :=
  (∃ j i, InTree N cut j i ∧ InRange (nodeAddr base N cut j i) 32 p) ∨
    ∃ j u, InUnits N j u ∧ InRange (unitAddr uptr j u) 8 p

/-- Memory and the claims' states represent a configuration: memory its builder, every byte outside
the builder and `Free` as `Out` of the tasks' places (each task's rows and its other writes, which
the deep pass's proof gives), and the claims' states its tasks' places (`Loc`). -/
def RepL {L : Type} (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop) (m : DataMem × (Claim → L)) (x : Conf) : Prop :=
  RepMem p base units uptr N cut d0 m.1 x.1 ∧
    (∀ q, ¬ InBuilder base uptr N cut q → ¬ Free q → m.1.get? q = Out x.2 q) ∧ Loc m.2 x.2

/-- The reading of memory that the site's model sees: the nodes from the cut up and the counters
of a tree of `N` leaves cut at `cut`. -/
def merkleAbs (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d : DataMem) :
    (Nat → Nat → List UInt8) × (Nat → Nat → Nat) :=
  (fun j i ↦ if InTree N cut j i then bytesOf d (nodeAddr base N cut j i) 32 else [],
    fun j u ↦ if InUnits N j u then wordOf d (unitAddr uptr j u) 8 else 0)

open Classical in
/-- The site's view of memory: the builder's reading, and every byte outside the builder and
`Free`. -/
noncomputable def merkleView (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Free : BitVec 64 → Prop) (d : DataMem) :
    ((Nat → Nat → List UInt8) × (Nat → Nat → Nat)) × (BitVec 64 → Option UInt8) :=
  (merkleAbs base uptr N cut d,
    fun q ↦ if ¬ InBuilder base uptr N cut q ∧ ¬ Free q then d.get? q else none)

/-- **The site's `Same`** (the pool contract's linearizable route, as B rules it): the same builder
bytes, and the same bytes outside the builder and `Free`. -/
def MerkleSame (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (Free : BitVec 64 → Prop)
    (a b : DataMem) : Prop :=
  merkleAbs base uptr N cut a = merkleAbs base uptr N cut b ∧
    ∀ q, ¬ InBuilder base uptr N cut q → ¬ Free q → a.get? q = b.get? q

theorem merkleAbs_rep {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {d0 a b : DataMem} {st : Builder} (ha : RepMem p base units uptr N cut d0 a st)
    (hb : RepMem p base units uptr N cut d0 b st) :
    merkleAbs base uptr N cut a = merkleAbs base uptr N cut b := by
  refine Prod.ext (funext fun j ↦ funext fun i ↦ ?_) (funext fun j ↦ funext fun u ↦ ?_)
  · simp only [merkleAbs]
    split
    · rename_i hin
      rw [ha.nodes_eq j i hin, hb.nodes_eq j i hin]
    · exact rfl
  · simp only [merkleAbs]
    split
    · rename_i hin
      rw [ha.units_eq j u hin, hb.units_eq j u hin]
    · exact rfl

/-- **Memories that represent the same configuration are the same for the site.** -/
theorem merkleSame_of_rep {L : Type} {p base units : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {d0 : DataMem} {Free : BitVec 64 → Prop}
    {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
    {a b : DataMem} (h : Ctx.SameConfL (RepL p base units uptr N cut d0 Free Out Loc) a b) :
    MerkleSame base uptr N cut Free a b := by
  obtain ⟨la, lb, x, hx, hy⟩ := h
  exact ⟨merkleAbs_rep hx.1 hy.1, fun q h1 h2 ↦ (hx.2.1 q h1 h2).trans (hy.2.1 q h1 h2).symm⟩

theorem merkleView_same {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {Free : BitVec 64 → Prop} {a b : DataMem} (h : MerkleSame base uptr N cut Free a b) :
    merkleView base uptr N cut Free a = merkleView base uptr N cut Free b := by
  refine Prod.ext h.1 (funext fun q ↦ ?_)
  simp only [merkleView]
  split
  · rename_i hq; exact h.2 q hq.1 hq.2
  · rfl

/-- **The view sees only the represented configuration.** -/
theorem merkleView_reads {L : Type} {p base units : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {d0 : DataMem} {Free : BitVec 64 → Prop}
    {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop} :
    Ctx.ReadsConfL (RepL p base units uptr N cut d0 Free Out Loc) (merkleView base uptr N cut Free) :=
  fun _ _ la lb x hx hy ↦ merkleView_same (merkleSame_of_rep ⟨la, lb, x, hx, hy⟩)

/-- **A written node reads as its digest.** -/
theorem merkleAbs_node {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {d0 d : DataMem} {st : Builder} (h : RepMem p base units uptr N cut d0 d st) {j i : Nat}
    (hin : InTree N cut j i) {v : Digest256} (hv : st.nodes j i = some v) :
    (merkleAbs base uptr N cut d).1 j i = digestBytes v := by
  simp only [merkleAbs, ite_eq_left hin]
  rw [h.nodes_eq j i hin, hv]

/-- **What the C5 site's machine instance gives the pool's contract**, once each machine step of an
absorb (with the deep task's other writes) simulates the model's under the representation (`hs`,
the deep pass's machine proof): its claims are linearizable from every memory that, with the
claims' initial states, represents a dispatch's start, up to `MerkleSame` (the same builder bytes
and the same bytes outside the builder and `Free`); `merkleView` is the same on memories that
relation relates (`DrainPost.ofLinearizable`'s `habs`) and after the claims of a tiling in any
order (its `hord`). -/
theorem merkle_obligations {L : Type} {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut : Nat} {d0 : DataMem} {Free : BitVec 64 → Prop}
    {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
    {cstep : Claim → Nat → DataMem × L → DataMem × L}
    (hs : cx.SimulatesL (RepL p base units uptr N cut d0 Free Out Loc) cstep) (l0 : Claim → L)
    (first T : Nat) :
    let Rep := RepL p base units uptr N cut d0 Free Out Loc
    let eff := fun c d ↦ (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1
    LinearizableL (Ctx.MPreL cx Rep l0) (MerkleSame base uptr N cut Free) (Ctx.mStepsL cstep first)
        l0 eff T ∧
      (∀ a b, MerkleSame base uptr N cut Free a b →
        merkleView base uptr N cut Free a = merkleView base uptr N cut Free b) ∧
      ∀ c n (cs π : List Claim) d, Tiles T c n cs → π.Perm cs → Ctx.MPreL cx Rep l0 d →
        merkleView base uptr N cut Free (runClaims eff π d) =
          merkleView base uptr N cut Free (runClaims eff cs d) :=
  ⟨Ctx.LinearizableL.mono (Ctx.sim_linearizableL hs l0 first T) fun _ _ h ↦ merkleSame_of_rep h,
    fun _ _ h ↦ merkleView_same h,
    fun _ _ _ _ _ ht hp hd ↦ Ctx.sim_orderL hs merkleView_reads ht hp hd⟩

end

end ProverAsm.Runtime
