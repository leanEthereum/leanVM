module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutOf.StableSort

/-!
# `IntoIter<Vec<usize>, E>::dying_next`, by contract

`alloc::collections::btree::map::IntoIter::<Vec<usize>, E>::dying_next(&mut self)`, which hands out
the next entry of a `Form` (`BTreeMap<Vec<usize>, E>`) consumed by value, as the pinned `x86v3clmul`
tier compiles it: RDI the result's 24 bytes, RSI the iterator. It deallocates each node it leaves
for good, and at the end the nodes from the front up to the root. It reads only the nodes' links
(`parent` 0, `parent_idx` 536, `len` 538, `edges` 544), never a key or a value, so its contract is
on the tree's shape (`ShapeAt`, `FrontAt`): the `Node` tree of `LayoutTables/Contract.lean`
without `NodeAt`'s keys and values.

The iterator's layout, read off the pinned assembly: the front handle at 0 (32 bytes), the back
handle at 32, the remaining length at 64. A handle is a tag word (`0` none, `1` some), then either
a leaf edge (its node, its height `0`, its index) or the lazy root (`0`, the root, its height).
The result is a `Option<Handle<_, KV>>`: the node (`0` for none), its height, the key's index.

The iterator's state (`Front`) when the front has consumed `k` of the tree's entries
(`Front.edge n h k`): the front is the leaf edge after the `k`th entry (`frontEdge`); the nodes
left of the path from the root to that edge are deallocated, the path's and those right of it
are live (`restBlocks`) and hold their links (`FrontAt`). One step (`Front.step`):

- `k` below the count: the result is the `k`th entry's handle (`kvAt`), the nodes the front
  climbs out of on its way to it are deallocated, leaf first (`climbed`), and the front moves to
  the edge after it;
- otherwise: the path's nodes are deallocated, leaf first (`pathBlocks`), the front is taken
  (`Front.taken`), and the result is none.

The lazy root (`Front.root`) is the state before the first step. Its tree is as at `k = 0`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

/-! ## The tree's shape -/

/-- The subtree's count of entries. -/
def count (n : Node) : Nat := n.entries.length

/-- Where the front is after `k` entries of a node whose children have the counts `cs`: the child
`i` it is in, and how many of that child's entries it has consumed. A child's entries are
followed by the node's key, so the front stays in a child until that key is consumed; past the
last child it stays in the last. -/
def pick : List Nat → Nat → Nat × Nat
  | c :: cs@(_ :: _), k =>
    if k ≤ c then (0, k) else ((pick cs (k - c - 1)).1 + 1, (pick cs (k - c - 1)).2)
  | _, k => (0, k)

/-- A node's links at `a`, its parent `par` (its address and the edge's index, none for the
root): at most eleven keys, `len`, `parent` (`0` at the root) and, below the root, `parent_idx`. -/
def HeadAt (d : DataMem) (par : Option (BitVec 64 × Nat)) (a : BitVec 64) (len : Nat) : Prop :=
  len ≤ 11 ∧ WordAt d (off a 538) 2 len ∧
    match par with
    | none => UsizeAt d a 0
    | some (p, j) => UsizeAt d a p.toNat ∧ WordAt d (off a 536) 2 j

/-- **The subtree's shape** at height `h`, its parent `par`: each node's links (`HeadAt`); a leaf
at height `0`, otherwise one more child than keys, each at its edge, at height `h - 1`. -/
def ShapeAt (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) : Node → Prop
  | .mk a keys edges =>
    HeadAt d par a keys.length ∧ (h = 0 → edges = []) ∧
    (0 < h → edges.length = keys.length + 1 ∧
      ∀ j (hj : j < edges.length), UsizeAt d (off a (544 + 8 * j)) edges[j].addr.toNat ∧
        ShapeAt d (h - 1) (some (a, j)) edges[j])
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hj)
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The subtree's live shape after `k` of its entries**: as `ShapeAt` for the node, its links
and every edge; the child the front is in (`pick`) after its own entries consumed, the children
right of it whole; nothing of the children left of it, which are deallocated. At a leaf, `k` is
at most its key count. -/
def FrontAt (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) : Node → Nat → Prop
  | .mk a keys edges, k =>
    HeadAt d par a keys.length ∧ (h = 0 → edges = [] ∧ k ≤ keys.length) ∧
    (0 < h → edges.length = keys.length + 1 ∧
      ∀ j (hj : j < edges.length), UsizeAt d (off a (544 + 8 * j)) edges[j].addr.toNat ∧
        (j = (pick (edges.map count) k).1 →
          FrontAt d (h - 1) (some (a, j)) edges[j] (pick (edges.map count) k).2) ∧
        ((pick (edges.map count) k).1 < j → ShapeAt d (h - 1) (some (a, j)) edges[j]))
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hj)
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The subtree's nodes' blocks (not its keys' buffers). -/
def nodeBlocks : Node → List (BitVec 64 × Nat)
  | .mk a _ edges => (a, Node.size edges) :: (edges.attach.map fun ⟨c, _⟩ ↦ nodeBlocks c).flatten

/-- The blocks still live after `k` of the subtree's entries: the front's path's nodes and those
right of it. -/
def restBlocks : Node → Nat → List (BitVec 64 × Nat)
  | .mk a _ edges, k =>
    let p := pick (edges.map count) k
    (a, Node.size edges) :: if hp : p.1 < edges.length then
      restBlocks edges[p.1] p.2 ++ (edges.drop (p.1 + 1)).flatMap nodeBlocks
    else []
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The blocks of the front's path's nodes after `k` of the subtree's entries, leaf first. -/
def pathBlocks : Node → Nat → List (BitVec 64 × Nat)
  | .mk a _ edges, k =>
    let p := pick (edges.map count) k
    (if hp : p.1 < edges.length then pathBlocks edges[p.1] p.2 else []) ++ [(a, Node.size edges)]
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The blocks of the nodes the front climbs out of, leaf first, on its way from the edge after
`k` of the subtree's entries to the next entry (`k` below the count): the path's nodes below the
node that holds that entry. -/
def climbed : Node → Nat → List (BitVec 64 × Nat)
  | .mk _ _ edges, k =>
    let p := pick (edges.map count) k
    if hp : p.1 < edges.length then
      if p.2 < count edges[p.1] then climbed edges[p.1] p.2 else pathBlocks edges[p.1] p.2
    else []
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The handle of the subtree's entry `k`** (counted from `0`), the subtree at height `h`: the
node that holds it, its height and the key's index. -/
def kvAt : Node → Nat → Nat → BitVec 64 × Nat × Nat
  | .mk a _ edges, h, k =>
    let p := pick (edges.map count) k
    if hp : p.1 < edges.length then
      if p.2 < count edges[p.1] then kvAt edges[p.1] (h - 1) p.2 else (a, h, p.1)
    else (a, h, k)
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The leaf edge after `k` of the subtree's entries**: its leaf and its index. -/
def frontEdge : Node → Nat → BitVec 64 × Nat
  | .mk a _ edges, k =>
    let p := pick (edges.map count) k
    if hp : p.1 < edges.length then frontEdge edges[p.1] p.2 else (a, k)
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-! ## The iterator -/

/-- The iterator's front: taken, the lazy root of the tree `n` at height `h`, or the edge after `k`
of its entries. -/
inductive Front where
  | taken
  | root (n : Node) (h : Nat)
  | edge (n : Node) (h : Nat) (k : Nat)

/-- The blocks of the tree still live. -/
def Front.blocks : Front → List (BitVec 64 × Nat)
  | .taken => []
  | .root n _ => restBlocks n 0
  | .edge n _ k => restBlocks n k

/-- **The iterator at `it` in the state `fr`**: its front handle, its length (the entries left)
and the tree's live shape. The back handle (32 to 64) is not read. -/
def IterAt (d : DataMem) (it : BitVec 64) : Front → Prop
  | .taken => UsizeAt d it 0 ∧ UsizeAt d (off it 64) 0
  | .root n h => UsizeAt d it 1 ∧ UsizeAt d (off it 8) 0 ∧ UsizeAt d (off it 16) n.addr.toNat ∧
      UsizeAt d (off it 24) h ∧ UsizeAt d (off it 64) (count n) ∧ FrontAt d h none n 0
  | .edge n h k => k ≤ count n ∧ UsizeAt d it 1 ∧ UsizeAt d (off it 8) (frontEdge n k).1.toNat ∧
      UsizeAt d (off it 16) 0 ∧ UsizeAt d (off it 24) (frontEdge n k).2 ∧
      UsizeAt d (off it 64) (count n - k) ∧ FrontAt d h none n k

/-- **One step**: the next state, the result's handle (none at the end) and the blocks
deallocated, in order. -/
def Front.step : Front → Front × Option (BitVec 64 × Nat × Nat) × List (BitVec 64 × Nat)
  | .taken => (.taken, none, [])
  | .root n h =>
    if 0 < count n then (.edge n h 1, some (kvAt n h 0), climbed n 0) else (.taken, none, pathBlocks n 0)
  | .edge n h k =>
    if k < count n then (.edge n h (k + 1), some (kvAt n h k), climbed n k)
    else (.taken, none, pathBlocks n k)

/-- The result at `out`: none (a null node), or a handle's node, height and index. -/
def HandleAt (d : DataMem) (out : BitVec 64) : Option (BitVec 64 × Nat × Nat) → Prop
  | none => UsizeAt d out 0
  | some (a, h, i) => UsizeAt d out a.toNat ∧ UsizeAt d (off out 8) h ∧ UsizeAt d (off out 16) i

/-! ## The contract -/

/-- `<IntoIter<Vec<usize>, verifier::field::E>>::dying_next`. -/
def dyingNextLabel : Label :=
  "_RNvMsz_NtNtNtCsgFX3jaOk65H_5alloc11collections5btree3mapINtB5_8IntoIterINtNtBb_3vec3VecjENtNtCs2L9M1WNSt1a_8verifier5field1EE10dying_nextB1t_"

/-- `dying_next`'s entry, with the runtime at `σ` and `S` bytes of stack: the result's 24 bytes at
RDI, the iterator's 72 at RSI in the state `fr`; the tree's live nodes live blocks; the three apart,
off the stack, none the runtime's; `free`'s GOT slot; the direction flag clear. -/
def DyingNextPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (fr : Front)
    (m : MachineData) : Prop :=
  let out := reg m .rdi; let it := reg m .rsi
  RtPre rt S σ m ∧ Mapped m.dmem it 72 ∧ Mapped m.dmem out 24 ∧ IterAt m.dmem it fr ∧
    (∀ b ∈ fr.blocks, b ∈ σ.live) ∧ Regions σ m S ((it, 72) :: (out, 24) :: fr.blocks) ∧
    SlotsOwn σ S [(it, 72), (out, 24)] ["free"] m ∧ m.df = false

/-- `dying_next`'s return, after `fr.step`: memory changes only in the front handle, the length,
the result and the blocks deallocated, which are no longer live (in order, as `free` takes them);
the runtime takes none of the iterator or the result; the iterator in the next state, the result
the step's handle; the direction flag clear; the hole left alone (`HoleKept`: `free` maps no byte of the hole).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def DyingNextPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (fr : Front)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let it := reg m .rsi; let s := fr.step
  ∃ σ' : RtState,
    NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun p ↦ InRange it 32 p ∨ InRange (off it 64) 8 p ∨
      InRange out 24 p ∨ ∃ b ∈ s.2.2, InRange b.1 b.2 p)
      (fun p ↦ ∃ b ∈ s.2.2, InRange b.1 b.2 p) m m' ∧
    (∀ p, InRange it 72 p ∨ InRange out 24 p → ¬ σ'.own p) ∧
    σ'.live = s.2.2.foldl List.erase σ.live ∧ IterAt m'.dmem it s.1 ∧ HandleAt m'.dmem out s.2.1 ∧
    m'.df = false ∧ HoleKept m m'

/-- **`dying_next`'s contract**: it always returns (it calls no stop entry). -/
def DyingNextSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ fr, Spec (Kraken.label! dyingNextLabel) (DyingNextPre rt S σ fr) (DyingNextPost rt S σ fr)

/-! ## A check on a small tree -/

/-- A root at `0x100` with the keys `b`, `d` over the leaves at `0x200` (`a`), `0x300` (`c`) and
`0x400` (`e`, `f`). -/
private def ex : Node :=
  let key (x : Nat) : Buf × List Nat × LeanVM.Parameters.E := (⟨0, 0⟩, [x], default)
  .mk 0x100 [key 2, key 4] [.mk 0x200 [key 1] [], .mk 0x300 [key 3] [], .mk 0x400 [key 5, key 6] []]

/-- Entry `0` is the first leaf's key; leaving that leaf after it deallocates nothing yet. Entry
`1` is the root's first key, reached by climbing out of the first leaf, and the front then is the
second leaf's first edge. Entry `5` is the last leaf's last key; after it the path is the last
leaf and the root. -/
example : kvAt ex 1 0 = (0x200, 0, 0) ∧ climbed ex 0 = [] ∧ frontEdge ex 1 = (0x200, 1) ∧
    kvAt ex 1 1 = (0x100, 1, 0) ∧ climbed ex 1 = [(0x200, 544)] ∧ frontEdge ex 2 = (0x300, 0) ∧
    kvAt ex 1 5 = (0x400, 0, 1) ∧ count ex = 6 ∧ pathBlocks ex 6 = [(0x400, 544), (0x100, 640)] ∧
    restBlocks ex 2 = [(0x100, 640), (0x300, 544), (0x400, 544)] := by
  simp [ex, kvAt, climbed, frontEdge, count, pathBlocks, restBlocks, pick, Node.entries, Node.weave,
    nodeBlocks, Node.size]

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
