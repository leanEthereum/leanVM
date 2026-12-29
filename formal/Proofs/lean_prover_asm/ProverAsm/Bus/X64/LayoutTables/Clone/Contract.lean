module

public import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# `BTreeMap<Vec<usize>, E>::clone::clone_subtree`, by contract

`<BTreeMap<_, _, _> as Clone>::clone::clone_subtree::<Vec<usize>, E, Global>(node, height)`, as the
pinned `x86v3clmul` tier compiles it: RDI the result's 24 bytes (a `BTreeMap`: the root, its
height, the length), RSI the subtree's node, RDX its height. It builds a copy of the subtree in new
blocks and reads the source without writing it.

- At height `0` it allocates a leaf (`malloc(544)`), then appends each key and value of the
  source leaf in order: a key's clone is a new buffer of its length (`malloc(8 * len)`, then
  `memcpy`; none for an empty key, whose clone is the dangling `Vec` of capacity `0`), the value's
  24 bytes are copied.
- At a positive height it clones the first child (a recursive call at `height - 1`), allocates an
  internal node (`malloc(640)`) over it, then for each key appends the key's clone, the value and
  the clone of the next child (a recursive call), linking each child to its new parent. The length
  is the sum of the children's lengths and the node's key count.

Each node's clone has the source node's key count, keys and values, so the copy holds the
source's entries (`Node.entries`) at the source's height. The blocks it owns (`Node.blocks`) are
the call's new live blocks, in the allocator's order (`NewBlocks`, up to the order of
`Node.blocks`).

The code's other paths cannot be taken under the contract:

- a failed allocation ends at `handle_alloc_error` or `raw_vec::handle_error`, stop entries;
- the child clones are never empty (every clone allocates its root), so neither the `unwrap` of
  the first child's root (`unwrap_failed`) nor the fallback `Root::new` for an empty child is
  reached;
- the height check (`assert!(subroot.height() == out_node.height() - 1)`) and the node's capacity
  check (`assert!(idx < CAPACITY)`) hold: a child's clone is at `height - 1`, and a node of the
  copy has fewer keys than the source's at most eleven while it grows;
- the landing pads (the `free`, the two `drop_glue::<BTreeMap>`, `_Unwind_Resume`,
  `panic_in_cleanup`) run only when a callee unwinds, and no callee does: each returns or stops.

Stack: the frame is 192 bytes (the return address, six pushes, 136 bytes of locals); a recursive
call enters 192 bytes below the caller's entry RSP, so a subtree of height `h` needs
`192 * (h + 1)` bytes and the runtime's `Sr` below the deepest frame (`cloneStack`).

The caller, `verifier::layout::tables`, calls it once: the `vec![constant(E::ZERO); n]` of
`Flushes::constraints`, inlined, clones the one-term form it has just built in a fresh leaf
(`malloc(544)`, length `1`) with RDX `0` (`xorl %edx, %edx`). There `h = 0` and `count n = 1`, so
`count n < 2 ^ 64` holds and the stack is `cloneStack Sr 0 = Sr + 192`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

/-- The subtree's count of entries. -/
def count (n : Node) : Nat := n.entries.length

/-- `clone_subtree::<Vec<usize>, verifier::field::E, Global>`. -/
def cloneSubtreeLabel : Label :=
  "_RINvNvXs0_NtNtNtCsgFX3jaOk65H_5alloc11collections5btree3mapINtB8_8BTreeMappppENtNtCskADBYZwJmSU_4core5clone5Clone5clone13clone_subtreeINtNtBe_3vec3VecjENtNtCs2L9M1WNSt1a_8verifier5field1ENtNtBe_5alloc6GlobalEB2u_"

/-- The stack a clone of a subtree of height `h` needs, the runtime's callees needing `Sr`: a frame
of 192 bytes per level. -/
def cloneStack (Sr h : Nat) : Nat := Sr + 192 * (h + 1)

section
variable [Kraken.Labels]

/-- `clone_subtree(node, height)`'s entry, with the runtime at `σ` and `S` bytes of stack: RSI the
subtree `n` at height `h` (RDX), its parent `par` (which the code does not read), its entries'
count a `usize`; the result's 24 bytes at RDI; the result and the subtree's blocks, which are live,
apart, off the stack and none the runtime's; RSP 8 past a multiple of 16 (the ABI's: the code moves
a value through the stack with `vmovaps`); the direction flag clear. The runtime's GOT slots,
`malloc`'s and `memcpy`'s among them, are `RtPre`'s. -/
def ClonePre (rt : Runtime) (S : Nat) (σ : RtState) (h : Nat) (par : Option (BitVec 64 × Nat))
    (n : Node) (m : MachineData) : Prop :=
  let out := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ reg m .rsi = n.addr ∧
    (reg m .rdx).toNat = h ∧ NodeAt m.dmem h par n ∧ count n < 2 ^ 64 ∧ Mapped m.dmem out 24 ∧
    (∀ b ∈ n.blocks, b ∈ σ.live) ∧ Regions σ m S ((out, 24) :: n.blocks)

/-- `clone_subtree`'s return: memory changed only in the result, the runtime's memory, the stack and
what was unmapped; the runtime takes none of the result, and owns only what it owned or what was
unmapped at the entry (the call gives it nothing: `NewBlocks` makes the new blocks the copy's, not
the runtime's). The result is the root `n'` of a copy at height `h`, the parent's link of a root,
holding the subtree's count and entries; the blocks the copy owns are the call's new live blocks;
the direction flag clear; the hole left alone (`HoleKept`). -/
def ClonePost (rt : Runtime) (S : Nat) (σ : RtState) (h : Nat) (n : Node) (m m' : MachineData) :
    Prop :=
  let out := reg m .rdi
  ∃ σ' n' bs, RtPost rt S σ σ' (InRange out 24) m m' ∧ (∀ p, InRange out 24 p → ¬σ'.own p) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    UsizeAt m'.dmem out n'.addr.toNat ∧ UsizeAt m'.dmem (off out 8) h ∧
    UsizeAt m'.dmem (off out 16) (count n) ∧ NodeAt m'.dmem h none n' ∧ n'.entries = n.entries ∧
    bs.Perm n'.blocks ∧ NewBlocks S σ σ' m m' bs ∧ m'.df = false ∧ HoleKept m m'

/-- **`clone_subtree`'s contract**, the runtime's callees needing `Sr` bytes of stack: a failed
allocation ends at a stop entry. -/
def CloneSubtreeSpec [Host] (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ h par n, cloneStack Sr h ≤ S →
    SpecOrStop (Kraken.label! cloneSubtreeLabel) (ClonePre rt S σ h par n) (ClonePost rt S σ h n)

end

end ProverAsm.Bus.X64.LayoutTables.Clone

end
