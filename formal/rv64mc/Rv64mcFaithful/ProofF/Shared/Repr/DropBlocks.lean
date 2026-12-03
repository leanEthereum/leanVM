/-
  Rv64mcFaithful.ProofF.Shared.Repr.DropBlocks

  **The blocks a value owns, in the order its drop frees them**, as functions of memory: the block lists the drops'
  contracts name (`Drop/DropGlueVecVecFormDefs.lean`, `DropGlueVecBusBlockDefs.lean`, `DropGlueLayoutDefs.lean`) and
  the length conditions their preconditions ask. A `Vec<T>` is 24 bytes: `cap` at 0, `ptr` at 8, `len` at 16; its
  buffer is the block `⟨ptr, alignSize (size_of T * cap)⟩` where `cap ≠ 0`, none where `cap = 0` (`oldBlocks`).
  `vecB` lists a vector's elements' blocks element by element (`seqB`), then its buffer. A `BusBlock` is 48 bytes with
  its coordinates `Vec<Form>` at 0; a `Table` is 80 bytes, its padding `Vec<E>` at 0 and its push and pull
  `Vec<Vec<Form>>` at 24 and 48; a `Layout`'s tables are at 0, its bus sides at 24, 48, 72, its placements (24-byte
  elements) at 96 and table log heights (8-byte) at 120.

  Moved from the drops' definitions so that `Shared/` imports no track module; the names keep the drops' namespace,
  `Rv64mc.ProofF.Drop.VecVecForm`.

  ## Main definitions

  * `hcap`, `hptr`, `hlen`, `seqB`, `vecB`, `usizeB`, `formB`, `formsB`, `vvB`, `bbB`, `tableB`, `layoutB`
  * `formOk`, `formsOk`, `vvOk`, `bbOk`, `tableOk`, `layoutOk`, `DropPost`
-/

import Rv64mcFaithful.ProofF.Alloc.Hyps

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)

/-- A `Vec`'s capacity, its header at `a`. -/
def hcap (m : MachineState) (a : Nat) : Nat := memNat m a

/-- A `Vec`'s pointer. -/
def hptr (m : MachineState) (a : Nat) : Nat := memNat m (a + 8)

/-- A `Vec`'s length. -/
def hlen (m : MachineState) (a : Nat) : Nat := memNat m (a + 16)

/-- The blocks of `n` elements of `sz` bytes from `c`, each element's (`f`) in order. -/
def seqB (f : Nat → List Hole) (c sz : Nat) : Nat → List Hole
  | 0 => []
  | n + 1 => f c ++ seqB f (c + sz) sz n

/-- The blocks a `Vec` of `sz`-byte elements at `a` owns: its elements', then its buffer. -/
def vecB (sz : Nat) (f : Nat → List Hole) (m : MachineState) (a : Nat) : List Hole :=
  seqB f (hptr m a) sz (hlen m a) ++ oldBlocks (hcap m a) (hptr m a) sz

/-- A monomial `Vec<usize>`'s buffer. -/
def usizeB (m : MachineState) (a : Nat) : List Hole := oldBlocks (hcap m a) (hptr m a) 8

/-- A `Form`'s blocks: its terms' monomials, then the terms' buffer. -/
def formB (m : MachineState) (a : Nat) : List Hole := vecB 40 (usizeB m) m a

/-- A `Vec<Form>`'s blocks. -/
def formsB (m : MachineState) (a : Nat) : List Hole := vecB 24 (formB m) m a

/-- **A `Vec<Vec<Form>>`'s blocks**, in the order the drop frees them. -/
def vvB (m : MachineState) (a : Nat) : List Hole := vecB 24 (formsB m) m a

/-- A `Form`'s terms: the length at most the capacity. -/
def formOk (m : MachineState) (a : Nat) : Prop := hlen m a ≤ hcap m a

/-- A `Vec<Form>`: the length at most the capacity, every element a `Form`. -/
def formsOk (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ ∀ j < hlen m a, formOk m (hptr m a + 24 * j)

/-- A `Vec<Vec<Form>>`: the length at most the capacity, every element a `Vec<Form>`. -/
def vvOk (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ ∀ k < hlen m a, formsOk m (hptr m a + 24 * k)

/-- **The drop's relation to the live set** (R2-5): exactly the vector's blocks `B` removed, none left in use. -/
def DropPost (live B live' : List Hole) : Prop := live' = live.diff B ∧ ∀ b ∈ B, b ∉ live'

/-- **A `Vec<BusBlock>`'s blocks**, in the order the drop frees them. -/
def bbB (m : MachineState) (a : Nat) : List Hole := vecB 48 (formsB m) m a

/-- A `Vec<BusBlock>`: the length at most the capacity, every `BusBlock`'s coordinates a `Vec<Form>`. -/
def bbOk (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ ∀ k < hlen m a, formsOk m (hptr m a + 48 * k)

/-- **A `Table`'s blocks**: its padding row's buffer, then its push and pull `Vec<Vec<Form>>`s'. -/
def tableB (m : MachineState) (t : Nat) : List Hole :=
  oldBlocks (hcap m t) (hptr m t) 16 ++ vvB m (t + 24) ++ vvB m (t + 48)

/-- **A `Layout`'s blocks**, in the order the drop frees them. -/
def layoutB (m : MachineState) (a : Nat) : List Hole :=
  vecB 80 (tableB m) m a ++ bbB m (a + 24) ++ bbB m (a + 48) ++ bbB m (a + 72) ++
    oldBlocks (hcap m (a + 96)) (hptr m (a + 96)) 24 ++ oldBlocks (hcap m (a + 120)) (hptr m (a + 120)) 8

/-- A `Table`'s flushes: each a `Vec<Vec<Form>>`. -/
def tableOk (m : MachineState) (t : Nat) : Prop := vvOk m (t + 24) ∧ vvOk m (t + 48)

/-- A `Layout`: its tables' length at most their capacity, each table's flushes, and the three bus sides. -/
def layoutOk (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ (∀ k < hlen m a, tableOk m (hptr m a + 80 * k)) ∧ bbOk m (a + 24) ∧ bbOk m (a + 48) ∧
    bbOk m (a + 72)

end Rv64mc.ProofF.Drop.VecVecForm
