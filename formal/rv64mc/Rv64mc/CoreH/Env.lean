/-
  Rv64mc.CoreH.Env

  The link-time environment of the faithful image's contracts (`heap-framework.md` 5.3): today's `Env`
  (`Core/Env.lean`) with the bump allocator's word `NEXT` removed and the allocator `linked_list_allocator` in its
  place (`alloc : AllocEnv`, `Heap/Frame.lean`: the static `ALLOCATOR`, its fields' offsets and the heap's ends).
  The heap ends at `alloc.top`; the order is the heap, the static data, the stack (`layout`). The allocator's static
  lies outside the heap, below the stack and outside the static data (`alloc_ok`), and its fields are 8-byte words
  inside it (`AllocEnv.Fields`).

  Nothing in a contract reads the allocator's state from `EnvH`: that is the ghost `(h, live)` of `AllocAt`, which a
  contract quantifies over (`CoreH/Contract.lean`).

  ## Main definitions

  * `AllocEnv.Fields`, `EnvH`, `AllocEnv.image`

  ## Main results

  * `AllocEnv.image_fields`, `AllocEnv.image_guest`: the image's allocator
-/

import Rv64mc.Heap.Frame

namespace Rv64mc

open RiscvZkvm.Rv64 Rv64mc.Heap

/-- The allocator's fields are 8-byte words, 8-aligned, inside its static, at distinct offsets; `Hole`'s two fields
are distinct 8-aligned words of a hole's 16-byte header. What a proof of the allocator's code needs of the offsets. -/
def AllocEnv.Fields (ae : AllocEnv) : Prop :=
  ae.heap % 8 = 0 ∧ ae.statSize % 8 = 0 ∧
    (∀ o ∈ [ae.firstSizeOff, ae.firstNextOff, ae.bottomOff, ae.topOff, ae.pendingOff, ae.usedOff],
      o % 8 = 0 ∧ o + 8 ≤ ae.statSize) ∧
    [ae.firstSizeOff, ae.firstNextOff, ae.bottomOff, ae.topOff, ae.pendingOff, ae.usedOff].Nodup ∧
    ae.sizeOff % 8 = 0 ∧ ae.nextOff % 8 = 0 ∧ ae.sizeOff + 8 ≤ 16 ∧ ae.nextOff + 8 ≤ 16 ∧ ae.sizeOff ≠ ae.nextOff

/-- **The link-time environment of the faithful image**: `Env` without `NEXT`, with the allocator. -/
structure EnvH where
  /-- The invariant every function keeps: what the static data hold. -/
  Static : MachineState → Prop
  /-- The first address `Static` reads. -/
  staticLo : Word
  /-- The address after the last one `Static` reads. -/
  staticHi : Word
  /-- `Static` reads only the memory in `[staticLo, staticHi)`. -/
  static_frame : ∀ m m' : MachineState,
    (∀ a : Word, staticLo.toNat ≤ a.toNat → a.toNat < staticHi.toNat → m'.getMem a = m.getMem a) →
      Static m → Static m'
  /-- Words of the static data a contract may read, address and value: the constant tables of the image. -/
  data : List (Word × Word)
  /-- Where `Static` holds, each word of `data` is in place. -/
  static_data : ∀ m : MachineState, Static m → ∀ q ∈ data, m.getMem q.1 = q.2
  /-- The lowest address the stack reaches. -/
  stackLimit : Word
  /-- The allocator: its static, its fields' offsets, the heap `[alloc.bottom, alloc.top)`. -/
  alloc : AllocEnv
  /-- The allocator's static outside the heap, below the stack, outside the static data. -/
  alloc_ok : AllocEnv.Ok stackLimit staticLo staticHi alloc
  /-- Its fields are words inside it. -/
  alloc_fields : AllocEnv.Fields alloc
  /-- The heap, the static data and the stack, in this order. -/
  layout : alloc.top ≤ staticLo.toNat ∧ staticLo.toNat ≤ staticHi.toNat ∧ staticHi.toNat ≤ stackLimit.toNat

/-- **The image's allocator** (`guest/src/main.rs`'s `ALLOCATOR`, read from the lift and `-Zprint-type-sizes`): the
static `linked_list_allocator::Heap` at `0xa0002008` (48 bytes: `used` at 0, then `HoleList` at 8, whose `first`
hole is `size` at 8 and `next` at 16, then `bottom` at 24, `top` at 32, `pending_extend` at 40); `Hole`'s `size` at 0
and `next` at 8; the heap `0x20000000..0x78000000` (`HEAP_START`, `HEAP_END`). -/
def AllocEnv.image : AllocEnv where
  heap := 0xa0002008
  statSize := 48
  firstSizeOff := 8
  firstNextOff := 16
  bottomOff := 24
  topOff := 32
  pendingOff := 40
  usedOff := 0
  sizeOff := 0
  nextOff := 8
  bottom := 0x20000000
  top := 0x78000000

theorem AllocEnv.image_fields : AllocEnv.Fields AllocEnv.image := by
  unfold AllocEnv.Fields AllocEnv.image; decide

theorem AllocEnv.image_guest : AllocEnv.Guest AllocEnv.image := ⟨rfl, rfl⟩

namespace EnvH

variable (env : EnvH)

theorem heap_le_static : env.alloc.top ≤ env.staticLo.toNat := env.layout.1

/-- The allocator's static ends at or below `stackLimit`. -/
theorem stat_le_stack : env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat := env.alloc_ok.2.2.2.1

theorem bottom_pos : 0 < env.alloc.bottom := env.alloc_ok.1

end EnvH

end Rv64mc
