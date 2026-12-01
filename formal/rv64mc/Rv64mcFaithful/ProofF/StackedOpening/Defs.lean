/-
  Rv64mcFaithful.ProofF.StackedOpening.Defs

  What the drop region of `verify_stacked_opening` (labels 1326 to 1449 of
  `Rv64mc.GenF.Verifier.VerifyStackedOpening`, the drops of its locals before the epilogue) assumes of its callee
  `HoleList::deallocate`, and the ghost blocks it frees.

  **`deallocate`'s contract** (`DeallocSpecT`), a local hypothesis until `ProofF/Alloc/Hyps.lean` states the proved
  one: from the allocator in memory (`AllocAt`) with the block `b` in use, `a0` the `HoleList` (the allocator's static
  plus 8), `a1` the block's address, `a2` the alignment 8 and `a3` a size whose `alignSize` is `b`'s, it returns the
  block's size in `a1` and leaves the allocator in memory without `b`, but for the word `used`, which is larger by
  the block's size (`AllocPend`): the caller's inlined `GlobalAlloc::dealloc` subtracts it. It writes its stack, the
  allocator's static and the heap outside the blocks in use but `b` (`HeapW`), and never stops.

  **`AllocPend ae m h live s`** is `AllocAt` of `m` with its `used` word put back to `h.used`, the word being
  `h.used + s`. `AllocPend.sub` is the caller's store of `used - s`.

  ## Main definitions

  * `DeallocPre`, `DeallocPost`, `DeallocW`, `DeallocSpecT`, `AllocPend`
  * `vecBlocks`: the block of a `Vec` from its pointer and its size in bytes, none where its capacity is zero

  ## Main results

  * `AllocPend.sub`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.CoreH.Tactic

namespace Rv64mc.ProofF.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- The address of the allocator's `used` word. -/
def usedAddr (ae : AllocEnv) : Word := BitVec.ofNat 64 (ae.heap + ae.usedOff)

/-- **The allocator in memory, `used` larger by `s`**: `AllocAt` of `m` with `used` put back. -/
def AllocPend (ae : AllocEnv) (m : MachineState) (h : LHeap) (live : List Hole) (s : Nat) : Prop :=
  AllocAt ae (m.setMem (usedAddr ae) (BitVec.ofNat 64 h.used)) h live ∧ memNat m (ae.heap + ae.usedOff) = h.used + s

/-- **`deallocate`'s precondition** for the block `b`, with the blocks in use `live`. -/
def DeallocPre (env : EnvH) (live : List Hole) (b : Hole) (regs : Reg → Word) (m : MachineState) : Prop :=
  (∃ h, AllocAt env.alloc m h live) ∧ b ∈ live ∧ (regs .x10).toNat = env.alloc.heap + 8 ∧
    (regs .x11).toNat = b.addr ∧ regs .x12 = 8#64 ∧ alignSize (regs .x13).toNat = b.size

/-- **`deallocate`'s postcondition**: the size in `a1`, the allocator without `b` but for `used`. -/
def DeallocPost (env : EnvH) (live : List Hole) (b : Hole) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  (r' .x11).toNat = b.size ∧ ∃ h, AllocPend env.alloc m' h (live.erase b) b.size

/-- **`deallocate`'s write set**: its stack, the allocator's static, the heap outside the blocks in use but `b`. -/
def DeallocW (env : EnvH) (live : List Hole) (b : Hole) : (Reg → Word) → MachineState → Word → Prop :=
  HeapW env live [b] fun _ _ _ => False

/-- **`deallocate`'s total contract**, needing `need` bytes of stack, never stopping. -/
def DeallocSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ live b, HoldsTH env p i need (DeallocPre env live b) (DeallocPost env live b) (DeallocW env live b)

/-- The block of a `Vec` at `ptr` of `bytes` bytes (the capacity times the element's size, as the code computes
it), none where the capacity `cap` is zero. -/
def vecBlocks (cap ptr bytes : Word) : List Hole :=
  if cap = 0#64 then [] else [⟨ptr.toNat, alignSize bytes.toNat⟩]

/-- **The caller's update of `used`**: storing `used - s` puts the allocator in memory. -/
theorem AllocPend.sub {ae : AllocEnv} {m : MachineState} {h : LHeap} {live : List Hole} {s : Nat}
    {a v : Word} (hp : AllocPend ae m h live s) (ha : a = usedAddr ae) (hv : v = m.getMem a - BitVec.ofNat 64 s) :
    AllocAt ae (m.setMem a v) h live := by
  obtain ⟨hat, hu⟩ := hp
  subst ha hv
  have hb : m.getMem (usedAddr ae) - BitVec.ofNat 64 s = BitVec.ofNat 64 h.used := by
    unfold memNat at hu
    apply BitVec.eq_of_toNat_eq
    have hu' : (m.getMem (usedAddr ae)).toNat = h.used + s := hu
    rw [BitVec.toNat_sub, hu', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : h.used + s < 2 ^ 64 := hu' ▸ (m.getMem (usedAddr ae)).isLt
    rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
    omega
  rw [hb]
  exact hat

end Rv64mc.ProofF.StackedOpening
