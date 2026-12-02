/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.Defs

  **The contract of `verify_layer`'s `from_iter`** on the faithful image
  (`Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter`, 181 instructions):
  `<Vec<E> as SpecFromIterNested<E, Map<Range<usize>, verify_layer::{closure#5}>>>::from_iter`, the Rust
  `(0..BITS).map(|j| lane_weights[j / 64] * eq_z[j % 64]).collect()`, adapted from the legacy
  `Spec/Keccak/NextWeights.lean` (its Env-free `products` and `products_eq` reused).

  **The arguments.** The result's slot (`sret`, a `Vec<E>`) in `a0`, on the caller's stack. The iterator at `a1`
  (32 bytes): the closure's two captures, `&lane_weights` (an array of 25 `E`) and `&eq_z` (a `Vec<E>`'s header), then
  the range's `start` and `end`. Each region the call reads (`StableAt`) is 8-aligned and on the caller's stack or
  inside a block in use, so that neither the allocation nor the call's stores can change it; `eq_z`'s buffer is one
  of the blocks in use (`EVecAtH` with its blocks in `live`). The `Pre` excludes the three panics: `end ≤ 1600` (no
  lane index past `25`) and `eq_z` at least `64` long (no `j % 64` past it); the capacity overflow follows.
  `verify_layer` calls it with `start = 0`, `end = 1600` and `eq_z = eq_kernel(&local[..6])` (64 elements).

  **The result.** `ContractTH` owning nothing: on return the slot holds a `Vec<E>` of `products` (`Model.limbs` of
  each), whose block (none for an empty range) is fresh and the only one added to the live set. The peak and the
  drift are the buffer's `alignSize`; `HeapStop` at that peak (the allocation's `Err`, `halt`).

  ## Main definitions

  * `StableAt`, `nwP`, `NwPre`, `NwPost`, `NwOut`, `NextWeightsC`

  ## Main results

  * `nwP_le`: the peak at most `25600` bytes, below `2^30`, at every range `verify_layer` can pass
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Spec.Keccak.NextWeights
import Rv64mcFaithful.ProofF.Shared.Repr.Vec

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.Spec.Keccak.NextWeights (products)

/-- **`n` bytes at `a` that stay put under the call**: 8-aligned, on the caller's stack (at or above its `sp`), or
inside a block in use. -/
def StableAt (live : List Hole) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
    ∃ b ∈ live, b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.stop)

/-- **The peak and the drift**: the buffer of `end - start` elements, `alignSize`-charged, none for an empty
range. -/
def nwP (s e : Nat) : Nat := if s < e then alignSize (GenF.Layouts.E.byteSize * (e - s)) else 0

/-- **The precondition**: nothing owned; the slot on the caller's stack; the iterator, `lane_weights` (`ws`, 25
elements) and `eq_z`'s header stable, `eq_z` (`zs`, at least 64 elements) a `Vec<E>` whose blocks are in use; the
range `[s, e)` with `e ≤ 1600`. -/
def NwPre (ws zs : List E) (zbs : List Hole) (s e : Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧
    ((regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ 0xc0000000 ∧
      (regs .x10).toNat % 8 = 0) ∧
    StableAt live (regs .x2) (regs .x11) 32 ∧
    (StableAt live (regs .x2) (m.getMem (regs .x11)) (GenF.Layouts.E.byteSize * 25) ∧ ws.length = 25 ∧
      EListAt m (m.getMem (regs .x11)) (ws.map Model.limbs)) ∧
    (StableAt live (regs .x2) (m.getMem (regs .x11 + 8#64)) GenF.Layouts.Vec.byteSize ∧
      EVecAtH m (m.getMem (regs .x11 + 8#64)) (zs.map Model.limbs) zbs ∧ (∀ b ∈ zbs, b ∈ live) ∧
      64 ≤ zs.length) ∧
    m.getMem (regs .x11 + 16#64) = BitVec.ofNat 64 s ∧ s < 2 ^ 64 ∧
    m.getMem (regs .x11 + 24#64) = BitVec.ofNat 64 e ∧ e ≤ 1600

/-- **The postcondition**: the live set is the entry's with the result's blocks `bs` in front, each fresh, and the
slot holds a `Vec<E>` of `products ws zs s e` owning exactly `bs`. -/
def NwPost (ws zs : List E) (s e : Nat) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bs, live' = bs ++ live ∧ (∀ b ∈ bs, b ∉ live) ∧
    EVecAtH m' (regs .x10) ((products ws zs s e).map Model.limbs) bs

/-- What it writes besides its stack, the allocator's static and the free heap: the slot. -/
def NwOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize

/-- **The total contract of `verify_layer`'s `from_iter`**, for every `lane_weights`, `eq_z` (owning `zbs`) and
range. -/
def NextWeightsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws zs zbs s e, ContractTH env p i need (NwPre ws zs zbs s e) (NwPost ws zs s e) NwOut
    (fun _ _ => nwP s e) (fun _ _ => nwP s e)

/-- **The peak is small**: at most `alignSize (16 * 1600) = 25600` bytes for every range ending by `1600`. -/
theorem nwP_le {s e : Nat} (he : e ≤ 1600) : nwP s e ≤ 25600 := by
  unfold nwP
  split
  · unfold alignSize alignUp minSize
    simp only [GenF.Layouts.E.byteSize]
    rw [Nat.max_eq_left (by omega)]
    omega
  · omega

end Rv64mc.ProofF.Keccak.NextWeights
