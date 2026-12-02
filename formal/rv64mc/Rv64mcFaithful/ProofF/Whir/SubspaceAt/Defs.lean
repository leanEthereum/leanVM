/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Defs

  **`Subspace::at`'s cut predicates** (`Rv64mc.GenF.Verifier.Whir.Subspace.At`, contract `SubspaceAtC`). The frame
  is `0xc0` bytes below the entry `sp` (`top`): thirteen saved registers at its top (`pro`), the result's slot
  address at `sp`, from `sp + 8` the loop's spills (`spills`: the loop's end `8 c`, the spread's masks, the two
  vectors' pointers), then the result's header (`cap`, `ptr`, `len` at `sp + 0x40`). The loop's head is label 164
  (index 328), the exit label 185 (index 370).

  * `LoopI k`: at the head of iteration `k < c` (`c` the shorter vector's length): the basis after `k` steps in
    `s1` (`bas`), the first `k` elements in the buffer (one block of `alignSize (8 n)` bytes, `n` the roots'
    length, fresh), the frame's words from `sp` up the spills over some `X` holding the saves (`SavedH`) and the
    header (`HdrH`), the length `k` at `sp + 0x50`.
  * `ExitI`: at the exit, the frame's words from `sp` up some `B`'s holding the saves and the header, the length
    `c` at `sp + 0x50`; the buffer's blocks (`BufH`) in use, fresh, its `c` elements.

  ## Main definitions

  * `spF`, `pro`, `spills`, `SavedH`, `HdrH`, `Arr`, `LoopI`, `ExitI`
-/

import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mc.Proof.Whir.SubspaceAtW.Model
import Rv64mc.GenF.Tmpl.Verifier.Whir.Subspace.At
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceAtW (bas)

/-- The frame's stack pointer, `0xc0` below the entry's. -/
abbrev spF (top : Word) : Word := top + 0xffffffffffffff40#64

/-- **The prologue's saves**: the thirteen callee-saved registers below `top`. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 0xfffffffffffffff8#64) (regs .x1)).setMem (top + 0xfffffffffffffff0#64)
    (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
    (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
    (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
    (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).setMem (top + 0xffffffffffffffb0#64)
    (regs .x24)).setMem (top + 0xffffffffffffffa8#64) (regs .x25)).setMem (top + 0xffffffffffffffa0#64)
    (regs .x26)).setMem (top + 0xffffffffffffff98#64) (regs .x27)

/-- **The loop's spills** from `sp + 0x38` down to `sp + 8`, in the code's order: the roots' and the inverses'
pointers, the spread's masks (eight, four, two and one bits), the loop's end `8 c`. -/
def spills (X : MachineState) (top : Word) (c : Nat) (ip rp : Word) : MachineState :=
  ((((((X.setMem (top + 0xffffffffffffff78#64) rp).setMem (top + 0xffffffffffffff70#64) ip).setMem
    (top + 0xffffffffffffff68#64) 0x00ff00ff00ff00ff#64).setMem (top + 0xffffffffffffff60#64)
    0x0f0f0f0f0f0f0f0f#64).setMem (top + 0xffffffffffffff58#64) 0x3333333333333333#64).setMem
    (top + 0xffffffffffffff50#64) 0x5555555555555555#64).setMem (top + 0xffffffffffffff48#64)
    (BitVec.ofNat 64 (8 * c))

/-- **The saves kept in `B`**: its words from `top - 0x68` up are the prologue's. -/
def SavedH (m : MachineState) (top : Word) (regs : Reg → Word) (B : MachineState) : Prop :=
  ∀ a, top + 0xffffffffffffff98#64 ≤ a → B.getMem a = (pro m top regs).getMem a

/-- **The header's words in `B`**: the slot's address at `sp`, the capacity and the pointer at `sp + 0x40`. -/
def HdrH (B : MachineState) (top sret cap ptr : Word) : Prop :=
  B.getMem (spF top) = sret ∧ B.getMem (top + 0xffffffffffffff80#64) = cap ∧
    B.getMem (top + 0xffffffffffffff88#64) = ptr

/-- **The `K`s `xs` from `q`**, one word each, inside a block of `live` starting at `q` when nonempty. -/
def Arr (m : MachineState) (live : List Hole) (q : Word) (xs : List K) : Prop :=
  q.toNat + 8 * xs.length < 2 ^ 64 ∧
    (∀ j (h : j < xs.length), m.getMem (q + BitVec.ofNat 64 (8 * j)) = xs[j].toBitVec) ∧
    (0 < xs.length → ∃ b ∈ live, b.addr = q.toNat ∧ q.toNat + 8 * xs.length ≤ b.stop)

/-- **The loop's head at iteration `k`** (index 328). -/
def LoopI (env : EnvH) (s : Model.SubspaceRust) (live : List Hole) (τ : Nat) (regs : Reg → Word)
    (m : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ (rp ip : Word) (b : Hole) (g : LHeap),
    k < min s.roots.length s.inverses.length ∧ Arr m live rp s.roots ∧ Arr m live ip s.inverses ∧
    R .x2 = spF (regs .x2) ∧ R .x9 = (bas s.roots (BF64.ofBitVec (regs .x12)) k).toBitVec ∧
    R .x19 = BitVec.ofNat 64 b.addr ∧ R .x20 = BitVec.ofNat 64 s.roots.length ∧ R .x21 = BitVec.ofNat 64 (8 * k) ∧
    R .x22 = BitVec.ofNat 64 k ∧ R .x24 = 0x0000ffff0000ffff#64 ∧
    (∃ X, SavedH m (regs .x2) regs X ∧ HdrH X (regs .x2) (regs .x10) (BitVec.ofNat 64 s.roots.length)
      (BitVec.ofNat 64 b.addr) ∧ ∀ a, spF (regs .x2) ≤ a → M.getMem a =
        ((spills X (regs .x2) (min s.roots.length s.inverses.length) ip rp).setMem
          (regs .x2 + 0xffffffffffffff90#64) (BitVec.ofNat 64 k)).getMem a) ∧
    (∀ j (h : j < k) (h' : j < (s.at (BF64.ofBitVec (regs .x12))).length),
      M.getMem (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 (8 * j)) =
        (s.at (BF64.ofBitVec (regs .x12)))[j].toBitVec) ∧
    AllocAt env.alloc M g (b :: live) ∧ b ∉ live ∧ b.size = alignSize (8 * s.roots.length) ∧
    b.stop ≤ τ + alignSize (8 * s.roots.length) ∧ env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧
    b.addr % 8 = 0 ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code

/-- **The exit** (index 370): the frame's words from `sp` up `B`'s, with the length `c` at `sp + 0x50`. -/
def ExitI (env : EnvH) (s : Model.SubspaceRust) (live : List Hole) (τ : Nat) (regs : Reg → Word)
    (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ (ptr : Word) (bufs : List Hole) (g : LHeap) (B : MachineState),
    R .x2 = spF (regs .x2) ∧ SavedH m (regs .x2) regs B ∧
    HdrH B (regs .x2) (regs .x10) (BitVec.ofNat 64 s.roots.length) ptr ∧
    (∀ a, spF (regs .x2) ≤ a → M.getMem a = (B.setMem (regs .x2 + 0xffffffffffffff90#64)
      (BitVec.ofNat 64 (min s.roots.length s.inverses.length))).getMem a) ∧
    BufH ptr (8 * s.roots.length) bufs ∧ ptr.toNat + 8 * s.roots.length < 2 ^ 64 ∧
    (∀ j (h : j < (s.at (BF64.ofBitVec (regs .x12))).length),
      M.getMem (ptr + BitVec.ofNat 64 (8 * j)) = (s.at (BF64.ofBitVec (regs .x12)))[j].toBitVec) ∧
    AllocAt env.alloc M g (bufs ++ live) ∧ PostRel live [] τ (atP s regs m) (bufs ++ live) ∧
    (∀ b ∈ bufs, b ∉ live) ∧ (∀ b ∈ bufs, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top) ∧
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M ∧ env.Static M ∧ M.code = m.code

end Rv64mc.ProofF.Whir.SubspaceAt
