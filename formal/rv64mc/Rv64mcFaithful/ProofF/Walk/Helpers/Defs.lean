/-
  Rv64mcFaithful.ProofF.Walk.Helpers.Defs

  **The contracts of the two small helpers `walk` calls that no other track owns**, statements only. Neither uses
  the heap or a frame, so each is a `HoldsTH` over its arguments, as `Keccak/ZipNew.lean`'s.

  * **`Zip<IntoIter<usize, 2>, IntoIter<(u64, u64), 2>>::next`** (`Rv64mc.GenF.Core.Iter.Adapters.Zip.
    ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next`, 27 instructions; `walk`'s labels 752
    and 803): the result's slot (`Option<(usize, (u64, u64))>`, 32 bytes) in `a0`, the `Zip` at `a1` (its first 80 bytes
    read): the first iterator's `alive` range (start, end) at `+0`, `+8`, its two `usize`s at `+0x10`; the second's
    range at `+0x20`, `+0x28`, its two pairs at `+0x30`. Not the general `Zip::next`: the image's, which advances the
    first iterator before it tests the second. Where the first is exhausted it writes `None` (tag `0`); where only the
    second is, it advances the first and writes `None`; otherwise it advances both and writes `Some` (tag `1`) with the
    two items.
  * **`Iter<Table>::fold` with `walk`'s closure 2** (`Rv64mc.GenF.Core.Slice.Iter.IterTable.AsIterator.
    FoldUsizeMapFoldRefTableH135d2bfa`, 32 instructions; `walk`'s label 300): the slice's start in `a0` and end in
    `a1`, it returns the sum of `N_CONSTRAINTS[table.opcode]` over the tables (`nConstraintsOf`'s sum), reading each
    opcode at `+72` of its 80-byte `Table`. An opcode of `6` or more panics (`panic_bounds_check`); the precondition
    excludes it, so the contract never stops. The table `N_CONSTRAINTS` (`d_c48_401b839e`) in the static data is the
    image theorem's hypothesis, not the statement's.

  ## Main definitions

  * `ZipNextPre`, `ZipNextPost`, `ZipNextOut`, `ZipNextC`
  * `FoldPre`, `FoldPost`, `FoldTablesC`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mc.Model.Layout
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.GenF.Layouts

namespace Rv64mc.ProofF.Walk.Helpers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.Shared (ReadOk DstOk)
open Rv64mc.Spec.Transcript (Apart)

/-! ## `Zip<IntoIter<usize, 2>, IntoIter<(u64, u64), 2>>::next` -/

/-- **The call's arguments**: the slot (32 bytes) writable, the `Zip`'s first 80 bytes readable and its two ranges'
starts writable, both 8-aligned and apart; each range within its array (`start ≤ end ≤ 2`). -/
def ZipNextPre (env : EnvH) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ DstOk env (regs .x2) (regs .x10) 32 ∧ (regs .x11).toNat % 8 = 0 ∧
    ReadOk env (regs .x2) (regs .x11) 80 ∧ DstOk env (regs .x2) (regs .x11) 40 ∧
    Apart (regs .x10) 32 (regs .x11) 80 ∧
    (m.getMem (regs .x11)).toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat ∧
    (m.getMem (regs .x11 + 8#64)).toNat ≤ 2 ∧
    (m.getMem (regs .x11 + 0x20#64)).toNat ≤ (m.getMem (regs .x11 + 0x28#64)).toNat ∧
    (m.getMem (regs .x11 + 0x28#64)).toNat ≤ 2

/-- **The result and the `Zip` after the call**, by cases on the two ranges at entry (`a` the first's start, `b`
the second's): the first exhausted, `None` and nothing advanced; the second exhausted, `None` and the first
advanced; otherwise `Some ((usize a), (pair b))` and both advanced. -/
def ZipNextPost (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  let z := regs .x11
  let a := m.getMem z
  let b := m.getMem (z + 0x20#64)
  if a = m.getMem (z + 8#64) then
    m'.getMem (regs .x10) = 0#64 ∧ m'.getMem z = a ∧ m'.getMem (z + 0x20#64) = b
  else if b = m.getMem (z + 0x28#64) then
    m'.getMem (regs .x10) = 0#64 ∧ m'.getMem z = a + 1#64 ∧ m'.getMem (z + 0x20#64) = b
  else
    m'.getMem (regs .x10) = 1#64 ∧
      m'.getMem (regs .x10 + 8#64) = m.getMem (z + BitVec.ofNat 64 (0x10 + 8 * a.toNat)) ∧
      m'.getMem (regs .x10 + 0x10#64) = m.getMem (z + BitVec.ofNat 64 (0x30 + 16 * b.toNat)) ∧
      m'.getMem (regs .x10 + 0x18#64) = m.getMem (z + BitVec.ofNat 64 (0x38 + 16 * b.toNat)) ∧
      m'.getMem z = a + 1#64 ∧ m'.getMem (z + 0x20#64) = b + 1#64

/-- What it writes: the slot, and the `Zip`'s two starts. -/
def ZipNextOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 32) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + 8) ∨
    ((regs .x11).toNat + 0x20 ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + 0x28)

/-- **`Zip<IntoIter<usize, 2>, IntoIter<(u64, u64), 2>>::next` of the image**: `ZipNextPost`; it writes its stack,
the slot and the two starts, and never stops. -/
def ZipNextC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (ZipNextPre env) ZipNextPost (fun regs m a => StackW env (regs .x2) (ZipNextOut regs m) a)

/-! ## `Iter<Table>::fold` (closure 2) -/

/-- **The call's arguments** for the tables `ts`: the start 8-aligned, the end `|ts|` tables (80 bytes each)
further, below `2^64`; each table's opcode word readable, the opcode below `6`. -/
def FoldPre (env : EnvH) (ts : List Model.TableRust) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ (regs .x10).toNat + GenF.Layouts.Table.byteSize * ts.length < 2 ^ 64 ∧
    regs .x11 = regs .x10 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * ts.length) ∧
    ∀ k (h : k < ts.length),
      ReadOk env (regs .x2) (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode))
          8 ∧
        ts[k].opcode < 6 ∧
        m.getMem (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
          BitVec.ofNat 64 ts[k].opcode

/-- **The result**: the tables' constraints' count in `a0`. -/
def FoldPost (ts : List Model.TableRust) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = BitVec.ofNat 64 (ts.map Model.TableRust.nConstraints).sum

/-- **`Iter<Table>::fold` with `walk`'s closure 2, of the image**, for every list of tables: `FoldPost`; it writes
nothing outside its stack, and never stops. -/
def FoldTablesC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ts, HoldsTH env p i need (FoldPre env ts) (FoldPost ts) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

end Rv64mc.ProofF.Walk.Helpers
