/-
  Rv64mc.Proof.Runtime.ExtendDesugaredT.Parts

  The pieces of `Vec<(StackWeight, E)>::extend_desugared`'s total proof over `walk`'s `filter_map` of the column
  claims through `ColumnClaim::on_stack` (`Proof/Runtime/ExtendDesugaredT`): the contract, what every part keeps
  (`Mem`, `VecOk`), the loop's invariants, and `kept` (a word the caller owns outside `Out` is the entry's).

  ## Main definitions

  * `Away`, `PreT`, `PostT`, `Out`, `specT`, `Mem`, `VecOk`, `LInv`, `PInv`

  ## Main results

  * `slots`, `kept`
-/

import Rv64mc.Proof.Bus.OnStackT
import Rv64mc.Proof.Runtime.DoReserveT
import Rv64mc.Proof.Runtime.MemcpyT
import Rv64mc.Gen.Tmpl.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45

namespace Rv64mc.Proof.Runtime.ExtendDesugaredT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

/-- `n` bytes from `a` apart from the vector at `s`: from its header's `24` bytes and from its buffer's `80`-byte
    elements of capacity. -/
def Away (m : MachineState) (s a : Word) (n : Nat) : Prop :=
  (a.toNat + n ≤ s.toNat ∨ s.toNat + 24 ≤ a.toNat) ∧
    (a.toNat + n ≤ (vecPtr m s).toNat ∨ (vecPtr m s).toNat + 80 * (vecCap m s).toNat ≤ a.toNat)

/-- The total precondition: the vector (`a0`) of `80`-byte elements (`VecT`), at or above the stack pointer; the
    iterator (`a1`: the claims' cursor and end, the closure's reference to the layout) in a window, 8-byte aligned,
    owned; the claims whole `48`-byte elements, unless none in a window, 8-byte aligned, owned and `Away` from the
    vector; each claim's point `OwnSlice`; the layout (`192` bytes) in a window, 8-byte aligned, owned, `Away` from the
    vector, its placements none or in a window, 8-byte aligned and owned. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VecT env m (regs .x10) 80 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
    InWin env (regs .x11) 24 ∧ (regs .x11).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x11) 24 ∧
    (m.getMem (regs .x11)).toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat ∧
    ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) % 48 = 0 ∧
    (m.getMem (regs .x11 + 8#64) = m.getMem (regs .x11) ∨
      InWin env (m.getMem (regs .x11)) ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) ∧
      (m.getMem (regs .x11)).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (m.getMem (regs .x11))
        ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat) ∧
      Away m (regs .x10) (m.getMem (regs .x11))
        ((m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat)) ∧
    (∀ c : Word, (m.getMem (regs .x11)).toNat ≤ c.toNat → c.toNat + 48 ≤ (m.getMem (regs .x11 + 8#64)).toNat →
      OwnSlice env m (regs .x2) (m.getMem (c + 8#64)) (m.getMem (c + 16#64)).toNat) ∧
    InWin env (m.getMem (regs .x11 + 16#64)) 192 ∧ (m.getMem (regs .x11 + 16#64)).toNat % 8 = 0 ∧
    env.Owned m (regs .x2) (m.getMem (regs .x11 + 16#64)) 192 ∧
    Away m (regs .x10) (m.getMem (regs .x11 + 16#64)) 192 ∧
    ((m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (m.getMem (regs .x11 + 16#64) + 104#64))
        (24 * (m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat) ∧
      (m.getMem (m.getMem (regs .x11 + 16#64) + 104#64)).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (m.getMem (m.getMem (regs .x11 + 16#64) + 104#64))
        (24 * (m.getMem (m.getMem (regs .x11 + 16#64) + 112#64)).toNat))

/-- The total postcondition: the vector `VecT`, its buffer the entry's (pointer and capacity) or allocated since the
    entry. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  VecT env m' (regs .x10) 80 ∧
    ((vecPtr m' (regs .x10) = vecPtr m (regs .x10) ∧ vecCap m' (regs .x10) = vecCap m (regs .x10)) ∨
      (env.next m).toNat ≤ (vecPtr m' (regs .x10)).toNat)

/-- What it writes besides its stack and what it allocates: the vector's header and its buffer at the entry. -/
def Out (regs : Reg → Word) (m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) 24 b ∨ InRange (vecPtr m (regs .x10)) (80 * (vecCap m (regs .x10)).toNat) b

/-- **The total contract of `extend_desugared`**: `PreT` to `PostT`, writing at most `Out`, or `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- What every part keeps of memory: `SavedT.MemOk` with the seven saved registers' slots, from `top - 8` (the
    return address) down to `top - 56` (`s5`). -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Rv64mc.Proof.Runtime.SavedT.MemOk env top (Out regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64]
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21] m M

/-- The saved slots lie in the `56` bytes below `top`. -/
theorem slots : Rv64mc.Proof.Runtime.SavedT.SlotsIn 56
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64] :=
  Rv64mc.Proof.Runtime.SavedT.slots_le

/-- The vector `VecT`, its buffer the entry's or allocated since the entry. -/
def VecOk (env : Env) (regs : Reg → Word) (m M : MachineState) : Prop :=
  VecT env M (regs .x10) 80 ∧
    ((vecPtr M (regs .x10) = vecPtr m (regs .x10) ∧ vecCap M (regs .x10) = vecCap m (regs .x10)) ∨
      (env.next m).toNat ≤ (vecPtr M (regs .x10)).toNat)

/-- The loop's head (instruction 14), `k` claims left before the end `e`: the stack pointer, the vector in `s0`, the
    layout `l` in `s1`, the end in `s3`, `-1` in `s4`, the cursor `a1`; `s6` to `s11` as at the entry; `Mem`,
    `VecOk`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (e l : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551472#64 ∧ R .x8 = regs .x10 ∧ R .x9 = l ∧ R .x19 = e ∧
    R .x20 = 0xffffffffffffffff#64 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧ (R .x11).toNat + 48 * k = e.toNat ∧
    Mem env ret top regs m M ∧ VecOk env regs m M

/-- After `on_stack` (instruction 20), `k` claims left before this one's end: `LInv`'s registers with the next
    cursor in `s5`; `Mem`, `VecOk`. -/
def PInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (e l : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551472#64 ∧ R .x8 = regs .x10 ∧ R .x9 = l ∧ R .x19 = e ∧
    R .x20 = 0xffffffffffffffff#64 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧ (R .x21).toNat + 48 * k = e.toNat ∧
    Mem env ret top regs m M ∧ VecOk env regs m M

/-- **A word the caller owns outside `Out` is the entry's.** -/
theorem kept {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hM : Mem env ret top regs m M)
    (hlim : env.stackLimit.toNat ≤ top.toNat) {b : Word}
    (hb : b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat) (ho : ¬ Out regs m b) :
    M.getMem b = m.getMem b := by
  have hl := env.layout
  have hn := hM.1.2.1
  have hn' := hM.1.1
  refine hM.1.2.2 b fun hw => ?_
  unfold Env.MayWrite at hw
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · subst hw; omega
  · exact ho hw

end Rv64mc.Proof.Runtime.ExtendDesugaredT
