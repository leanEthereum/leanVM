/-
  Rv64mc.Proof.Multilinear.EqKernelT.Parts

  The pieces of `eq_kernel`'s total proof (`Proof/Multilinear/EqKernelT`): the contract (`PreT`, `PostT`, `specT`),
  what every part keeps (`Frm`: the saved registers' slots, `SavedT.MemOk`; the result's header at `sret`, `VecT`, its
  length `N` and buffer `q`, allocated since the entry), the loops' invariants and the lemmas that carry `Frm` across a
  store into the buffer (`Frm.store`) and across `Scaler::new` (`Frm.new`) and `Scaler::mul` (`Frm.mul`).

  The frame is `128` bytes: the thirteen saved registers' slots in the `104` bytes below `top`, the `Scaler` in the
  `24` bytes below them, at the stack pointer `top - 128`.

  ## Main definitions

  * `SliceT`, `PreT`, `PostT`, `specT`, `Mem`, `Frm`, `OInv`, `IInv`, `FInv`

  ## Main results

  * `shl_toNat`, `Frm.store`, `Frm.new`, `Frm.mul`
-/

import Rv64mc.Proof.Runtime.FromElemT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Proof.Runtime.VecHdrT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Proof.Multilinear.ScalerMulSafeT
import Rv64mc.Proof.Layout.FormReprT
import Rv64mc.Core.AbortStop
import Rv64mc.Spec.Whir.Basic
import Rv64mc.Gen.Tmpl.Verifier.Multilinear.EqKernel

namespace Rv64mc.Proof.Multilinear.EqKernelT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.ScalerMulSafeT (ScalerOk)

/-- A slice of `n` elements of `E` at `q`: none, or in a window and 8-byte aligned (`TryFromFnT.SliceT`'s form). -/
def SliceT (env : Env) (q : Word) (n : Nat) : Prop :=
  n = 0 ∨ (InWin env q (16 * n) ∧ q.toNat % 8 = 0)

/-- The total precondition: the result's slot (`24` bytes at `a0`) in a window, 8-byte aligned, the caller's; the
    point (`a1`, `a2`) `SliceT`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 24 ∧
    SliceT env (regs .x11) (regs .x12).toNat

/-- The total postcondition: the result a vector of `E`s (`VecT`) of `1 << (len & 63)` elements (`vec!`'s length, the
    point's length `len` in `a2`), its buffer allocated since the entry. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  VecT env m' (regs .x10) 16 ∧ vecLen m' (regs .x10) = 1#64 <<< (regs .x12 &&& 63#64).toNat ∧
    (env.next m).toNat ≤ (vecPtr m' (regs .x10)).toNat

/-- **The total contract of `eq_kernel`**: `PreT` to `PostT`, writing at most the result's header besides its stack
    and what it allocates (the partial contract's `SretOut`), or ending the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop)

/-- What every part keeps of memory: `SavedT.MemOk` with the thirteen saved registers' slots, from `top - 8` (the
    return address) down to `top - 104` (`s11`). -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Spec.Whir.SretOut Layouts.Vec.byteSize regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
      18446744073709551512#64]
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

/-- The saved slots lie in the `104` bytes below `top`. -/
theorem slots : SlotsIn 104
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
      18446744073709551512#64] := slots_le

/-- `Mem`, and the result's header at `sret` (`a0`): a vector (`VecT`) of length `N`, its buffer `q`, of at least `N`
    elements, allocated since the entry, below `NEXT`, 8-byte aligned. -/
def Frm (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word) (M : MachineState) :
    Prop :=
  Mem env ret top regs m M ∧ VecT env M (regs .x10) 16 ∧ vecLen M (regs .x10) = N ∧ vecPtr M (regs .x10) = q ∧
    1 ≤ N.toNat ∧ N.toNat * 16 < 2 ^ 63 ∧ 0x10000000 ≤ q.toNat ∧ q.toNat % 8 = 0 ∧
    q.toNat + 16 * N.toNat ≤ (env.next M).toNat ∧ (env.next m).toNat ≤ q.toNat

/-- The outer loop's head (instruction 40), `k` of the point's `len` coordinates left: the stack pointer, the length
    `N` in `x9`, the buffer `q + 8` in `x24`, the constants `2`, `63`, `1`, `59`, the coordinate `i = len - k` in
    `x19` (below `59`, since `2^(i + 1) ≤ N` before it), the point's cursor `x8` and end `x20`; `Frm`. -/
def OInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x9 = N ∧ R .x24 = q + 8#64 ∧ R .x21 = 2#64 ∧ R .x22 = 63#64 ∧
    R .x23 = 1#64 ∧ R .x25 = 59#64 ∧ (R .x19).toNat + k = (regs .x12).toNat ∧ (R .x19).toNat < 59 ∧
    (R .x8).toNat = (regs .x11).toNat + 16 * (R .x19).toNat ∧
    (R .x20).toNat = (regs .x11).toNat + 16 * (regs .x12).toNat ∧ 1 ≤ k ∧ Frm env ret top regs m N q M

/-- The inner loop's head (instruction 60), `j` of the `h = 2^i` pairs left: `OInv`'s registers, the low half's cursor
    `x18` and the high half's `x26` (each `8` past its element), the high half's end `x27`; `2 h ≤ N`; the scaler at
    the stack pointer `ScalerOk`; `Frm`. -/
def IInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word) (k j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x9 = N ∧ R .x24 = q + 8#64 ∧ R .x21 = 2#64 ∧ R .x22 = 63#64 ∧
    R .x23 = 1#64 ∧ R .x25 = 59#64 ∧ (R .x19).toNat + k = (regs .x12).toNat ∧ (R .x19).toNat + 1 < 59 ∧
    (R .x8).toNat = (regs .x11).toNat + 16 * (R .x19).toNat ∧
    (R .x20).toNat = (regs .x11).toNat + 16 * (regs .x12).toNat ∧ 1 ≤ k ∧
    (R .x18).toNat + 16 * j = q.toNat + 8 + 16 * 2 ^ (R .x19).toNat ∧
    (R .x26).toNat + 16 * j = q.toNat + 8 + 32 * 2 ^ (R .x19).toNat ∧
    (R .x27).toNat = q.toNat + 8 + 32 * 2 ^ (R .x19).toNat ∧ 1 ≤ j ∧ j ≤ 2 ^ (R .x19).toNat ∧
    2 * 2 ^ (R .x19).toNat ≤ N.toNat ∧ ScalerOk env M (top + 18446744073709551488#64) ∧
    Frm env ret top regs m N q M

/-- The exit (instruction 77): the stack pointer, the length `N`; `Frm`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ Frm env ret top regs m N q M

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A shift by `y & 63` as the code computes it, `y` below `64`, without overflow. -/
theorem shl_toNat {c y : Word} (hy : y.toNat < 64) (hc : c.toNat * 2 ^ y.toNat < 2 ^ 64) :
    (c <<< (y &&& 63#64).toNat).toNat = c.toNat * 2 ^ y.toNat := by
  have hm : (y &&& 63#64).toNat = y.toNat := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [hm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hc]

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {N q : Word}

/-- A word of the result's header is apart from the stack below `top` and from what was allocated since the entry. -/
theorem sret_apart {a b : Word}
    (htop : env.stackLimit.toNat ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (hb1 : (regs .x10).toNat ≤ b.toNat) (hb2 : b.toNat < (regs .x10).toNat + 24)
    (ha : (env.next m).toNat ≤ a.toNat ∧ a.toNat < env.heapEnd.toNat ∨
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) : b ≠ a := by
  have := env.layout
  exact Tactic.ne_of_toNat (by omega)

/-- **`Frm` across a store into the buffer**, every word of the stack read as before. -/
theorem Frm.store {M : MachineState} {a : Word} (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (h : Frm env ret top regs m N q M) (hlo : q.toNat ≤ a.toNat) (hhi : a.toNat + 8 ≤ q.toNat + 16 * N.toNat)
    (v : Word) :
    Frm env ret top regs m N q (M.setMem a v) ∧
      ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → (M.setMem a v).getMem b = M.getMem b := by
  have hlay := env.layout
  obtain ⟨hM, hV, hl, hq, h1, h2, h3, h4, h5, h6⟩ := h
  have hnM := hM.1.2.1
  obtain ⟨hM', n1⟩ := hM.fresh (a := a) (v := v) slots (by omega) (by omega) (by omega)
  have hlt := Layout.FormReprT.vecT_lt hV
  have kp : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 →
      (M.setMem a v).getMem b = M.getMem b := fun b hb1 hb2 =>
    MachineState.getMem_setMem_ne (sret_apart (a := a) (by omega) (by have := hM.next_le; omega) ho hb1 hb2
      (.inl ⟨by omega, by omega⟩))
  refine ⟨⟨hM', Layout.FormReprT.vecT_keep hV (by rw [n1]) kp, ?_, ?_, h1, h2, h3, h4, by rw [n1]; exact h5, h6⟩,
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))⟩
  · rw [vecLen_eq, kp _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      ← vecLen_eq, hl]
  · rw [vecPtr_eq, kp _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      ← vecPtr_eq, hq]

/-- **`Frm` across `Scaler::new`** (`m1`, from the stack pointer `top - 128`, writing at most the scaler), every word of
    the saved slots read as before. -/
theorem Frm.new {M m1 : MachineState} {out : Word → Prop} (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (h : Frm env ret top regs m N q M) (hf : env.Frame (top + 18446744073709551488#64) out M m1)
    (hout : ∀ a, out a → InRange (top + 18446744073709551488#64) 24 a)
    (hk : ∀ a : Word, top + 18446744073709551488#64 ≤ a → ¬ out a → m1.getMem a = M.getMem a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551488#64).toNat ≤ a.toNat →
      ¬ out a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (hs : env.Static m1) : Frm env ret top regs m N q m1 := by
  have hlay := env.layout
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  obtain ⟨hM, hV, hl, hq, h1, h2, h3, h4, h5, h6⟩ := h
  have hnm := hM.next_le
  have hnM := hM.1.2.1
  have hlt := Layout.FormReprT.vecT_lt hV
  obtain ⟨hM', -⟩ := hM.call_at slots (by omega) hlim e488 hf
    (fun a ha => by have := hout a ha; unfold InRange at this; omega) hk hc hs
  have kp : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 →
      m1.getMem b = M.getMem b := fun b hb1 hb2 =>
    hk2 b (by omega) fun hb => by have := hout b hb; unfold InRange at this; omega
  refine ⟨hM', Layout.FormReprT.vecT_keep hV hf.1 kp, ?_, ?_, h1, h2, h3, h4, by have := hf.1; omega, h6⟩
  · rw [vecLen_eq, kp _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      ← vecLen_eq, hl]
  · rw [vecPtr_eq, kp _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      ← vecPtr_eq, hq]

/-- **`Frm` and the scaler across `Scaler::mul`** (`m1`, from the stack pointer `top - 128`, writing nothing of the
    caller's). -/
theorem Frm.mul {M m1 : MachineState} (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (h : Frm env ret top regs m N q M) (hS : ScalerOk env M (top + 18446744073709551488#64))
    (hf : env.Frame (top + 18446744073709551488#64) (fun _ => False) M m1)
    (hk : ∀ a : Word, top + 18446744073709551488#64 ≤ a → m1.getMem a = M.getMem a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551488#64).toNat ≤ a.toNat →
      m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (hs : env.Static m1) :
    Frm env ret top regs m N q m1 ∧ ScalerOk env m1 (top + 18446744073709551488#64) := by
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  refine ⟨Frm.new hlim ho h hf (fun _ h => h.elim) (fun a ha _ => hk a ha) (fun a ha _ => hk2 a ha) hc hs,
    hS.keep (by omega) hf.1 fun b hb _ => hk b (Tactic.le_of_toNat hb)⟩

end Rv64mc.Proof.Multilinear.EqKernelT
