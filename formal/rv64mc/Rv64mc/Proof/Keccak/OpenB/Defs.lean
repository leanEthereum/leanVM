/-
  Rv64mc.Proof.Keccak.OpenB.Defs

  What `keccak::open`'s no-abort proof (`OpenB`) shares: its budget (`opBudget`: `vec![None; 6]`, `sumcheck` of six
  rounds of count `3`, `eq_kernel` of one and of six coordinates), its callees' second contracts with their heap use
  (`FeoW`, `ScW`, `EkW`, the forms the `Table` theorems give, preconditions unfolded), the entry's facts with no
  abort (`CtxB`) and the words the head's parts carry besides `OpenT`'s (`HW`: `first` at `sp + 0x60`, the ground
  tag).

  ## Main definitions

  * `feoB`, `scB`, `eq1B`, `eq6B`, `opBudget`, `FeoW`, `ScW`, `EkW`, `CtxB`, `HW`

  ## Main results

  * `tag_notIn`, `tag_call`, `hw_keep`, `sp_at`, `len1`, `suffix_placed`
-/

import Rv64mc.Proof.Keccak.OpenB.Loop
import Rv64mc.Proof.Runtime.FromElemOptB
import Rv64mc.Proof.Transcript.SumcheckB
import Rv64mc.Proof.Multilinear.EqKernelB

namespace Rv64mc.Proof.Keccak.OpenB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Keccak.OpenT (Ctx BaseM fr)

/-- `vec![None; 6]`'s budget (`FromElemOptB.feoBudget` at `6`). -/
def feoB : Nat := 96 * 6 + 224

/-- `sumcheck`'s budget at six rounds of count `3` (`SumcheckB.scBudget`). -/
def scB : Nat := 16 * 6 + 7 + 6 * Transcript.SumcheckB.srpS 3

/-- `eq_kernel`'s budget at one coordinate (`EqKernelB.eqBudget`). -/
def eq1B : Nat := 64 * 2 + 160 + Field.ScaledNewB.scaledBudget * 1

/-- `eq_kernel`'s budget at six coordinates. -/
def eq6B : Nat := 64 * 64 + 160 + Field.ScaledNewB.scaledBudget * 6

/-- **`keccak::open`'s budget**: its four allocating callees'. -/
def opBudget (_regs : Reg → Word) (_m : MachineState) : Nat := feoB + scB + eq1B + eq6B

/-- `from_elem::<Option<E>>` with no abort and its heap use (`BoolB1a3.fromElemOptionEW`). -/
def FeoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => Runtime.FromElemOptT.FromElemOptPreT env regs m ∧ Fits env Runtime.FromElemOptB.feoBudget regs m ∧
      Runtime.WinB.Placed env m (regs .x11) 24)
    (fun regs m r' m' => Runtime.CloneT.ClonePostT env 24 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemOptB.feoBudget regs m) SretVecOut

/-- `sumcheck` with no abort and its heap use (`BoolB1c4.sumcheckW`). -/
def ScW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => Transcript.SumcheckT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧
      StreamPlaced env m (regs .x11) ∧ 2 ≤ (regs .x14).toNat ∧ Fits env Transcript.SumcheckB.scBudget regs m)
    (fun regs m r' m' => (Transcript.SumcheckT.PostT env regs m r' m' ∧
      (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → m'.getMem (regs .x11) = 0#64)) ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget regs m)
    Transcript.SumcheckT.Out

/-- `eq_kernel` with no abort and its heap use (`BoolB1bI.eqKernelW`). -/
def EkW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => Multilinear.EqKernelT.PreT env regs m ∧ Fits env Multilinear.EqKernelB.eqBudget regs m ∧
      ((regs .x12).toNat = 0 ∨ Runtime.WinB.Placed env m (regs .x11) (16 * (regs .x12).toNat)))
    (fun regs m r' m' => Multilinear.EqKernelT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Multilinear.EqKernelB.eqBudget regs m)
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- **The entry's facts with no abort**: the stream `Placed`, `8 < depth ≤ 12` (so `slot_bits = 6`), `4 ≤ log_steps`
    with the claim's point of `log_steps - 3` elements, the claim's weights `1600`, `first + count ≤ 2`, the heap
    holding `opBudget`. -/
structure CtxB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop where
  sp : StreamPlaced env m (regs .x11)
  d1 : 8 < (regs .x13).toNat
  d2 : (regs .x13).toNat ≤ 12
  l4 : 4 ≤ (regs .x12).toNat
  pl : (m.getMem (regs .x14 + 40#64)).toNat + 3 = (regs .x12).toNat
  wl : (m.getMem (regs .x14 + 64#64)).toNat = 1600
  fc : (regs .x15).toNat + (regs .x16).toNat ≤ 2
  fit : (env.next m).toNat + (feoB + scB + eq1B + eq6B) ≤ env.heapEnd.toNat

/-- The words the head's parts carry besides `OpenT`'s: `first` (`a5`) at `sp + 0x60`, the ground tag `0`. -/
def HW (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550416#64) = regs .x15 ∧ M.getMem (regs .x11) = 0#64

/-- The transcript is not in a slot of the frame. -/
theorem tag_notIn {env : Env} {ret top c : Word} {regs : Reg → Word} {m M : MachineState} {n : Nat}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hc : 18446744073709550320 ≤ c.toNat) (hn : c.toNat + n ≤ 18446744073709551616) :
    ¬ InRange (top + c) n (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have h1 := hC.tO.1.1
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  simp only [Layouts.Transcript.byteSize] at h1
  unfold InRange
  omega

/-- **The ground tag kept by a call** from `sp` (`top - 1296`) leaving every word below `NEXT` or from `sp` on outside
    what it writes (`hk`) as before, writing no word of the transcript. -/
theorem tag_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (htop : 1296 ≤ top.toNat)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550320#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a) (ho : ¬ out' (regs .x11)) :
    X.getMem (regs .x11) = M.getMem (regs .x11) :=
  hk _ (tag_lt hC hB htop) ho

/-- **`HW` kept** by a memory reading `first`'s word and the ground tag as before. -/
theorem hw_keep {top : Word} {regs : Reg → Word} {M X : MachineState} (h : HW top regs M)
    (h1 : X.getMem (top + 18446744073709550416#64) = M.getMem (top + 18446744073709550416#64))
    (h2 : X.getMem (regs .x11) = M.getMem (regs .x11)) : HW top regs X :=
  ⟨h1.trans h.1, h2.trans h.2⟩

/-- **The stream `Placed` at every part's memory**, from the entry's through `BaseM`'s frame: `open` writes neither
    the proof's address nor the stream's words. -/
theorem sp_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hCB : CtxB env regs m)
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) :
    StreamPlaced env M (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hC.tO
  have hA := hC.tT.2.2.1
  have hS := hC.apST
  have hSP := hC.apSP
  have ha := hC.tT.2.1.lt
  have hq := hC.tT.2.2.2.2.1.lt
  unfold Apart at hA hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hS hSP hO1 hO2 hP1 hP2 ha hq
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine Transcript.TranscriptOkB.StreamPlaced.frame hCB.sp hC.tO hB.1.1 hnx (by omega) ?_ fun k hk => ?_
  · simp only [OpenT.Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega
  · simp only [OpenT.Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega

/-- The segments' coordinates: `point.len - pack_bits = 1` for a point of `log_steps - 3` elements. -/
theorem len1 {l a : Word} (hl : l.toNat + 3 = a.toNat) (h4 : 4 ≤ a.toNat) :
    (l - (a + 18446744073709551612#64)).toNat = 1 := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **A suffix `[k..]` of a live slice `Placed`**. -/
theorem suffix_placed {env : Env} {m M : MachineState} {q l k : Word} (hl : env.Live m q (16 * l.toNat))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (hk : k.toNat ≤ l.toNat) :
    Runtime.WinB.Placed env M (q + k <<< 4) (16 * (l - k).toNat) := by
  have hlt := (env.next m).isLt
  unfold Env.Live at hl
  have e : (l - k).toNat = l.toNat - k.toNat := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hk)]
  have e4 : (k <<< 4).toNat = 16 * k.toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e2 : (q + k <<< 4).toNat = q.toNat + 16 * k.toNat := by rw [BitVec.toNat_add, e4]; omega
  left
  rw [e2, e]
  omega

end Rv64mc.Proof.Keccak.OpenB
