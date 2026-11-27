/-
  Rv64mc.Proof.Bus.TableSumcheckT.Base

  The contract of `verifier::bus::table_sumcheck`'s total proof (`TableSumcheckT`) and what every part keeps. The
  frame is `0x150` bytes (`sp = top - 336`), the thirteen saved registers' slots in the `104` bytes below `top`. The
  transcript is the eighth argument on the stack (`top + 24`, `tr`); the equality point's length and the target are
  the others (`top`, `top + 8`, `top + 16`).

  Every part keeps `BaseM`: `SavedT.MemOk` with the slots and `Out`, the transcript `TranscriptAtT` and its proof's
  address. Since `sret` and the transcript lie at or above `top + 32`, nothing the function or its callees write lies
  below `NEXT` at the entry (`keep_low`) or among the stack arguments (`keep_args`), so the arguments' facts stay
  stated on the entry's memory.

  ## Main definitions

  * `tr`, `Out`, `ESl`, `BusFormsT`, `Ctx`, `PreT`, `RowsT`, `PostT`, `specT`, `Mem`, `BaseM`

  ## Main results

  * `keep_low`, `keep_args`, `base_call`, `tr_keep`, `base_slot`, `base_fresh`
-/

import Rv64mc.Proof.Transcript.NextScalarsT
import Rv64mc.Proof.Layout.FormReprT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Proof.Runtime.WinT
import Rv64mc.Core.AbortStop
import Rv64mc.Gen.Tmpl.Verifier.Bus.TableSumcheck

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Layout.FormReprT (FormsT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

/-- The transcript's address: the stack word at `top + 24`. -/
abbrev tr (m : MachineState) (top : Word) : Word := m.getMem (top + 24#64)

/-- What `table_sumcheck` writes besides its stack and what it allocates: `sret`'s 24 bytes, the transcript's sponge
    and its stream offset. -/
def Out (regs : Reg → Word) (m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) 24 b ∨ InRange (tr m (regs .x2)) Layouts.Sponge.byteSize b ∨
    b = tr m (regs .x2) + BitVec.ofNat 64 Layouts.Transcript.stream_offset

/-- A slice of `n` `E`s at `q` owned by the caller, and none or in a window and 8-byte aligned (`dot`'s). -/
def ESl (env : Env) (m : MachineState) (top q : Word) (n : Nat) : Prop :=
  env.Owned m top q (16 * n) ∧ (n = 0 ∨ InWin env q (16 * n) ∧ q.toNat % 8 = 0)

/-- **`bus_forms`**: `n` `Vec<Form>`s at `q`, none or in a window, 8-byte aligned and below `NEXT`, each a vector
    (`VecT`) of 24-byte `Form`s (`FormsT`). -/
def BusFormsT (env : Env) (m : MachineState) (q : Word) (n : Nat) : Prop :=
  (n = 0 ∨ InWin env q (24 * n) ∧ q.toNat % 8 = 0 ∧ q.toNat + 24 * n ≤ (env.next m).toNat) ∧
    ∀ i, i < n → VecT env m (q + BitVec.ofNat 64 (24 * i)) 24 ∧
      FormsT env m (vecPtr m (q + BitVec.ofNat 64 (24 * i))) (vecLen m (q + BitVec.ofNat 64 (24 * i))).toNat

/-- **The entry's facts** at the stack top `top`: `sret`, the transcript, the slices. -/
structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  wS : InWin env (regs .x10) 24
  aS : (regs .x10).toNat % 8 = 0
  hS : top.toNat + 32 ≤ (regs .x10).toNat
  tT : TranscriptAtT env m (tr m top)
  tO : OwnedT env m top (tr m top)
  hT : top.toNat + 32 ≤ (tr m top).toNat
  apST : Apart (regs .x10) 24 (tr m top) Layouts.Transcript.byteSize
  apSP : Apart (regs .x10) 24 (m.getMem (tr m top + 328#64)) Layouts.Proof.byteSize
  tab : regs .x12 = 0#64 ∨ InWin env (regs .x11) (80 * (regs .x12).toNat) ∧ (regs .x11).toNat % 8 = 0
  log : regs .x14 = 0#64 ∨ InWin env (regs .x13) (8 * (regs .x14).toNat) ∧ (regs .x13).toNat % 8 = 0
  forms : BusFormsT env m (regs .x15) (regs .x16).toNat
  cp : ESl env m top (regs .x17) (regs .x28).toNat
  fp : ESl env m top (regs .x29) (regs .x30).toNat
  eq : m.getMem top = 0#64 ∨ InWin env (regs .x31) (16 * (m.getMem top).toNat) ∧ (regs .x31).toNat % 8 = 0

/-- **The total precondition**: `Ctx` at the entry's stack pointer. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := Ctx env (regs .x2) regs m

/-- **The rows at `a`**: a vector of 48-byte rows, its buffer allocated between `m` and `m'` unless its capacity is
    `0`, each row's point (its first 24 bytes) and values (the next 24) vectors of `E`s. -/
def RowsT (env : Env) (m m' : MachineState) (a : Word) : Prop :=
  VecT env m' a 48 ∧ ((vecCap m' a).toNat = 0 ∨ env.Fresh m m' (vecPtr m' a) (48 * (vecCap m' a).toNat)) ∧
    ∀ j, j < (vecLen m' a).toNat → VecT env m' (vecPtr m' a + BitVec.ofNat 64 (48 * j)) 16 ∧
      VecT env m' (vecPtr m' a + BitVec.ofNat 64 (48 * j) + 24#64) 16

/-- **The total postcondition**: the transcript `TranscriptAtT` and owned again, its proof's address kept, and unless
    `sret` holds `Err` (the niche `-1`), `RowsT` there. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (tr m (regs .x2)) ∧ OwnedT env m' (regs .x2) (tr m (regs .x2)) ∧
    m'.getMem (tr m (regs .x2) + 328#64) = m.getMem (tr m (regs .x2) + 328#64) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → RowsT env m m' (regs .x10))

/-- **The total contract of `table_sumcheck`**: `PreT` to `PostT`, writing at most `Out`, or ending the run with
    `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- The saved registers' offsets, `top - 8` (the return address) down to `top - 104` (`s11`). -/
abbrev slotCs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- The saved registers' values. -/
abbrev slotVs (ret : Word) (regs : Reg → Word) : List Word :=
  [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
    regs .x25, regs .x26, regs .x27]

/-- What every part keeps of memory: `SavedT.MemOk` with the slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Out regs m) slotCs (slotVs ret regs) m M

/-- The saved slots lie in the `104` bytes below `top`. -/
theorem slots : SlotsIn 104 slotCs := slots_le

/-- **What every part keeps**: `Mem`, the transcript `TranscriptAtT`, its proof's address. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (tr m top) ∧
    M.getMem (tr m top + 328#64) = m.getMem (tr m top + 328#64)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The transcript's and `sret`'s words as numbers. -/
theorem Ctx.lts (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    (regs .x10).toNat + 24 ≤ 0xc0000000 ∧ (tr m top).toNat + 360 ≤ 0xc0000000 ∧ top.toNat + 32 ≤ 0xc0000000 := by
  have hl := env.layout
  have := env.heapEnd.isLt
  have h1 := hC.wS
  have h2 := hC.tT.2.1
  have := hC.hS
  have := hC.hT
  unfold InWin at h1 h2
  simp only [Layouts.Transcript.byteSize] at h2
  omega

/-- `Out` lies at or above `top + 32`. -/
theorem out_ge (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) (hx2 : regs .x2 = top)
    {b : Word} (h : Out regs m b) : top.toNat + 32 ≤ b.toNat ∧ b.toNat < 0xc0000000 := by
  have := hC.lts hlim
  have := hC.hS
  have := hC.hT
  unfold Out at h
  rw [hx2] at h
  rcases h with h | h | h
  · unfold InRange at h; omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
  · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]
    simp only [Layouts.Transcript.stream_offset]; omega

/-- **Every word below `NEXT` at the entry is kept.** -/
theorem keep_low (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hB : BaseM env ret top regs m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) {a : Word}
    (ha : a.toNat < (env.next m).toNat) : M.getMem a = m.getMem a := by
  have hl := env.layout
  refine hB.1.1.2.2 a fun h => ?_
  rcases h with h | h | h | h
  · omega
  · omega
  · rw [h] at ha; omega
  · have := out_ge hC hlim hx2 h; omega

/-- **The stack arguments are kept.** -/
theorem keep_args (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) (hx2 : regs .x2 = top)
    (hB : BaseM env ret top regs m M) {a : Word} (h1 : top.toNat ≤ a.toNat) (h2 : a.toNat < top.toNat + 32) :
    M.getMem a = m.getMem a := by
  have hl := env.layout
  have := hB.1.1.2.1
  refine hB.1.1.2.2 a fun h => ?_
  rcases h with h | h | h | h
  · omega
  · omega
  · rw [h] at h1; omega
  · have := out_ge hC hlim hx2 h; omega

/-- The stack arguments, as the code reads them. -/
theorem keep_args4 (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) (hx2 : regs .x2 = top)
    (hB : BaseM env ret top regs m M) :
    M.getMem top = m.getMem top ∧ M.getMem (top + 8#64) = m.getMem (top + 8#64) ∧
      M.getMem (top + 16#64) = m.getMem (top + 16#64) ∧ M.getMem (top + 24#64) = m.getMem (top + 24#64) := by
  have := hC.lts hlim
  exact ⟨keep_args hC hlim hx2 hB (Nat.le_refl _) (by omega), keep_args hC hlim hx2 hB (by tn) (by tn),
    keep_args hC hlim hx2 hB (by tn) (by tn), keep_args hC hlim hx2 hB (by tn) (by tn)⟩

/-- **`BaseM` across a call** from `sp` (`top - 336`) writing at most the frame's words below the slots, words
    allocated since the entry, the sponge and the stream offset, after which the transcript is `TranscriptAtT` with
    its proof's address kept; the frame's words outside the callee's `out` read as before. -/
theorem base_call {X : MachineState} {out' : Word → Prop} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551280#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 336 ≤ a.toNat ∧ a.toNat + 112 ≤ top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) ∨
      InRange (tr m top) Layouts.Sponge.byteSize a ∨
        a = tr m top + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (tr m top)) (hP : X.getMem (tr m top + 328#64) = M.getMem (tr m top + 328#64))
    (hx2 : regs .x2 = top) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, top.toNat - 336 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have rd : ∀ a : Word, top.toNat - 336 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hk a (Tactic.le_of_toNat (by omega)) h2
  refine ⟨⟨hB.1.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_) (fun a h1 h2 => rd a (by omega)
    fun ho => ?_), hT, hP.trans hB.2.2⟩, rd⟩
  · rcases hout a ha with h | h | h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh h
    · exact Tactic.mw_out (Or.inr (Or.inl (hx2 ▸ h)))
    · exact Tactic.mw_out (Or.inr (Or.inr (hx2 ▸ h)))
  · rcases hout a ho with h | h | h | h
    · omega
    · have := env.layout; have := hf.2.1; omega
    · have := hC.hT; unfold InRange at h; omega
    · have := hC.hT; have := hC.lts (by omega)
      have e := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
      simp only [Layouts.Transcript.stream_offset] at e
      omega

/-- **The transcript kept by a call** from `sp` writing at most the frame's words and words allocated since the
    entry. -/
theorem tr_keep {X : MachineState} {out' : Word → Prop} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551280#64) out' M X)
    (hout : ∀ a, out' a → (top.toNat - 336 ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat)) :
    TranscriptAtT env X (tr m top) ∧ X.getMem (tr m top + 328#64) = M.getMem (tr m top + 328#64) := by
  have hl := env.layout
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hnM := hB.1.1.2.1
  have hnm := hB.1.1.1
  have hnX := hf.2.1
  have hlt := hC.lts (by omega)
  have hT := hC.hT
  have hO : OwnedT env M (top + 18446744073709551280#64) (tr m top) :=
    (hC.tO.of_next hnm hB.2.2).mono (by omega)
  obtain ⟨hP1, hP2⟩ := hC.tO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  obtain ⟨-, hT', hP'⟩ := hB
  have h := hT'.frame hO hf hnM (by omega) (fun k hk ho => ?_) (fun k hk ho => ?_)
  · exact ⟨h.1, h.2.2⟩
  · have e : (tr m top + BitVec.ofNat 64 k).toNat = (tr m top).toNat + k :=
      toNat_add_ofNat (by rcases hk with h | h | h <;> omega)
    rcases hout _ ho with h | h <;> omega
  · rw [hP'] at ho
    have e : (m.getMem (tr m top + 328#64) + BitVec.ofNat 64 k).toNat = (m.getMem (tr m top + 328#64)).toNat + k :=
      toNat_add_ofNat (by rcases hk with h | h <;> omega)
    rcases hout _ ho with h | h <;> rcases hP1 with h' | h' <;> omega

/-- **`BaseM` across a store** at a word at or above `NEXT` at the entry and below `top`, given `Mem` after it. -/
theorem base_store {a v : Word} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hM' : Mem env ret top regs m (M.setMem a v))
    (ha : (env.next m).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) : BaseM env ret top regs m (M.setMem a v) := by
  obtain ⟨-, hT, hP⟩ := hB
  obtain ⟨n0, n320, n328, n8, n16⟩ := Transcript.NextScalarsT.tr_words hC.tO hP ha
  have r328 : (M.setMem a v).getMem (tr m top + 328#64) = M.getMem (tr m top + 328#64) :=
    MachineState.getMem_setMem_ne n328
  exact ⟨hM', hT.of_get (MachineState.getMem_setMem_ne n0) (MachineState.getMem_setMem_ne n320) r328
    (MachineState.getMem_setMem_ne n8) (MachineState.getMem_setMem_ne n16), r328.trans hP⟩

/-- **`BaseM` across a store into the frame** below the slots. -/
theorem base_slot {a v : Word} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hlo : top.toNat - 336 ≤ a.toNat)
    (hhi : a.toNat + 112 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hl := env.layout
  have hnM := hB.1.1.2.1
  have hnm := hB.1.1.1
  obtain ⟨h1, n1⟩ := hB.1.slot (a := a) (v := v) slots (F := 336) hlim (by omega) (by omega)
  exact ⟨base_store hC hB h1 ⟨by omega, by omega⟩, n1⟩

/-- **`BaseM` across a store into what the function allocated.** -/
theorem base_fresh {a v : Word} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hl := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨h1, n1⟩ := hB.1.fresh (a := a) (v := v) slots (by omega) hlo hhi
  exact ⟨base_store hC hB h1 ⟨hlo, by omega⟩, n1⟩

/-- **`BaseM` across a call writing nothing of the transcript**: at most the frame's words below the slots and words
    allocated since the entry. -/
theorem base_callF {X : MachineState} {out' : Word → Prop} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551280#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 336 ≤ a.toNat ∧ a.toNat + 112 ≤ top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat))
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hx2 : regs .x2 = top) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, top.toNat - 336 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  obtain ⟨hT, hP⟩ := tr_keep hC hB hlim hf fun a ha => (hout a ha).imp (fun h => ⟨h.1, by omega⟩) id
  exact base_call hC hB hlim hf hc hs (fun a ha => (hout a ha).imp id .inl) hk hT hP hx2

/-- The transcript owned from the stack pointer `top - 336`, in a memory `BaseM` holds of. -/
theorem owned_sp (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) :
    OwnedT env M (top + 18446744073709551280#64) (tr m top) := by
  have : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  exact (hC.tO.of_next hB.1.1.1 hB.2.2).mono (by omega)

/-- A frame slot at `sp + c` (`n` bytes, below the slots) apart from the transcript and its proof. -/
theorem slot_apart (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) {a : Word} {n : Nat}
    (h1 : top.toNat - 336 ≤ a.toNat) (h2 : a.toNat + n ≤ top.toNat) :
    Apart a n (tr m top) Layouts.Transcript.byteSize ∧
      Apart a n (M.getMem (tr m top + 328#64)) Layouts.Proof.byteSize := by
  have hl := env.layout
  have hnM := hB.1.1.2.1
  have hnm := hB.1.1.1
  have := hC.hT
  obtain ⟨hP1, -⟩ := hC.tO.2
  rw [hB.2.2]
  unfold Apart
  simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize] at hP1 ⊢
  omega

end Rv64mc.Proof.Bus.TableSumcheckT
