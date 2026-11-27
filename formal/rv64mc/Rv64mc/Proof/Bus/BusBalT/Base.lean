/-
  Rv64mc.Proof.Bus.BusBalT.Base

  The contract of `verifier::bus::verify_bus_balance` (index 48) and what its parts share (`BusBalT`). Passed the
  result's slot (`a0`, a `Result<BusResult, VerifierError>` of 120 bytes: the claims, the bytecode point, the point,
  the forms and the totals, five vectors; `Err` is the niche `usize::MAX` in its first word), the `Layout` (`a1`) and
  the transcript (`a2`), it returns with the transcript kept and, unless `Err`, the five vectors `VecT`, each claim's
  point `VecT` and each element of the forms a vector of `Form`s (`BusFormsT`, `table_sumcheck`'s).

  The result and the transcript lie at or above the entry's stack pointer (the caller's frame), so nothing the
  function writes lies below `NEXT` at the entry: every heap object the `Layout` names is kept (`keep_low`). The parts
  keep `BaseM`: `SavedT.MemOk` with the thirteen saved slots (`GkrT.offs`), the transcript `TranscriptAtT` and owned at
  the entry's stack top, its proof's address. The frame is `0x480` bytes (`sp = top - 1152`).

  ## Main definitions

  * `Out`, `BlocksF`, `LayoutT`, `Ctx`, `PreT`, `ClaimsT`, `BusFormsT`, `ResOk`, `PostT`, `specT`, `Mem`, `BaseM`,
    `FKeep`, `FKeepP`, `BQ`

  ## Main results

  * `Ctx.lts`, `out_ge`, `keep_low`, `keep_high`, `keep_lay`, `base_call`, `base_post`, `base_frame`, `base_none`,
    `base_slot`, `base_fresh`,
    `base_res`, `fr_apart`, `frs`, `slot_post`, `fkeep_of`, `fkeepP_of`, `hkeep_of`
  * `bs_slot`, `bq_slot`, `bq_fresh`, `bq_fresh0`, `rd_qf`, `rd_fq`, `next_slot`: stores and reads with literal
    offsets, side conditions by `decide` (macros `rdf`, `rdq`, `nxf`, `nxq`)
-/

import Rv64mc.Proof.Bus.GkrT.Base
import Rv64mc.Proof.Layout.FormReprT
import Rv64mc.Proof.Bytecode.BlocksReprT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (offs slots VecOk HKeep rd_set next_set)

/-- What `verify_bus_balance` writes besides its stack and what it allocates: the 120-byte result, the transcript's
    sponge and its stream offset. -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) 120 b ∨ InRange (regs .x12) Layouts.Sponge.byteSize b ∨
    b = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset

/-- **`n` bus blocks from `q`** (48 bytes each): each one's coordinates (its first 24 bytes) a vector of `Form`s. -/
def BlocksF (env : Env) (m : MachineState) (q : Word) (n : Nat) : Prop :=
  ∀ j, j < n → VecT env m (q + BitVec.ofNat 64 (48 * j)) 24 ∧
    FormsT env m (vecPtr m (q + BitVec.ofNat 64 (48 * j))) (vecLen m (q + BitVec.ofNat 64 (48 * j))).toNat

/-- **The `Layout` at `a`** (192 bytes) its caller owns (at `top`): its tables a vector of 80-byte tables, each one's
    padding (its first 24 bytes) a vector of `E`s; its `push`, `pull` and `count` (at `+ 24`, `+ 48`, `+ 72`) vectors
    of bus blocks (`BlocksF`); its bytecode (the pointer at `+ 0x90`, 32 bytes, owned) whose blocks are a vector of
    24-byte headers, each `Bytecode::new`'s (`BlocksT`). -/
def LayoutT (env : Env) (m : MachineState) (top a : Word) : Prop :=
  InWin env a 192 ∧ a.toNat % 8 = 0 ∧ env.Owned m top a 192 ∧
    (VecT env m a 80 ∧ ∀ i, i < (vecLen m a).toNat → VecT env m (vecPtr m a + BitVec.ofNat 64 (80 * i)) 16) ∧
    (VecT env m (a + 24#64) 48 ∧ BlocksF env m (vecPtr m (a + 24#64)) (vecLen m (a + 24#64)).toNat) ∧
    (VecT env m (a + 48#64) 48 ∧ BlocksF env m (vecPtr m (a + 48#64)) (vecLen m (a + 48#64)).toNat) ∧
    (VecT env m (a + 72#64) 48 ∧ BlocksF env m (vecPtr m (a + 72#64)) (vecLen m (a + 72#64)).toNat) ∧
    (InWin env (m.getMem (a + 144#64)) 32 ∧ (m.getMem (a + 144#64)).toNat % 8 = 0 ∧
      env.Owned m top (m.getMem (a + 144#64)) 32 ∧ VecT env m (m.getMem (a + 144#64)) 24 ∧
      BlocksT env m (vecPtr m (m.getMem (a + 144#64))) (vecLen m (m.getMem (a + 144#64))).toNat)

/-- **The entry's facts** at the stack top `top`: the transcript (`a2`) `TranscriptAtT`, owned, at or above `top`;
    the result (`a0`, 120 bytes) in a window, 8-byte aligned, at or above `top`, apart from the transcript, its proof
    and the `Layout`; the `Layout` (`a1`) `LayoutT`, apart from the transcript. -/
structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  tT : TranscriptAtT env m (regs .x12)
  tO : OwnedT env m top (regs .x12)
  hT : top.toNat ≤ (regs .x12).toNat
  wS : InWin env (regs .x10) 120
  aS : (regs .x10).toNat % 8 = 0
  hS : top.toNat ≤ (regs .x10).toNat
  apST : Apart (regs .x10) 120 (regs .x12) Layouts.Transcript.byteSize
  apSP : Apart (regs .x10) 120 (m.getMem (regs .x12 + 328#64)) Layouts.Proof.byteSize
  apSL : Apart (regs .x10) 120 (regs .x11) 192
  apLT : Apart (regs .x11) 192 (regs .x12) Layouts.Transcript.byteSize
  lay : LayoutT env m top (regs .x11)

/-- **The total precondition**: `Ctx` at the entry's stack pointer. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := Ctx env (regs .x2) regs m

/-- **The claims at `a`**: a vector of 48-byte `ColumnClaim`s, each one's point (its first 24 bytes) a vector of
    `E`s. -/
def ClaimsT (env : Env) (m : MachineState) (a : Word) : Prop :=
  VecT env m a 48 ∧ ∀ j, j < (vecLen m a).toNat → VecT env m (vecPtr m a + BitVec.ofNat 64 (48 * j)) 16

/-- **`bus_forms`**: `n` `Vec<Form>`s at `q`, none or in a window, 8-byte aligned and below `NEXT`, each a vector
    (`VecT`) of 24-byte `Form`s (`FormsT`). The body of `table_sumcheck`'s `BusFormsT`, word for word. -/
def BusFormsT (env : Env) (m : MachineState) (q : Word) (n : Nat) : Prop :=
  (n = 0 ∨ InWin env q (24 * n) ∧ q.toNat % 8 = 0 ∧ q.toNat + 24 * n ≤ (env.next m).toNat) ∧
    ∀ i, i < n → VecT env m (q + BitVec.ofNat 64 (24 * i)) 24 ∧
      FormsT env m (vecPtr m (q + BitVec.ofNat 64 (24 * i))) (vecLen m (q + BitVec.ofNat 64 (24 * i))).toNat

/-- **The result at `a`, unless `Err`**: the claims `ClaimsT`, the bytecode point (`+ 24`), the point (`+ 48`) and
    the totals (`+ 96`) vectors of `E`s, the forms (`+ 72`) a vector of `Vec<Form>`s each `BusFormsT`. -/
def ResOk (env : Env) (m : MachineState) (a : Word) : Prop :=
  m.getMem a ≠ 18446744073709551615#64 →
    ClaimsT env m a ∧ VecT env m (a + 24#64) 16 ∧ VecT env m (a + 48#64) 16 ∧
      (VecT env m (a + 72#64) 24 ∧ BusFormsT env m (vecPtr m (a + 72#64)) (vecLen m (a + 72#64)).toNat) ∧
      VecT env m (a + 96#64) 16

/-- **The total postcondition**: the transcript `TranscriptAtT` and owned again, its proof's address kept,
    `ResOk`. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (regs .x12) ∧ OwnedT env m' (regs .x2) (regs .x12) ∧
    m'.getMem (regs .x12 + 328#64) = m.getMem (regs .x12 + 328#64) ∧ ResOk env m' (regs .x10)

/-- **The total contract of `verify_bus_balance`**: `PreT` to `PostT`, writing at most `Out`, or ending the run with
    `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- What every part keeps of memory: `SavedT.MemOk` writing at most `Out`, with the thirteen saved slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Out regs m) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

/-- What the parts keep: `Mem`, the transcript `TranscriptAtT` and owned at `top`, its proof's address. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (regs .x12) ∧ OwnedT env M top (regs .x12) ∧
    M.getMem (regs .x12 + 328#64) = m.getMem (regs .x12 + 328#64)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {q : Word} {n : Nat}

/-- The result's and the transcript's words as numbers. -/
theorem Ctx.lts (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    (regs .x10).toNat + 120 ≤ 0xc0000000 ∧ (regs .x12).toNat + 360 ≤ 0xc0000000 := by
  have hl := env.layout
  have := env.heapEnd.isLt
  have h1 := hC.wS
  have h2 := hC.tT.2.1
  have := hC.hS
  have := hC.hT
  unfold InWin at h1 h2
  simp only [Layouts.Transcript.byteSize] at h2
  omega

/-- `Out` lies at or above `top`, below the stack's end. -/
theorem out_ge (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) {b : Word} (h : Out regs m b) :
    top.toNat ≤ b.toNat ∧ b.toNat < 0xc0000000 := by
  have := hC.lts hlim
  have := hC.hS
  have := hC.hT
  unfold Out at h
  rcases h with h | h | h
  · unfold InRange at h; omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
  · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]
    simp only [Layouts.Transcript.stream_offset]; omega

/-- **Every word below `NEXT` at the entry is kept.** -/
theorem keep_low (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) {a : Word} (ha : a.toNat < (env.next m).toNat) : M.getMem a = m.getMem a := by
  have hl := env.layout
  have hnx := hB.1.1.2.1
  have hn0 := hB.1.1.1
  refine hB.1.1.2.2 a fun h => ?_
  rcases h with h | h | h | h
  · omega
  · omega
  · rw [h] at ha; omega
  · have := out_ge hC hlim h; omega

/-- **A word at or above `top` outside `Out` is kept.** -/
theorem keep_high (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m M) {a : Word}
    (ha : top.toNat ≤ a.toNat) (ho : ¬ Out regs m a) : M.getMem a = m.getMem a := by
  have hl := env.layout
  have hnx := hB.1.1.2.1
  have hn0 := hB.1.1.1
  refine hB.1.1.2.2 a fun h => ?_
  rcases h with h | h | h | h
  · omega
  · omega
  · rw [h] at ha; omega
  · exact ho h

/-- **The `Layout`'s 192 bytes are kept.** -/
theorem keep_lay (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) {k : Nat} (hk : k < 192) :
    M.getMem (regs .x11 + BitVec.ofNat 64 k) = m.getMem (regs .x11 + BitVec.ofNat 64 k) := by
  have hl := env.layout
  have hw := hC.lay.1.lt
  have hO := hC.lay.2.2.1
  have e : (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := toNat_add_ofNat (by omega)
  rcases hO.1 with h | h
  · exact keep_low hC hlim hB (by omega)
  · refine keep_high hlim hB (by omega) fun ho => ?_
    have h1 := hC.apSL
    have h2 := hC.apLT
    unfold Apart at h1 h2
    simp only [Layouts.Transcript.byteSize] at h2
    unfold Out at ho
    rcases ho with h | h | h
    · unfold InRange at h; omega
    · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
    · have := congrArg BitVec.toNat h
      rw [e, toNat_add_ofNat (by have := hC.lts hlim; simp only [Layouts.Transcript.stream_offset]; omega)] at this
      simp only [Layouts.Transcript.stream_offset] at this; omega

/-- The transcript and its proof lie below `NEXT` at the entry or at or above `top`. -/
theorem tr_low (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M) :
    ((regs .x12).toNat + 360 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x12).toNat) ∧
      ((M.getMem (regs .x12 + 328#64)).toNat + 48 ≤ (env.next m).toNat ∨
        top.toNat ≤ (M.getMem (regs .x12 + 328#64)).toNat) := by
  obtain ⟨⟨h1, -⟩, ⟨h3, -⟩⟩ := hO
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 h3
  rw [hB.2.2.2]
  exact ⟨h1, h3⟩

/-- **A range of the frame is apart from the transcript and its proof.** -/
theorem fr_apart (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M) {a : Word} {n : Nat}
    (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat + n ≤ top.toNat) :
    Apart a n (regs .x12) Layouts.Transcript.byteSize ∧
      Apart a n (M.getMem (regs .x12 + 328#64)) Layouts.Proof.byteSize := by
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hn0 := hB.1.1.1
  obtain ⟨h1, h2⟩ := tr_low hO hB
  unfold Apart
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize]
  constructor
  · rcases h1 with h | h <;> omega
  · rcases h2 with h | h <;> omega

/-- **`BaseM` across a call** from `sp` (`top - 1152`) writing at most the frame below the slots, what it or the
    function allocated, the sponge and the stream offset, and leaving the sponge `SpongeT`; what it keeps of the frame
    and of the heap below `NEXT`. -/
theorem base_call {out' : Word → Prop} (hO0 : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 1152 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hsT : SpongeT env X (regs .x12)) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a := by
  obtain ⟨hM, hT, hO, hP⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hn0 := hM.1.1
  have hnX := hf.2.1
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  obtain ⟨_, hwT, hA, _, hQ, _⟩ := id hT
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hO
  have ha := hwT.lt
  have hq := hQ.lt
  unfold Apart at hA
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hq ha hO1 hO2 hP1 hP2
  have h336 : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  obtain ⟨w1, w2⟩ := tr_low hO0 ⟨hM, hT, hO, hP⟩
  have hms : ¬ out' (regs .x12 + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ out' (M.getMem (regs .x12 + 328#64) + BitVec.ofNat 64 k) := by
    refine ⟨fun h => ?_, fun k hk h => ?_⟩
    · rcases hout _ h with h | h | h | h
      · rw [toNat_add_ofNat (by omega)] at h; omega
      · rw [toNat_add_ofNat (by omega)] at h; rcases w1 with w | w <;> omega
      · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; simp only [Layouts.Sponge.byteSize] at h; omega
      · have := congrArg BitVec.toNat h; rw [h336, toNat_add_ofNat (by omega)] at this; omega
    · have e : (M.getMem (regs .x12 + 328#64) + BitVec.ofNat 64 k).toNat =
          (M.getMem (regs .x12 + 328#64)).toNat + k := toNat_add_ofNat (by omega)
      rcases hout _ h with h | h | h | h
      · rw [e] at h; omega
      · rw [e] at h; rcases w2 with w | w <;> omega
      · unfold InRange at h; rw [e] at h; simp only [Layouts.Sponge.byteSize] at h; omega
      · have := congrArg BitVec.toNat h; rw [h336, e] at this; omega
  have hTT := hT.frameS hsT (hO.mono (by rw [hsp]; omega)) hf hnM (by rw [hsp]; omega) hms.1 hms.2
  have rd : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out' a →
      X.getMem a = M.getMem a := fun a h1 h2 => by
    rcases h1 with h1 | h1
    · exact hf.getMem_below_next hnM h1 h2
    · exact hk a (Tactic.le_of_toNat (by omega)) h2
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_) (fun a h1 h2 => rd a (by omega)
    fun h => ?_), hTT.1, OwnedT.of_next hO hf.1 hTT.2.2, hTT.2.2.trans hP⟩, rd⟩
  · rcases hout a ha with h | h | h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh h
    · exact Tactic.mw_out (Or.inr (Or.inl h))
    · exact Tactic.mw_out (Or.inr (Or.inr h))
  · rcases hout a h with h | h | h | h
    · omega
    · omega
    · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
    · have := congrArg BitVec.toNat h; rw [h336] at this; omega

/-- **The sponge kept by a call writing no word of it.** -/
theorem sponge_keep {out' : Word → Prop} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550464#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → (top.toNat - 1152 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      ((env.next M).toNat ≤ a.toNat ∧ a.toNat < env.heapEnd.toNat)) :
    SpongeT env X (regs .x12) := by
  obtain ⟨hM, hT, hO, -⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hn0 := hM.1.1
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hlT := hT.2.1.lt
  have hO1 := hO.1.1
  simp only [Layouts.Transcript.byteSize] at hO1 hlT
  have e320 : (regs .x12 + 320#64).toNat = (regs .x12).toNat + 320 := toNat_add_ofNat (k := 320) (by omega)
  refine spongeT_of_get hT.1 (hk _ (by omega) fun h => ?_) (hk _ (by omega) fun h => ?_)
  · rcases hout _ h with h | h <;> omega
  · rcases hout _ h with h | h <;> omega

/-- **`BaseM` across a call writing at most the frame below the slots and what it allocated.** -/
theorem base_frame {out' : Word → Prop} (hO0 : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 1152 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      ((env.next M).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat))
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a := by
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  have hnX := hf.2.1
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine base_call hO0 hB hlim hf hc hs (fun a h => ?_) hk
    (sponge_keep (out' := out') hB hlim (fun a h1 h2 => ?_) fun a h => ?_)
  · rcases hout a h with h | h
    · exact .inl h
    · exact .inr (.inl ⟨by omega, h.2⟩)
  · rcases h1 with h1 | h1
    · exact hf.getMem_below_next hnM h1 h2
    · exact hk a (Tactic.le_of_toNat h1) h2
  · rcases hout a h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, by omega⟩

/-- **`BaseM` across a call writing nothing of the caller's.** -/
theorem base_none (hO0 : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = M.getMem a) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a :=
  have h := base_frame hO0 hB hlim hf hc hs (fun _ h => h.elim) (fun a h _ => hk a h)
  ⟨h.1, fun a ha => h.2 a ha id⟩

/-- **`BaseM` across a store** at a word at or above `NEXT` at the entry and below `top`. -/
theorem base_store {a v : Word} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hM' : Mem env ret top regs m (M.setMem a v))
    (hn : env.next (M.setMem a v) = env.next M) (ha : (env.next m).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) := by
  obtain ⟨-, hT, hO', hP⟩ := id hB
  have hw := tr_low hO hB
  have hlT := hT.2.1.lt
  have hq := hT.2.2.2.2.1.lt
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hlT hq
  have rd : ∀ x : Word, (x.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ x.toNat) →
      (M.setMem a v).getMem x = M.getMem x := fun x hx =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have e320 : (regs .x12 + 320#64).toNat = (regs .x12).toNat + 320 := toNat_add_ofNat (by omega)
  have e328 : (regs .x12 + 328#64).toNat = (regs .x12).toNat + 328 := toNat_add_ofNat (by omega)
  have e8 : (M.getMem (regs .x12 + 328#64) + 8#64).toNat = (M.getMem (regs .x12 + 328#64)).toNat + 8 :=
    toNat_add_ofNat (by omega)
  have e16 : (M.getMem (regs .x12 + 328#64) + 16#64).toNat = (M.getMem (regs .x12 + 328#64)).toNat + 16 :=
    toNat_add_ofNat (by omega)
  have r328 := rd (regs .x12 + 328#64) (by rcases hw.1 with h | h <;> omega)
  refine ⟨hM', hT.of_get (rd _ (by rcases hw.1 with h | h <;> omega)) (rd _ (by rcases hw.1 with h | h <;> omega))
    r328 (rd _ (by rcases hw.2 with h | h <;> omega)) (rd _ (by rcases hw.2 with h | h <;> omega)),
    OwnedT.of_next hO' (by rw [hn]) r328, r328.trans hP⟩

/-- **`BaseM` across a store into the frame** below the slots. -/
theorem base_slot {a v : Word} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hlo : top.toNat - 1152 ≤ a.toNat)
    (hhi : a.toNat + 112 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hn0 := hB.1.1.1
  obtain ⟨h1, n1⟩ := hB.1.slot (a := a) (v := v) slots (F := 1152) hlim hlo (by omega)
  exact ⟨base_store hO hB h1 n1 ⟨by omega, by omega⟩, n1⟩

/-- **`BaseM` across a store into what the function allocated.** -/
theorem base_fresh {a v : Word} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨h1, n1⟩ := hB.1.fresh (a := a) (v := v) slots (by omega) hlo hhi
  exact ⟨base_store hO hB h1 n1 ⟨hlo, by omega⟩, n1⟩

/-- **`BaseM` across a store into the result.** -/
theorem base_res {a v : Word} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hlo : (regs .x10).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (regs .x10).toNat + 120) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  obtain ⟨hM, hT, hO, hP⟩ := hB
  have hlS := hC.wS.lt
  have hlT := hT.2.1.lt
  have hq := hT.2.2.2.2.1.lt
  have hST := hC.apST
  have hSP := hC.apSP
  have hS := hC.hS
  unfold Apart at hST hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hlT hq hST hSP
  rw [← hP] at hSP
  have hna : a ≠ env.nextAddr := hC.wS.ne_next (by omega) (by omega)
  have hn : env.next (M.setMem a v) = env.next M := Tactic.next_setMem hna
  have hM' : Mem env ret top regs m (M.setMem a v) := by
    refine ⟨Tactic.frame_out hM.1 (Or.inl ⟨by omega, by omega⟩) hna,
      by rw [MachineState.code_setMem]; exact hM.2.1,
      Tactic.static_store hM.2.2.1 ?_, hM.2.2.2.keep (K := 104) (by omega) (fun x h1 h2 => ?_) slots⟩
    · have := hC.wS; unfold InWin at this; rcases this with h | h <;> omega
    · exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have rd : ∀ x : Word, (x.toNat + 8 ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 120 ≤ x.toNat) →
      (M.setMem a v).getMem x = M.getMem x := fun x hx =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have e320 : (regs .x12 + 320#64).toNat = (regs .x12).toNat + 320 := toNat_add_ofNat (by omega)
  have e328 : (regs .x12 + 328#64).toNat = (regs .x12).toNat + 328 := toNat_add_ofNat (by omega)
  have e8 : (M.getMem (regs .x12 + 328#64) + 8#64).toNat = (M.getMem (regs .x12 + 328#64)).toNat + 8 :=
    toNat_add_ofNat (by omega)
  have e16 : (M.getMem (regs .x12 + 328#64) + 16#64).toNat = (M.getMem (regs .x12 + 328#64)).toNat + 16 :=
    toNat_add_ofNat (by omega)
  have r328 := rd (regs .x12 + 328#64) (by omega)
  exact ⟨⟨hM', hT.of_get (rd _ (by omega)) (rd _ (by omega)) r328 (rd _ (by omega)) (rd _ (by omega)),
    OwnedT.of_next hO (by rw [hn]) r328, r328.trans hP⟩, hn⟩

/-- **`BaseM` after a call** from `sp` (`top - 1152`), from its frame alone: as `base_call`. -/
theorem base_post {out' : Word → Prop} (hO0 : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 1152 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (hsT : SpongeT env X (regs .x12)) : BaseM env ret top regs m X := by
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  exact (base_call hO0 hB hlim hf hc hs hout (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho)
    hsT).1

/-- `NextScalar.Out`'s words from the frame's stack pointer with a slot of `n` bytes at `sp + k`: the slot, the
    sponge, the stream offset. -/
theorem ns_out {r : Reg → Word} {M' : MachineState} {k n : Nat} {a : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h10 : (r .x10).toNat = top.toNat - 1152 + k) (hk : k + n + 104 ≤ 1152) (h11 : r .x11 = regs .x12)
    (h : NextScalar.Out n r M' a) :
    (top.toNat - 1152 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  unfold NextScalar.Out at h
  rw [h11] at h
  rcases h with h | h | h
  · unfold InRange at h; exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **What a call keeps of the frame**: every word of the frame (`[top - 1152, top)`) outside `[lo, hi)`. -/
def FKeep (top : Word) (lo hi : Nat) (M' m' : MachineState) : Prop :=
  ∀ a : Word, top.toNat - 1152 ≤ a.toNat → a.toNat < top.toNat → (a.toNat + 8 ≤ lo ∨ hi ≤ a.toNat) →
    m'.getMem a = M'.getMem a

/-- **What a call keeps of the frame**, for an `out` given as a predicate `P` on addresses. -/
def FKeepP (top : Word) (P : Nat → Prop) (M' m' : MachineState) : Prop :=
  ∀ a : Word, top.toNat - 1152 ≤ a.toNat → a.toNat < top.toNat → ¬ P a.toNat → m'.getMem a = M'.getMem a

/-- **`FKeepP` from a call's frame**, its `out` in `P`, what it allocated, the sponge and the stream offset. -/
theorem fkeepP_of {out' : Word → Prop} {P : Nat → Prop} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X)
    (hout : ∀ a, out' a → P a.toNat ∨ ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    FKeepP top P M X := by
  intro a h1 h2 h3
  have hlay := env.layout
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hT := tr_low hO hB
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  have hnX := hf.2.1
  have hlT := hB.2.1.2.1.lt
  simp only [Layouts.Transcript.byteSize] at hlT
  refine hf.getMem_above (by omega) (by omega) fun h => ?_
  rcases hout a h with h | h | h | h
  · exact h3 h
  · omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rcases hT.1 with h' | h' <;> omega
  · have e : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
      toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
    rw [h, e] at h1 h2; rcases hT.1 with h' | h' <;> omega

/-- **`FKeep` from a call's frame**, its `out` the frame's `[lo, hi)`, what it allocated, the sponge and the stream
    offset. -/
theorem fkeep_of {out' : Word → Prop} {lo hi : Nat} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X)
    (hout : ∀ a, out' a → (lo ≤ a.toNat ∧ a.toNat < hi) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    FKeep top lo hi M X := fun a h1 h2 h3 =>
  fkeepP_of (P := fun x => lo ≤ x ∧ x < hi) hO hB hlim hf hout a h1 h2 (by omega)

/-- **`HKeep` from a call's frame**, its `out` in the frame, the sponge and the stream offset. -/
theorem hkeep_of {out' : Word → Prop} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hf : env.Frame (top + 18446744073709550464#64) out' M X)
    (hout : ∀ a, out' a → top.toNat - 1152 ≤ a.toNat ∨ (env.next M).toNat ≤ a.toNat ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    HKeep env m M X := by
  intro a h1 h2
  have hlay := env.layout
  have hT := tr_low hO hB
  have hnM := hB.1.1.2.1
  have hlT := hB.2.1.2.1.lt
  simp only [Layouts.Transcript.byteSize] at hlT
  refine hf.getMem_below_next hnM h2 fun h => ?_
  rcases hout a h with h | h | h | h
  · omega
  · omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rcases hT.1 with h' | h' <;> omega
  · have e : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
      toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
    rw [h, e] at h1 h2; rcases hT.1 with h' | h' <;> omega

/-- **A range of the frame**: in a window, owned at the frame's stack pointer, apart from the transcript and its
    proof. -/
theorem frs (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) {a : Word} {n : Nat}
    (hlo : top.toNat - 1152 ≤ a.toNat) (hhi : a.toNat + n ≤ top.toNat) :
    InWin env a n ∧ env.Owned M (top + 18446744073709550464#64) a n ∧
      Apart a n (regs .x12) Layouts.Transcript.byteSize ∧
      Apart a n (M.getMem (regs .x12 + 328#64)) Layouts.Proof.byteSize := by
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hap := fr_apart hO hB (a := a) (n := n) (by omega) hhi
  exact ⟨.inr ⟨by omega, by omega⟩, ⟨.inr (by omega), by omega⟩, hap⟩

/-- **A call writing at most a frame slot `[S, S + n)`** and what it allocates: `BaseM`, the rest of the frame and
    the function's heap kept. -/
theorem slot_post {out' : Word → Prop} {S : Word} {kS n : Nat} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (eS : S.toNat = top.toNat - 1152 + kS) (hk : kS + n + 104 ≤ 1152) (hout : ∀ a, out' a → InRange S n a) :
    BaseM env ret top regs m X ∧ FKeep top S.toNat (S.toNat + n) M X ∧ HKeep env m M X := by
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hnM := hB.1.1.2.1
  have hk' : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a :=
    fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho
  refine ⟨(base_frame hO hB hlim hf hc hs (fun a h => .inl ?_) hk').1,
    fkeep_of hO hB hlim hf fun a h => .inl ?_, hkeep_of hO hB hlim hf fun a h => .inl ?_⟩ <;>
  · have := hout a h; unfold InRange at this; omega

/-- A frame slot `top + c` below the saved slots, as a number. -/
theorem slot_nat (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {c : Word}
    (hc1 : 18446744073709550464 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504) :
    top.toNat - 1152 ≤ (top + c).toNat ∧ (top + c).toNat + 112 ≤ top.toNat := by
  have := c.isLt
  rw [BitVec.toNat_add]
  omega

/-- `base_slot` at `top + c`, its bounds on `c` by `decide`. -/
theorem bs_slot (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {c v : Word}
    (hc1 : 18446744073709550464 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504)
    (hB : BaseM env ret top regs m M) : BaseM env ret top regs m (M.setMem (top + c) v) :=
  have h := slot_nat hlim hc1 hc2
  (base_slot hO hB hlim h.1 h.2).1

/-- `BaseM` with a block of `n` bytes at `q` the function allocated. -/
def BQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (n : Nat)
    (M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ (env.next m).toNat ≤ q.toNat ∧ q.toNat + n ≤ (env.next M).toNat

/-- `BQ` across a store into the frame at `top + c`. -/
theorem bq_slot (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {q c v : Word} {n : Nat} (hc1 : 18446744073709550464 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504)
    (h : BQ env ret top regs m q n M) : BQ env ret top regs m q n (M.setMem (top + c) v) := by
  have hs := slot_nat hlim hc1 hc2
  obtain ⟨b, n1⟩ := base_slot hO h.1 hlim hs.1 hs.2
  exact ⟨b, h.2.1, by rw [n1]; exact h.2.2⟩

/-- `BQ` across a store into the block at `q + k`. -/
theorem bq_fresh (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {q v : Word} {n : Nat} (k : Nat) (hk : k + 8 ≤ n) (h : BQ env ret top regs m q n M) :
    BQ env ret top regs m q n (M.setMem (q + BitVec.ofNat 64 k) v) := by
  have hnx := h.1.1.1.2.1
  have := env.heapEnd.isLt
  have e : (q + BitVec.ofNat 64 k).toNat = q.toNat + k := toNat_add_ofNat (by have := h.2.2; omega)
  obtain ⟨b, n1⟩ := base_fresh hO h.1 hlim (a := q + BitVec.ofNat 64 k) (v := v) (by rw [e]; have := h.2.1; omega)
    (by rw [e]; have := h.2.2; omega)
  exact ⟨b, h.2.1, by rw [n1]; exact h.2.2⟩

/-- `BQ` across a store into the block at `q`. -/
theorem bq_fresh0 (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {q v : Word} {n : Nat} (hk : 8 ≤ n) (h : BQ env ret top regs m q n M) :
    BQ env ret top regs m q n (M.setMem q v) := by
  obtain ⟨b, n1⟩ := base_fresh hO h.1 hlim (a := q) (v := v) h.2.1 (by have := h.2.2; omega)
  exact ⟨b, h.2.1, by rw [n1]; exact h.2.2⟩

/-- A read in the frame through a store into a block below the heap's end. -/
theorem rd_qf (hq : q.toNat + n ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {X : MachineState} {c v : Word} {k : Nat} (hk : k + 8 ≤ n) (hc1 : 18446744073709550464 ≤ c.toNat) :
    (X.setMem (q + BitVec.ofNat 64 k) v).getMem (top + c) = X.getMem (top + c) := by
  have := env.layout
  have := c.isLt
  refine rd_set ?_
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A read in the frame through a store at a block's start below the heap's end. -/
theorem rd_qf0 (hq : q.toNat + n ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {X : MachineState} {c v : Word} (hc1 : 18446744073709550464 ≤ c.toNat) :
    (X.setMem q v).getMem (top + c) = X.getMem (top + c) := by
  have := env.layout
  have := c.isLt
  refine rd_set ?_
  rw [BitVec.toNat_add]
  omega

/-- A read in a block below the heap's end through a store into the frame. -/
theorem rd_fq (hq : q.toNat + n ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {X : MachineState} {c v : Word} {k : Nat} (hk : k + 8 ≤ n) (hc1 : 18446744073709550464 ≤ c.toNat) :
    (X.setMem (top + c) v).getMem (q + BitVec.ofNat 64 k) = X.getMem (q + BitVec.ofNat 64 k) := by
  have := env.layout
  have := c.isLt
  refine rd_set ?_
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A read at a block's start below the heap's end through a store into the frame. -/
theorem rd_fq0 (hq : q.toNat + n ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {X : MachineState} {c v : Word} (hc1 : 18446744073709550464 ≤ c.toNat) :
    (X.setMem (top + c) v).getMem q = X.getMem q := by
  have := env.layout
  have := c.isLt
  refine rd_set ?_
  rw [BitVec.toNat_add]
  omega

/-- A store into the frame keeps `NEXT`. -/
theorem next_slot (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {X : MachineState} {c v : Word}
    (hc1 : 18446744073709550464 ≤ c.toNat) : env.next (X.setMem (top + c) v) = env.next X := by
  have := c.isLt
  refine next_set (.inr ?_)
  rw [BitVec.toNat_add]
  omega

/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), offsets summed first. -/
macro "rdf" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]))

set_option hygiene false in
/-- Reads through stores into the frame and into a block `q` (`hQ : q + n ≤ heapEnd`, `hQw : q + n < 2^64`), each
    apart by `decide` on the offsets. -/
macro "rdq" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off, rd_qf hQ hlim,
    rd_qf0 hQ hlim, rd_fq hQ hlim, rd_fq0 hQ hlim, GkrT.rd_q0 hQw, GkrT.rd_0q hQw]))

set_option hygiene false in
/-- `NEXT` through stores into the frame (`hlim`). -/
macro "nxf" : tactic => `(tactic| simp (disch := decide) only [next_slot hlim])

set_option hygiene false in
/-- `NEXT` through stores into the frame and the block `q` (`hQ`). -/
macro "nxq" : tactic => `(tactic| simp (disch := decide) only [next_slot hlim, GkrT.next_q hQ, GkrT.next_q0 hQ])

end Rv64mc.Proof.Bus.BusBalT
