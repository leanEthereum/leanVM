/-
  Rv64mc.Proof.Bus.GkrT.Base

  The contract of `verifier::bus::verify_gkr_grand_products` (index 152) and what its parts share (`GkrT`). Passed the
  result's slot (`a0`, a `Result<(E, Vec<E>, Vec<E>), VerifierError>` of 64 bytes: the point's vector, the count root,
  the values' vector; `Err` is the niche `usize::MAX` in its first word), the depth (`a1`) and the transcript (`a2`),
  it returns with the transcript kept and, unless `Err`, both vectors `VecT`.

  The parts keep `BaseM`: `SavedT.MemOk` with the thirteen saved slots (the same offsets as `sumcheck`'s), the
  transcript `TranscriptAtT` and owned at the entry's stack top, its proof's address. `base_call` carries it across a
  call from the frame's stack pointer (`top - 416`) that writes at most the frame below the slots, the sponge and the
  stream offset; `base_fresh` and `base_slot` across a store into what the function allocated or into the frame,
  `base_res` across a store into the result. `VecOk` is a vector's header words' facts (`VecT` without the header's
  window), which the parts keep of vectors whose headers move between frame slots and registers.

  ## Main definitions

  * `Out`, `PreT`, `PostT`, `specT`, `Ctx`, `Mem`, `BaseM`, `VecOk`, `ResOk`

  ## Main results

  * `base_call`, `base_none`, `base_slot`, `base_fresh`, `base_res`, `fr_apart`, `vecOk_of`, `vecT_of`
-/

import Rv64mc.Proof.Transcript.SumcheckT
import Rv64mc.Proof.Runtime.VecHdrT

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

/-- What `verify_gkr_grand_products` writes besides its stack and what it allocates: the 64-byte result, the
    transcript's sponge and its stream offset. -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) 64 b ∨ InRange (regs .x12) Layouts.Sponge.byteSize b ∨
    b = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset

/-- The total precondition: the transcript (`a2`) `TranscriptAtT` and owned with its proof; the 64-byte result
    (`a0`) in a window, 8-byte aligned, owned, apart from the transcript and its proof. The depth (`a1`) is any. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAtT env m (regs .x12) ∧ OwnedT env m (regs .x2) (regs .x12) ∧
    InWin env (regs .x10) 64 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 64 ∧
    Apart (regs .x10) 64 (regs .x12) Layouts.Transcript.byteSize ∧
    Apart (regs .x10) 64 (m.getMem (regs .x12 + 328#64)) Layouts.Proof.byteSize

/-- The result's two vectors, unless `Err`: the point at `+ 0` and the values at `+ 40`, each `VecT`. -/
def ResOk (env : Env) (m : MachineState) (a : Word) : Prop :=
  m.getMem a ≠ 18446744073709551615#64 → VecT env m a 16 ∧ VecT env m (a + 40#64) 16

/-- The total postcondition: the transcript `TranscriptAtT` and owned again, its proof's address kept, `ResOk`. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (regs .x12) ∧ OwnedT env m' (regs .x2) (regs .x12) ∧
    m'.getMem (regs .x12 + 328#64) = m.getMem (regs .x12 + 328#64) ∧ ResOk env m' (regs .x10)

/-- **The total contract of `verify_gkr_grand_products`**: `PreT` to `PostT`, writing at most `Out`, or ending the
    run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- `PreT`'s facts at the stack top `top`, held whole. -/
structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  tT : TranscriptAtT env m (regs .x12)
  tO : OwnedT env m top (regs .x12)
  wS : InWin env (regs .x10) 64
  aS : (regs .x10).toNat % 8 = 0
  oS : env.Owned m top (regs .x10) 64
  apST : Apart (regs .x10) 64 (regs .x12) Layouts.Transcript.byteSize
  apSP : Apart (regs .x10) 64 (m.getMem (regs .x12 + 328#64)) Layouts.Proof.byteSize

/-- The saved slots' offsets from `top`: `top - 8` (the return address) down to `top - 104` (`s11`). -/
abbrev offs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- What every part keeps of memory: `SavedT.MemOk` writing at most `Out`, with the thirteen saved slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Out regs m) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

/-- The saved slots lie in the `104` bytes below `top`. -/
theorem slots : SlotsIn 104 offs := slots_le

/-- What the parts keep: `Mem`, the transcript `TranscriptAtT` and owned at `top`, its proof's address. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (regs .x12) ∧ OwnedT env M top (regs .x12) ∧
    M.getMem (regs .x12 + 328#64) = m.getMem (regs .x12 + 328#64)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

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
    (hlo : env.stackLimit.toNat ≤ a.toNat)
    (hhi : a.toNat + n ≤ top.toNat) :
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

/-- **`BaseM` across a call** from `sp` (`top - 416`) writing at most the frame below the slots, the sponge and the
    stream offset, and leaving the sponge `SpongeT`; what it keeps of the frame and of the heap below `NEXT`. -/
theorem base_call {out' : Word → Prop} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551200#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (hk : ∀ a : Word, top + 18446744073709551200#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hsT : SpongeT env X (regs .x12)) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 416 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a := by
  obtain ⟨hM, hT, hO, hP⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  obtain ⟨_, hwT, hA, _, hQ, _⟩ := id hT
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hO
  have ha := hwT.lt
  have hq := hQ.lt
  unfold Apart at hA
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hq ha hO1 hO2 hP1 hP2
  have h336 : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  have hno : ∀ a : Word, ((regs .x12).toNat + 360 ≤ a.toNat ∨ a.toNat < (regs .x12).toNat) →
      (a.toNat < env.heapEnd.toNat ∨ top.toNat ≤ a.toNat + 104 ∨ a.toNat < top.toNat - 416) → ¬ out' a :=
    fun a h1 h2 h => by
      rcases hout a h with h | h | h
      · omega
      · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
      · have := congrArg BitVec.toNat h; rw [h336] at this; omega
  have hms : ¬ out' (regs .x12 + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ out' (M.getMem (regs .x12 + 328#64) + BitVec.ofNat 64 k) := by
    refine ⟨fun h => ?_, fun k hk => hno _ ?_ ?_⟩
    · rcases hout _ h with h | h | h
      · rw [toNat_add_ofNat (by omega)] at h; omega
      · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; simp only [Layouts.Sponge.byteSize] at h; omega
      · have := congrArg BitVec.toNat h; rw [h336, toNat_add_ofNat (by omega)] at this; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  have hTT := hT.frameS hsT (hO.mono (by rw [hsp]; omega)) hf hnM (by rw [hsp]; omega) hms.1 hms.2
  have rd : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 416 ≤ a.toNat) → ¬ out' a →
      X.getMem a = M.getMem a := fun a h1 h2 => by
    rcases h1 with h1 | h1
    · exact hf.getMem_below_next hnM h1 h2
    · exact hk a (Tactic.le_of_toNat (by omega)) h2
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_) (fun a h1 h2 => rd a (by omega)
    (hno a (by omega) (by omega))), hTT.1, OwnedT.of_next hO hf.1 hTT.2.2, hTT.2.2.trans hP⟩, rd⟩
  rcases hout a ha with h | h | h
  · exact Tactic.mw_stack ⟨by omega, by omega⟩
  · exact Tactic.mw_out (Or.inr (Or.inl h))
  · exact Tactic.mw_out (Or.inr (Or.inr h))

/-- **The sponge kept by a call writing no word of it.** -/
theorem sponge_keep {out' : Word → Prop} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551200#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) :
    SpongeT env X (regs .x12) := by
  obtain ⟨hM, hT, hO, -⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hn0 := hM.1.1
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hlT := hT.2.1.lt
  have hO1 := hO.1.1
  simp only [Layouts.Transcript.byteSize] at hO1 hlT
  have e320 : (regs .x12 + 320#64).toNat = (regs .x12).toNat + 320 := toNat_add_ofNat (k := 320) (by omega)
  refine spongeT_of_get hT.1 (hk _ (by omega) fun h => ?_) (hk _ (by omega) fun h => ?_)
  · have := hout _ h; omega
  · have := hout _ h; omega

/-- **`BaseM` across a call writing at most the frame below the slots.** -/
theorem base_frame {out' : Word → Prop} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551200#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hk : ∀ a : Word, top + 18446744073709551200#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 416 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a := by
  have hnM := hB.1.1.2.1
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  refine base_call hB hlim hf hc hs (fun a h => .inl (hout a h)) hk (sponge_keep hB hlim (fun a h1 h2 => ?_) hout)
  rcases h1 with h1 | h1
  · exact hf.getMem_below_next hnM h1 h2
  · exact hk a (Tactic.le_of_toNat h1) h2

/-- **`BaseM` across a call writing nothing of the caller's.** -/
theorem base_none (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551200#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709551200#64 ≤ a → X.getMem a = M.getMem a) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 416 ≤ a.toNat) → X.getMem a = M.getMem a :=
  have h := base_frame hB hlim hf hc hs (fun _ h => h.elim) (fun a h _ => hk a h)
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
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hlo : top.toNat - 416 ≤ a.toNat)
    (hhi : a.toNat + 112 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hn0 := hB.1.1.1
  obtain ⟨h1, n1⟩ := hB.1.slot (a := a) (v := v) slots (F := 416) hlim hlo (by omega)
  exact ⟨base_store hO hB h1 n1 ⟨by omega, by omega⟩, n1⟩

/-- **`BaseM` across a store into what the function allocated.** -/
theorem base_fresh {a v : Word} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨h1, n1⟩ := hB.1.fresh (a := a) (v := v) slots (by omega) hlo hhi
  exact ⟨base_store hO hB h1 n1 ⟨hlo, by omega⟩, n1⟩

/-- **`BaseM` across a store into the result.** -/
theorem base_res {a v : Word} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hlo : (regs .x10).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (regs .x10).toNat + 64) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  obtain ⟨hM, hT, hO, hP⟩ := hB
  have hlS := hC.wS.lt
  have hlT := hT.2.1.lt
  have hq := hT.2.2.2.2.1.lt
  have hST := hC.apST
  have hSP := hC.apSP
  unfold Apart at hST hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hlT hq hST hSP
  rw [← hP] at hSP
  have hna : a ≠ env.nextAddr := hC.wS.ne_next (by omega) (by omega)
  have hn : env.next (M.setMem a v) = env.next M := Tactic.next_setMem hna
  have hM' : Mem env ret top regs m (M.setMem a v) := by
    refine ⟨Tactic.frame_out hM.1 (Or.inl ⟨by omega, by omega⟩) hna, by rw [MachineState.code_setMem]; exact hM.2.1,
      Tactic.static_store hM.2.2.1 ?_, hM.2.2.2.keep (K := 104) (by omega) (fun x h1 h2 => ?_) slots⟩
    · have := hC.wS; unfold InWin at this; rcases this with h | h <;> omega
    · refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
      rcases hC.oS.1 with h | h
      · have := hM.1.1; have := hM.1.2.1; omega
      · omega
  have rd : ∀ x : Word, (x.toNat + 8 ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 64 ≤ x.toNat) →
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

/-- **`BaseM` after a call** from `sp` (`top - 416`), from its frame alone: as `base_call`. -/
theorem base_post {out' : Word → Prop} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551200#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (hsT : SpongeT env X (regs .x12)) : BaseM env ret top regs m X := by
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  exact (base_call hB hlim hf hc hs hout (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho)
    hsT).1

/-- `NextScalar.Out`'s words from the frame's stack pointer with a slot of `n` bytes at `sp + k`: the slot, the
    sponge, the stream offset. -/
theorem ns_out {r : Reg → Word} {M' : MachineState} {k n : Nat} {a : Word} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (h10 : (r .x10).toNat = top.toNat - 416 + k) (hk : k + n + 104 ≤ 416) (h11 : r .x11 = regs .x12)
    (h : NextScalar.Out n r M' a) :
    (top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  unfold NextScalar.Out at h
  rw [h11] at h
  rcases h with h | h | h
  · unfold InRange at h; exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **What a call keeps of the frame**: every word of the frame (`[top - 416, top)`) outside `[lo, hi)`. -/
def FKeep (top : Word) (lo hi : Nat) (M' m' : MachineState) : Prop :=
  ∀ a : Word, top.toNat - 416 ≤ a.toNat → a.toNat < top.toNat → (a.toNat + 8 ≤ lo ∨ hi ≤ a.toNat) →
    m'.getMem a = M'.getMem a

/-- **`FKeep` from a call's frame** from `sp` (`top - 416`), its `out` the frame's `[lo, hi)`, the sponge and the
    stream offset. -/
theorem fkeep_of {out' : Word → Prop} {lo hi : Nat} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551200#64) out' M X)
    (hout : ∀ a, out' a → (lo ≤ a.toNat ∧ a.toNat < hi) ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    FKeep top lo hi M X := by
  intro a h1 h2 h3
  have hlay := env.layout
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hT := tr_low hO hB
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  have hlT := hB.2.1.2.1.lt
  simp only [Layouts.Transcript.byteSize] at hlT
  refine hf.getMem_above (by omega) (by omega) fun h => ?_
  rcases hout a h with h | h | h
  · omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rcases hT.1 with h' | h' <;> omega
  · have e : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
      toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
    rw [h, e] at h1 h2; rcases hT.1 with h' | h' <;> omega

/-- A word of the frame below `lo` kept by `FKeep`. -/
theorem FKeep.lo {lo hi : Nat} {M' m' : MachineState} {a : Word} (h : FKeep top lo hi M' m')
    (h1 : top.toNat - 416 ≤ a.toNat) (h2 : a.toNat + 8 ≤ lo) (h3 : lo ≤ top.toNat) : m'.getMem a = M'.getMem a :=
  h a h1 (by omega) (.inl h2)

/-- A word of the frame at or above `hi` kept by `FKeep`. -/
theorem FKeep.hi {lo hi : Nat} {M' m' : MachineState} {a : Word} (h : FKeep top lo hi M' m')
    (h1 : top.toNat - 416 ≤ a.toNat) (h2 : hi ≤ a.toNat) (h3 : a.toNat < top.toNat) : m'.getMem a = M'.getMem a :=
  h a h1 h3 (.inr h2)

/-- **A vector's header words' facts**: the buffer `BufT` of `c` elements of 16 bytes at `q`, the length `l` at most
    the capacity, fewer than `2^63` bytes. -/
def VecOk (env : Env) (M : MachineState) (c q l : Word) : Prop :=
  BufT env M c q 16 ∧ l.toNat ≤ c.toNat ∧ c.toNat * 16 < 2 ^ 63

/-- `VecOk` kept as `NEXT` grows. -/
theorem VecOk.mono {c q l : Word} (h : VecOk env M c q l) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    VecOk env X c q l :=
  ⟨h.1.mono hn, h.2⟩

/-- The header words of a `VecT`. -/
theorem vecOk_of {a : Word} (h : VecT env M a 16) :
    VecOk env M (M.getMem a) (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) := by
  obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := h
  have ec : rvCapAt a = a := by simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt a = a + 8#64 := by simp only [rvPtrAt, Layouts.RawVecInner.ptr]
  rw [ec, ep] at hb
  rw [ec] at hc
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hl
  exact ⟨hb, hl, hc⟩

/-- **A header whose words have `VecOk`**, in a window and 8-byte aligned, is a `VecT`. -/
theorem vecT_of {a c q l : Word} (hw : InWin env a 24) (ha : a.toNat % 8 = 0) (h0 : M.getMem a = c)
    (h8 : M.getMem (a + 8#64) = q) (h16 : M.getMem (a + 16#64) = l) (h : VecOk env M c q l) : VecT env M a 16 := by
  have ec : rvCapAt a = a := by simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt a = a + 8#64 := by simp only [rvPtrAt, Layouts.RawVecInner.ptr]
  refine ⟨hw, ⟨hw.sub (Nat.le_refl _) (by simp only [Layouts.RawVecInner.byteSize]; omega), ha, ?_, ?_⟩, ?_⟩
  · rw [ec, ep, h0, h8]; exact h.1
  · rw [ec, h0]; exact h.2.2
  · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, h0, h16]; exact h.2.1

end Rv64mc.Proof.Bus.GkrT
