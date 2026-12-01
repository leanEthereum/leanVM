/-
  Rv64mc.Proof.Keccak.OpenT.Base

  The contract of `verifier::keccak::open(transcript, shape, claim, first, count, value)
  -> Result<(Vec<E>, [E; 64], E), VerifierError>` (`PreT`, `PostT`, `specT`) and the invariant its parts carry
  (`BaseM`: `SavedT.MemOk` with the thirteen saved slots, the transcript `TranscriptAtT` and owned, its proof's
  address), carried across calls by `base_call` and across stores by `base_slot`, `base_out`; as
  `VerifyLayerT.Base` for `verify_layer`, with `open`'s frame (`1296` bytes), its result (`1064` bytes: the slot's
  challenges, the row of `64` `E`s, the value) and its claim in `a4`.

  ## Main definitions

  * `ClaimT`, `PreT`, `PostT`, `Out`, `specT`, `Ctx`, `Mem`, `BaseM`

  ## Main results

  * `slots`, `base_call`, `sponge_keep`, `base_none`, `base_store`, `base_slot`, `base_out`, `claim_rd`,
    `claim_keep`, `vec_slice`, `tabW_of_vec`, `vec_keep3`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyT
import Rv64mc.Proof.Transcript.SumcheckT
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Keccak.InstanceWeightsT
import Rv64mc.Proof.Keccak.TryFromFnT
import Rv64mc.Proof.Keccak.LinearTransposeT
import Rv64mc.Proof.Runtime.FromIterET
import Rv64mc.Proof.Runtime.FromIterOptT
import Rv64mc.Proof.Field.ESumRangeT
import Rv64mc.Proof.Field.ESumRcBitsT
import Rv64mc.Proof.Field.ESumLaneT
import Rv64mc.Proof.Multilinear.EqKernelT
import Rv64mc.Proof.Multilinear.PolyEvalSafeT
import Rv64mc.Proof.Keccak.VerifyLayerT.Base
import Rv64mc.Proof.Runtime.FromElemOptT
import Rv64mc.Proof.Runtime.MemsetT
import Rv64mc.Proof.Runtime.MemWrappersT
import Rv64mc.Gen.Tmpl.Verifier.Keccak.Open

namespace Rv64mc.Proof.Keccak.OpenT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

/-- A `Claim` (`VerifyLayerT.ClaimT`). -/
abbrev ClaimT (env : Env) (m : MachineState) (c : Word) : Prop := VerifyLayerT.ClaimT env m c

/-- The total precondition: the transcript (`a1`) `TranscriptAtT` and owned with its proof; the result (`a0`,
    `1064` bytes) in a window, 8-byte aligned, owned, apart from the transcript and its proof; the claim (`a4`)
    `ClaimT`, owned, apart from the transcript and from the result. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAtT env m (regs .x11) ∧ OwnedT env m (regs .x2) (regs .x11) ∧
    InWin env (regs .x10) 1064 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 1064 ∧
    Apart (regs .x10) 1064 (regs .x11) Layouts.Transcript.byteSize ∧
    Apart (regs .x10) 1064 (m.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize ∧
    ClaimT env m (regs .x14) ∧ env.Owned m (regs .x2) (regs .x14) 88 ∧
    Apart (regs .x14) 88 (regs .x11) Layouts.Transcript.byteSize ∧ Apart (regs .x14) 88 (regs .x10) 1064

/-- The total postcondition: the transcript `TranscriptAtT` and owned again, its proof's address kept, and, unless
    the result holds `Err` (the niche `-1` in its first word), the slot's challenges at the result's start a vector
    (`VecT`). -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (regs .x11) ∧ OwnedT env m' (regs .x2) (regs .x11) ∧
    m'.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env m' (regs .x10) 16)

/-- What `open` writes besides its stack and what it allocates: the result's `1064` bytes, the sponge, the
    stream offset. -/
abbrev Out (regs : Reg → Word) (m : MachineState) : Word → Prop := NextScalar.Out 1064 regs m

/-- **The total contract of `keccak::open`**: `PreT` to `PostT`, writing at most `Out`, or ending the run with
    `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- The entry's facts the parts carry whole. -/
structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  tT : TranscriptAtT env m (regs .x11)
  tO : OwnedT env m top (regs .x11)
  wS : InWin env (regs .x10) 1064
  aS : (regs .x10).toNat % 8 = 0
  oS : env.Owned m top (regs .x10) 1064
  apST : Apart (regs .x10) 1064 (regs .x11) Layouts.Transcript.byteSize
  apSP : Apart (regs .x10) 1064 (m.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize
  cC : ClaimT env m (regs .x14)
  oC : env.Owned m top (regs .x14) 88
  apCT : Apart (regs .x14) 88 (regs .x11) Layouts.Transcript.byteSize
  apCS : Apart (regs .x14) 88 (regs .x10) 1064

/-- What every part keeps of memory: `SavedT.MemOk` with the thirteen saved registers' slots, from `top - 8` (the
    return address) down to `top - 104` (`s11`). -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Out regs m)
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
      18446744073709551512#64] :=
  slots_le

/-- What the parts keep: `Mem`, the transcript `TranscriptAtT` and owned, its proof's address. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (regs .x11) ∧ OwnedT env M top (regs .x11) ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`BaseM` across a call** from `sp` (`top - 1296`) writing at most words of the frame below the slots, the
    result, the transcript's sponge and its stream offset, and leaving the sponge `SpongeT`; every other word of the
    frame read as before. -/
theorem base_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550320#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x10) 1064 a ∨
      InRange (regs .x11) Layouts.Sponge.byteSize a ∨
        a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (hk : ∀ a : Word, top + 18446744073709550320#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hsT : SpongeT env X (regs .x11)) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, top.toNat - 1296 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  obtain ⟨hM, hT, hO, hP⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hsp : (top + 18446744073709550320#64).toNat = top.toNat - 1296 := by tn
  obtain ⟨_, hwT, hA, _, hQ, _⟩ := id hT
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hO
  have ha := hwT.lt
  have hq := hQ.lt
  have hS := hC.apST
  have hSP := hC.apSP
  rw [← hP] at hSP
  unfold Apart at hA hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hq ha hO1 hO2 hP1 hP2 hS hSP
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  have hno : ∀ a : Word, ((regs .x11).toNat + 360 ≤ a.toNat ∨ a.toNat < (regs .x11).toNat) →
      ((regs .x10).toNat + 1064 ≤ a.toNat ∨ a.toNat < (regs .x10).toNat) →
      (a.toNat < env.heapEnd.toNat ∨ top.toNat ≤ a.toNat + 104) → ¬ out' a := fun a h1 h3 h2 h => by
    rcases hout a h with h | h | h | h
    · omega
    · unfold InRange at h; omega
    · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
    · have := congrArg BitVec.toNat h; rw [h336] at this; omega
  have hms : ¬ out' (regs .x11 + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ out' (M.getMem (regs .x11 + 328#64) + BitVec.ofNat 64 k) := by
    refine ⟨fun h => ?_, fun k hk => hno _ ?_ ?_ ?_⟩
    · rcases hout _ h with h | h | h | h
      · rw [toNat_add_ofNat (by omega)] at h; omega
      · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; omega
      · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; simp only [Layouts.Sponge.byteSize] at h; omega
      · have := congrArg BitVec.toNat h; rw [h336, toNat_add_ofNat (by omega)] at this; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  have hTT := hT.frameS hsT (hO.mono (by rw [hsp]; omega)) hf hnM (by rw [hsp]; omega) hms.1 hms.2
  have rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hk a (Tactic.le_of_toNat (by omega)) h2
  have hnm := hM.1.1
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_) (fun a h1 h2 => rd a (by omega)
    (hno a (by omega) (by have := hC.oS.1; omega) (by omega))), hTT.1, OwnedT.of_next hO hf.1 hTT.2.2,
    hTT.2.2.trans hP⟩, rd⟩
  rcases hout a ha with h | h | h | h
  · exact Tactic.mw_stack ⟨by omega, by omega⟩
  · exact Tactic.mw_out (Or.inl h)
  · exact Tactic.mw_out (Or.inr (Or.inl h))
  · exact Tactic.mw_out (Or.inr (Or.inr h))

/-- **The sponge kept by a call writing no word of it**, the transcript owned by the caller. -/
theorem sponge_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550320#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → (top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x10) 1064 a) :
    SpongeT env X (regs .x11) := by
  obtain ⟨hM, hT, hO, -⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hsp : (top + 18446744073709550320#64).toNat = top.toNat - 1296 := by tn
  have hlT := hT.2.1.lt
  have hO1 := hO.1.1
  have hS := hC.apST
  unfold Apart at hS
  simp only [Layouts.Transcript.byteSize] at hO1 hlT hS
  have e320 : (regs .x11 + 320#64).toNat = (regs .x11).toNat + 320 := toNat_add_ofNat (k := 320) (by omega)
  refine spongeT_of_get hT.1 (hk _ (by omega) fun h => ?_) (hk _ (by omega) fun h => ?_)
  · rcases hout _ h with h | h
    · omega
    · unfold InRange at h; omega
  · rcases hout _ h with h | h
    · omega
    · unfold InRange at h; omega

/-- **`BaseM` and the frame across a call writing nothing outside its stack.** -/
theorem base_none {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550320#64) (fun _ => False) M X) (hc : X.code = M.code) (hs : env.Static X)
    (k1 : ∀ a : Word, top + 18446744073709550320#64 ≤ a → X.getMem a = M.getMem a)
    (k2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550320#64).toNat ≤ a.toNat →
      X.getMem a = M.getMem a) :
    BaseM env ret top regs m X ∧ ∀ a : Word, top.toNat - 1296 ≤ a.toNat → X.getMem a = M.getMem a :=
  have h := base_call hB hC hlim hf hc hs (fun _ h => h.elim) (fun a h _ => k1 a h)
    (sponge_keep (out' := fun _ => False) hB hC hlim (fun a h _ => k2 a h) fun _ h => h.elim)
  ⟨h.1, fun a ha => h.2 a ha id⟩

/-- **`BaseM` across a store** at a word at or above `NEXT` at the entry and below `top`. -/
theorem base_store {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hM' : Mem env ret top regs m (M.setMem a v)) (hn : env.next (M.setMem a v) = env.next M)
    (ha : (env.next m).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) := by
  obtain ⟨-, hT, hO', hP⟩ := hB
  have hw := Transcript.SumcheckRoundPolyT.tr_words hO hT hP
  have hlT := hT.2.1.lt
  have hq := hT.2.2.2.2.1.lt
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hlT hq
  have rd : ∀ x : Word, (x = regs .x11 ∨ x = regs .x11 + 320#64 ∨ x = regs .x11 + 328#64 ∨
      x = M.getMem (regs .x11 + 328#64) + 8#64 ∨ x = M.getMem (regs .x11 + 328#64) + 16#64) →
      (M.setMem a v).getMem x = M.getMem x := fun x hx =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hw x hx; omega))
  have r328 := rd _ (.inr (.inr (.inl rfl)))
  exact ⟨hM', hT.of_get (rd _ (.inl rfl)) (rd _ (.inr (.inl rfl))) r328 (rd _ (.inr (.inr (.inr (.inl rfl)))))
    (rd _ (.inr (.inr (.inr (.inr rfl))))), OwnedT.of_next hO' (by rw [hn]) r328, r328.trans hP⟩

/-- **`BaseM` across a store into the frame** below the slots. -/
theorem base_slot {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlo : top.toNat - 1296 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  obtain ⟨h1, n1⟩ := hB.1.slot (a := a) (v := v) slots (F := 1296) hlim (by omega) (by omega)
  exact ⟨base_store hB hO h1 n1 ⟨by omega, by omega⟩, n1⟩

/-- `base_slot`'s `BaseM` alone, for chains of stores. -/
theorem base_slot' {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlo : top.toNat - 1296 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) :=
  (base_slot hB hO hlim hnx hlo hhi).1

/-- **A word outside the frame read through a store into it** (`top + c`, `c` of the last `1296` bytes below
    `2 ^ 64`). -/
theorem getMem_setMem_frame {M : MachineState} {x top c v : Word} (hc : 18446744073709550320 ≤ c.toNat)
    (htop : 1296 ≤ top.toNat) (hx : x.toNat + 1296 < top.toNat ∨ top.toNat ≤ x.toNat) :
    (M.setMem (top + c) v).getMem x = M.getMem x := by
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  omega

/-- The claim lies outside the frame: below `NEXT` at the entry (so below the stack's limit), or at or above
    `top`. -/
theorem claim_out {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {c : Word}
    (hk : c.toNat < 88) :
    (regs .x14 + c).toNat + 1296 < top.toNat ∨ top.toNat ≤ (regs .x14 + c).toNat := by
  have hlay := env.layout
  have hlC := hC.cC.1.lt
  have e : (regs .x14 + c).toNat = (regs .x14).toNat + c.toNat := by rw [BitVec.toNat_add]; omega
  rw [e]
  rcases hC.oC.1 with h | h <;> omega

/-- **A word of the claim** in a window and aligned. -/
theorem claim_dw {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hC : Ctx env top regs m)
    (hW : Windows env top m) {c : Word} (hc : c.toNat + 8 ≤ 88) (h8 : c.toNat % 8 = 0) :
    inWindow (regs .x14 + c) 8 = true ∧ (regs .x14 + c).toNat % 8 = 0 := by
  have hlC := hC.cC.1.lt
  exact hC.cC.1.dword hW hC.cC.2.1 (by rw [BitVec.toNat_add]; omega) hc h8

/-- **Two frame words apart**: `top + d` is not in the `n` bytes from `top + c` (both in the frame's last `1296`
    bytes below `2 ^ 64`). -/
theorem notIn {env : Env} {top c d : Word} {n : Nat} (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (h : 18446744073709550320 ≤ c.toNat ∧ 18446744073709550320 ≤ d.toNat ∧
      (d.toNat < c.toNat ∨ c.toNat + n ≤ d.toNat)) :
    ¬ InRange (top + c) n (top + d) := by
  have := c.isLt
  have := d.isLt
  have := top.isLt
  have ec : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  have ed : (top + d).toNat = top.toNat + d.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  unfold InRange
  omega

/-- A frame word `top + c` as a number. -/
theorem frame_toNat {top c : Word} (hlim : 1296 ≤ top.toNat) (hc : 18446744073709550320 ≤ c.toNat) :
    (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
  have := c.isLt
  have := top.isLt
  rw [BitVec.toNat_add]; omega

/-- **`BaseM` across a store into the result** (`Out`), at a word `x` of it. -/
theorem base_out {env : Env} {ret top v x : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (h1 : (regs .x10).toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ (regs .x10).toNat + 1064) :
    BaseM env ret top regs m (M.setMem x v) ∧ env.next (M.setMem x v) = env.next M := by
  have hlay := env.layout
  obtain ⟨hM, hT, hO, hP⟩ := hB
  have hwS := hC.wS
  have hlS := hwS.lt
  have hne : x ≠ env.nextAddr := hwS.ne_next h1 (by omega)
  have hn : env.next (M.setMem x v) = env.next M := Tactic.next_setMem hne
  have hS := hC.apST
  have hSP := hC.apSP
  rw [← hP] at hSP
  have hlT := hT.2.1.lt
  unfold Apart at hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hS hSP hlT
  have hq := hT.2.2.2.2.1.lt
  simp only [Layouts.Proof.byteSize] at hq
  have rd : ∀ y : Word, y.toNat ≠ x.toNat → (M.setMem x v).getMem y = M.getMem y := fun y hy =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have r328 := rd (regs .x11 + 328#64) (by rw [toNat_add_ofNat (by omega)]; omega)
  refine ⟨⟨⟨Tactic.frame_out hM.1 (Or.inl ⟨by omega, by omega⟩) hne,
    by rw [MachineState.code_setMem]; exact hM.2.1, Tactic.static_store hM.2.2.1 (by unfold InWin at hwS; omega),
    ?_⟩, hT.of_get (rd _ (by omega)) (rd _ (by rw [toNat_add_ofNat (by omega)]; omega)) r328
      (rd _ (by rw [toNat_add_ofNat (by omega)]; omega)) (rd _ (by rw [toNat_add_ofNat (by omega)]; omega)),
    OwnedT.of_next hO (by rw [hn]) r328, r328.trans hP⟩, hn⟩
  have hoS := hC.oS
  refine hM.2.2.2.keep (K := 104) (by omega) (fun y h1 h2 => rd y ?_) slots
  rcases hoS.1 with h | h
  · have := hM.1.1; have := hM.1.2.1; omega
  · omega

/-- **`BaseM` across three stores into the result** at `S`, `S + 8`, `S + 16`. -/
theorem base_out3 {env : Env} {ret top a b c : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) :
    BaseM env ret top regs m
      (((M.setMem (regs .x10) a).setMem (regs .x10 + 8#64) b).setMem (regs .x10 + 16#64) c) := by
  have hlS := hC.wS.lt
  obtain ⟨b1, -⟩ := base_out (x := regs .x10) (v := a) hB hC hlim (Nat.le_refl _) (by omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10 + 8#64) (v := b) b1 hC hlim (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega)
  exact (base_out (x := regs .x10 + 16#64) (v := c) b2 hC hlim (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega)).1

/-- **The claim's words read as at the entry**, through `Mem`'s frame: the claim is owned and outside `Out`. -/
theorem claim_rd {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {x : Word}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (h1 : (regs .x14).toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ (regs .x14).toNat + 88) : M.getMem x = m.getMem x := by
  have hf := hB.1.1
  have hlT := hC.tT.2.1.lt
  have hlC := hC.cC.1.lt
  have hS := hC.apCT
  have hR := hC.apCS
  unfold Apart at hS hR
  simp only [Layouts.Transcript.byteSize] at hS hlT
  have e : regs .x14 + BitVec.ofNat 64 (x.toNat - (regs .x14).toNat) = x := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat (by omega)]; omega
  rw [← e]
  refine getMem_owned_out hf (le_trans hf.1 hf.2.1) hlim hC.oC (by omega) ?_
  rw [e]
  simp only [Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize, not_or]
  refine ⟨by omega, by omega, fun he => ?_⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
  simp only [Layouts.Transcript.stream_offset] at this
  omega

/-- `claim_rd` at a word `regs .x14 + c` of the claim. -/
theorem claim_rdc {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c : Word}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hc : c.toNat + 8 ≤ 88) : M.getMem (regs .x14 + c) = m.getMem (regs .x14 + c) := by
  have := hC.cC.1.lt
  have e : (regs .x14 + c).toNat = (regs .x14).toNat + c.toNat := by rw [BitVec.toNat_add]; omega
  exact claim_rd hB hC hlim (by omega) (by omega)

/-- **The claim `ClaimT` at `M`**, its words read as at the entry. -/
theorem claim_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    ClaimT env M (regs .x14) := by
  obtain ⟨hw, ha, h0, h24, h48⟩ := hC.cC
  have hlC := hw.lt
  have hn := hB.1.next_le
  have e24 : (regs .x14 + 24#64).toNat = (regs .x14).toNat + 24 := toNat_add_ofNat (by omega)
  have e48 : (regs .x14 + 48#64).toNat = (regs .x14).toNat + 48 := toNat_add_ofNat (by omega)
  refine ⟨hw, ha, Layout.FormReprT.vecT_keep h0 hn fun b h1 h2 => claim_rd hB hC hlim h1 (by omega),
    Layout.FormReprT.vecT_keep h24 hn fun b h1 h2 => claim_rd hB hC hlim (by omega) (by omega),
    Layout.FormReprT.vecT_keep h48 hn fun b h1 h2 => claim_rd hB hC hlim (by omega) (by omega)⟩

/-- **A vector's buffer as a slice**: none, or from `0x10000000`, live, in a window and 8-byte aligned. -/
theorem buf_win {env : Env} {M : MachineState} {l q : Word} (hb : BufT env M l q 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    l.toNat = 0 ∨ (env.Live M q (16 * l.toNat) ∧ InWin env q (16 * l.toNat) ∧ q.toNat % 8 = 0) := by
  rcases hb with h0 | ⟨hge, hl, hal⟩
  · exact .inl h0
  · unfold Env.Live at hl
    exact .inr ⟨by unfold Env.Live; omega, .inl ⟨hge, by omega⟩, hal⟩

/-- **A vector's elements as a slice**: none, or live, in a window and 8-byte aligned. -/
theorem vec_slice {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (M.getMem (a + 16#64)).toNat = 0 ∨ (env.Live M (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧
      InWin env (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧ (M.getMem (a + 8#64)).toNat % 8 = 0) := by
  have hb := (Layout.FormReprT.vecT_buf h).1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb
  exact buf_win hb hnx

/-- **A vector's elements `TabW`.** -/
theorem tabW_of_vec {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Field.ESumWinT.TabW env (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) := by
  rcases vec_slice h hnx with h0 | ⟨-, hw, ha⟩
  · exact .inl h0
  · exact .inr ⟨hw, ha⟩

/-- **A vector's `VecT` kept** when its three header words read as before and `NEXT` did not go down. -/
theorem vec_keep3 {env : Env} {M X : MachineState} {a : Word} (h : VecT env M a 16)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (h0 : X.getMem a = M.getMem a)
    (h8 : X.getMem (a + 8#64) = M.getMem (a + 8#64)) (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) :
    VecT env X a 16 := by
  obtain ⟨hw, ⟨hw', ha, hb, hc⟩, hl⟩ := h
  have e0 : rvCapAt a = a := BitVec.add_zero a
  have e8 : rvPtrAt a = a + 8#64 := rfl
  have c0 : vecCap X a = X.getMem a := Runtime.VecHdrT.vecCap_eq X a
  have c0' : vecCap M a = M.getMem a := Runtime.VecHdrT.vecCap_eq M a
  rw [e0, e8] at hb
  rw [e0] at hc
  rw [c0'] at hl
  refine ⟨hw, ⟨hw', ha, ?_, ?_⟩, ?_⟩
  · rw [e0, e8, h0, h8]
    rcases hb with hb | ⟨h1, h2, h3⟩
    · exact .inl hb
    · exact .inr ⟨h1, by unfold Env.Live at h2 ⊢; omega, h3⟩
  · rw [e0, h0]; exact hc
  · rw [c0, Runtime.VecHdrT.vecLen_eq, h16, h0]; exact hl

/-- **`NEXT` through a store into the frame.** -/
theorem next_setMem_frame {env : Env} {M : MachineState} {top c v : Word} (hc : 18446744073709550320 ≤ c.toNat)
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) : env.next (M.setMem (top + c) v) = env.next M := by
  have hlay := env.layout
  refine Tactic.next_setMem (Tactic.ne_of_toNat ?_)
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  omega

/-- **A frame vector kept** by a call that left every frame word as it was (`rd`), `NEXT` not lower. -/
theorem vec_rd {env : Env} {M X : MachineState} {top c : Word} {s : Nat} (h : VecT env M (top + c) s)
    (hc : 18446744073709550320 ≤ c.toNat) (htop : 1296 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → X.getMem a = M.getMem a) : VecT env X (top + c) s := by
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  exact Layout.FormReprT.vecT_keep h hn fun b h1 _ => rd b (by omega)

/-- A frame word `top + c` (`c = 2 ^ 64 - k`) as a number. -/
theorem fr {top c : Word} {k : Nat} (hck : c.toNat + k = 18446744073709551616) (htop : k ≤ top.toNat) :
    (top + c).toNat = top.toNat - k := by
  have := top.isLt
  rw [BitVec.toNat_add]; omega

/-- **A frame vector kept** (at `top - k`) by a call writing none of its words (`out'`), `rd` reading the frame's
    other words as before. -/
theorem vec_rd' {env : Env} {M X : MachineState} {top c : Word} {s k : Nat} {out' : Word → Prop}
    (h : VecT env M (top + c) s) (hck : c.toNat + k = 18446744073709551616) (hk : k ≤ 1296)
    (htop : 1296 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a)
    (hno : ∀ a : Word, top.toNat - k ≤ a.toNat → a.toNat < top.toNat - k + 24 → ¬ out' a) :
    VecT env X (top + c) s := by
  have e := fr (top := top) hck (by omega)
  exact Layout.FormReprT.vecT_keep h hn fun b h1 h2 => rd b (by omega) (hno b (by omega) (by omega))

/-- A callee's `n`-byte result slot at the frame word `top + c` (`c = 2 ^ 64 - k`): a word it writes lies in it, in
    the frame below the slots. -/
theorem slot_in {top c a : Word} {k n : Nat} (hck : c.toNat + k = 18446744073709551616) (hk : n + 104 ≤ k)
    (hk' : k ≤ 1296) (htop : 1296 ≤ top.toNat) (h : InRange (top + c) n a) :
    (top.toNat - k ≤ a.toNat ∧ a.toNat < top.toNat - k + n) ∧
      (top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := by
  have e := fr (top := top) hck (by omega)
  unfold InRange at h
  omega

/-- A word of the frame is neither the transcript's sponge nor its stream offset: the transcript is owned by the
    caller. -/
theorem frame_not_tr {env : Env} {m : MachineState} {top T a : Word} (hO : OwnedT env m top T)
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h1 : top.toNat - 1296 ≤ a.toNat) (h2 : a.toNat < top.toNat) :
    ¬ (InRange T Layouts.Sponge.byteSize a ∨ a = T + BitVec.ofNat 64 Layouts.Transcript.stream_offset) := by
  have hlay := env.layout
  obtain ⟨⟨hO1, hO2⟩, -⟩ := hO
  simp only [Layouts.Transcript.byteSize] at hO1 hO2
  rintro (h | h)
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
  · have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
    simp only [Layouts.Transcript.stream_offset] at this
    omega

/-- The result's tag `-1` kept by stores at its other words. -/
theorem tag_keep {M : MachineState} {S : Word} {k : Nat} {v : Word} (h : M.getMem S = 18446744073709551615#64)
    (hS : S.toNat + 1064 < 2 ^ 64) (hk : 0 < k) (hk' : k < 1064) :
    (M.setMem (S + BitVec.ofNat 64 k) v).getMem S = 18446744073709551615#64 := by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
  exact h

/-- The equalities' elements (a `Vec<Option<E>>` at `a`) as `sumcheck`'s `eq_factors`: none, or in the statement's
    windows and aligned. -/
theorem eq_vec24 {env : Env} {M : MachineState} {top a : Word} (h : VecT env M a 24) (hW : Windows env top M)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    M.getMem (a + 16#64) = 0#64 ∨
      inWindow (M.getMem (a + 8#64)) (24 * (M.getMem (a + 16#64)).toNat) = true ∧
        (M.getMem (a + 8#64)).toNat % 8 = 0 := by
  have hb := (Layout.FormReprT.vecT_buf h).1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb
  rcases hb with h0 | ⟨hge, hl, hal⟩
  · exact .inl (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  · unfold Env.Live at hl
    exact .inr ⟨Runtime.MemsetT.InWin.inWindow (.inl ⟨hge, by omega⟩) hW, hal⟩

set_option hygiene false in
/-- A frame word read as before a call (`rd`, from `top - 1296`) and stores at other frame words. -/
macro "kept " rd:term : tactic =>
  `(tactic| (
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [$rd:term _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    simp (disch := decide) only [Transcript.getMem_setMem_off]))

set_option hygiene false in
/-- A frame word read as before a call writing a frame slot `SretOut`-like (`rd` from `top - 1296`, `out'` unfolded
    by `simp` to an `InRange` of two frame words). -/
macro "keptS " rd:term : tactic =>
  `(tactic| (
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine $rd:term _ (by
      rw [frame_toNat (by omega) (by decide)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega) ?_
    simp only [Spec.Whir.SretOut, Spec.Runtime.SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact notIn hlim (by decide)))

end Rv64mc.Proof.Keccak.OpenT
