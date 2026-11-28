/-
  Rv64mc.Proof.WalkT.S3Keep

  What `S3` carries and its calls behind sealed contracts. From step 163 on, `S3` keeps `M3`: the `Layout`, `W3`, the
  column claims (`ClaimsV`), the bus point and the totals (`VecOk`), each read from the frame words `S3` stored
  (`sp + 0x40` to `sp + 0x98`) or from buffers below `NEXT`; `m3_intro` builds it from `verify_bus_balance`'s result
  at the slot, `M3.keep` carries it across a call or a store that agrees below `NEXT` and keeps those frame words and
  the `Layout`. The fourteen stores of steps 138 to 161 keep `BaseM` (`BaseM.stores`). The calls: `n_constraints`
  (`ncSealed`), `grinding_bits` (`gbSealed`), `grind_check` (`gcSealed`), `Sponge::sample` (`saSealed`), `powers`
  (`pwSealed`: the vector at `sp + 0x3b0`, its length `a3`).

  ## Main definitions

  * `M3`, `FrameW`, `FrameOk`, `OffLay`, `stores`, `GcPre`, `GcPost`, `SaPre`, `SaPost`, `PwPre`, `PwPost`

  ## Main results

  * `BusFormsT.keep`, `ClaimsV.keep`, `W3.keep`, `M3.keep`, `claimsV_of`, `m3_intro`, `BaseM.stores`, `stores_lay`,
    `out3_get`, `out3_next`, `ncSealed`, `gbSealed`, `gcSealed`, `gcOut`, `saSealed`, `saOut`, `pwSealed`, `pwOut`
-/

import Rv64mc.Proof.WalkT.S2Call
import Rv64mc.Proof.Layout.TableT
import Rv64mc.Proof.Transcript.GrindingBitsT
import Rv64mc.Proof.Transcript.GrindCheckT
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Field.PowersT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (vecT_keep)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT.keep_below)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SpongeReprT (SpongeT)
open Rv64mc.Proof.Bus.TableSumcheckT (BusFormsT)
open Rv64mc.Proof.Bus.GkrT (VecOk VecOk.mono vecOk_of)

variable {env : Env} {M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## Keeping the claims, the forms, `W3` -/

/-- `bus_forms` kept by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem BusFormsT.keep {q : Word} {n : Nat} (h : BusFormsT env M q n) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : BusFormsT env X q n := by
  obtain ⟨h0, hi⟩ := h
  refine ⟨h0.imp id fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩, fun i hi' => ?_⟩
  rcases h0 with h0 | ⟨hw, -, hl⟩
  · omega
  have e : (q + BitVec.ofNat 64 (24 * i)).toNat = q.toNat + 24 * i :=
    toNat_add_ofNat (by have := (env.next M).isLt; omega)
  exact VecFormT.keep_below (hi i hi') (by rw [e]; omega) hn hk

/-- The claims kept by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem ClaimsV.keep {c q l : Word} (h : ClaimsV env M c q l) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : ClaimsV env X c q l := by
  obtain ⟨hb, hl, hc, hj⟩ := h
  refine ⟨hb.mono hn, hl, hc, fun j hj' => vecT_keep (hj j hj') hn fun b h1 h2 => hk b ?_⟩
  rcases hb with h0 | ⟨-, hL, -⟩
  · omega
  unfold Env.Live at hL
  have hjs : 48 * j + 48 ≤ c.toNat * 48 := by
    rw [Nat.mul_comm c.toNat 48, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)] at h1 h2
  omega

/-- The frame words `S3` stores (`[sp + 0x40, sp + 0x98)`) and the `Layout` (`[sp + 0x200, sp + 0x2c0)`). -/
def FrameW (top b : Word) : Prop :=
  (top.toNat ≤ b.toNat + 1200 ∧ b.toNat + 1112 < top.toNat) ∨ (top.toNat ≤ b.toNat + 752 ∧ b.toNat + 560 < top.toNat)

/-- `W3` kept by an agreeing memory keeping its frame words. -/
theorem W3.keep {top : Word} (h : W3 env top M) (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) : W3 env top X := by
  have w : ∀ d : Nat, 1112 < d → d ≤ 1200 → X.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) =
      M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) := fun d h1 h2 =>
    hs _ (.inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have k68 := w 1160 (by omega) (by omega)
  have k50 := w 1184 (by omega) (by omega)
  have k58 := w 1176 (by omega) (by omega)
  have k60 := w 1168 (by omega) (by omega)
  have k78 := w 1144 (by omega) (by omega)
  have k80 := w 1136 (by omega) (by omega)
  simp only [Nat.reducePow, Nat.reduceSub] at k68 k50 k58 k60 k78 k80
  rw [← k68] at h1 h2
  rw [← k50, ← k58, ← k60] at h3
  rw [← k78, ← k80] at h4 h5
  exact ⟨h1, h2, h3.mono hA.next, WalkT.BusFormsT.keep h4 hA.next hA.below, h5.mono hA.next⟩

/-! ## `M3` -/

/-- **What `S3` keeps from step 163 on**, besides `K`: the `Layout` (`LayS`), `W3`, the claims (capacity `c`, pointer
    `sp + 0x90`, length `sp + 0x70`) `ClaimsV`, the bus point (pointer `p`, length `sp + 0x88`) and the totals (`t`,
    `n`) `VecOk`. -/
def M3 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (c p t n : Word) : Prop :=
  LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M c (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) ∧
    (∃ c', VecOk env M c' p (M.getMem (top + 18446744073709550488#64))) ∧ (∃ c', VecOk env M c' t n)

/-- **`M3` kept** by an agreeing memory keeping `S3`'s frame words and the `Layout`. -/
theorem M3.keep {top : Word} {regs : Reg → Word} {c p t n : Word} (h : M3 env top regs M c p t n)
    (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat) (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) :
    M3 env top regs X c p t n := by
  obtain ⟨hL, hW, hC, ⟨c1, hP⟩, ⟨c2, hT⟩⟩ := h
  have k90 : X.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709550496#64) :=
    hs _ (.inl ⟨by tn, by tn⟩)
  have k70 : X.getMem (top + 18446744073709550464#64) = M.getMem (top + 18446744073709550464#64) :=
    hs _ (.inl ⟨by tn, by tn⟩)
  have k88 : X.getMem (top + 18446744073709550488#64) = M.getMem (top + 18446744073709550488#64) :=
    hs _ (.inl ⟨by tn, by tn⟩)
  refine ⟨hL.keep hA hlim fun b h1 h2 => hs b (.inr ⟨h1, h2⟩), hW.keep hA hlim hs, ?_, ⟨c1, ?_⟩,
    ⟨c2, hT.mono hA.next⟩⟩
  · rw [k90, k70]; exact hC.keep hA.next hA.below
  · rw [k88]; exact hP.mono hA.next

/-- The claims of a `ClaimsW` vector, as words. -/
theorem claimsV_of {a : Word} (h : ClaimsW env M a) :
    ClaimsV env M (M.getMem a) (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) := by
  obtain ⟨⟨-, ⟨-, -, hb, hc⟩, hl⟩, hj⟩ := h
  rw [rvCapAt_eq, rvPtrAt_eq] at hb
  rw [rvCapAt_eq] at hc
  rw [vecLen_eq, vecCap_eq] at hl
  refine ⟨hb, hl, hc, fun j hj' => ?_⟩
  have := hj j (by rw [vecLen_eq]; exact hj')
  rwa [vecPtr_eq] at this

/-- **`M3` from `verify_bus_balance`'s result** at the slot of `M`, in a memory `X` agreeing with it, holding the
    `Layout`, `log_inv_rate` and the out-of-domain point, with the result's words stored at `sp + 0x70` to `0x90`. -/
theorem m3_intro {top : Word} {regs : Reg → Word} (hR : BusResW env M (top + 18446744073709551056#64))
    (hA : Agree env top M X) (hLS : LayS env top regs X)
    (h68 : 1 ≤ (X.getMem (top + 18446744073709550456#64)).toNat ∧
      (X.getMem (top + 18446744073709550456#64)).toNat ≤ 4)
    (hO : VecOk env X (X.getMem (top + 18446744073709550432#64)) (X.getMem (top + 18446744073709550440#64))
      (X.getMem (top + 18446744073709550448#64)))
    (e90 : X.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709551064#64))
    (e70 : X.getMem (top + 18446744073709550464#64) = M.getMem (top + 18446744073709551072#64))
    (e88 : X.getMem (top + 18446744073709550488#64) = M.getMem (top + 18446744073709551120#64))
    (e78 : X.getMem (top + 18446744073709550472#64) = M.getMem (top + 18446744073709551136#64))
    (e80 : X.getMem (top + 18446744073709550480#64) = M.getMem (top + 18446744073709551144#64)) :
    M3 env top regs X (M.getMem (top + 18446744073709551056#64)) (M.getMem (top + 18446744073709551112#64))
      (M.getMem (top + 18446744073709551160#64)) (M.getMem (top + 18446744073709551168#64)) := by
  obtain ⟨hC, -, hP, ⟨hF, hFs⟩, hT⟩ := hR
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hC hP hF hFs hT
  have hC' := claimsV_of hC
  have hP' := vecOk_of hP
  have hT' := vecOk_of hT
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hF
  rw [rvCapAt_eq, rvPtrAt_eq] at hb
  rw [vecLen_eq, vecCap_eq] at hl
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hC' hP' hT' hb hl
  rw [vecPtr_eq, vecLen_eq] at hFs
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hFs
  refine ⟨hLS, ⟨h68.1, h68.2, hO, ?_, ?_⟩, ?_, ⟨M.getMem (top + 18446744073709551104#64), ?_⟩,
    ⟨M.getMem (top + 18446744073709551152#64), hT'.mono hA.next⟩⟩
  · rw [e78, e80]; exact WalkT.BusFormsT.keep hFs hA.next hA.below
  · rw [e78, e80]; exact (Runtime.DropSliceT.BufT.of_le hb hl).mono hA.next
  · rw [e90, e70]; exact hC'.keep hA.next hA.below
  · rw [e88]; exact hP'.mono hA.next

/-! ## The stores of steps 138 to 161 -/

/-- A frame word `top + c` below the slots and apart from the transcript, as `BaseM.slot` asks. -/
def FrameOk (c : Word) : Prop :=
  112 ≤ 2 ^ 64 - c.toNat ∧ 2 ^ 64 - c.toNat ≤ 1264 ∧ (2 ^ 64 - c.toNat ≤ 752 ∨ 1120 ≤ 2 ^ 64 - c.toNat)

instance (c : Word) : Decidable (FrameOk c) := by unfold FrameOk; infer_instance

/-- `∀ c ∈ cs, FrameOk c` for a list of literal offsets. -/
macro "frame_ok" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
  forall_eq, FrameOk, BitVec.toNat_ofNat]; decide))

/-- Stores at `top + c` of each `(c, v)` in order, the first innermost. -/
def stores (X : MachineState) (top : Word) : List (Word × Word) → MachineState
  | [] => X
  | (c, v) :: l => stores (X.setMem (top + c) v) top l

/-- **Stores into the frame** below the slots and apart from the transcript keep `BaseM`, and agree. -/
theorem BaseM.stores {ret top : Word} {regs : Reg → Word} {m : MachineState} :
    ∀ {X : MachineState} (cs vs : List Word), BaseM env ret top regs m X →
      env.Owned X top (regs .x13) Layouts.Proof.byteSize → (∀ c ∈ cs, FrameOk c) →
      env.stackLimit.toNat + 1264 ≤ top.toNat →
      BaseM env ret top regs m (stores X top (cs.zip vs)) ∧ Agree env top X (stores X top (cs.zip vs))
  | _, [], _, hB, _, _, _ => ⟨hB, Agree.rfl'⟩
  | _, _ :: _, [], hB, _, _, _ => ⟨hB, Agree.rfl'⟩
  | X, c :: cs, v :: vs, hB, hpO, hl, hlim => by
    have hc := hl c (List.mem_cons_self ..)
    unfold FrameOk at hc
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      have := c.isLt; rw [BitVec.toNat_add]; omega
    obtain ⟨b1, a1⟩ := hB.slot (a := top + c) (v := v) hpO (by omega) (by omega) (by omega) hlim
    obtain ⟨b2, a2⟩ := BaseM.stores cs vs b1 (a1.owned_keep hpO) (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hlim
    exact ⟨b2, a1.trans a2⟩

/-- A frame word `top + c` off the `Layout`'s 192 bytes at `sp + 0x200`. -/
def OffLay (c : Word) : Prop := 2 ^ 64 - c.toNat ≤ 560 ∨ 752 < 2 ^ 64 - c.toNat ∧ 2 ^ 64 - c.toNat ≤ 1264

instance (c : Word) : Decidable (OffLay c) := by unfold OffLay; infer_instance

/-- `∀ c ∈ cs, OffLay c` for a list of literal offsets. -/
macro "off_lay" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
  forall_eq, OffLay, BitVec.toNat_ofNat]; decide))

/-- **Stores off the `Layout`** keep its 192 bytes. -/
theorem stores_lay {top : Word} (hlim : 1264 ≤ top.toNat) :
    ∀ {X : MachineState} (cs vs : List Word), (∀ c ∈ cs, OffLay c) →
      ∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat →
        (stores X top (cs.zip vs)).getMem b = X.getMem b
  | _, [], _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, _ => rfl
  | X, c :: cs, v :: vs, hl, b, h1, h2 => by
    have hc := hl c (List.mem_cons_self ..)
    unfold OffLay at hc
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      have := c.isLt; rw [BitVec.toNat_add]; omega
    show (stores (X.setMem (top + c) v) top (cs.zip vs)).getMem b = X.getMem b
    rw [stores_lay hlim cs vs (fun p hp => hl p (List.mem_cons_of_mem _ hp)) b h1 h2]
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **Three stores into the result** (at or above `top`) keep every word below `top`. -/
theorem out3_get {X : MachineState} {top r v0 v1 v2 b : Word} (hr : top.toNat ≤ r.toNat)
    (hr' : r.toNat + 80 ≤ 0xc0000000) (hb : b.toNat < top.toNat) :
    (((X.setMem r v0).setMem (r + 8#64) v1).setMem (r + 16#64) v2).getMem b = X.getMem b := by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- **Three stores into the result** keep `NEXT`. -/
theorem out3_next {X : MachineState} {top r v0 v1 v2 : Word} (hr : top.toNat ≤ r.toNat)
    (hr' : r.toNat + 80 ≤ 0xc0000000) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    env.next (((X.setMem r v0).setMem (r + 8#64) v1).setMem (r + 16#64) v2) = env.next X := by
  have hlay := env.layout
  unfold Env.next
  exact out3_get hr hr' (by omega)

/-! ## The calls -/

/-- **`n_constraints`' contract at `walk`'s calls**: nothing of its result is needed. -/
theorem ncSealed {p : Lprog (Op Reg) Reg} {j needK : Nat} (hnc : Layout.TableT.nConstraintsSpecT env p j needK) :
    HoldsT env p j needK (fun _ _ => True) (fun _ _ _ _ => True) (Stop := AbortStop) :=
  Isa.TContract.mono hnc (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, _⟩, hc⟩ => ⟨⟨ha, hf, hst, trivial⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)

/-- **`grinding_bits`' contract at `walk`'s call**: nothing of its result is needed. -/
theorem gbSealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgb : Transcript.GrindingBitsT.specT env p j needG) :
    HoldsT env p j needG (fun _ _ => True) (fun _ _ _ _ => True) (Stop := AbortStop) :=
  Isa.TContract.mono hgb (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, _⟩, hc⟩ => ⟨⟨ha, hf, hst, trivial⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h.elim)

/-- `grind_check`'s arguments at step 186, sealed: the stack pointer, the transcript `TranscriptAtT` and owned. -/
@[irreducible] def GcPre (env : Env) (top : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = tr top ∧ TranscriptAtT env M' (tr top) ∧ OwnedT env M' (sp top) (tr top)

/-- `grind_check`'s postcondition at step 186, sealed: the transcript kept, its proof's address kept. -/
@[irreducible] def GcPost (env : Env) (top : Word) (_r : Reg → Word) (M : MachineState) (_r' : Reg → Word)
    (M' : MachineState) : Prop :=
  TranscriptAtT env M' (tr top) ∧ OwnedT env M' (sp top) (tr top) ∧
    M'.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)

/-- **`grind_check`'s contract at step 186.** -/
theorem gcSealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hgc : Transcript.GrindCheckT.specT env p j needC)
    {top : Word} : HoldsT env p j needC (GcPre env top) (GcPost env top) GrindCheck.Out (Stop := AbortStop) := by
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPre at hcp
    obtain ⟨e2, e10, hT, hO⟩ := hcp
    unfold Transcript.GrindCheckT.PreT
    rw [e10, e2]; exact ⟨hT, hO⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold GcPre at hcp
    obtain ⟨e2, e10, -, -⟩ := hcp
    unfold Transcript.GrindCheckT.PostT at hP
    unfold GcPost
    rw [e10, e2] at hP
    exact hP

/-- What `grind_check` may write at step 186: the sponge and the stream offset. -/
theorem gcOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (hlim : 1264 ≤ top.toNat)
    (e10 : r .x10 = tr top) (h : GrindCheck.Out r M a) :
    top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 752 < top.toNat := by
  have et : (tr top).toNat = top.toNat - 1112 := by tn
  unfold GrindCheck.Out InRange at h
  rw [e10] at h
  simp only [Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at h
  rcases h with h | h
  · omega
  · rw [h, toNat_add_ofNat (by omega)]; omega

/-- `Sponge::sample`'s arguments at step 243, sealed: the stack pointer, the sponge `SpongeT` and owned. -/
@[irreducible] def SaPre (env : Env) (top : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = tr top ∧ SpongeT env M' (tr top) ∧ env.Owned M' (sp top) (tr top) Layouts.Sponge.byteSize

/-- `Sponge::sample`'s postcondition at step 243, sealed: the sponge `SpongeT` again. -/
@[irreducible] def SaPost (env : Env) (top : Word) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word)
    (M' : MachineState) : Prop :=
  SpongeT env M' (tr top)

/-- **`Sponge::sample`'s contract at step 243**: the sponge again. -/
theorem saSealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SampleT.specT env p j needS)
    {top : Word} : HoldsT env p j needS (SaPre env top) (SaPost env top) Sample.Out (Stop := AbortStop) := by
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPre at hcp
    obtain ⟨e2, e10, hS, hO⟩ := hcp
    unfold Transcript.SampleT.PreT
    rw [e10, e2]; exact ⟨hS, hO⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold SaPre at hcp
    obtain ⟨-, e10, -, -⟩ := hcp
    unfold Transcript.SampleT.PostT at hP
    unfold SaPost
    rw [e10] at hP
    exact hP

/-- What `Sponge::sample` may write at step 243: the sponge. -/
theorem saOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (hlim : 1264 ≤ top.toNat)
    (e10 : r .x10 = tr top) (h : Sample.Out r M a) : top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 785 ≤ top.toNat := by
  have et : (tr top).toNat = top.toNat - 1112 := by tn
  unfold Sample.Out InRange at h
  rw [e10] at h
  simp only [Layouts.Sponge.byteSize] at h
  omega

/-- `powers`' arguments at step 251, sealed: the stack pointer, the result's slot `sp + 0x3b0`. -/
@[irreducible] def PwPre (top : Word) (r : Reg → Word) (_M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551296#64

/-- `powers`' postcondition at step 251, sealed: a vector of `E`s at `sp + 0x3b0`, its length `a3`. -/
@[irreducible] def PwPost (env : Env) (top : Word) (r : Reg → Word) (_M : MachineState) (_r' : Reg → Word)
    (M' : MachineState) : Prop :=
  VecT env M' (top + 18446744073709551296#64) 16 ∧ M'.getMem (top + 18446744073709551312#64) = r .x13

/-- **`powers`' contract at step 251.** -/
theorem pwSealed {p : Lprog (Op Reg) Reg} {j needW : Nat} (hpw : Field.PowersT.SpecT env p j needW) {top : Word}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needW (PwPre top) (PwPost env top) (Spec.Whir.SretOut Layouts.Vec.byteSize) AbortStop := by
  have e : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine Isa.TContract.mono hpw (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold PwPre at hcp
    obtain ⟨e2, e10⟩ := hcp
    unfold Field.PowersT.PreT Spec.Field.Powers.Pre Env.Owned
    rw [e10, e2, e, esp]
    simp only [Layouts.Vec.byteSize]
    exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold PwPre at hcp
    obtain ⟨-, e10⟩ := hcp
    obtain ⟨-, hV, hL, -⟩ := hP
    unfold PwPost
    rw [e10] at hV hL
    rw [vecLen_eq, BitVec.add_assoc] at hL
    simp only [BitVec.reduceAdd] at hL
    exact ⟨hV, hL⟩

/-- What `powers` may write at step 251: `[sp + 0x3b0, sp + 0x3c8)`. -/
theorem pwOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (hlim : 1264 ≤ top.toNat)
    (e10 : r .x10 = top + 18446744073709551296#64) (h : Spec.Whir.SretOut Layouts.Vec.byteSize r M a) :
    top.toNat ≤ a.toNat + 320 ∧ a.toNat + 296 ≤ top.toNat := by
  have e : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
  unfold Spec.Whir.SretOut InRange at h
  rw [e10, e] at h
  simp only [Layouts.Vec.byteSize] at h
  omega

end Rv64mc.Proof.WalkT
