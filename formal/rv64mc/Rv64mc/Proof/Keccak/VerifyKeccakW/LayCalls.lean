/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.LayCalls

  `verify_keccak`'s callees from its first layer's result to the inputs' `sumcheck` (template labels 264 to 441),
  sealed with values: each wrapper is `VerifyKeccakT`'s sealed contract at the call (`VlPre`/`VlPost`,
  `OpPre`/`OpPost`, `TrPre`/`NsPost`, `CcPre`/`VPost`) with the callee's functional pre- and postcondition beside it,
  stated at the frame's literal offsets: `verify_layer` (`vlW_sealed`, from `VerifyLayerW.FnTP`), `open`
  (`opW_sealed`, from `OpenW.FnT`), `next_scalar` (`nsW_sealed`, `NextScalarT.specT` with `NextScalar.spec`) and
  `concat` (`ccW_sealed`, from `ConcatSliceEW.FnT`). Each post also keeps the heap below `NEXT` (`HeapKept`), the
  transcript being in a caller's frame. Keep lemmas for the claims the frame holds (`claimAt_keepW`, `claimAt_copy`).

  ## Main definitions

  * `VlPreW`, `VlQW`, `OpPreW`, `OpQW`, `NsPreW`, `NsQW`, `CcPreW`, `CcQW`

  ## Main results

  * `slotArgsW`, `ns_ge`, `heap_out`, `claimAt_keepW`, `claimAt_copy`
  * `vlW_sealed`, `opW_sealed`, `nsW_sealed`, `ccW_sealed`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.Defs
import Rv64mc.Proof.Runtime.ConcatSliceEW

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A transcript call's slot `top + s`** of `n` bytes as `SlotArgs` places it, the transcript above `top`. -/
theorem slotArgsW {r : Reg → Word} {n : Nat} {M' : MachineState} (hB : BaseM env ret top regs m M')
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hT : top.toNat ≤ (regs .x11).toNat) {s : Word}
    (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + n ≤ 18446744073709551512)
    (hap1 : Apart (top + s) n (regs .x11) Layouts.Transcript.byteSize)
    (hap2 : Apart (top + s) n (M'.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize)
    (r2 : r .x2 = top + 18446744073709549072#64) (r10 : r .x10 = top + s) (r11 : r .x11 = regs .x11) :
    NextScalar.SlotArgs env n r M' := by
  have hq := VerifyLayerW.proofSafe_of_owned hB.2.2.1
  have h1 := hB.2.2.1.1.2
  have e2 : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  have e10 := slot_eq hlim hs1
  unfold NextScalar.SlotArgs InFrame
  rw [r2, r10, r11]
  simp only [Layouts.Transcript.byteSize] at h1
  exact ⟨⟨by rw [e2]; omega, h1⟩, ⟨by rw [e2, e10]; omega, by rw [e10]; omega⟩,
    VerifyLayerW.proofSafe_sp hq (by rw [e2]; omega), hap1, hap2⟩

/-- **What a transcript call writes is from the frame's stack pointer on**: its slot `top + s`, the sponge and the
    stream offset (the transcript at or above `top`). -/
theorem ns_ge {r : Reg → Word} {M' : MachineState} {n : Nat} {s : Word} (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hs1 : 18446744073709549072 ≤ s.toNat) (e10 : r .x10 = top + s) (e11 : r .x11 = regs .x11) :
    ∀ a, NextScalar.Out n r M' a → top.toNat - 2544 ≤ a.toNat := by
  have hsl := slot_eq hlim hs1
  intro a h
  unfold NextScalar.Out at h
  rw [e10, e11] at h
  rcases h with h | h
  · unfold InRange at h; omega
  · have := VerifyLayerW.tr_out_ge hO hT h; omega

/-- **The heap below `NEXT` kept by a call from the frame's stack pointer** writing from it on. -/
theorem heap_out {X : MachineState} {out' : Word → Prop} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hf : env.Frame (top + 18446744073709549072#64) out' M X)
    (hout : ∀ a, out' a → top.toNat - 2544 ≤ a.toNat) : HeapKept env M X :=
  HeapKept.of_frame hf hB.1.1.2.1 fun b hb => by
    have := env.layout; have := hout b hb; have := hB.1.1.2.1; omega

/-- **A claim at `a` kept** by a memory agreeing below `NEXT` and on the claim's `88` bytes, `NEXT` not lower. -/
theorem claimAt_keepW {M' : MachineState} {a : Word} {c : KeccakClaim} (h : ClaimAt env M a c)
    (ha : a.toNat + 88 < 2 ^ 64) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 88) →
      M'.getMem b = M.getMem b) : ClaimAt env M' a c := by
  have hj : ∀ j, j ≤ 88 → (a + BitVec.ofNat 64 j).toNat = a.toNat + j := fun j hj => toNat_add_ofNat (by omega)
  have hv : ∀ {xs : List E} (j : Nat), j + 24 ≤ 88 → MuW env M (a + BitVec.ofNat 64 j) xs →
      MuW env M' (a + BitVec.ofNat 64 j) xs := fun j hj' h =>
    muW_keep h (by rw [hj j (by omega)]; omega) hn fun b hb => hk b (by rw [hj j (by omega)] at hb; omega)
  obtain ⟨h0, h24, h48, e0, e1⟩ := h
  have hw : ∀ k, k + 8 ≤ 88 → M'.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) :=
    fun k hk' => hk _ (.inr (by rw [hj k (by omega)]; omega))
  simp only [Layouts.KeccakClaim.value, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd] at e0 e1
  refine ⟨hv 0 (by decide) h0, hv 24 (by decide) h24, hv 48 (by decide) h48, ?_, ?_⟩
  · simp only [Layouts.KeccakClaim.value, Layouts.E.c0, BitVec.add_zero]
    exact (hw 72 (by decide)).trans e0
  · simp only [Layouts.KeccakClaim.value, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd]
    exact (hw 80 (by decide)).trans e1

/-- **A claim at `a` copied to `d`**: its eleven words equal. -/
theorem claimAt_copy {a d : Word} {c : KeccakClaim} (h : ClaimAt env M a c)
    (h0 : M.getMem d = M.getMem a) (h8 : M.getMem (d + 8#64) = M.getMem (a + 8#64))
    (h16 : M.getMem (d + 16#64) = M.getMem (a + 16#64)) (h24 : M.getMem (d + 24#64) = M.getMem (a + 24#64))
    (h32 : M.getMem (d + 32#64) = M.getMem (a + 32#64)) (h40 : M.getMem (d + 40#64) = M.getMem (a + 40#64))
    (h48 : M.getMem (d + 48#64) = M.getMem (a + 48#64)) (h56 : M.getMem (d + 56#64) = M.getMem (a + 56#64))
    (h64 : M.getMem (d + 64#64) = M.getMem (a + 64#64)) (h72 : M.getMem (d + 72#64) = M.getMem (a + 72#64))
    (h80 : M.getMem (d + 80#64) = M.getMem (a + 80#64)) : ClaimAt env M d c := by
  obtain ⟨v0, v24, v48, e0, e1⟩ := h
  simp only [Layouts.KeccakClaim.mu, Layouts.KeccakClaim.point, Layouts.KeccakClaim.weights,
    Layouts.KeccakClaim.value, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd] at v0 v24 v48 e0 e1
  simp only [ClaimAt, EAt, Layouts.KeccakClaim.mu, Layouts.KeccakClaim.point, Layouts.KeccakClaim.weights,
    Layouts.KeccakClaim.value, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨OpenW.a_muW_copy v0 h0 h8 h16, OpenW.a_muW_copy v24 h24 ?_ ?_, OpenW.a_muW_copy v48 h48 ?_ ?_,
    h72.trans e0, h80.trans e1⟩
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h32
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h40
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h56
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h64

/-! ### `verify_layer` -/

/-- `verify_layer`'s arguments with values, sealed: `VlPre`, the shape `sh` and the step `k` (below `2^63`), the
    transcript at `t`, the claim `cl` at `top + c` with a point and `1600` weights. -/
@[irreducible] def VlPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s c : Word)
    (sh : Model.KeccakShape) (k : Nat) (cl : KeccakClaim) (t : Model.TState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  VlPre env ret top regs m s c r M' ∧ (⟨(r .x12).toNat, (r .x13).toNat⟩ : Model.KeccakShape) = sh ∧
    (r .x14).toNat = k ∧ k < 2 ^ 63 ∧ TranscriptAt env M' (regs .x11) t ∧ ClaimAt env M' (top + c) cl ∧ Sized cl

/-- After `verify_layer` into `top + s` with values, sealed: `VlPost`, the heap kept, and the layer's outcome: its
    claim at `top + s` and the transcript after it, or `Err`'s niche. -/
@[irreducible] def VlQW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (sh : Model.KeccakShape) (k : Nat) (cl : KeccakClaim) (t : Model.TState) (r : Reg → Word) (M' : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  VlPost env ret top regs m s r M' r' m' ∧ HeapKept env M' m' ∧
    match (Model.verifyLayerRust sh k cl).run t with
    | some (c', t') => ClaimAt env m' (top + s) c' ∧ TranscriptAt env m' (regs .x11) t'
    | none => m'.getMem (top + s) = 18446744073709551615#64

/-- **`verify_layer`'s functional contract at a call**, the result `top + s` and the claim `top + c` apart, from
    `VlPreW` to `VlQW`. -/
theorem vlW_sealed {p : Lprog (Op Reg) Reg} {j needV : Nat} (hvl : VerifyLayerW.FnTP env p j needV)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat) {s c : Word}
    (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 88 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0)
    (hc1 : 18446744073709549072 ≤ c.toNat) (hc2 : c.toNat + 88 ≤ 18446744073709551512)
    (hcs : c.toNat + 88 ≤ s.toNat ∨ s.toNat + 88 ≤ c.toNat) (sh : Model.KeccakShape) (k : Nat) (cl : KeccakClaim)
    (t : Model.TState) :
    HoldsT env p j needV (VlPreW env ret top regs m s c sh k cl t) (VlQW env ret top regs m s sh k cl t)
      VerifyLayerT.Out (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  have e2 : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono (hvl t cl) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold VlPreW at hcp
    obtain ⟨hv, -, hk, hk63, hTt, hCA, hSz⟩ := hcp
    unfold VlPre at hv
    obtain ⟨e2', e10, e11, e15, hcl', hB⟩ := hv
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 88) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + c) (n := 88) (by omega) (by omega)
    refine ⟨⟨⟨?_, ?_⟩, by rw [hk]; exact hk63⟩, hSz⟩
    · unfold VerifyLayerT.PreT
      rw [e2', e10, e11, e15]
      refine ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩
      unfold Apart; rw [hsl, hcl]; omega
    · refine ⟨by rw [e11]; exact hTt, slotArgsW hB hlim hT hs1 hs2 hap1 hap2 e2' e10 e11, by rw [e15]; exact hCA,
        ?_, ?_, ?_⟩
      · unfold InFrame; rw [e2', e15, e2, hcl]; simp only [Layouts.KeccakClaim.byteSize]; omega
      · unfold Apart; rw [e15, e10, hsl, hcl]
        simp only [Layouts.KeccakClaim.byteSize, Layouts.ResultKeccakClaim.byteSize]; omega
      · rw [e15, e11]; exact hapc
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold VlPreW at hcp
    obtain ⟨hv, hsh, hk, -, -, -, -⟩ := hcp
    unfold VlPre at hv
    obtain ⟨e2', e10, e11, -, -, hB⟩ := hv
    have e2'' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2'
    subst e2''
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hPT, hPF⟩ := hP
    unfold VerifyLayerT.PostT at hPT
    rw [e10, e11] at hPT
    obtain ⟨b, fk⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hPT.1.1
    unfold VlQW VlPost
    refine ⟨⟨b, fk, hPT.2.2.2⟩, heap_out hB hlim hf (ns_ge hO hlim hT hs1 e10 e11), ?_⟩
    unfold Spec.Keccak.VerifyLayer.Post at hPF
    rw [hsh, hk, e10, e11] at hPF
    rcases hr : (Model.verifyLayerRust sh k cl).run t with _ | ⟨c', t'⟩ <;> rw [hr] at hPF
    · simpa only [Layouts.ResultKeccakClaim.tagOffset, Layouts.ResultKeccakClaim.Err.tag, BitVec.add_zero] using hPF
    · exact hPF

/-! ### `open` -/

/-- `open`'s arguments with values, sealed: `OpPre`, the shape `sh`, `first` `f` and `count` `n` (their sum below
    `2^32`, the depth at most `24`), the value `v`'s limbs in `a7`, `t3`, the transcript at `t`, the claim `cl` at
    `top + c`. -/
@[irreducible] def OpPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s c : Word)
    (sh : Model.KeccakShape) (f n : Nat) (cl : KeccakClaim) (v : E) (t : Model.TState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  OpPre env ret top regs m s c r M' ∧ (⟨(r .x12).toNat, (r .x13).toNat⟩ : Model.KeccakShape) = sh ∧
    (r .x15).toNat = f ∧ (r .x16).toNat = n ∧ (r .x13).toNat ≤ 24 ∧ f + n < 2 ^ 32 ∧
    r .x17 = (Model.limbs v).1 ∧ r .x28 = (Model.limbs v).2 ∧ TranscriptAt env M' (regs .x11) t ∧
    ClaimAt env M' (top + c) cl

/-- After `open` into `top + s` with values, sealed: `OpPost`, the heap kept, and the opening: the slot's challenges
    a vector at `top + s`, the row at `+ 24`, the value at `+ 1048` and the transcript after it, or `Err`'s niche. -/
@[irreducible] def OpQW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (sh : Model.KeccakShape) (f n : Nat) (cl : KeccakClaim) (v : E) (t : Model.TState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  OpPost env ret top regs m s r M' r' m' ∧ HeapKept env M' m' ∧
    match (Model.openRust sh cl f n v).run t with
    | some ((slot, row, v'), t') => MuW env m' (top + s) slot ∧ EListAt m' (top + s + 24#64) (row.map Model.limbs) ∧
        EAt m' (top + s + 1048#64) (Model.limbs v') ∧ TranscriptAt env m' (regs .x11) t'
    | none => m'.getMem (top + s) = 18446744073709551615#64

/-- **`open`'s functional contract at a call**, the result `top + s` and the claim `top + c` apart, from `OpPreW` to
    `OpQW`. -/
theorem opW_sealed {p : Lprog (Op Reg) Reg} {j needO : Nat} (hop : OpenW.FnT env p j needO)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat) {s c : Word}
    (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 1064 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0)
    (hc1 : 18446744073709549072 ≤ c.toNat) (hc2 : c.toNat + 88 ≤ 18446744073709551512)
    (hcs : c.toNat + 88 ≤ s.toNat ∨ s.toNat + 1064 ≤ c.toNat) (sh : Model.KeccakShape) (f n : Nat)
    (cl : KeccakClaim) (v : E) (t : Model.TState) :
    HoldsT env p j needO (OpPreW env ret top regs m s c sh f n cl v t) (OpQW env ret top regs m s sh f n cl v t)
      OpenT.Out (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  have e2 : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono (hop t cl v) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold OpPreW at hcp
    obtain ⟨hv, -, hf', hn', hd, hfn, h17, h28, hTt, hCA⟩ := hcp
    unfold OpPre at hv
    obtain ⟨e2', e10, e11, e14, hcl', hB⟩ := hv
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 1064) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + c) (n := 88) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · unfold OpenT.PreT
      rw [e2', e10, e11, e14]
      refine ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩
      unfold Apart; rw [hsl, hcl]; omega
    · refine ⟨by rw [e11]; exact hTt, slotArgsW hB hlim hT hs1 hs2 hap1 hap2 e2' e10 e11, by rw [e14]; exact hCA,
        ?_, ?_, ?_, h17, h28, hd, by rw [hf', hn']; exact hfn⟩
      · unfold InFrame; rw [e2', e14, e2, hcl]; simp only [Layouts.KeccakClaim.byteSize]; omega
      · unfold Apart; rw [e14, e10, hsl, hcl]
        simp only [Layouts.KeccakClaim.byteSize, Layouts.ResultLayerOut.byteSize]; omega
      · rw [e14, e11]; exact hapc
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold OpPreW at hcp
    obtain ⟨hv, hsh, hf', hn', -, -, h17, h28, -, -⟩ := hcp
    unfold OpPre at hv
    obtain ⟨e2', e10, e11, -, -, hB⟩ := hv
    have e2'' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2'
    subst e2''
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hPT, hPF⟩ := hP
    unfold OpenT.PostT at hPT
    rw [e10, e11] at hPT
    obtain ⟨b, fk⟩ := tr_post hO hB hlim hs1 hs2 hf hc hst e10 e11 hPT.1.1
    unfold OpQW OpPost
    refine ⟨⟨b, fk, hPT.2.2.2⟩, heap_out hB hlim hf (ns_ge hO hlim hT hs1 e10 e11), ?_⟩
    unfold Spec.Keccak.Open.Post at hPF
    rw [Spec.Keccak.Open.shapeOf, hsh, hf', hn', e10, e11] at hPF
    rcases hr : (Model.openRust sh cl f n v).run t with _ | ⟨⟨slot, row, v'⟩, t'⟩ <;> rw [hr] at hPF
    · simpa only [Layouts.ResultLayerOut.tagOffset, Layouts.ResultLayerOut.Err.tag, BitVec.add_zero] using hPF
    · exact hPF

/-! ### `next_scalar` -/

/-- `next_scalar`'s arguments with values, sealed: `TrPre`, the transcript at `t`. -/
@[irreducible] def NsPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (t : Model.TState) (r : Reg → Word) (M' : MachineState) : Prop :=
  TrPre env ret top regs m s r M' ∧ TranscriptAt env M' (regs .x11) t

/-- After `next_scalar` into `top + s` with values, sealed: `NsPost`, the heap kept, and the scalar: `Ok`'s tag and
    the scalar's limbs at `+ 8` and the transcript after it, or `Err`'s tag. -/
@[irreducible] def NsQW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (t : Model.TState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NsPost env ret top regs m s r M' r' m' ∧ HeapKept env M' m' ∧
    match Model.TM.nextScalar.run t with
    | some (v, t') => m'.getMem (top + s) = 0#64 ∧ EAt m' (top + s + 8#64) (Model.limbs v) ∧
        TranscriptAt env m' (regs .x11) t'
    | none => m'.getMem (top + s) = 1#64

/-- **`next_scalar`'s functional contract at a call** into `top + s`, from `NsPreW` to `NsQW`. -/
theorem nsW_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hnsP : NextScalar.spec env p j needS) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : top.toNat ≤ (regs .x11).toNat) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) (t : Model.TState) :
    HoldsT env p j needS (NsPreW env ret top regs m s t) (NsQW env ret top regs m s t)
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono (hns.of_holds_out (hnsP t))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreW at hcp
    obtain ⟨hv, hTt⟩ := hcp
    unfold TrPre at hv
    obtain ⟨e2, e10, e11, hB⟩ := hv
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    refine ⟨?_, by rw [e11]; exact hTt, slotArgsW hB hlim hT hs1 hs2 hap1 hap2 e2 e10 e11⟩
    unfold Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e10, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NsPreW at hcp
    obtain ⟨hv, -⟩ := hcp
    unfold TrPre at hv
    obtain ⟨e2, e10, e11, hB⟩ := hv
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hPT, hPF⟩ := hP
    unfold Transcript.NextScalarT.PostT Transcript.NextSafeT.PostT at hPT
    rw [e11] at hPT
    unfold NsQW NsPost
    refine ⟨tr_post hO hB hlim hs1 (by omega) hf hc hst e10 e11 hPT.1.1,
      heap_out hB hlim hf (ns_ge hO hlim hT hs1 e10 e11), ?_⟩
    unfold NextScalar.Post at hPF
    rw [e10, e11] at hPF
    rcases hr : Model.TM.nextScalar.run t with _ | ⟨v, t'⟩ <;> rw [hr] at hPF
    · simpa only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] using hPF.1
    · obtain ⟨⟨h0, h8⟩, hT'⟩ := hPF
      exact ⟨by simpa only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, BitVec.add_zero] using h0, h8, hT'⟩

/-! ### `concat` -/

/-- `concat`'s arguments with values, sealed: `CcPre`, the slices `xss`. -/
@[irreducible] def CcPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s a : Word)
    (xss : List (List E)) (r : Reg → Word) (M' : MachineState) : Prop :=
  CcPre env ret top regs m s a r M' ∧ ConcatSlice.Pre env xss r M'

/-- After `concat` into `top + s` with values, sealed: `VPost`, the heap and everything from `top` on kept, and a
    fresh vector of the slices' elements at `top + s`. -/
@[irreducible] def CcQW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (xss : List (List E)) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VPost env ret top regs m s r M' r' m' ∧ HeapKept env M' m' ∧
    (∀ b : Word, top.toNat ≤ b.toNat → m'.getMem b = M'.getMem b) ∧
    Spec.Multilinear.FreshVecE env M' m' (top + s) xss.flatten

/-- **`concat`'s functional contract at a call** into `top + s` with the array at `top + a`, from `CcPreW` to
    `CcQW`. -/
theorem ccW_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : Runtime.ConcatSliceEW.FnT env p j needC)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s a : Word}
    (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0)
    (ha1 : 18446744073709549072 ≤ a.toNat)
    (ha2 : a.toNat + 48 ≤ 18446744073709551512) (ha8 : a.toNat % 8 = 0) (xss : List (List E)) :
    HoldsT env p j needC (CcPreW env ret top regs m s a xss) (CcQW env ret top regs m s xss) SretVecOut
      (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hal' := slot_eq hlim ha1
  refine Isa.TContract.mono (hcc xss) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreW at hcp
    obtain ⟨hv, hxs⟩ := hcp
    unfold CcPre at hv
    obtain ⟨e2, e10, e11, hn0, hn3, hsl', hB⟩ := hv
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    obtain ⟨hwa, hoa, -, -⟩ := frs hO hB hlim htop (a := top + a) (n := 16 * (r .x12).toNat) (by omega)
      (by omega)
    refine ⟨?_, hxs⟩
    unfold Runtime.ConcatSliceET.PreT SretPre
    rw [e2, e10, e11]
    exact ⟨ho, hw, by rw [hsl]; omega, hn0, hoa, hwa, by rw [hal']; omega, hsl'⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreW at hcp
    obtain ⟨hv, -⟩ := hcp
    unfold CcPre at hv
    obtain ⟨e2, e10, -, -, -, -, hB⟩ := hv
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hPT, hPF⟩ := hP
    unfold Runtime.ConcatSliceET.PostT at hPT
    rw [e10] at hPT
    obtain ⟨b, fk⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    have e2s : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    have hout : ∀ x, SretVecOut r M' x → top.toNat - 2544 ≤ x.toNat ∧ x.toNat + 24 ≤ top.toNat := fun x h =>
      by
      unfold SretVecOut InRange at h; rw [e10, hsl] at h; simp only [Layouts.Vec.byteSize] at h; omega
    unfold CcQW VPost
    refine ⟨⟨b, fk, hPT.1⟩, heap_out hB hlim hf fun x h => (hout x h).1,
      fun x hx => hf.getMem_above (by rw [e2s]; omega) (by rw [e2s]; omega) fun h => by have := hout x h; omega, ?_⟩
    unfold ConcatSlice.Post at hPF
    rw [e10] at hPF
    exact hPF

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.slotArgsW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.slotArgsW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.ns_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.ns_ge

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.heap_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.heap_out

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_keepW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_keepW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.claimAt_copy

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.vlW_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.vlW_sealed

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.opW_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.opW_sealed

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.nsW_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.nsW_sealed

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.ccW_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.ccW_sealed
