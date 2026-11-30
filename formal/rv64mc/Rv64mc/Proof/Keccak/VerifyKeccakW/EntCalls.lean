/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.EntCalls

  The callees' functional contracts at `verify_keccak`'s calls from label 14 to label 114, sealed for the executor as
  `VerifyKeccakT/Calls.lean`'s safety wrappers are, each with the values its caller reads: `grind_check` (`gcW`: the
  mirror's `grind_check` run decides the returned tag, and gives the transcript after it), `samples` (`saW`: the
  challenges `MuW` and the transcript after them), `concat` (`ccW`: the slices' concatenation `MuW`) and `eq_kernel`
  (`ekW`: the kernel `MuW`). Across `concat` and `eq_kernel` what lies below `NEXT` and from `top` on is kept
  (`KeepHA`), and so the transcript.

  ## Main definitions

  * `KeepHA`, `GcPreW`, `GcPostW`, `SaPreW`, `SaPostW`, `CcPreW`, `CcPostW`, `EkPreW`, `EkPostW`

  ## Main results

  * `gcW`, `saW`, `ccW`, `ekW`
  * `fresh_muW`, `keepHA_tr`, `keepHA_slot`, `keepHA_none`, `keepHA_of`, `KeepHA.slot`, `KeepHA.trans`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.Defs
import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Calls
import Rv64mc.Proof.Runtime.ConcatSliceEW
import Rv64mc.Proof.Multilinear.EqKernelW
import Rv64mc.Model.Extra.Samples

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **What a call kept**: `NEXT` not lower, every word below `NEXT` and from `top` on. -/
def KeepHA (env : Env) (top : Word) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat) → X.getMem b = M.getMem b

/-- **The transcript kept** across `KeepHA`, at or above `top`, its proof owned at `top`. -/
theorem keepHA_tr {M X : MachineState} {tk : Model.TState} (hB : BaseM env ret top regs m M)
    (hT0 : top.toNat ≤ (regs .x11).toNat) (hT : TranscriptAt env M (regs .x11) tk) (h : KeepHA env top M X) :
    TranscriptAt env X (regs .x11) tk :=
  VerifyLayerW.tr_keep hT hB.2.2.1.1.2 hT0 (VerifyLayerW.proofSafe_of_owned hB.2.2.1) h.1 h.2

/-- `KeepHA` composes. -/
theorem KeepHA.trans {M X Y : MachineState} (h1 : KeepHA env top M X) (h2 : KeepHA env top X Y) :
    KeepHA env top M Y :=
  ⟨le_trans h1.1 h2.1, fun b hb => (h2.2 b (hb.imp_left fun h => by have := h1.1; omega)).trans (h1.2 b hb)⟩

/-- **`KeepHA` across a store into the frame.** -/
theorem keepHA_slot {M : MachineState} {c v : Word} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc1 : 18446744073709549072 ≤ c.toNat) :
    KeepHA env top M (M.setMem (top + c) v) := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have hsl := slot_eq hlim hc1
  have := c.isLt
  refine ⟨by rw [next_slot hlim hc1], fun b hb => rd_set ?_⟩
  rw [hsl]; rcases hb with hb | hb <;> omega

/-- Nothing changed. -/
theorem KeepHA.refl (M : MachineState) : KeepHA env top M M := ⟨le_refl _, fun _ _ => rfl⟩

/-- **`KeepHA` kept by a store into the frame.** -/
theorem KeepHA.slot {M X : MachineState} {c v : Word} (h : KeepHA env top M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hc1 : 18446744073709549072 ≤ c.toNat) : KeepHA env top M (X.setMem (top + c) v) := by
  have hlay := env.layout
  have hsl := slot_eq hlim hc1
  have := c.isLt
  refine ⟨by rw [next_slot hlim hc1]; exact h.1, fun b hb => ?_⟩
  rw [rd_set (by rw [hsl]; rcases hb with hb | hb <;> omega)]
  exact h.2 b hb

/-- **`KeepHA` across a call writing nothing of the caller's**, from `base_none`'s reads. -/
theorem keepHA_none {M X : MachineState} (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 2544 ≤ a.toNat) → X.getMem a = M.getMem a) :
    KeepHA env top M X :=
  ⟨hn, fun b hb => hk b (hb.imp_right fun h => by omega)⟩

/-- **A fresh vector of a nonempty list is allocated.** -/
theorem fresh_muW {M M' : MachineState} {a : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env M M' a xs) (hne : xs ≠ []) : MuW env M' a xs := by
  obtain ⟨ptr, cap, hv, hfr⟩ := h
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hle := hv.len_le
  simp only [List.length_map] at hle
  refine ⟨ptr, cap, hv, ?_⟩
  rcases hfr with h0 | hf
  · omega
  · unfold Env.Fresh at hf; unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map] at hf ⊢; omega

/-- `grind_check`'s arguments with values, sealed: `GcPre`, the transcript `t`, the bits `b` in `a1`. -/
@[irreducible] def GcPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (b : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x11) t ∧ r .x11 = BitVec.ofNat 64 b ∧ b < 2 ^ 32

/-- After `grind_check` with values, sealed: `TrPost`, and the mirror's run of `grind_check(b)` from `t`: the `Ok`
    niche in `a0` and the transcript after it, or another word. -/
@[irreducible] def GcPostW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (b : Nat) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧
    match (Model.TM.grindCheck b).run t with
    | some ((), t') => r' .x10 = BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag ∧ TranscriptAt env m' (regs .x11) t'
    | none => r' .x10 ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

/-- **`grind_check`'s functional contract at its call**, from `GcPreW` to `GcPostW`. -/
theorem gcW {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : GcF env p j needG) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hT0 : top.toNat ≤ (regs .x11).toNat) (t : Model.TState)
    (b : Nat) :
    HoldsT env p j needG (GcPreW env ret top regs m t b) (GcPostW env ret top regs m t b) GrindCheck.Out
      (Stop := AbortStop) := by
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono (hgc t) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreW GcPre at hcp
    obtain ⟨⟨e2, e10, hB⟩, hT, e11, hb⟩ := hcp
    refine ⟨?_, ?_⟩
    · rw [Transcript.GrindCheckT.PreT, e2, e10]
      exact ⟨hB.2.1, hB.2.2.1.mono (by omega)⟩
    · unfold GrindCheck.Pre
      rw [e2, e10, e11]
      refine ⟨hT, ⟨by omega, hB.2.2.1.1.2⟩,
        VerifyLayerW.proofSafe_sp (VerifyLayerW.proofSafe_of_owned hB.2.2.1) (by omega), ?_⟩
      rw [BitVec.toNat_ofNat]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPreW GcPre at hcp
    obtain ⟨⟨e2, e10, hB⟩, -, e11, hb⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GcPostW TrPost
    obtain ⟨hPT, hPV⟩ := hP
    rw [Transcript.GrindCheckT.PostT, e10] at hPT
    have ho : ∀ a, GrindCheck.Out r M' a → InRange (regs .x11) Layouts.Sponge.byteSize a ∨
        a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GrindCheck.Out at h; rwa [e10] at h
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => .inr (ho a h)) hPT.1.1,
      fkeep_of hO hB hlim hf fun a h => .inr (ho a h)⟩, ?_⟩
    unfold GrindCheck.Post at hPV
    rw [e10, e11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hPV
    exact hPV

/-- `samples(n)`'s arguments with values, sealed: `TrPre` into `top + s`, the transcript `tk`, the count `n`. -/
@[irreducible] def SaPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (tk : Model.TState) (n : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  TrPre env ret top regs m s r M' ∧ TranscriptAt env M' (regs .x11) tk ∧ r .x12 = BitVec.ofNat 64 n

/-- After `samples` with values, sealed: `SaPost`, the heap kept, the challenges `xs` at `top + s` and the
    transcript `t'`. -/
@[irreducible] def SaPostW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (xs : List E) (t' : Model.TState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  SaPost env ret top regs m s r M' r' m' ∧ HeapKept env M' m' ∧ MuW env m' (top + s) xs ∧
    TranscriptAt env m' (regs .x11) t'

/-- **`samples`' functional contract at a call** into `top + s`, its run `(xs, t')` from `tk`, from `SaPreW` to
    `SaPostW`. -/
theorem saW {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SamplesT.specT env p j needS)
    (hsP : Samples.spec env p j needS) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT0 : top.toNat ≤ (regs .x11).toNat) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) {tk t' : Model.TState} {n : Nat}
    {xs : List E} (hr : (Model.TM.samples n).run tk = some (xs, t')) (hn : 0 < n) (hn64 : n < 2 ^ 64) :
    HoldsT env p j needS (SaPreW env ret top regs m s tk n) (SaPostW env ret top regs m s xs t')
      (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono ((sa_sealed (ret := ret) hsa hO hlim htop hal hs1 hs2 hs8).of_holds (hsP tk))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · have hcp' := hcp
    unfold SaPreW at hcp'
    obtain ⟨hTr, hT, e12⟩ := hcp'
    refine ⟨hTr, ?_⟩
    unfold TrPre at hTr
    obtain ⟨e2, e10, e11, hB⟩ := hTr
    obtain ⟨-, -, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Samples.Pre NextScalar.SlotArgs
    rw [e2, e10, e11]
    exact ⟨hT, ⟨by omega, hB.2.2.1.1.2⟩,
      ⟨by rw [hsp, hsl]; omega, by rw [hsl]; simp only [Layouts.Vec.byteSize]; omega⟩,
      VerifyLayerW.proofSafe_sp (VerifyLayerW.proofSafe_of_owned hB.2.2.1) (by omega), hap1, hap2⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold SaPreW at hcp
    obtain ⟨hTr, -, e12⟩ := hcp
    have hTr' := hTr
    unfold TrPre at hTr'
    obtain ⟨e2, e10, e11, hB⟩ := hTr'
    have he := hpre.1.1
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hS, hV⟩ := hP
    unfold SaPostW
    have hlay := env.layout
    have hnM := hB.1.1.2.1
    have hTl := hB.2.2.1.1.2
    simp only [Layouts.Transcript.byteSize] at hTl
    unfold Samples.Post at hV
    rw [e12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at hV
    obtain ⟨hF, hT'⟩ := hV xs t' hr
    rw [e10] at hF
    rw [e11] at hT'
    have hne : xs ≠ [] := fun h => by
      have := Model.Returns.samples n tk xs t' hr; rw [h] at this; simp at this; omega
    refine ⟨hS, HeapKept.of_frame hf hnM fun a h => ?_, fresh_muW hF hne, hT'⟩
    unfold NextScalar.Out at h
    rw [e10, e11] at h
    rcases h with h | h | h
    · unfold InRange at h; rw [hsl] at h; omega
    · unfold InRange at h; omega
    · have : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
        toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
      rw [h, this]; omega

/-- **`KeepHA` from a call's frame** from `sp` whose `out` is the slot `top + s`. -/
theorem keepHA_of {M X : MachineState} {out' : Word → Prop} {s : Word} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512)
    (hf : env.Frame (top + 18446744073709549072#64) out' M X) (ho : ∀ a, out' a → InRange (top + s) 24 a) :
    KeepHA env top M X := by
  have hsl := slot_eq hlim hs1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  refine ⟨hf.1, fun b hb => ?_⟩
  rcases hb with hb | hb
  · exact hf.getMem_below_next hnM hb fun h => by
      have := ho b h; unfold InRange at this; rw [hsl] at this; omega
  · exact hf.getMem_above (by omega) (by omega) fun h => by
      have := ho b h; unfold InRange at this; rw [hsl] at this; omega

/-- `concat`'s arguments with values, sealed: `CcPre`, the transcript `tk`, the slices `xss`. -/
@[irreducible] def CcPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s a : Word)
    (tk : Model.TState) (xss : List (List E)) (r : Reg → Word) (M' : MachineState) : Prop :=
  CcPre env ret top regs m s a r M' ∧ TranscriptAt env M' (regs .x11) tk ∧ ConcatSlice.Pre env xss r M'

/-- After a builder into `top + s` with values, sealed: `VPost`, `KeepHA`, the transcript `tk`, the vector `xs`. -/
@[irreducible] def VPostW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (tk : Model.TState) (xs : List E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  VPost env ret top regs m s r M' r' m' ∧ KeepHA env top M' m' ∧ TranscriptAt env m' (regs .x11) tk ∧
    MuW env m' (top + s) xs

/-- **`concat`'s functional contract at a call** into `top + s` with the array at `top + a`, from `CcPreW` to
    `VPostW` of the slices' concatenation. -/
theorem ccW {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : Runtime.ConcatSliceEW.FnT env p j needC)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT0 : top.toNat ≤ (regs .x11).toNat) {s a : Word}
    (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0)
    (ha1 : 18446744073709549072 ≤ a.toNat) (ha2 : a.toNat + 48 ≤ 18446744073709551512) (ha8 : a.toNat % 8 = 0)
    (tk : Model.TState) (xss : List (List E)) (hne : xss.flatten ≠ []) :
    HoldsT env p j needC (CcPreW env ret top regs m s a tk xss) (VPostW env ret top regs m s tk xss.flatten)
      SretVecOut (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hal' := slot_eq hlim ha1
  refine Isa.TContract.mono (hcc xss) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreW CcPre at hcp
    obtain ⟨⟨e2, e10, e11, hn0, hn3, hsl', hB⟩, -, hV⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    obtain ⟨hwa, hoa, -, -⟩ := frs hO hB hlim htop (a := top + a) (n := 16 * (r .x12).toNat) (by omega)
      (by omega)
    refine ⟨?_, hV⟩
    unfold Runtime.ConcatSliceET.PreT SretPre
    rw [e2, e10, e11]
    exact ⟨ho, hw, by rw [hsl]; omega, hn0, hoa, hwa, by rw [hal']; omega, hsl'⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreW CcPre at hcp
    obtain ⟨⟨e2, e10, -, -, -, -, hB⟩, hT, -⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold VPostW VPost
    obtain ⟨hPT, hPV⟩ := hP
    unfold Runtime.ConcatSliceET.PostT at hPT
    unfold ConcatSlice.Post at hPV
    rw [e10] at hPT hPV
    have ho : ∀ a, SretVecOut r M' a → InRange (top + s) 24 a := fun a h => by
      unfold SretVecOut at h; rwa [e10] at h
    obtain ⟨b, f⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    have hK := keepHA_of hB hlim hs1 hs2 hf ho
    exact ⟨⟨b, f, hPT.1⟩, hK, keepHA_tr hB hT0 hT hK, fresh_muW hPV hne⟩

/-- `eq_kernel`'s arguments with values, sealed: `EkPre`, the transcript `tk`, the point `pt` (its elements, its
    length, allocated). -/
@[irreducible] def EkPreW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (tk : Model.TState) (pt : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  EkPre env ret top regs m s r M' ∧ TranscriptAt env M' (regs .x11) tk ∧
    SliceArgs EListAt M' (r .x11) (r .x12) (pt.map Model.limbs) ∧
      env.Live M' (r .x11) (Layouts.E.byteSize * pt.length)

/-- **`eq_kernel`'s functional contract at a call** into `top + s`, from `EkPreW` to `VPostW` of the kernel. -/
theorem ekW {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : Multilinear.EqKernelW.FnT env p j needK)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT0 : top.toNat ≤ (regs .x11).toNat) {s : Word}
    (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0)
    (tk : Model.TState) (pt : List E) :
    HoldsT env p j needK (EkPreW env ret top regs m s tk pt) (VPostW env ret top regs m s tk (Model.eqKernelRust pt))
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono (hek pt) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPreW EkPre at hcp
    obtain ⟨⟨e2, e10, hsl', hB⟩, -, hA, hL⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    refine ⟨?_, ⟨?_, hA, hL⟩, ?_⟩
    · unfold Multilinear.EqKernelT.PreT
      rw [e2, e10]
      exact ⟨hw, by rw [hsl]; omega, ho, hsl'⟩
    · rw [e2, e10]; exact ho
    · rw [e2, e10]
      exact ⟨by rw [hsp, hsl]; exact Nat.le_add_right _ _, by rw [hsl]; simp only [Layouts.Vec.byteSize]; omega⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EkPreW EkPre at hcp
    obtain ⟨⟨e2, e10, -, hB⟩, hT, -⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold VPostW VPost
    obtain ⟨hPT, hPV⟩ := hP
    unfold Multilinear.EqKernelT.PostT at hPT
    unfold Spec.Multilinear.EqKernel.Post at hPV
    rw [e10] at hPT hPV
    have ho : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize r M' a → InRange (top + s) 24 a := fun a h => by
      unfold Spec.Whir.SretOut at h; rwa [e10] at h
    obtain ⟨b, f⟩ := sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h
    have hK := keepHA_of hB hlim hs1 hs2 hf ho
    exact ⟨⟨b, f, hPT.1⟩, hK, keepHA_tr hB hT0 hT hK, OpenW.a_fresh_muW hPV⟩

end Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_tr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_tr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.trans

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_slot

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.refl

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.slot

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_none

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.fresh_muW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.fresh_muW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gcW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.gcW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.saW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.saW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.keepHA_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.ccW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.ccW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.ekW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.ekW
