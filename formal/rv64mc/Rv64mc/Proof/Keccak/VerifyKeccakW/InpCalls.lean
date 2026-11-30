/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpCalls

  The functional contracts of `verify_keccak`'s callees at its inputs' calls, sealed as `VerifyKeccakT.Calls` seals
  their total ones: each wrapper's precondition is `VerifyKeccakT`'s sealed one and the values the callee reads (the
  transcript's state, the claim, the arguments), its postcondition `VerifyKeccakT`'s sealed one, the heap below
  `NEXT` kept (`HeapKept`) and the callee's result at literal frame offsets, read off the mirror's run. The inputs'
  `sumcheck` (`scK`, through `SumcheckW.FnT`, the static `&[None; 4]` as `Table/KeccakP8P2o.noneKeccak` gives it),
  their `open` (`opK`, `OpenW.FnT`), the row's copy (`mcK`, `memcpy`'s total contract, whose postcondition holds the
  bytes copied), the slices' `next_scalars` (`nssK`, its total and first contracts combined).

  ## Main definitions

  * `ScK`, `ScKQ`, `OpRes`, `OpK`, `OpKQ`, `NsRes`, `NssK`, `NssKQ`, `McK`, `McKQ`

  ## Main results

  * `slotK`, `heapK`, `out_hi`, `trK`, `scK`, `opK`, `nssK`, `mcK`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpModel

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A slot of the frame and the transcript as `SlotArgs` places them**, the transcript in a caller's frame. -/
theorem slotK {s : Word} {n : Nat} (r : Reg → Word) (hO : OwnedT env m top (regs .x11))
    (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hT : top.toNat ≤ (regs .x11).toNat) (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + n ≤ 18446744073709551512) (r2 : r .x2 = top + 18446744073709549072#64) (r10 : r .x10 = top + s)
    (r11 : r .x11 = regs .x11) : NextScalar.SlotArgs env n r M := by
  have hOM := hB.2.2.1
  have hsl := slot_eq hlim hs1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  obtain ⟨-, -, hap1, hap2⟩ := frs hO hB hlim htop (a := top + s) (n := n) (by omega) (by omega)
  have h1 := hOM.1.2
  simp only [Layouts.Transcript.byteSize] at h1
  unfold NextScalar.SlotArgs InFrame
  rw [r2, r10, r11, hsp, hsl]
  exact ⟨⟨by omega, by simpa only [Layouts.Transcript.byteSize] using h1⟩, ⟨by omega, by omega⟩,
    VerifyLayerW.proofSafe_sp (VerifyLayerW.proofSafe_of_owned hOM) (by omega), hap1, hap2⟩

/-- **The heap below `NEXT` kept by a call from the frame's stack pointer** writing at or above it. -/
theorem heapK {X : MachineState} {out' : Word → Prop} (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hf : env.Frame (top + 18446744073709549072#64) out' M X)
    (hout : ∀ a, out' a → top.toNat - 2544 ≤ a.toNat) : HeapKept env M X :=
  HeapKept.of_frame hf hB.1.1.2.1 fun b hb => by
    have := env.layout; have := hout b hb; have := hB.1.1.2.1; omega

/-- **A call's writes at or above `top - 2544`**: its frame's slot, the sponge or the stream offset, the transcript
    in a caller's frame. -/
theorem out_hi {r : Reg → Word} {M' : MachineState} {n : Nat} {a : Word} (hT : top.toNat ≤ (regs .x11).toNat)
    (hTn : (regs .x11).toNat + 360 < 2 ^ 64) (hlo : ∀ b : Word, InRange (r .x10) n b → top.toNat - 2544 ≤ b.toNat)
    (h11 : r .x11 = regs .x11)
    (h : NextScalar.Out n r M' a) : top.toNat - 2544 ≤ a.toNat := by
  unfold NextScalar.Out at h
  rcases h with h | h | h
  · exact hlo a h
  · rw [h11] at h; unfold InRange at h; omega
  · rw [h11] at h; rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega

/-- **The transcript kept** by a memory agreeing below `NEXT` and from `top` on outside the result. -/
theorem trK {X : MachineState} {tk : Model.TState} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTk : TranscriptAt env M (regs .x11) tk) (hh : HeapKept env M X)
    (hk : ∀ a : Word, top.toNat ≤ a.toNat → ¬ InRange (regs .x10) 88 a → X.getMem a = M.getMem a) :
    TranscriptAt env X (regs .x11) tk := by
  have hO := hB.2.2.1
  have hA := hC.apST
  have hAP := hC.apSP
  rw [← hB.2.2.2] at hAP
  have hq := VerifyLayerW.proofSafe_of_owned hO
  have ha := hO.1.2
  unfold Apart at hA hAP
  unfold ProofSafe proofAddr at hq
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize, Layouts.Transcript.proof] at hA hAP hq ha
  refine hTk.keep hO.1.2 (fun b hb => hk b ?_ ?_) (fun b hb => ?_) hh
  · unfold InRange at hb; omega
  · unfold InRange at hb ⊢; simp only [Layouts.Transcript.byteSize] at hb; omega
  · unfold InRange at hb
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.proof] at hb
    rcases hq with hl | hf
    · unfold Env.Live at hl; exact hh.2 b (by omega)
    · exact hk b (by omega) fun h => by unfold InRange at h; omega

/-- The inputs' `sumcheck` at its call, sealed: `ScPre` at `sp + 0x560`, the transcript at `tk`, the claim `v`, the
    degree `3`, the four equalities at `za`. -/
@[irreducible] def ScK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (za : Word)
    (tk : Model.TState) (v : E) (r : Reg → Word) (M' : MachineState) : Prop :=
  ScPre env ret top regs m 18446744073709550448#64 r M' ∧ TranscriptAt env M' (regs .x11) tk ∧
    r .x12 = (Model.limbs v).1 ∧ r .x13 = (Model.limbs v).2 ∧ r .x14 = 3#64 ∧ r .x15 = za ∧ r .x16 = 4#64

/-- After the inputs' `sumcheck`, sealed: `ScPost`, the heap kept, and the mirror's run: the point a fresh vector at
    `sp + 0x560` and the value at `sp + 0x578` with the transcript at its state, or `Err`. -/
@[irreducible] def ScKQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (v : E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ScPost env ret top regs m 18446744073709550448#64 r M' r' m' ∧ HeapKept env M' m' ∧
    match (Model.TM.sumcheck v 3 (List.replicate 4 none)).run tk with
    | some ((pt, c), t') => Spec.Multilinear.FreshVecE env M' m' (top + 18446744073709550448#64) pt ∧
        EAt m' (top + 18446744073709550472#64) (Model.limbs c) ∧ TranscriptAt env m' (regs .x11) t'
    | none => m'.getMem (top + 18446744073709550448#64) = 18446744073709551615#64

/-- **The inputs' `sumcheck` with values**, from `ScK` to `ScKQ`, through `SumcheckW.FnT`. -/
theorem scK {p : Lprog (Op Reg) Reg} {j needC : Nat} (hsc : Transcript.SumcheckW.FnT env p j needC)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat)
    {za : Word} (hzS : InStatic env za (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M za (List.replicate 4 none)) (tk : Model.TState) (v : E) :
    HoldsT env p j needC (ScK env ret top regs m za tk v) (ScKQ env ret top regs m tk v) Transcript.SumcheckT.Out
      (Stop := AbortStop) := by
  have hs1 : 18446744073709549072 ≤ (18446744073709550448#64 : Word).toNat := by decide
  have hsl := slot_eq hlim hs1
  rw [show (18446744073709550448#64 : Word).toNat = 18446744073709550448 from rfl] at hsl
  have hTn := hO.1.2
  simp only [Layouts.Transcript.byteSize] at hTn
  refine Isa.TContract.mono (hsc tk v (List.replicate 4 none))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold ScK at hcp
    obtain ⟨hsp, hTk, e12, e13, -, e15, e16⟩ := hcp
    unfold ScPre at hsp
    obtain ⟨e2, e10, e11, heq, hB⟩ := hsp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709550448#64) (n := 40)
      (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [Transcript.SumcheckT.PreT, e2, e10, e11]
      exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, heq⟩
    · refine ⟨e11 ▸ hTk, slotK r hO hB hlim htop hT hs1 (by decide) e2 e10 e11, e12, e13,
        ⟨by rw [e16]; rfl, e15 ▸ hzS.2 M' hB.1.2.2.1⟩, .inr ?_⟩
      rw [e15]; simpa only [List.length_replicate] using hzS.1
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScK at hcp
    obtain ⟨hsp, -, -, -, e14, -, -⟩ := hcp
    unfold ScPre at hsp
    obtain ⟨e2, e10, e11, -, hB⟩ := hsp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScKQ ScPost
    obtain ⟨hPT, hPS⟩ := hP
    rw [Transcript.SumcheckT.PostT, e10, e11] at hPT
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 (by decide) hf hc hst e10 e11 hPT.1.1
    refine ⟨⟨b, f, fun h => (hPT.2.2.2 h).1⟩, heapK hB hlim hf fun a h => out_hi hT hTn (fun b hb => by
      rw [e10] at hb; unfold InRange at hb; rw [hsl] at hb; omega) e11 h, ?_⟩
    unfold Sumcheck.Post at hPS
    rw [e14, e10, e11, show (3#64 : Word).toNat = 3 from rfl] at hPS
    rcases hr : (Model.TM.sumcheck v 3 (List.replicate 4 none)).run tk with _ | ⟨⟨pt, c⟩, t'⟩ <;>
      rw [hr] at hPS <;>
      simpa only [Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag,
        BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hPS

/-- `open`'s result at `sp + 0x560` as the mirror's run `r` says: the slot's challenges, the row at `sp + 0x578`,
    the value at `sp + 0x978` and the transcript at its state, or `Err`. -/
def OpRes (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState)
    (r : Option ((List E × List E × E) × Model.TState)) : Prop :=
  match r with
  | some ((slot, row, v'), t') => MuW env M (top + 18446744073709550448#64) slot ∧
      EListAt M (top + 18446744073709550472#64) (row.map Model.limbs) ∧
      EAt M (top + 18446744073709551496#64) (Model.limbs v') ∧ TranscriptAt env M (regs .x11) t'
  | none => M.getMem (top + 18446744073709550448#64) = 18446744073709551615#64

/-- The inputs' `open` at its call, sealed: `OpPre` (the result at `sp + 0x560`, the claim at `sp + 0xf0`), the
    transcript at `tk`, the claim `c`, the value `v`, the shape `⟨ls, dp⟩`, `first = 0`, `count = n`. -/
@[irreducible] def OpK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (c : KeccakClaim) (v : E) (ls dp n : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  OpPre env ret top regs m 18446744073709550448#64 18446744073709549312#64 r M' ∧
    TranscriptAt env M' (regs .x11) tk ∧ ClaimAt env M' (top + 18446744073709549312#64) c ∧
    r .x17 = (Model.limbs v).1 ∧ r .x28 = (Model.limbs v).2 ∧ (r .x12).toNat = ls ∧ (r .x13).toNat = dp ∧
    dp ≤ 24 ∧ r .x15 = 0#64 ∧ r .x16 = BitVec.ofNat 64 n ∧ n ≤ 24

/-- After the inputs' `open`, sealed: `OpPost`, the heap kept, and the mirror's run: the slot's challenges a vector at
    `sp + 0x560`, the row at `sp + 0x578`, the value at `sp + 0x978` with the transcript at its state, or `Err`. -/
@[irreducible] def OpKQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (c : KeccakClaim) (v : E) (ls dp n : Nat) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  OpPost env ret top regs m 18446744073709550448#64 r M' r' m' ∧ HeapKept env M' m' ∧
    OpRes env top regs m' ((Model.openRust ⟨ls, dp⟩ c 0 n v).run tk)

/-- **The inputs' `open` with values**, from `OpK` to `OpKQ`, through `OpenW.FnT`. -/
theorem opK {p : Lprog (Op Reg) Reg} {j needO : Nat} (hop : OpenW.FnT env p j needO)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat)
    (tk : Model.TState) (c : KeccakClaim) (v : E) (ls dp n : Nat) :
    HoldsT env p j needO (OpK env ret top regs m tk c v ls dp n) (OpKQ env ret top regs m tk c v ls dp n) OpenT.Out
      (Stop := AbortStop) := by
  have hs1 : 18446744073709549072 ≤ (18446744073709550448#64 : Word).toNat := by decide
  have hc1 : 18446744073709549072 ≤ (18446744073709549312#64 : Word).toNat := by decide
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  rw [show (18446744073709550448#64 : Word).toNat = 18446744073709550448 from rfl] at hsl
  rw [show (18446744073709549312#64 : Word).toNat = 18446744073709549312 from rfl] at hcl
  have hTn := hO.1.2
  simp only [Layouts.Transcript.byteSize] at hTn
  refine Isa.TContract.mono (hop tk c v)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold OpK at hcp
    obtain ⟨hsp, hTk, hCA, e17, e28, -, e13, hdp, e15, e16, hn⟩ := hcp
    unfold OpPre at hsp
    obtain ⟨e2, e10, e11, e14, hcl', hB⟩ := hsp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709550448#64) (n := 1064)
      (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hO hB hlim htop (a := top + 18446744073709549312#64) (n := 88)
      (by omega) (by omega)
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    refine ⟨?_, ?_⟩
    · unfold OpenT.PreT
      rw [e2, e10, e11, e14]
      refine ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩
      unfold Apart; rw [hsl, hcl]; omega
    · refine ⟨e11 ▸ hTk, slotK r hO hB hlim htop hT hs1 (by decide) e2 e10 e11, e14 ▸ hCA, ?_, ?_, ?_, e17, e28,
        by rw [e13]; exact hdp, ?_⟩
      · unfold InFrame; rw [e2, e14, hsp, hcl]; simp only [Layouts.KeccakClaim.byteSize]; omega
      · unfold Apart; rw [e14, e10, hsl, hcl]; simp only [Layouts.KeccakClaim.byteSize,
          Layouts.ResultLayerOut.byteSize]; omega
      · rw [e14, e11]; unfold Apart; simp only [Layouts.Transcript.byteSize, Layouts.KeccakClaim.byteSize]
        rw [hcl]; omega
      · rw [e15, e16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold OpK at hcp
    obtain ⟨hsp, -, -, -, -, e12, e13, -, e15, e16, hn⟩ := hcp
    unfold OpPre at hsp
    obtain ⟨e2, e10, e11, -, -, hB⟩ := hsp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold OpKQ OpPost
    obtain ⟨hPT, hPS⟩ := hP
    unfold OpenT.PostT at hPT
    rw [e10, e11] at hPT
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 (by decide) hf hc hst e10 e11 hPT.1.1
    refine ⟨⟨b, f, hPT.2.2.2⟩, heapK hB hlim hf fun a h => out_hi hT hTn (fun b hb => by
      rw [e10] at hb; unfold InRange at hb; rw [hsl] at hb; omega) e11 h, ?_⟩
    unfold Spec.Keccak.Open.Post at hPS
    simp only [Spec.Keccak.Open.shapeOf, e12, e13, e15, e16, e10, e11, show (0#64 : Word).toNat = 0 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at hPS
    unfold OpRes
    rcases hr : (Model.openRust ⟨ls, dp⟩ c 0 n v).run tk with _ | ⟨⟨slot, row, v'⟩, t'⟩ <;>
      rw [hr] at hPS <;>
      simpa only [Layouts.ResultLayerOut.tagOffset, Layouts.ResultLayerOut.Err.tag, BitVec.add_zero,
        BitVec.add_assoc, BitVec.reduceAdd] using hPS

/-- `next_scalars(64)`'s result at `sp + 0x560` as the mirror's run `r` says: the scalars a vector and the
    transcript at its state, or `Err`. -/
def NsRes (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (r : Option (List E × Model.TState)) :
    Prop :=
  match r with
  | some (xs, t') => MuW env M (top + 18446744073709550448#64) xs ∧ TranscriptAt env M (regs .x11) t'
  | none => M.getMem (top + 18446744073709550448#64) = 18446744073709551615#64

/-- The slices' `next_scalars` at its call, sealed: `TrPre` at `sp + 0x560`, the transcript at `tk`, `64` scalars. -/
@[irreducible] def NssK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  TrPre env ret top regs m 18446744073709550448#64 r M' ∧ TranscriptAt env M' (regs .x11) tk ∧ r .x12 = 64#64

/-- After the slices' `next_scalars`, sealed: `NssPost`, the heap kept, and the mirror's run: the scalars a fresh
    vector at `sp + 0x560` with the transcript at its state, or `Err`. -/
@[irreducible] def NssKQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NssPost env ret top regs m 18446744073709550448#64 r M' r' m' ∧ HeapKept env M' m' ∧
    NsRes env top regs m' ((Model.TM.nextScalars 64).run tk)

/-- **The slices' `next_scalars` with values**, from `NssK` to `NssKQ`, through its total and first contracts. -/
theorem nssK {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarsT.specT env p j needS)
    (hnsP : NextScalars.spec env p j needS)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat)
    (tk : Model.TState) :
    HoldsT env p j needS (NssK env ret top regs m tk) (NssKQ env ret top regs m tk)
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  have hs1 : 18446744073709549072 ≤ (18446744073709550448#64 : Word).toNat := by decide
  have hsl := slot_eq hlim hs1
  rw [show (18446744073709550448#64 : Word).toNat = 18446744073709550448 from rfl] at hsl
  have hTn := hO.1.2
  simp only [Layouts.Transcript.byteSize] at hTn
  refine Isa.TContract.mono (hns.of_holds_out (hnsP tk))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold NssK at hcp
    obtain ⟨hsp, hTk, -⟩ := hcp
    unfold TrPre at hsp
    obtain ⟨e2, e10, e11, hB⟩ := hsp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709550448#64) (n := 24)
      (by omega) (by omega)
    refine ⟨?_, e11 ▸ hTk, slotK r hO hB hlim htop hT hs1 (by decide) e2 e10 e11⟩
    unfold Transcript.NextScalarsT.PreT Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
    rw [e2, e10, e11]
    exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NssK at hcp
    obtain ⟨hsp, -, e12⟩ := hcp
    unfold TrPre at hsp
    obtain ⟨e2, e10, e11, hB⟩ := hsp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NssKQ NssPost
    obtain ⟨hPT, hPS⟩ := hP
    unfold Transcript.NextScalarsT.PostT Transcript.NextScalarsT.OkVec at hPT
    rw [e10, e11] at hPT
    obtain ⟨b, f⟩ := tr_post hO hB hlim hs1 (by decide) hf hc hst e10 e11 hPT.1.1
    refine ⟨⟨b, f, hPT.2.2.2⟩, heapK hB hlim hf fun a h => out_hi hT hTn (fun b hb => by
      rw [e10] at hb; unfold InRange at hb; rw [hsl] at hb; omega) e11 h, ?_⟩
    unfold NextScalars.Post at hPS
    rw [e12, e10, e11, show (64#64 : Word).toNat = 64 from rfl] at hPS
    unfold NsRes
    rcases hr : (Model.TM.nextScalars 64).run tk with _ | ⟨xs, t'⟩ <;> rw [hr] at hPS
    · simpa only [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, BitVec.add_zero] using hPS
    · refine ⟨fresh_muW hPS.1 ?_, hPS.2⟩
      exact List.ne_nil_of_length_pos (by rw [ns_len hr]; decide)

/-- The row's copy at its call, sealed: `McPre`, the row's `64` `E`s at `sp + 0x578`, the transcript at `tk`. -/
@[irreducible] def McK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (row : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  McPre env ret top regs m r M' ∧ EListAt M' (top + 18446744073709550472#64) (row.map Model.limbs) ∧
    row.length = 64 ∧ TranscriptAt env M' (regs .x11) tk

/-- After the row's copy, sealed: `McPost`, the heap kept, the row at `sp + 0x160`, the transcript kept. -/
@[irreducible] def McKQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (row : List E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  McPost env ret top regs m r M' r' m' ∧ HeapKept env M' m' ∧
    EListAt m' (top + 18446744073709549424#64) (row.map Model.limbs) ∧ TranscriptAt env m' (regs .x11) tk

/-- **The row's copy with values**, from `McK` to `McKQ`: `memcpy`'s total contract, whose postcondition holds the
    bytes copied. -/
theorem mcK {p : Lprog (Op Reg) Reg} {j needY : Nat} (hmc : Runtime.MemcpyT.MemcpySpecT env p j needY)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat)
    (tk : Model.TState) (row : List E) :
    HoldsT env p j needY (McK env ret top regs m tk row) (McKQ env ret top regs m tk row) CopyOut := by
  have hO := hC.tO
  have e10 : (top + 18446744073709549424#64).toNat = top.toNat - 2544 + 352 := by tn
  have e11 : (top + 18446744073709550472#64).toNat = top.toNat - 2544 + 1400 := by tn
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono hmc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold McK McPre at hcp
    obtain ⟨⟨e2, h10, h11, h12, hB⟩, -⟩ := hcp
    have hlay := env.layout
    unfold CopyPreT CopyPre NoWrap OffStack
    rw [e2, h10, h11, h12, e10, e11, hsp]
    simp only [show (1024#64 : Word).toNat = 1024 from rfl]
    refine ⟨⟨by omega, by omega, fun _ b h1 h2 => ?_⟩, .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega),
      Runtime.MemsetT.InWin.inWindow (Or.inr ⟨by omega, by omega⟩) hW', .inr (by omega)⟩⟩
    unfold InRange at h1 h2
    rw [e10] at h1
    rw [e11] at h2
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold McK at hcp
    obtain ⟨hmp, hRow, hl, hTk⟩ := hcp
    have hmp' := hmp
    unfold McPre at hmp'
    obtain ⟨e2, h10, h11, h12, hB⟩ := hmp'
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hin : ∀ a, CopyOut r M' a →
        top.toNat - 2544 + 352 ≤ a.toNat ∧ a.toNat < top.toNat - 2544 + 352 + 1024 :=
      fun a h => by
        have := Runtime.VecHdrT.copyOut_in (P := top + 18446744073709549424#64) (n := 1024) h10
          (by rw [h12]; rfl) (by rw [e10]; omega) h
        rw [e10] at this
        exact this
    have hlay := env.layout
    have hnM := hB.1.1.2.1
    have hh : HeapKept env M' m' := heapK hB hlim hf fun a h => by have := hin a h; omega
    unfold McKQ McPost
    refine ⟨⟨?_, ?_⟩, hh, ?_, ?_⟩
    · have hso : ∀ a, CopyOut r M' a → top.toNat - 2544 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
        have := hin a h; omega
      exact base_post hB hlim hf hc hst (fun a h => .inl (hso a h))
        (sponge_keep (out' := CopyOut r M') hB hlim (fun a h1 h2 => by
          rcases h1 with h1 | h1
          · exact hf.getMem_below_next hnM h1 h2
          · exact hf.getMem_above (by omega) h1 h2) hso)
    · exact fkeep_of hO hB hlim hf fun a h => .inl (by have := hin a h; simp only [BitVec.toNat_ofNat]; omega)
    · obtain ⟨-, hb, -⟩ := hP
      rw [h10, h11, h12] at hb
      refine OpenW.elist_copy hRow (by rw [e10]; omega) (by rw [e11]; omega)
        (by simp only [List.length_map, hl]; omega) fun k hk => ?_
      simp only [List.length_map, hl] at hk
      exact hb k (by rw [show (1024#64 : Word).toNat = 1024 from rfl]; omega)
    · exact trK hB hC hT hTk hh fun a h1 _ => hf.getMem_above (by omega) (by omega) fun h => by
        have := hin a h; omega

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slotK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slotK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.heapK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.heapK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.out_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.out_hi

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.trK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.trK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.scK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.scK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.opK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.opK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.nssK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.nssK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.mcK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.mcK
