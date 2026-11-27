/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.TailBase

  What `verify_keccak`'s last parts (labels 512 to 65, `VerifyKeccakT.Tail`) share: `BaseM` across a call writing
  the result's words (`base_call_res`), the sealed contracts of `multilinear_eval` (`ml_sealed`), of `concat` into
  the result (`cr_sealed`) and of `dot` on the row and the slices (`dt2_sealed`, from `DotOwnT` when the slices are
  not empty and from `DotNe.neT` when they are), slices from vectors' words (`sliceE_of`, `sliceT_of`), a claim kept
  through its nine words (`claimT_keep`), and the states `TB` (labels 543 and 573).

  ## Main definitions

  * `MlPre`, `CrPre`, `CrPost`, `Dt2Pre`, `TB`

  ## Main results

  * `base_call_res`, `ml_sealed`, `cr_sealed`, `dt2_sealed`, `sliceE_of`, `sliceT_of`, `claimT_keep`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Inv
import Rv64mc.Proof.Keccak.VerifyKeccakT.DotNe
import Rv64mc.Proof.Multilinear.MultilinearEvalET

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **`BaseM` across a call writing at most words of the result.** -/
theorem base_call_res {out' : Word → Prop} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709549072#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (regs .x10) 88 a) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 2544 ≤ a.toNat) → ¬ out' a →
        X.getMem a = M.getMem a := by
  obtain ⟨hM, hT, hO, hP⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hn0 := hM.1.1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  obtain ⟨_, hwT, hA, _, hQ, _⟩ := id hT
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hO
  have ha := hwT.lt
  have hq := hQ.lt
  have hST := hC.apST
  have hSP := hC.apSP
  rw [← hP] at hSP
  have hlS := hC.wS.lt
  have hoS := hC.oS.1
  unfold Apart at hA hST hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hq ha hO1 hO2 hP1 hP2 hST hSP
  have hno : ∀ a : Word, (a.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 88 ≤ a.toNat) → ¬ out' a :=
    fun a h ho => by have := hout a ho; unfold InRange at this; omega
  have rd : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 2544 ≤ a.toNat) → ¬ out' a →
      X.getMem a = M.getMem a := fun a h1 h2 => by
    rcases h1 with h1 | h1
    · exact hf.getMem_below_next hnM h1 h2
    · exact hf.getMem_above (by omega) (by omega) h2
  have e320 : (regs .x11 + 320#64).toNat = (regs .x11).toNat + 320 := toNat_add_ofNat (by omega)
  have e328 : (regs .x11 + BitVec.ofNat 64 328).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
  have hsT : SpongeT env X (regs .x11) := spongeT_of_get hT.1
    (rd _ (by rcases hO1 with h | h <;> omega) (hno _ (by omega)))
    (rd _ (by rcases hO1 with h | h <;> omega) (hno _ (by omega)))
  have hms : ¬ out' (regs .x11 + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ out' (M.getMem (regs .x11 + 328#64) + BitVec.ofNat 64 k) := by
    refine ⟨hno _ (by omega), fun k hk => hno _ ?_⟩
    rw [toNat_add_ofNat (by omega)]; omega
  have hTT := hT.frameS hsT (hO.mono (by rw [hsp]; omega)) hf hnM (by rw [hsp]; omega) hms.1 hms.2
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => Tactic.mw_out (Or.inl (hout a ha)))
    (fun a h1 h2 => rd a (by omega) (hno a (by omega))), hTT.1, OwnedT.of_next hO hf.1 hTT.2.2,
    hTT.2.2.trans hP⟩, rd⟩

/-- `multilinear_eval`'s arguments, sealed: the stack pointer, the result `top + s`, both slices `SliceE`,
    `BaseM`. -/
@[irreducible] def MlPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = top + s ∧
    Multilinear.MultilinearEvalET.SliceE env (r .x11) (r .x12) ∧
    Multilinear.MultilinearEvalET.SliceE env (r .x13) (r .x14) ∧ BaseM env ret top regs m M'

/-- After a call writing at most the 24 bytes at `top + s`, sealed: `BaseM`, `FK`. -/
@[irreducible] def SPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word)
    (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FK top s 24 M' m'

/-- **`multilinear_eval`'s contract at a call** into `top + s`, from `MlPre` to `SPost`. -/
theorem ml_sealed {p : Lprog (Op Reg) Reg} {j needL : Nat}
    (hml : Multilinear.MultilinearEvalET.specT env p j needL)
    (hO : OwnedT env m top (regs .x11)) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) :
    HoldsT env p j needL (MlPre env ret top regs m s) (SPost env ret top regs m s) (Spec.Whir.SretOut 24)
      (Stop := AbortStop) := by
  have hsl := slot_eq hlim hs1
  refine Isa.TContract.mono hml (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold MlPre at hcp
    obtain ⟨e2, e10, h1, h2, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    unfold Multilinear.MultilinearEvalET.PreT
    rw [e2, e10]
    exact ⟨hw, by rw [hsl]; omega, ho, h1, h2⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold MlPre at hcp
    obtain ⟨e2, e10, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SPost
    exact sret_post hO hB hlim hs1 hs2 hf hc hst e10 fun a h => h

/-- `concat`'s arguments into the result, sealed: the stack pointer, the result `regs .x10`, the array of three
    slices at `top + a`, each `SliceT` at the call's stack pointer, `BaseM`. -/
@[irreducible] def CrPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (a : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ r .x10 = regs .x10 ∧ r .x11 = top + a ∧ r .x12 = 3#64 ∧
    (∀ k, k < 3 →
      Runtime.ConcatSliceET.SliceT env M' (top + 18446744073709549072#64) (Runtime.ConcatSliceET.sptr M' (top + a) k)
        (Runtime.ConcatSliceET.slen M' (top + a) k)) ∧ BaseM env ret top regs m M'

/-- After `concat` into the result, sealed: `BaseM`, the frame kept, the result's point `VecT`. -/
@[irreducible] def CrPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top 0 0 M' m' ∧ VecT env m' (regs .x10) 16

/-- **`concat`'s contract at its call into the result**, the array at `top + a`, from `CrPre` to `CrPost`. -/
theorem cr_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : Runtime.ConcatSliceET.SpecT env p j needC)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {a : Word} (ha1 : 18446744073709549072 ≤ a.toNat)
    (ha2 : a.toNat + 48 ≤ 18446744073709551512) (ha8 : a.toNat % 8 = 0) :
    HoldsT env p j needC (CrPre env ret top regs m a) (CrPost env ret top regs m) SretVecOut
      (Stop := AbortStop) := by
  have hal' := slot_eq hlim ha1
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CrPre at hcp
    obtain ⟨e2, e10, e11, e12, hsl', hB⟩ := hcp
    obtain ⟨hwa, hoa, -, -⟩ := frs hC.tO hB hlim htop (a := top + a) (n := 16 * (r .x12).toNat)
      (by omega) (by rw [e12]; simp only [BitVec.toNat_ofNat]; omega)
    have hn := hB.1.1.1
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    unfold Runtime.ConcatSliceET.PreT SretPre
    rw [e2, e10, e11]
    rw [e12] at hoa hwa ⊢
    refine ⟨⟨?_, hC.oS.2.trans_le' (by simp only [Layouts.Vec.byteSize]; omega)⟩,
      hC.wS.sub (Nat.le_refl _) (by omega), hC.aS, by decide, hoa, hwa, by rw [hal']; omega, hsl'⟩
    rcases hC.oS.1 with h | h
    · exact .inl (by simp only [Layouts.Vec.byteSize]; omega)
    · exact .inr (by rw [hsp]; omega)
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CrPre at hcp
    obtain ⟨e2, e10, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CrPost
    unfold Runtime.ConcatSliceET.PostT at hP
    rw [e10] at hP
    have ho : ∀ a, SretVecOut r M' a → InRange (regs .x10) 88 a := fun a h => by
      unfold SretVecOut InRange at h
      rw [e10] at h
      simp only [Layouts.Vec.byteSize] at h
      unfold InRange; omega
    obtain ⟨b, k⟩ := base_call_res hB hC hlim hf hc hst ho
    refine ⟨b, fun x h1 h2 _ => k x (.inr h1) fun h => ?_, hP.1⟩
    have h' := ho x h
    unfold InRange at h'
    have hn0 := hB.1.1.1
    have hnM := hB.1.1.2.1
    have hlay := env.layout
    rcases hC.oS.1 with h3 | h3 <;> omega

/-- `dot`'s arguments, sealed, at its call on the row and the slices: `DtPre`, or the lengths differ. -/
@[irreducible] def Dt2Pre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  DtPre env ret top regs m r M' ∨ (r .x2 = top + 18446744073709549072#64 ∧ r .x13 ≠ r .x11)

/-- **`dot`'s contract at its call on the row and the slices**, from `Dt2Pre` to `TrPost`. -/
theorem dt2_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotOwnT.specT env p j needD)
    (hne : NeSpecT env p j needD) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) :
    HoldsT env p j needD (Dt2Pre env ret top regs m) (TrPost env ret top regs m) (Stop := AbortStop) := by
  intro Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  unfold Dt2Pre at hP
  rcases hP with hP | ⟨-, hP⟩
  · exact dt_sealed hdt hlim Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  · exact hne Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨_, _, _, h⟩, _⟩ => h.elim

/-- **A vector's first `l'` elements as a `SliceE`.** -/
theorem sliceE_of {c q l l' : Word} (h : VecOk env M c q l) (hl : l'.toNat ≤ l.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : Multilinear.MultilinearEvalET.SliceE env q l' := by
  obtain ⟨hb, hlc, -⟩ := h
  by_cases h0 : l'.toNat = 0
  · exact .inl h0
  rcases hb with hb | ⟨hge, hlv, hal⟩
  · omega
  · unfold Env.Live at hlv
    exact .inr ⟨.inl ⟨hge, by omega⟩, hal⟩

/-- **A vector's first `l'` elements as `concat`'s `SliceT`.** -/
theorem sliceT_of {c q l l' sp top' : Word} {M'' : MachineState} (h : VecOk env M c q l) (hl : l'.toNat ≤ l.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hW : Windows env top' M'') :
    Runtime.ConcatSliceET.SliceT env M sp q l' := by
  obtain ⟨hb, hlc, -⟩ := h
  by_cases h0 : l'.toNat = 0
  · exact .inl h0
  rcases hb with hb | ⟨hge, hlv, hal⟩
  · omega
  · unfold Env.Live at hlv
    have := hW.heapEnd_le
    have := env.layout
    refine .inr ⟨inWindow_iff.2 (.inl ⟨hge, by omega⟩), .inl (by omega), .inl (by omega)⟩

/-- **A claim kept** when its nine words read as before and `NEXT` did not go down. -/
theorem claimT_keep {c : Word} (h : VerifyLayerT.ClaimT env M c) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (h0 : X.getMem c = M.getMem c) (h8 : X.getMem (c + 8#64) = M.getMem (c + 8#64))
    (h16 : X.getMem (c + 16#64) = M.getMem (c + 16#64)) (h24 : X.getMem (c + 24#64) = M.getMem (c + 24#64))
    (h32 : X.getMem (c + 32#64) = M.getMem (c + 32#64)) (h40 : X.getMem (c + 40#64) = M.getMem (c + 40#64))
    (h48 : X.getMem (c + 48#64) = M.getMem (c + 48#64)) (h56 : X.getMem (c + 56#64) = M.getMem (c + 56#64))
    (h64 : X.getMem (c + 64#64) = M.getMem (c + 64#64)) : VerifyLayerT.ClaimT env X c := by
  obtain ⟨hw, ha, v0, v24, v48⟩ := h
  have e : ∀ a b : Word, a + 24#64 + b = a + (24#64 + b) := fun a b => BitVec.add_assoc _ _ _
  have e' : ∀ a b : Word, a + 48#64 + b = a + (48#64 + b) := fun a b => BitVec.add_assoc _ _ _
  refine ⟨hw, ha, VerifyLayerT.vec_keep3 v0 hn h0 h8 h16, VerifyLayerT.vec_keep3 v24 hn h24 ?_ ?_,
    VerifyLayerT.vec_keep3 v48 hn h48 ?_ ?_⟩
  · rw [e]; exact h32
  · rw [e]; exact h40
  · rw [e']; exact h56
  · rw [e']; exact h64

/-- The tail's state (labels 543 and 573): the stack pointer, the result at `sp + 0x40`, `log_steps - 4` at
    `sp + 0x10`, the last claim (`sp + 0xf0`) `ClaimT`, the outputs' capacity at `sp + 0x38` (`-1` or `VecOk`), the
    inputs' `low` (`s10`, `s5`) and slot (`s2`, `s8`) `SlOk`, the scalars' capacity, pointer (`s3`, `s4`) and length
    (`sp + 0x30`) `VecOk`, `BaseM`. -/
def TB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ M.getMem (top + 18446744073709549136#64) = regs .x10 ∧
    M.getMem (top + 18446744073709549088#64) = regs .x15 - 4#64 ∧
    VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    (M.getMem (top + 18446744073709549128#64) = 18446744073709551615#64 ∨
      VecOk env M (M.getMem (top + 18446744073709549128#64)) (M.getMem (top + 18446744073709549408#64))
        (M.getMem (top + 18446744073709549416#64))) ∧
    SlOk env M (R .x26) (R .x21) ∧ SlOk env M (R .x18) (R .x24) ∧
    VecOk env M (R .x19) (R .x20) (M.getMem (top + 18446744073709549120#64)) ∧ BaseM env ret top regs m M

end Rv64mc.Proof.Keccak.VerifyKeccakT
