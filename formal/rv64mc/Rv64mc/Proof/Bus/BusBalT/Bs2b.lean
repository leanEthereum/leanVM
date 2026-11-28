/-
  Rv64mc.Proof.Bus.BusBalT.Bs2b

  The bytecode's share's second part's second half (instructions 318 to 364) of `verify_bus_balance`: unless the
  transcript's `checked` byte is zero, `eq_kernel` of the challenges (into `sp + 0x2c8`), `dot` with the weights,
  `E::mul` by the share's value, the comparison with the sumcheck's claim (`err_ok` at 132), `Bytecode::evaluate` at
  the bytecode point (its `Err` to `err_ok` at 1800) and the comparison with the share (`err_ok` at 1796); then
  `BInv` at 364. `eq_kernel`, `dot` and `Bytecode::evaluate` are called through `ek_sealed`, `dt_sealed`,
  `ev_sealed`.

  `Bytecode::evaluate` reads the bytecode's header (the `Layout`'s pointer at `+ 0x90`), which `LayoutT` gives at the
  entry, owned at `top`. Nothing below `NEXT` at the entry is written (`keep_low`), but at or above `top` the function
  writes its `Out` (the result, the sponge, the stream offset), and `Ctx` does not put the bytecode apart from them:
  `BcApart` is that fact, a hypothesis of `ev_sealed` and `bs2b_ok`. At `verify_bus_balance`'s one call (`walk`,
  instruction 133) the bytecode is `walk`'s argument, apart from `walk`'s frame, where the result and the
  transcript lie.

  ## Main definitions

  * `BcApart`, `EkPre`, `EkPost`, `DtPre`, `DtPost`, `EvPre`, `EvPost`

  ## Main results

  * `keep_bc`, `ek_sealed`, `dt_sealed`, `ev_sealed`, `binv_mem`, `bs2b_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Bs2a
import Rv64mc.Proof.Multilinear.DotSafeT
import Rv64mc.Proof.Bytecode.EvaluateT
import Rv64mc.Proof.Field.EMulT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **The bytecode apart from what the function writes at or above `top`**: its 32 bytes (the `Layout`'s pointer at
    `+ 0x90`) apart from the result and from the transcript. -/
def BcApart (regs : Reg → Word) (m : MachineState) : Prop :=
  Apart (m.getMem (regs .x11 + 144#64)) 32 (regs .x10) 120 ∧
    Apart (m.getMem (regs .x11 + 144#64)) 32 (regs .x12) Layouts.Transcript.byteSize

/-- **The bytecode's words are kept.** -/
theorem keep_bc (hC : Ctx env top regs m) (hbc : BcApart regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) {x : Word} (h1 : (m.getMem (regs .x11 + 144#64)).toNat ≤ x.toNat)
    (h2 : x.toNat < (m.getMem (regs .x11 + 144#64)).toNat + 32) : M.getMem x = m.getMem x := by
  have hO := hC.lay.2.2.2.2.2.2.2.2.2.1
  rcases hO.1 with h | h
  · exact keep_low hC hlim hB (by omega)
  · refine keep_high hlim hB (by omega) fun ho => ?_
    have hl := hC.tT.2.1.lt
    obtain ⟨a1, a2⟩ := hbc
    unfold Out at ho
    simp only [Layouts.Transcript.byteSize] at hl a2
    rcases ho with ho | ho | ho
    · unfold InRange at ho; unfold Apart at a1; omega
    · unfold InRange at ho; simp only [Layouts.Sponge.byteSize] at ho; unfold Apart at a2; omega
    · rw [ho, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at h1 h2
      simp only [Layouts.Transcript.stream_offset] at h1 h2; unfold Apart at a2; omega

/-- `eq_kernel`'s arguments, sealed: the stack pointer, the result's slot (`a0`) 24 bytes of the frame, the point
    (`a1`, `a2`) a slice with some capacity's `VecOk`, `BaseM`. -/
@[irreducible] def EkPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ SlOk env M' (r .x11) (r .x12) ∧
    BaseM env ret top regs m M'

/-- After `eq_kernel`, sealed: `BaseM`, the frame but the slot and the function's heap kept, the slot a vector of
    `1 << len` elements. -/
@[irreducible] def EkPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    VecT env m' (r .x10) 16 ∧ vecLen m' (r .x10) = 1#64 <<< (r .x12 &&& 63#64).toNat

/-- `EqKernelT.SliceT` from `SlOk`. -/
theorem ekSlice_of {q l : Word} (h : SlOk env M q l) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Multilinear.EqKernelT.SliceT env q l.toNat := by
  obtain ⟨c, hb, hl, -⟩ := h
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · exact .inl (by omega)
  · unfold Env.Live at h2
    exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩

/-- **`eq_kernel`'s contract at its call**, from `EkPre` to `EkPost`. -/
theorem ek_sealed {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : Multilinear.EqKernelT.specT env p j needK)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needK (EkPre env ret top regs m) (EkPost env ret top regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono hek (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, hs, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold Multilinear.EqKernelT.PreT
    rw [e2]
    exact ⟨hwS, al, hoS, ekSlice_of hs hB.1.1.2.1⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EkPre at hcp
    obtain ⟨e2, hS, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold EkPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold Spec.Whir.SretOut at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨b, k1, k2, hP.1, hP.2.1⟩

/-- `dot`'s arguments, sealed: the stack pointer, two slices of sixteen elements each with some capacity's `VecOk`,
    `BaseM`. -/
@[irreducible] def DtPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ r .x11 = 16#64 ∧ r .x13 = 16#64 ∧ SlOk env M' (r .x10) (r .x11) ∧
    SlOk env M' (r .x12) (r .x13) ∧ BaseM env ret top regs m M'

/-- After a call writing nothing of the caller's, sealed: `BaseM`, the frame and the function's heap kept. -/
@[irreducible] def DtPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top 0 0 M' m' ∧ HKeep env m M' m'

/-- A nonempty slice with some capacity's `VecOk` lies below `NEXT`: owned, in a window and aligned. -/
theorem slOk_own {q l sp : Word} (h : SlOk env M q l) (hl0 : 0 < l.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    env.Owned M sp q (16 * l.toNat) ∧ InWin env q (16 * l.toNat) ∧ q.toNat % 8 = 0 := by
  obtain ⟨c, hb, hl, -⟩ := h
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · omega
  · unfold Env.Live at h2
    have := env.heapEnd.isLt
    exact ⟨⟨.inl (by omega), by omega⟩, .inl ⟨h1, by omega⟩, h3⟩

/-- `BaseM` after a call writing nothing of the caller's, and what it keeps (`DtPost`). -/
theorem dtPost_of {M' X : MachineState} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M')
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) (fun _ => False) M' X) (hc : X.code = M'.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = M'.getMem a)
    {r r' : Reg → Word} : DtPost env ret top regs m r M' r' X := by
  obtain ⟨b, k⟩ := base_none hO hB hlim hf hc hs hk
  have hn0 := hB.1.1.1
  unfold DtPost
  exact ⟨b, fun a h1 _ _ => k a (.inr h1), fun a _ h2 => k a (.inl h2)⟩

/-- **`dot`'s contract at its call**, from `DtPre` to `DtPost`. -/
theorem dt_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotOwnT.specT env p j needD)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needD (DtPre env ret top regs m) (DtPost env ret top regs m) (Stop := AbortStop) := by
  refine Isa.TContract.mono (Multilinear.DotSafeT.dotSafe hdt)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold DtPre at hcp
    obtain ⟨e2, e11, e13, h1, h2, hB⟩ := hcp
    rw [e13] at h2
    rw [e11] at h1
    have hnx := hB.1.1.2.1
    obtain ⟨o1, w1, a1⟩ := slOk_own (sp := r .x2) h1 (by decide) hnx
    obtain ⟨o2, w2, a2⟩ := slOk_own (sp := r .x2) h2 (by decide) hnx
    unfold Multilinear.DotSafeT.PreS
    rw [e11, e13]
    exact ⟨rfl, o1, o2, .inr ⟨w1, a1, w2, a2⟩⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold DtPre at hcp
    obtain ⟨e2, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    exact ⟨⟨ha, hf, hst, dtPost_of hO hB hlim hf hc hst fun a h => hf.getMem_above (by omega) (BitVec.le_def.1 h)
      id⟩, hc⟩

/-- `Bytecode::evaluate`'s arguments, sealed: the stack pointer, the result's slot (`a0`) 24 bytes of the frame,
    the bytecode (`a1`) the `Layout`'s at the entry, the point (`a2`, `a3`) a slice with some capacity's `VecOk`,
    `BaseM`. -/
@[irreducible] def EvPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ r .x11 = m.getMem (regs .x11 + 144#64) ∧
    SlOk env M' (r .x12) (r .x13) ∧ BaseM env ret top regs m M'

/-- After `Bytecode::evaluate`, sealed: `BaseM`, the frame but the slot and the function's heap kept. -/
@[irreducible] def EvPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m'

/-- **`Bytecode::evaluate`'s contract at its call**, from `EvPre` to `EvPost`: the bytecode's header kept
    (`keep_bc`), its blocks' `BlocksW` from `LayoutT`'s `BlocksT` at the stack top `0xc0000000` (so owned means
    allocated before the entry) and kept below `NEXT` at the entry (`keep_low`) and at or above `0xc0000000`. -/
theorem ev_sealed {p : Lprog (Op Reg) Reg} {j needE : Nat} (hev : Bytecode.EvaluateT.specT env p j needE)
    (hC : Ctx env top regs m) (hbc : BcApart regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needE (EvPre env ret top regs m) (EvPost env ret top regs m) (Spec.Whir.SretOut 24)
      (Stop := AbortStop) := by
  have hO := hC.tO
  refine Isa.TContract.mono hev (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EvPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hs, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hnx := hB.1.1.2.1
    have hn0 := hB.1.1.1
    have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
    obtain ⟨wb, ab, ob, vb, bb⟩ := hC.lay.2.2.2.2.2.2.2
    have hk : ∀ x : Word, (m.getMem (regs .x11 + 144#64)).toNat ≤ x.toNat →
        x.toNat < (m.getMem (regs .x11 + 144#64)).toNat + 24 → M'.getMem x = m.getMem x := fun x h1 h2 =>
      keep_bc hC hbc (by omega) hB h1 (by omega)
    have vb' := Layout.FormReprT.vecT_keep vb hn0 hk
    have hlt := Layout.FormReprT.vecT_lt vb
    have eP : vecPtr M' (m.getMem (regs .x11 + 144#64)) = vecPtr m (m.getMem (regs .x11 + 144#64)) := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
      exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have eL : vecLen M' (m.getMem (regs .x11 + 144#64)) = vecLen m (m.getMem (regs .x11 + 144#64)) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
      exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    unfold Bytecode.EvaluateT.PreT
    rw [e2, e11, eP, eL]
    refine ⟨hwS, al, hoS, wb, ab, ⟨ob.1.imp (fun h => by omega) (fun h => by omega), ob.2⟩, vb', ?_,
      ekSlice_of hs hnx⟩
    rcases Nat.eq_zero_or_pos (vecLen m (m.getMem (regs .x11 + 144#64))).toNat with h0 | h0
    · rw [h0]; exact Bytecode.EvaluateT.blocksW_zero
    · have hbf := Layout.FormReprT.vecT_buf vb
      have hlc := vb.2.2
      rcases hbf.1 with hz | ⟨-, hL, -⟩
      · omega
      · unfold Env.Live at hL
        refine Bytecode.EvaluateT.blocksW_keep (top := 0xc0000000#64)
          (Bytecode.BlocksReprT.blocksW_of bb hnm) ⟨.inl (by omega), by omega⟩ (fun x hx => ?_) hn0
          (by simp only [BitVec.toNat_ofNat]; omega)
        rcases hx with hx | hx
        · exact keep_low hC (by omega) hB (by omega)
        · exact keep_high (by omega) hB (by simp only [BitVec.toNat_ofNat] at hx; omega) fun ho => by
            have := out_ge hC (by omega) ho; simp only [BitVec.toNat_ofNat] at hx; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EvPre at hcp
    obtain ⟨e2, hS, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold EvPost
    exact slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h

/-- Frame offsets `binv_mem` reads. -/
theorem ar_bm {t b : Nat} (ht : 1152 ≤ t) :
    (t - 648 ≤ b → b < t - 648 + 24 → t - 992 ≤ b ∧ b < t - 552) ∧ (t - 992 ≤ t - 576 ∧ t - 576 + 24 ≤ t - 552) ∧
      (t - 992 ≤ b → b < t - 984 → b < t - 552) ∧ (t - 936 ≤ b → b < t - 904 → t - 992 ≤ b ∧ b < t - 552) ∧
      (t - 864 ≤ b → b < t - 648 → t - 992 ≤ b ∧ b < t - 552) := by
  omega

/-- **`BInv`'s memory facts** at a later memory agreeing on `[sp + 0xa0, sp + 0x258)` and below `NEXT`, `NEXT` no
    lower. -/
theorem binv_mem (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {a : Word} {Y : MachineState}
    (hCm : CMem env top m M a) (hCl : ClaimsC env m M (top + 18446744073709550968#64))
    (hV : VecT env M (top + 18446744073709551040#64) 16) (hF : FR (top.toNat - 992) (top.toNat - 552) M Y)
    (hH : ∀ b : Word, b.toNat < (env.next M).toNat → Y.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next Y).toNat) :
    CMem env top m Y a ∧ ClaimsC env m Y (top + 18446744073709550968#64) ∧
      VecT env Y (top + 18446744073709551040#64) 16 := by
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
  have eT : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by tn
  refine ⟨cmem_keep hCm hlim (fun x h1 h2 => hF x h1 ((ar_bm ht).2.2.1 h1 h2))
      (fun x h1 h2 => hF x ((ar_bm ht).2.2.2.1 h1 h2).1 ((ar_bm ht).2.2.2.1 h1 h2).2)
      (fun x h1 h2 => hF x ((ar_bm ht).2.2.2.2 h1 h2).1 ((ar_bm ht).2.2.2.2 h1 h2).2) hn,
    claimsC_keep hCl hn (fun b h1 h2 => ?_) hH, hF.vecT hV hn ?_ ?_⟩
  · rw [eC] at h1 h2
    exact hF b ((ar_bm ht).1 h1 h2).1 ((ar_bm ht).1 h1 h2).2
  · rw [eT]; exact (ar_bm (b := 0) ht).2.1.1
  · rw [eT]; exact (ar_bm (b := 0) ht).2.1.2

/-- Frame offsets `bs2b_ok` keeps across its calls. -/
theorem ar_b2 {t x : Nat} (ht : 1152 ≤ t) (h1 : t - 992 ≤ x) (h2 : x < t - 552) :
    t - 1152 ≤ x ∧ x < t ∧ x < t - 440 := by
  omega

set_option hygiene false in
/-- What `bs2b_ok`'s paths share after `E::mul`: the three calls' posts. -/
local macro "bs2b_chain" : tactic => `(tactic| (
  unfold EkPost at hret1_16
  unfold DtPost at hret2_16
  simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret1_16
  obtain ⟨hB1, hK1, hH1, -, -⟩ := hret1_16
  obtain ⟨hB2, hK2, hH2⟩ := hret2_16
  obtain ⟨hB3, hk3⟩ := base_none hCX.down.tO hB2 hlim hret3_14 hret3_18 hret3_15 keep3_1))

set_option rv_sym.heap true in
/-- **The bytecode's check**: `BInv`, or an error's start (132, 1796, 1800). -/
theorem bs2b_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needD needM needE : Nat} (hnK : 1152 + needK ≤ need) (hnD : 1152 + needD ≤ need)
    (hnM : 1152 + needM ≤ need) (hnE : 1152 + needE ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hev : Bytecode.EvaluateT.specT env p L.bytecode_Evaluate.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hbc : BcApart regs m)
    (herr : ∀ pc R M, (pc = 132 ∨ pc = 1796 ∨ pc = 1800) → XInv env ret top regs m pc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BS2Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 636, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hSl⟩, hV⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hek' := ek_sealed (ret := ret) hek hC.tO hlim hW.top_le
  have hdt' := dt_sealed (ret := ret) hdt hC.tO hlim
  have hev' := ev_sealed (ret := ret) hev hC hbc hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 4#64 := ⟨h2, h8, h22, h23, h9⟩
  have hwT : InWin env (regs .x12) 360 := hB.2.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hSl hV))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20
    (And.intro h21 h25))))))
  clear hB h2 h8 h22 h23 hC h18 h24 h26 h27 h20 h21 h25 h9 hCm hCl hSl hV
  rv_introT hR
  rv_symT hp stop [728, 132, 1796, 1800] with [hL, hlim, hwT, hwL, haL, hwS, haS] using [hek', hdt', hem, hev']
  · obtain ⟨hB, ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩, hCl, -, hV⟩ := hX.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl,
      hV⟩
  · unfold EkPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, hX.down.2.2.2.1, hX.down.1⟩
  · unfold EkPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨hB1, hK1, -, hV1, hl1⟩ := hret1_16
    obtain ⟨-, ⟨-, hWv, hWl, -⟩, -⟩ := hX.down
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl1 hWl
    simp only [BitVec.reduceAdd] at hl1 hWl
    have hv1 := GkrT.vecOk_of hV1
    have hw1 := (GkrT.vecOk_of hWv).mono hret1_14.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hw1
    unfold DtPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, reduceCtorEq, ite_false]
    refine ⟨trivial, by rw [hl1]; rfl, hWl, ⟨_, hv1⟩, ⟨_, hw1⟩, hB1⟩
  · bs2b_chain
    exact herr 132 _ _ (.inl rfl) ⟨rfl, rfl, hB3, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · bs2b_chain
    exact herr 132 _ _ (.inl rfl) ⟨rfl, rfl, hB3, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · bs2b_chain
    have hv := GkrT.vecOk_of hX.down.2.2.2.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    unfold EvPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      reduceCtorEq, ite_false]
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, keep_lay hCX.down (by omega) hB3 (k := 144) (by decide),
      ⟨_, hv.mono (by omega)⟩, hB3⟩
  · bs2b_chain
    unfold EvPost at hret4_16
    exact herr 1796 _ _ (.inr (.inl rfl)) ⟨rfl, rfl, hret4_16.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · bs2b_chain
    unfold EvPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨hB4, hK4, hH4⟩ := hret4_16
    obtain ⟨hB, hCm, hCl, -, hV⟩ := hX.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1 hK4
    have ht : 1152 ≤ top.toNat := by omega
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hF : FR (top.toNat - 992) (top.toNat - 552) M m4 := by
      intro x h1 h2
      obtain ⟨c1, c2, c3⟩ := ar_b2 ht h1 h2
      rw [hK4 x c1 c2 (.inl c3), keep3_1 x (BitVec.le_def.2 (by rw [hsp]; exact c1)),
        hK2 x c1 c2 (.inr (Nat.zero_le _)), hK1 x c1 c2 (.inl c3)]
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have hlo : ∀ b : Word, b.toNat < (env.next M).toNat → m4.getMem b = M.getMem b := fun b hb => by
      rw [heap_keep hCX.down (by omega) hB3 hB4 hH4 b (by omega), hk3 b (.inl (by omega)),
        heap_keep hCX.down (by omega) hB1 hB2 hH2 b (by omega), heap_keep hCX.down (by omega) hB hB1 hH1 b hb]
    obtain ⟨⟨hL3, hWv, hWl, hPt, hVa, hMe⟩, hCl', hV'⟩ := binv_mem hlim hCm hCl hV hF hlo (by omega)
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, hB4, hL3, hWv, hWl, hPt, hVa, hMe,
      hCl', hV'⟩
  · bs2b_chain
    unfold EvPost at hret4_16
    exact herr 1800 _ _ (.inr (.inr rfl)) ⟨rfl, rfl, bres hCX.down hlim (k := 8) (by decide) hret4_16.1,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => .inr rfl⟩

end Rv64mc.Proof.Bus.BusBalT
