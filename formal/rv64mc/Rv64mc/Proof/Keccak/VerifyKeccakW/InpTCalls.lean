/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpTCalls

  The functional contracts of `verify_keccak`'s callees in its last parts (labels 512 to 65), sealed as
  `VerifyKeccakT.TailBase` seals their total ones, each with the transcript kept and the heap below `NEXT` kept:
  `multilinear_eval(claim.mu, low)` into `sp + 0x560` (`mlK`, through `MultilinearEvalEW.FnT`), `dot(row, slices)`
  (`dtK`, through `DotOwnT.specT` on the two lists), `concat` of three slices into the result (`ccK`, through
  `ConcatSliceEW.FnT`).

  ## Main definitions

  * `MlK`, `MlKQ`, `DtK`, `DtKQ`, `CcK`, `CcKQ`

  ## Main results

  * `mlK`, `dtK`, `ccK`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpNs
import Rv64mc.Proof.Runtime.ConcatSliceEW
import Rv64mc.Proof.Multilinear.MultilinearEvalEW

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `multilinear_eval(mle, pt)` into `sp + 0x560`, sealed: `MlPre`, both slices `SlW`, the transcript at `tk`. -/
@[irreducible] def MlK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (mle pt : List E)
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) : Prop :=
  MlPre env ret top regs m 18446744073709550448#64 r M' ∧ SlW env M' (r .x11) (r .x12) mle ∧
    SlW env M' (r .x13) (r .x14) pt ∧ TranscriptAt env M' (regs .x11) tk

/-- After `multilinear_eval`, sealed: `SPost`, the heap and the transcript kept, the result at `sp + 0x560` the
    mirror's. -/
@[irreducible] def MlKQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (mle pt : List E)
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SPost env ret top regs m 18446744073709550448#64 r M' r' m' ∧ HeapKept env M' m' ∧
    ResultEAt m' (top + 18446744073709550448#64) (Model.multilinearEvalRust mle pt) ∧
    TranscriptAt env m' (regs .x11) tk

/-- **`multilinear_eval` with values**, from `MlK` to `MlKQ`. -/
theorem mlK {p : Lprog (Op Reg) Reg} {j needL : Nat} (hml : Multilinear.MultilinearEvalEW.FnT env p j needL)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat) (mle pt : List E) (tk : Model.TState) :
    HoldsT env p j needL (MlK env ret top regs m mle pt tk) (MlKQ env ret top regs m mle pt tk)
      (Spec.Whir.SretOut 24) (Stop := AbortStop) := by
  have hO := hC.tO
  have hs1 : 18446744073709549072 ≤ (18446744073709550448#64 : Word).toNat := by decide
  have hsl := slot_eq hlim hs1
  rw [show (18446744073709550448#64 : Word).toNat = 18446744073709550448 from rfl] at hsl
  refine Isa.TContract.mono (hml mle pt) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold MlK at hcp
    obtain ⟨hmp, hs1', hs2', -⟩ := hcp
    unfold MlPre at hmp
    obtain ⟨e2, e10, h1, h2, hB⟩ := hmp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709550448#64) (n := 24) (by omega)
      (by omega)
    refine ⟨?_, ?_⟩
    · unfold Multilinear.MultilinearEvalET.PreT
      rw [e2, e10]
      exact ⟨hw, by rw [hsl]; omega, ho, h1, h2⟩
    · obtain ⟨he1, hl1, hL1⟩ := hs1'
      obtain ⟨he2, hl2, hL2⟩ := hs2'
      refine ⟨by rw [e2, e10]; exact ho, ⟨by simpa only [List.length_map] using hl1, he1⟩,
        by simpa only [Layouts.E.byteSize] using hL1, ⟨by simpa only [List.length_map] using hl2, he2⟩,
        by simpa only [Layouts.E.byteSize] using hL2⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold MlK at hcp
    obtain ⟨hmp, -, -, hTk⟩ := hcp
    unfold MlPre at hmp
    obtain ⟨e2, e10, -, -, hB⟩ := hmp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hlay := env.layout
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    have hin : ∀ a, Spec.Whir.SretOut 24 r M' a → top.toNat - 2544 ≤ a.toNat ∧ a.toNat < top.toNat :=
      fun a h => by
        unfold Spec.Whir.SretOut InRange at h; rw [e10, hsl] at h; omega
    have hh := heapK hB hlim hf fun a h => (hin a h).1
    unfold MlKQ SPost
    refine ⟨sret_post hO hB hlim hs1 (by decide) hf hc hst e10 (fun a h => h), hh, ?_,
      trK hB hC hT hTk hh fun b h1 _ => hf.getMem_above (by omega) (by omega) fun h => by
        have := hin b h; omega⟩
    unfold Spec.Multilinear.MultilinearEvalE.Post at hP
    rw [e10] at hP
    exact hP

/-- `dot(xs, ys)`, sealed: `DtPre`, both slices' elements, the transcript at `tk`. -/
@[irreducible] def DtK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xs ys : List E)
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) : Prop :=
  DtPre env ret top regs m r M' ∧ SliceArgs EListAt M' (r .x10) (r .x11) (xs.map Model.limbs) ∧
    SliceArgs EListAt M' (r .x12) (r .x13) (ys.map Model.limbs) ∧ TranscriptAt env M' (regs .x11) tk

/-- After `dot`, sealed: `TrPost`, the heap and the transcript kept, the mirror's dot in `a0`, `a1`. -/
@[irreducible] def DtKQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xs ys : List E)
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ HeapKept env M' m' ∧ TranscriptAt env m' (regs .x11) tk ∧
    ∀ v, Model.dotRust xs ys = some v → r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2

/-- **`dot` with values**, from `DtK` to `DtKQ`. -/
theorem dtK {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotOwnT.specT env p j needD)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (xs ys : List E) (tk : Model.TState) :
    HoldsT env p j needD (DtK env ret top regs m xs ys tk) (DtKQ env ret top regs m xs ys tk)
      (Stop := AbortStop) := by
  intro Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  have hP' := hP
  unfold DtK at hP'
  obtain ⟨hdp, ⟨l1, e1⟩, ⟨l2, e2⟩, hTk⟩ := hP'
  unfold DtPre at hdp
  obtain ⟨e2', ho1, ho2, hw1, hw2, hB⟩ := hdp
  have hx : (r .x11).toNat = xs.length := by
    have := e1.1; simp only [List.length_map, Layouts.E.byteSize] at this
    rw [l1, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hy : (r .x13).toNat = ys.length := by
    have := e2.1; simp only [List.length_map, Layouts.E.byteSize] at this
    rw [l2, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine hdt xs ys Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, ?_, hal⟩, hW⟩ hstop
    fun r' m' ⟨⟨ha', hf, hs', hq⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', ?_⟩, hc⟩
  · have e2'' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2'
    subst e2''
    rw [hx] at ho1 hw1
    rw [hy] at ho2 hw2
    simp only [Multilinear.DotOwnT.PreT, Layouts.E.byteSize]
    exact ⟨⟨l1, e1⟩, ⟨l2, e2⟩, by rw [e2']; exact ho1, by rw [e2']; exact ho2, hw1, hw2⟩
  · have e2'' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2'
    subst e2''
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    obtain ⟨b, k⟩ := base_none hB hlim hf hc hs' (fun a h => hf.getMem_above (by omega) h id)
    have hh : HeapKept env M' m' := HeapKept.of_frame hf hB.1.1.2.1 fun _ h => h.elim
    unfold DtKQ TrPost
    exact ⟨⟨b, fun a h1 h2 _ => k a (.inr h1)⟩, hh,
      trK hB hC hT hTk hh fun a h1 _ => hf.getMem_above (by omega) (by omega) id, hq⟩

/-- `concat` of the slices `xss` into the result, the array at `sp + 0x560`, sealed: `CrPre`, `ConcatSlice.Pre`,
    the transcript at `tk`. -/
@[irreducible] def CcK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xss : List (List E))
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) : Prop :=
  CrPre env ret top regs m 18446744073709550448#64 r M' ∧ ConcatSlice.Pre env xss r M' ∧
    TranscriptAt env M' (regs .x11) tk

/-- After `concat` into the result, sealed: `CrPost`, the heap and the transcript kept, the result a fresh vector of
    the slices' elements. -/
@[irreducible] def CcKQ (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (xss : List (List E))
    (tk : Model.TState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CrPost env ret top regs m r M' r' m' ∧ HeapKept env M' m' ∧ TranscriptAt env m' (regs .x11) tk ∧
    Spec.Multilinear.FreshVecE env M' m' (regs .x10) xss.flatten

/-- **`concat` into the result with values**, from `CcK` to `CcKQ`. -/
theorem ccK {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : Runtime.ConcatSliceEW.FnT env p j needC)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hT : top.toNat ≤ (regs .x11).toNat)
    (hS : top.toNat ≤ (regs .x10).toNat) (xss : List (List E)) (tk : Model.TState) :
    HoldsT env p j needC (CcK env ret top regs m xss tk) (CcKQ env ret top regs m xss tk) SretVecOut
      (Stop := AbortStop) := by
  have ha1 : 18446744073709549072 ≤ (18446744073709550448#64 : Word).toNat := by decide
  have hal' := slot_eq hlim ha1
  rw [show (18446744073709550448#64 : Word).toNat = 18446744073709550448 from rfl] at hal'
  refine Isa.TContract.mono (hcc xss) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcK at hcp
    obtain ⟨hcr, hxs, -⟩ := hcp
    unfold CrPre at hcr
    obtain ⟨e2, e10, e11, e12, hsl', hB⟩ := hcr
    obtain ⟨hwa, hoa, -, -⟩ := frs hC.tO hB hlim htop (a := top + 18446744073709550448#64)
      (n := 16 * (r .x12).toNat) (by omega) (by rw [e12]; simp only [BitVec.toNat_ofNat]; omega)
    have hn := hB.1.1.1
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    refine ⟨?_, hxs⟩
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
    unfold CcK at hcp
    obtain ⟨hcr, -, hTk⟩ := hcp
    unfold CrPre at hcr
    obtain ⟨e2, e10, -, -, -, hB⟩ := hcr
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hPT, hPS⟩ := hP
    unfold Runtime.ConcatSliceET.PostT at hPT
    rw [e10] at hPT
    have ho : ∀ a, SretVecOut r M' a → InRange (regs .x10) 88 a := fun a h => by
      unfold SretVecOut InRange at h
      rw [e10] at h
      simp only [Layouts.Vec.byteSize] at h
      unfold InRange; omega
    have hn0 := hB.1.1.1
    have hnM := hB.1.1.2.1
    have hlay := env.layout
    have hlS := hC.wS.lt
    obtain ⟨b, k⟩ := base_call_res hB hC hlim hf hc hst ho
    have hh : HeapKept env M' m' := HeapKept.of_frame hf hnM fun a h => by
      have h' := ho a h
      unfold InRange at h'
      omega
    unfold CcKQ CrPost
    refine ⟨⟨b, fun x h1 h2 _ => k x (.inr h1) fun h => ?_, hPT.1⟩, hh,
      trK hB hC hT hTk hh fun a h1 h2 => k a (.inr (by omega)) fun h => h2 (ho a h), ?_⟩
    · have h' := ho x h
      unfold InRange at h'
      rcases hC.oS.1 with h3 | h3 <;> omega
    · unfold ConcatSlice.Post at hPS
      rw [e10] at hPS
      exact hPS

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.mlK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.mlK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.dtK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.dtK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.ccK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.ccK
