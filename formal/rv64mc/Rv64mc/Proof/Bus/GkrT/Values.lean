/-
  Rv64mc.Proof.Bus.GkrT.Values

  The sealed contracts of the values' part of `verify_gkr_grand_products` (instructions 287 to 378):
  `Transcript::samples` into `sp + 0xe0` (`sa_sealed`) and the shunt's `next` over the children
  (`multilinear_eval`'s collect, index 172, `se_sealed`) at its two calls (318, 354), each carrying `BaseM`. The
  shunt's pre asks the cursor `q + 24 j` and the end `q + 24 k` of the children's headers, which `ChOk` and `Blk`
  make `Obj`s with `SliceE` elements; its post gives the cursor `q + 24 (j + 1)` unless at the end (`None`).

  ## Main definitions

  * `SaPre`, `SaPost`, `SePre`, `SeOut`, `SePost`

  ## Main results

  * `sa_sealed`, `sliceE_of`, `se_sealed`
-/

import Rv64mc.Proof.Bus.GkrT.ProductsLoop
import Rv64mc.Proof.Transcript.SamplesT
import Rv64mc.Proof.Multilinear.ShuntEvalT

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `Transcript::samples`' arguments, sealed: the stack pointer, the slot `sp + 0xe0`, the transcript; `BaseM`. -/
@[irreducible] def SaPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = top + 18446744073709551424#64 ∧ r .x11 = regs .x12 ∧
    BaseM env ret top regs m M'

/-- After `Transcript::samples`, sealed: `BaseM`, the frame but the slot kept, the function's heap kept, the slot's
    words `VecOk`. -/
@[irreducible] def SaPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (top.toNat - 192) (top.toNat - 168) M' m' ∧ HKeep env m M' m' ∧
    VecOk env m' (m'.getMem (top + 18446744073709551424#64)) (m'.getMem (top + 18446744073709551432#64))
      (m'.getMem (top + 18446744073709551440#64))

/-- **`Transcript::samples`' contract at its call**, from `SaPre` to `SaPost`. -/
theorem sa_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SamplesT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needS (SaPre env ret top regs m) (SaPost env ret top regs m)
      (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have h24 : Layouts.Vec.byteSize = 24 := rfl
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551424#64) (n := 24) (by omega)
      (by omega)
    rw [Transcript.SamplesT.PreT, e2, e10, e11, h24]
    refine ⟨ho, hw, by rw [hsl]; omega, hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge, ?_⟩
    unfold Apart at hap1 ⊢
    simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize] at hap1 ⊢
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SaPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SaPost
    rw [Transcript.SamplesT.PostT, e10, e11] at hP
    have ho : ∀ a, NextScalar.Out Layouts.Vec.byteSize r M' a → (top.toNat - 192 ≤ a.toNat ∧
        a.toNat < top.toNat - 168) ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold NextScalar.Out at h
      rw [e10, e11] at h
      rcases h with h | h | h
      · unfold InRange at h; rw [hsl, h24] at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    refine ⟨base_post hB hlim hf hc hst (fun a h => ?_) hP.2.2, fkeep_of hO hB hlim hf ho,
      hkeep_of hO hB hlim hf fun a h => ?_, ?_⟩
    · rcases ho a h with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rcases ho a h with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · have := vecOk_of hP.1
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this

/-- A vector's elements `SliceE` from its header words' `VecOk`. -/
theorem sliceE_of {c q l : Word} (h : VecOk env M c q l) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Multilinear.MultilinearEvalET.SliceE env q l := by
  obtain ⟨hb, hl, -⟩ := h
  rcases hb with hb | ⟨h1, h2, h3⟩
  · exact .inl (by omega)
  · unfold Env.Live at h2
    exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩

/-- The shunt's `next` over the children (`multilinear_eval`'s collect) at a call, sealed: the stack pointer, the
    slot `S`, the shunt `H` (the cursor `q + 24 j`, the end `q + 24 k`, the point's header `sp + 0xe0` with its words
    `VecOk`, the residual `sp + 0xf8`), the children's `Blk` unless none and `ChOk`; `BaseM`. -/
@[irreducible] def SePre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H q : Word)
    (k j : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = S ∧ r .x11 = H ∧ M'.getMem H = q + BitVec.ofNat 64 (24 * j) ∧
    M'.getMem (H + 8#64) = q + BitVec.ofNat 64 (24 * k) ∧ M'.getMem (H + 16#64) = top + 18446744073709551424#64 ∧
    M'.getMem (H + 24#64) = top + 18446744073709551448#64 ∧
    VecOk env M' (M'.getMem (top + 18446744073709551424#64)) (M'.getMem (top + 18446744073709551432#64))
      (M'.getMem (top + 18446744073709551440#64)) ∧
    (k = 0 ∨ Blk env m M' q 96) ∧ ChOk env M' q k ∧ j ≤ k ∧ k ≤ 3 ∧ BaseM env ret top regs m M'

/-- What the shunt's `next` may write of the frame: the slot, the cursor's word, the residual. -/
def SeOut (top S H : Word) (x : Nat) : Prop :=
  (S.toNat ≤ x ∧ x < S.toNat + 24) ∨ x = H.toNat ∨ (top.toNat - 168 ≤ x ∧ x < top.toNat - 152)

/-- After the shunt's `next`, sealed: `BaseM`, the frame kept but `SeOut`, the function's heap kept; at the end the
    slot `None`, otherwise the cursor one child on. -/
@[irreducible] def SePost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H q : Word)
    (k j : Nat) (_r : Reg → Word) (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeepP top (SeOut top S H) M' m' ∧ HKeep env m M' m' ∧
    (j = k → m'.getMem S = 0#64) ∧ (j ≠ k → m'.getMem H = q + BitVec.ofNat 64 (24 * (j + 1)))

/-- **The shunt's `next` over the children at a call**, from `SePre` to `SePost`, for a slot `S` and a shunt `H`
    of the frame apart from each other and from the residual. -/
theorem se_sealed {p : Lprog (Op Reg) Reg} {i needE : Nat} (hse : Multilinear.ShuntEvalT.specT env p i needE)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    {S H : Word} (kS kH : Nat) (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH)
    (hkS : kS + 24 + 104 ≤ 416) (hkH : kH + 32 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0)
    (apSH : kS + 24 ≤ kH ∨ kH + 8 ≤ kS) (apRH : kH + 8 ≤ 248 ∨ 264 ≤ kH) (q : Word) (k j : Nat) :
    HoldsT env p i needE (SePre env ret top regs m S H q k j) (SePost env ret top regs m S H q k j)
      Multilinear.ShuntEvalT.OutT (Stop := AbortStop) := by
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eY : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have h8 : (H + 8#64).toNat = H.toNat + 8 := toNat_add_ofNat (by omega)
  have h16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  have h24 : (H + 24#64).toNat = H.toNat + 24 := toNat_add_ofNat (by omega)
  refine Isa.TContract.mono hse (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SePre at hcp
    obtain ⟨e2, e10, e11, hc0, hc8, hc16, hc24, hV, hBl, hCh, hjk, hk3, hB⟩ := hcp
    have hnx := hB.1.1.2.1
    obtain ⟨hwH, hoH, -, -⟩ := frs hO hB hlim htop (a := H) (n := 32) (by omega) (by omega)
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := S) (n := 24) (by omega) (by omega)
    obtain ⟨hwR, hoR, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551448#64) (n := 16)
      (by omega) (by omega)
    obtain ⟨hwY, hoY, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551424#64) (n := 24)
      (by omega) (by omega)
    unfold Multilinear.ShuntEvalT.PreT Multilinear.ShuntEvalT.Obj
    rw [e2, e10, e11, hc0, hc8, hc16, hc24]
    refine ⟨⟨hwS, by omega, hoS⟩, ⟨hwH, by omega, hoH⟩, by omega, by rw [eR]; omega, ?_,
      ⟨hwY, by omega, hoY⟩, sliceE_of (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hV) hnx,
      ⟨hwR, by omega, hoR⟩⟩
    by_cases hj : j = k
    · exact .inl (by rw [hj])
    · right
      have hB' := hBl.resolve_left (by omega)
      have e0 : (q + BitVec.ofNat 64 (24 * j)).toNat = q.toNat + 24 * j := by
        have := hB'.2.1; rw [toNat_add_ofNat (by omega)]
      have hq8 : ∀ o, o < 24 → q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o = q + BitVec.ofNat 64 (24 * j + o) :=
        fun o _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hv := hCh j (by omega)
      refine ⟨⟨.inl ⟨by have := hB'.1; omega, by have := hB'.2.1; omega⟩, by have := hB'.2.2; omega,
        .inl (by have := hB'.2.1; omega), by have := hB'.2.1; omega⟩, ?_⟩
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
        hq8 8 (by omega), hq8 16 (by omega)]
      exact sliceE_of hv hnx
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SePre at hcp
    obtain ⟨e2, e10, e11, hc0, hc8, -, hc24, -, hBl, -, hjk, hk3, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SePost
    obtain ⟨hA1, hA2⟩ := hP
    simp only [e10, e11, hc0, hc8] at hA1 hA2
    have ho : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → SeOut top S H a.toNat := fun a h => by
      unfold Multilinear.ShuntEvalT.OutT at h
      rw [e10, e11, hc24] at h
      rcases h with h | h | h
      · unfold InRange at h; exact .inl h
      · rw [h]; exact .inr (.inl rfl)
      · unfold InRange at h; rw [eR] at h; exact .inr (.inr ⟨h.1, by omega⟩)
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have hout : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
      fun a h => by have := ho a h; unfold SeOut at this; omega
    refine ⟨(base_frame hB hlim hf hc hst hout fun a ha ho =>
        hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho).1,
      fkeepP_of hO hB hlim hf fun a h => .inl (ho a h), hkeep_of hO hB hlim hf fun a h => .inl (hout a h).1,
      fun h => hA1 (by rw [h]), fun h => ?_⟩
    have hB' := hBl.resolve_left (by omega)
    have hne : q + BitVec.ofNat 64 (24 * j) ≠ q + BitVec.ofNat 64 (24 * k) := fun he => by
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat (by have := hB'.2.1; omega), toNat_add_ofNat (by have := hB'.2.1; omega)] at this
      omega
    rw [hA2 hne, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]

end Rv64mc.Proof.Bus.GkrT
