/-
  Rv64mc.Proof.Bus.GkrW.ValuesCalls

  The values part's callees with their functional contracts, sealed for the executor as `GkrT.Values` seals the
  total ones: each sealed precondition `GkrT`'s with what the functional one adds, each sealed postcondition
  `GkrT`'s with the mirror's outcome, the heap below `NEXT` kept (`HK`) and, for the shunt, every word at or above
  `top`.

  * `Transcript::samples` (`saF`, the total and partial contracts combined): a fresh `Vec` of the mirror's samples
    at `sp + 0xe0`, the transcript at the state after them.
  * The shunt's `next` over the children (`seF`, over `ShuntEvalW.FnT`): before the end one step of
    `multilinear_eval` on the current child and the samples (`SeStep`: `Some` of the value with the residual's word
    kept, or `None` with it not `Ok`'s niche); at the end the residual's word kept.

  ## Main definitions

  * `SaPreF`, `SaPostF`, `SeStep`, `SePreF`, `SePostF`

  ## Main results

  * `hk_frame`, `saF`, `seF`
-/

import Rv64mc.Proof.Bus.GkrW.ValuesRun
import Rv64mc.Proof.Bus.GkrW.HeadCalls
import Rv64mc.Proof.Bus.GkrT.Values

namespace Rv64mc.Proof.Bus.GkrW.Va

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (BaseM SaPre SaPost SePre SePost SeOut frs sa_sealed fkeepP_of base_frame hkeep_of
  sliceE_of)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}

/-- `HK` across a call from `sp` whose `out` lies at or above `sp`. -/
theorem hk_frame {out' : Word → Prop} {M X : MachineState} (hB : BaseM env ret top regs m M)
    (hf : env.Frame (top + 18446744073709551200#64) out' M X) (hout : ∀ a, out' a → top.toNat - 416 ≤ a.toNat)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) : HK env M X := fun a ha => by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  exact hf.getMem_below_next hnM ha fun h => by have := hout a h; omega

/-! ### `Transcript::samples` -/

/-- `samples`' arguments, sealed: `SaPre`, the count `n`, the transcript at `tj`. -/
@[irreducible] def SaPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (n : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  SaPre env ret top regs m r M' ∧ r .x12 = n ∧ TranscriptAt env M' (regs .x12) tj

/-- After `samples`, sealed: `SaPost`, a fresh `Vec` of the mirror's samples at `sp + 0xe0` with the transcript at
    the state after them, the heap kept. -/
@[irreducible] def SaPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tj : Model.TState)
    (n : Word) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SaPost env ret top regs m r M' r' m' ∧
    (∀ y t2, (Model.TM.samples n.toNat).run tj = some (y, t2) →
      Spec.Multilinear.FreshVecE env M' m' (top + 18446744073709551424#64) y ∧ TranscriptAt env m' (regs .x12) t2) ∧
    HK env M' m'

/-- **`Transcript::samples` with values at its call**, from `SaPreF` to `SaPostF`. -/
theorem saF {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SamplesT.specT env p j needS)
    (hsaP : Samples.spec env p j needS) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (tj : Model.TState) (n : Word) :
    HoldsT env p j needS (SaPreF env ret top regs m tj n) (SaPostF env ret top regs m tj n)
      (NextScalar.Out Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  refine Isa.TContract.mono ((sa_sealed (ret := ret) hsa hO hlim htop hal).of_holds (hsaP tj))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPreF at hcp
    obtain ⟨hs0, -, hT⟩ := hcp
    refine ⟨hs0, ?_⟩
    have hs1 := hs0
    unfold SaPre at hs1
    obtain ⟨e2, e10, e11, hB⟩ := hs1
    obtain ⟨-, -, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709551424#64) (n := 24)
      (by omega) (by omega)
    have hT1 := hS.2.1
    have hq := hS.2.2.2.1
    rw [h2] at hT1 hq
    unfold InFrame at hT1
    simp only [Layouts.Transcript.byteSize] at hT1
    have e : M'.getMem (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (regs .x12) :=
      hB.2.2.2
    refine ⟨by rw [e11]; exact hT, ?_, ?_, ?_, ?_, ?_⟩
    · unfold InFrame
      rw [e2, e11, hsp]
      simp only [Layouts.Transcript.byteSize]
      omega
    · unfold InFrame
      rw [e2, e10, hsp, hsl]
      simp only [Layouts.Vec.byteSize]
      omega
    · unfold ProofSafe proofAddr
      rw [e2, e11, hsp, e]
      unfold ProofSafe at hq
      rcases hq with hq | hq
      · left; unfold Env.Live at hq ⊢; have := hB.1.1.1; omega
      · right; omega
    · rw [e10, e11]; exact hap1
    · rw [e10]; unfold proofAddr; rw [e11]; exact hap2
  · have hcp := hpre.1.2.2.2.2.1
    unfold SaPreF at hcp
    obtain ⟨hs0, e12, -⟩ := hcp
    unfold SaPre at hs0
    obtain ⟨e2, e10, e11, hB⟩ := hs0
    have he := hpre.1.1
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SaPostF
    unfold Samples.Post at hP2
    rw [e10, e11, e12] at hP2
    have hT1 := hS.2.1
    rw [h2] at hT1
    unfold InFrame at hT1
    simp only [Layouts.Transcript.byteSize] at hT1
    refine ⟨hP1, hP2, hk_frame hB hf (fun a h => ?_) hlim⟩
    unfold NextScalar.Out at h
    rw [e10, e11] at h
    rcases h with h | h | h
    · unfold InRange at h; rw [hsl] at h; omega
    · unfold InRange at h; omega
    · rw [h, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)]; omega

/-! ### The shunt's `next` over the children -/

/-- One step of the shunt at a call with the slot `S`, the residual at `sp + 0xf8`: `multilinear_eval` on `c` and
    `pt`, `Some` of its value with the residual's first word kept, or `None` with it not `Ok`'s niche. -/
def SeStep (top S : Word) (c pt : List E) (M' m' : MachineState) : Prop :=
  match Model.multilinearEvalRust c pt with
  | some v => OptionEAt m' S (some v) ∧
      m'.getMem (top + 18446744073709551448#64) = M'.getMem (top + 18446744073709551448#64)
  | none => OptionEAt m' S none ∧
      m'.getMem (top + 18446744073709551448#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

/-- The shunt's `next` with values at a call, sealed: `SePre`, the current child `c` (unless at the end) at the
    cursor's header, the samples `pt` at `sp + 0xe0`. -/
@[irreducible] def SePreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H q : Word)
    (k j : Nat) (c pt : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  SePre env ret top regs m S H q k j r M' ∧
    (j ≠ k → Multilinear.ShuntEvalW.ESl env M' (q + BitVec.ofNat 64 (24 * j)) c) ∧
    Multilinear.ShuntEvalW.ESl env M' (top + 18446744073709551424#64) pt

/-- After the shunt's `next` with values, sealed: `SePost`; before the end `SeStep`, at it the residual's first word
    kept; the heap and every word at or above `top` kept. -/
@[irreducible] def SePostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H q : Word)
    (k j : Nat) (c pt : List E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  SePost env ret top regs m S H q k j r M' r' m' ∧ (j ≠ k → SeStep top S c pt M' m') ∧
    (j = k → m'.getMem (top + 18446744073709551448#64) = M'.getMem (top + 18446744073709551448#64)) ∧
    HK env M' m' ∧ ∀ b : Word, top.toNat ≤ b.toNat → m'.getMem b = M'.getMem b

/-- `SePreF` gives the shunt's functional precondition. -/
theorem seF_pre
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    {S H : Word} (kS kH : Nat) (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH)
    (hkS : kS + 24 + 104 ≤ 416) (hkH : kH + 32 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0)
    (apSH : kS + 24 ≤ kH ∨ kH + 8 ≤ kS) (apRH : kH + 8 ≤ 248 ∨ 264 ≤ kH) (apSR : kS + 24 ≤ 248 ∨ 264 ≤ kS)
    {q : Word} {k j : Nat} {c pt : List E} {r : Reg → Word} {M' : MachineState}
    (hcp : SePreF env ret top regs m S H q k j c pt r M') : Multilinear.ShuntEvalW.PreF env c pt r M' := by
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eY : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have h8 : (H + 8#64).toNat = H.toNat + 8 := toNat_add_ofNat (by omega)
  have h16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  have h24 : (H + 24#64).toNat = H.toNat + 24 := toNat_add_ofNat (by omega)
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  unfold SePreF at hcp
  obtain ⟨hcp, hcE, hpE⟩ := hcp
  unfold SePre at hcp
  obtain ⟨e2, e10, e11, hc0, hc8, hc16, hc24, hV, hBl, hCh, hjk, hk3, hB⟩ := hcp
  have hnx := hB.1.1.2.1
  obtain ⟨hwH, hoH, -, -⟩ := frs hO hB hlim htop (a := H) (n := 32) (by omega) (by omega)
  obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := S) (n := 24) (by omega) (by omega)
  obtain ⟨hwR, hoR, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551448#64) (n := 16)
    (by omega) (by omega)
  obtain ⟨hwY, hoY, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551424#64) (n := 24)
    (by omega) (by omega)
  unfold Multilinear.ShuntEvalW.PreF Multilinear.ShuntEvalT.PreT Multilinear.ShuntEvalT.Obj
  rw [e2, e10, e11, hc0, hc8, hc16, hc24]
  refine ⟨⟨⟨hwS, by omega, hoS⟩, ⟨hwH, by omega, hoH⟩, by omega, by rw [eR]; omega, ?_,
    ⟨hwY, by omega, hoY⟩, sliceE_of (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hV) hnx,
    ⟨hwR, by omega, hoR⟩⟩, fun hne => hcE fun h => hne (by rw [h]), hpE, by rw [eR]; omega,
    by rw [hsp]; omega⟩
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

/-- The shunt's functional postcondition gives `SePostF`. -/
theorem seF_post
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (_hge : 0x10000000 ≤ (env.next m).toNat)
    {S H : Word} (kS kH : Nat) (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH)
    (hkS : kS + 24 + 104 ≤ 416) (hkH : kH + 32 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0)
    (apSH : kS + 24 ≤ kH ∨ kH + 8 ≤ kS) (apRH : kH + 8 ≤ 248 ∨ 264 ≤ kH) (apSR : kS + 24 ≤ 248 ∨ 264 ≤ kS)
    {q : Word} {k j : Nat} {c pt : List E} {r r' : Reg → Word} {M' m' : MachineState}
    (hcp : SePreF env ret top regs m S H q k j c pt r M')
    (hf : env.Frame (top + 18446744073709551200#64) (Multilinear.ShuntEvalT.OutT r M') M' m')
    (hc : m'.code = M'.code) (hst : env.Static m') (hP : Multilinear.ShuntEvalW.PostF c pt r M' r' m') :
    SePostF env ret top regs m S H q k j c pt r M' r' m' := by
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eY : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have h8 : (H + 8#64).toNat = H.toNat + 8 := toNat_add_ofNat (by omega)
  have h16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  have h24 : (H + 24#64).toNat = H.toNat + 24 := toNat_add_ofNat (by omega)
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hPP := PLift.up hP
  clear hP
  unfold SePreF at hcp
  obtain ⟨hcp, -, -⟩ := hcp
  unfold SePre at hcp
  obtain ⟨-, e10, e11, hc0, hc8, -, hc24, -, hBl, -, hjk, hk3, hB⟩ := hcp
  unfold SePostF SePost
  have ho : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → SeOut top S H a.toNat := fun a h => by
    unfold Multilinear.ShuntEvalT.OutT at h
    rw [e10, e11, hc24] at h
    rcases h with h | h | h
    · unfold InRange at h; exact .inl h
    · rw [h]; exact .inr (.inl rfl)
    · unfold InRange at h; rw [eR] at h; exact .inr (.inr ⟨h.1, by omega⟩)
  have hout : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
    fun a h => by have := ho a h; unfold SeOut at this; omega
  have hne : j ≠ k → q + BitVec.ofNat 64 (24 * j) ≠ q + BitVec.ofNat 64 (24 * k) := fun hjk' he' => by
    have hB' := hBl.resolve_left (by omega)
    have := congrArg BitVec.toNat he'
    rw [toNat_add_ofNat (by have := hB'.2.1; omega), toNat_add_ofNat (by have := hB'.2.1; omega)] at this
    omega
  have hab : ∀ b : Word, top.toNat ≤ b.toNat → m'.getMem b = M'.getMem b := by
    intro b hb
    have h1 : env.stackLimit.toNat ≤ (top + 18446744073709551200#64).toNat := by rw [hsp]; omega
    have h2 : (top + 18446744073709551200#64).toNat ≤ b.toNat := by rw [hsp]; omega
    have h3 : ¬ Multilinear.ShuntEvalT.OutT r M' b := fun h => by have := hout b h; omega
    exact hf.getMem_above h1 h2 h3
  obtain ⟨⟨hA1, hA2⟩, hSt, hEnd⟩ := hPP.down
  simp only [e10, e11, hc0, hc8] at hA1 hA2 hEnd hSt
  refine ⟨⟨(base_frame hB hlim hf hc hst hout fun a ha ho =>
      hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho).1,
    fkeepP_of hO hB hlim hf (fun a h => .inl (ho a h)), hkeep_of hO hB hlim hf fun a h => .inl (hout a h).1,
    fun h => hA1 (by rw [h]), fun h => ?_⟩, fun h => ?_, fun h => ?_, hk_frame hB hf (fun a h => (hout a h).1) hlim,
    hab⟩
  · rw [hA2 (hne h), BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]
  · have hS' := hSt (hne h)
    unfold Multilinear.ShuntEvalW.Step at hS'
    rw [e10, e11, hc24] at hS'
    exact hS'
  · have hE := hEnd (by rw [h])
    rw [hc24] at hE
    exact hE


/-- **The shunt's `next` over the children with values at a call**, from `SePreF` to `SePostF`, for a slot `S`
    and a shunt `H` of the frame apart from each other and from the residual. -/
theorem seF {p : Lprog (Op Reg) Reg} {i needE : Nat} (hse : Multilinear.ShuntEvalW.FnT env p i needE)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    {S H : Word} (kS kH : Nat) (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH)
    (hkS : kS + 24 + 104 ≤ 416) (hkH : kH + 32 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0)
    (apSH : kS + 24 ≤ kH ∨ kH + 8 ≤ kS) (apRH : kH + 8 ≤ 248 ∨ 264 ≤ kH) (apSR : kS + 24 ≤ 248 ∨ 264 ≤ kS)
    (q : Word) (k j : Nat) (c pt : List E) :
    HoldsT env p i needE (SePreF env ret top regs m S H q k j c pt) (SePostF env ret top regs m S H q k j c pt)
      Multilinear.ShuntEvalT.OutT (Stop := AbortStop) :=
  Isa.TContract.mono (hse c pt) (fun _ _ _ _ ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', seF_pre hO hlim htop hal hge kS kH eS eH hkS hkH aS aH apSH apRH apSR hcp, h6'⟩, hW'⟩)
    (fun _ top' _ _ _ _ hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => by
      have hcp := hpre.1.2.2.2.2.1
      have e2 : top' = top + 18446744073709551200#64 := by
        have h := hcp
        unfold SePreF SePre at h
        exact hpre.1.1.2.symm.trans h.1.1
      subst e2
      exact ⟨⟨ha, hf, hst, seF_post hO hlim htop hal hge kS kH eS eH hkS hkH aS aH apSH apRH apSR hcp hf hc hst hP⟩,
        hc⟩)
    (fun _ _ _ _ _ _ _ h => h)

end Rv64mc.Proof.Bus.GkrW.Va
