/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningT.Mid

  The part of `verify_stacked_opening` (66) from `sample` (step 59, pc 118) to `verify_whir`'s return (step 89, pc
  178): `midA` steps through `sample` (the transcript across it, `tr_sample`) and `powers` (the scales' vector at
  `sp`, `PInv`), `midB` through the captures' stores at `sp + 0x18`, `dot` (both slices `OwnSlice`, by the executor)
  and `verify_whir` (74), whose precondition is sealed (`CallV`) and proved from `BaseM` and `PreT` (`callV_of`); then
  the exit (`exit_ok`). `mid` joins them.

  ## Main definitions

  * `PInv`, `CallV`, `PostV`

  ## Main results

  * `tr_sample`, `own_next`, `callV_of`, `midA`, `midB`, `mid`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningT.Loop
import Rv64mc.Proof.Field.PowersT
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Multilinear.DotSliceSafeT

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

/-- The state after `powers` (step 71, pc 142): `MInv`'s registers with `s8 = sp`, the scales' vector at `sp`
    (`VecT`, length `n`, its buffer an `OwnSlice` of `n` elements). -/
def PInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x13 ∧ R .x18 = regs .x12 ∧
    R .x19 = regs .x10 ∧ R .x20 = regs .x15 ∧ R .x21 = regs .x14 ∧ R .x22 = q ∧ R .x23 = regs .x15 ∧
    R .x24 = top + 18446744073709551488#64 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    BaseM env ret top regs m M ∧ OwnSlice env M top q (regs .x15).toNat ∧
    vecLen M (top + 18446744073709551488#64) = regs .x15 ∧
    OwnSlice env M top (vecPtr M (top + 18446744073709551488#64)) (regs .x15).toNat

/-- **The transcript across `Sponge::sample`** of its sponge, from `sp`. -/
theorem tr_sample {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    {out' : Word → Prop} (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hout : ∀ a, out' a → InRange (regs .x10) Layouts.Sponge.byteSize a)
    (hS : SpongeT env X (regs .x10))
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551488#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a) :
    TranscriptAtT env X (regs .x10) ∧ X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64) := by
  have hlay := env.layout
  obtain ⟨-, hT, ⟨-, hOq, hOq'⟩, -⟩ := hB
  have hap := hT.2.2.1
  have hwq := hT.2.1
  unfold Apart at hap
  unfold InWin at hwq
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hap hOq hOq' hwq
  have hsz : Layouts.Sponge.byteSize = 328 := rfl
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have nq : ∀ c : Nat, c ≤ 16 → X.getMem (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) =
      M.getMem (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) := fun c hc => by
    have e : (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat = (M.getMem (regs .x10 + 328#64)).toNat + c :=
      toNat_add_ofNat (by omega)
    refine hk2 _ (by rw [e, e128]; omega) fun ho => ?_
    have := hout _ ho
    unfold InRange at this
    rw [e, hsz] at this
    omega
  have e328 : (regs .x10 + 328#64).toNat = (regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have n328 : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64) :=
    hk2 _ (by rw [e328, e128]; omega) fun ho => by
      have := hout _ ho; unfold InRange at this; rw [e328, hsz] at this; omega
  exact ⟨hT.of_sponge hS n328 (nq 8 (by omega)) (nq 16 (by omega)), n328⟩

set_option rv_sym.heap true in
theorem midA (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need nS nW : Nat} (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need)
    (hsa : Transcript.SampleT.specT env p L.sample.idx nS) (hpw : Field.PowersT.SpecT env p L.powers.idx nW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top)
    (hpre : PreT env regs m) {q : Word}
    (hnext : ∀ R M, PInv env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInv env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, h512, hB, hq⟩ := hI
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBs := hB.1.2.2.1
  have hBL := PLift.up hB
  have hqL := PLift.up hq
  have hP' := PLift.up hpre
  clear hB hq hpre
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 (And.intro r12 r13)))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  rv_introT hR
  have hsp : SpongeT env M (regs .x10) := hBL.down.2.1.1
  obtain ⟨s1, s2, s3, s4⟩ := hsp
  obtain ⟨o1, o2⟩ := hBL.down.2.2.1.sponge
  have hsp128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have o1' : (regs .x10).toNat + Layouts.Sponge.byteSize ≤ (env.next M).toNat ∨
      (top + 18446744073709551488#64).toNat ≤ (regs .x10).toNat := by omega
  clear o1
  rv_symT hp stop [142] with [hL, hlim] using [hsa, hpw]
  have hpre := hP'.down
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x11).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hse := hlay.2.2.2
  -- after `sample`
  have hs1 : ∀ a, Sample.Out (updReg (Tactic.rf (R Reg.x0) L.s3.hi (top + 18446744073709551488#64) (R Reg.x3)
      (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (regs Reg.x11) (regs Reg.x13) (regs Reg.x10) (R Reg.x11)
      (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (regs Reg.x12) (regs Reg.x10)
      (regs Reg.x15) (regs Reg.x14) q (regs Reg.x15) (regs Reg.x15) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27)
      (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 248#64)) M a →
      InRange (regs .x10) Layouts.Sponge.byteSize a := fun a h => h
  obtain ⟨hT1, hP1⟩ := tr_sample hBL.down hlim htr hs1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_2
  obtain ⟨hB1, -⟩ := base_call hBL.down hlim htr hro hret1_14 hret1_20 hret1_15 (fun a h => by
    have := hs1 a h; unfold InRange at this ⊢; simp only [Layouts.Sponge.byteSize, Layouts.Transcript.byteSize] at *
    omega) keep1_1 hT1 hP1
  -- after `powers`
  have hn2 := hret2_14.1
  have hout2 : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (r1 Reg.x0) L.s4.hi
      (top + 18446744073709551488#64) (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (regs Reg.x11)
      (regs Reg.x13) (top + 18446744073709551488#64) (r1 Reg.x10) (r1 Reg.x11) (regs Reg.x15) (r1 Reg.x14)
      (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (regs Reg.x12) (regs Reg.x10) (regs Reg.x15) (regs Reg.x14) q
      (regs Reg.x15) (top + 18446744073709551488#64) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (r1 Reg.x28)
      (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31)) Reg.x1 (L.base + 284#64)) m1 a →
      top.toNat - 128 ≤ a.toNat ∧ a.toNat + 80 < top.toNat := fun a h => by
    have h' : InRange (top + 18446744073709551488#64) 24 a := h
    unfold InRange at h'; omega
  have hnm := hB1.1.1.1
  obtain ⟨hT2, hP2⟩ := tr_frame hB1 hO (by omega : (top + 18446744073709551488#64).toNat ≤ top.toNat) (by omega)
    hret2_14 fun a h => by have := hout2 a h; have := env.stackLimit.isLt; omega
  obtain ⟨hB2, -⟩ := base_call hB1 hlim htr hro hret2_14 hret2_25 hret2_15 (fun a h => .inl (hout2 a h))
    keep2_1 hT2 hP2
  have hq := hqL.down
  refine hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hB2,
    (hq.frame hret1_14 (Nat.le_refl _)).frame hret2_14 (Nat.le_refl _), hret2_23, ?_⟩
  exact OwnSlice.of_bufT hret2_20 (by rw [← hret2_23]; exact hret2_22) hret2_14.2.1

/-- `verify_whir`'s precondition, sealed so that the executor leaves it whole at the call. -/
@[irreducible] def CallV (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyWhirT.PreT env regs m

/-- `verify_whir`'s postcondition, sealed likewise. -/
@[irreducible] def PostV (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  VerifyWhirT.PostT env regs m r' m'

theorem callV {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : VerifyWhirT.specT env p i need) :
    HoldsT env p i need (CallV env) (PostV env) VerifyWhirT.Out (Stop := AbortStop) := by
  unfold CallV PostV; exact h

/-- A slice owned at `t` stays owned at any lower top in a memory whose `NEXT` is no lower. -/
theorem own_next {env : Env} {M X : MachineState} {t t' a : Word} {n : Nat} (h : OwnSlice env M t a n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (ht : t'.toNat ≤ t.toNat) : OwnSlice env X t' a n :=
  h.imp_right fun ⟨⟨h1, h2⟩, hw⟩ => ⟨⟨h1.imp (fun h => by omega) (fun h => by omega), h2⟩, hw⟩

/-- **`verify_whir`'s precondition at the call** (step 88): the transcript and the root from `PreT` through `BaseM`,
    the captures at `sp + 0x18` (the claims' pointer and count, the scales' vector at `sp`) `CapT` and `CapAway`. -/
theorem callV_of {env : Env} {ret top : Word} {regs r : Reg → Word} {m X : MachineState}
    (hB : BaseM env ret top regs m X) (hpre : PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (h2 : r .x2 = top + 18446744073709551488#64)
    (h10 : r .x10 = regs .x10) (h15 : r .x15 = regs .x11)
    (h16 : r .x16 = top + 18446744073709551512#64)
    (hX0 : X.getMem (top + 18446744073709551512#64) = regs .x14)
    (hX8 : X.getMem (top + 18446744073709551512#64 + 8#64) = regs .x15)
    (hX16 : X.getMem (top + 18446744073709551512#64 + 16#64) = top + 18446744073709551488#64)
    (hS16 : X.getMem (top + 18446744073709551488#64 + 16#64) = regs .x15)
    (hS8 : OwnSlice env X (top + 18446744073709551488#64) (X.getMem (top + 18446744073709551488#64 + 8#64))
      (regs .x15).toNat) :
    CallV env r X := by
  unfold CallV VerifyWhirT.PreT VerifyWhirT.CapT VerifyWhirT.CapAway
  have hlay := env.layout
  have s1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have s2 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpre' := hpre
  obtain ⟨-, hO, htr, -, hrw, hra, hro, hrT, hrP, -, hcl⟩ := hpre'
  rw [hre] at hO htr hro
  have hw : ∀ j, j < (regs .x15).toNat → WeightT env X (top + 18446744073709551488#64)
      (regs .x14 + BitVec.ofNat 64 (80 * j)) := fun j hj =>
    base_weight hB hpre hre hnx (by omega) (by omega) hj
  have hop := base_openings hB hpre hre hnx (by omega)
  obtain ⟨-, hT, hOX, hPX⟩ := hB
  rw [h2, h10, h15, h16]
  refine ⟨hT, hOX.mono (by omega), by omega, hop, hrw, hra, by omega, hrT,
    by rw [hPX]; exact hrP, ⟨?_, ?_, ⟨.inr (by omega), by omega⟩, ?_, ?_, ?_, ⟨.inr ?_, ?_⟩, ?_,
      ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals try simp only [hX0, hX8, hX16, hS16]
  all_goals first
    | exact hS8
    | exact fun j hj => hw j hj
    | exact fun j hj => (hcl j hj).2.1
    | exact fun j hj => (hcl j hj).2.2
    | exact .inr ⟨by omega, by omega⟩
    | omega
    | (unfold Apart; (try simp only [Layouts.Transcript.byteSize]); omega)

set_option rv_sym.heap true in
theorem midB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need nD nV : Nat} (hnD : 128 + nD ≤ need) (hnV : 128 + nV ≤ need)
    (hdot : HoldsT env p L.dot.idx nD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True)
      (Stop := AbortStop))
    (hvw : VerifyWhirT.specT env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hre : regs .x2 = top)
    (hpre : PreT env regs m) {q : Word} :
    ∀ R M, PInv env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, hB, hq, hl, hs⟩ := hI
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBs := hB.1.2.2.1
  have hBL := PLift.up hB
  have hP' := PLift.up hpre
  clear hB hpre
  obtain ⟨-, -, -, hp', hl'⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 M
  rw [hl', show (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 from rfl] at hl
  rw [hp', show (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 from rfl] at hs
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 (And.intro r12 r13)))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  rv_introT hR
  have hvw' := callV hvw
  rv_symT hp stop [178] with [hL, hlim, hl] using [hdot, hvw']
  all_goals
    have hpre := hP'.down
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
    have hro : top.toNat ≤ (regs .x11).toNat := hre ▸ hpre.2.2.2.2.2.2.1
    have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    have t512 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t520 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t528 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨b1, n1⟩ := base_slot hBL.down hO hlim hnx (a := top + 18446744073709551512#64) (v := regs .x14)
      (by omega) (by omega)
    obtain ⟨b2, n2⟩ := base_slot b1 hO hlim hnx (a := top + 18446744073709551520#64) (v := regs .x15)
      (by omega) (by omega)
    obtain ⟨b3, n3⟩ := base_slot b2 hO hlim hnx (a := top + 18446744073709551528#64)
      (v := top + 18446744073709551488#64) (by omega) (by omega)
    obtain ⟨hT1, hP1⟩ := tr_frame b3 hO (by omega) (by omega) hret1_14 fun a h => h.elim
    obtain ⟨B3, -⟩ := base_call b3 hlim htr hro hret1_14 hret1_16 hret1_15 (fun a h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT1 hP1
  · have rd : ∀ c : Word, top + 18446744073709551488#64 ≤ top + c → m1.getMem (top + c) =
        (((M.setMem (top + 18446744073709551512#64) (regs Reg.x14)).setMem (top + 18446744073709551520#64)
          (regs Reg.x15)).setMem (top + 18446744073709551528#64) (top + 18446744073709551488#64)).getMem (top + c) :=
      fun c h => keep1_1 _ h
    have t496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have t504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine callV_of B3 hpre hre hnx hlim hW.top_le hal rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
    · rw [rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [BitVec.add_assoc, show (18446744073709551512#64 : Word) + 8#64 = 18446744073709551520#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [BitVec.add_assoc, show (18446744073709551512#64 : Word) + 16#64 = 18446744073709551528#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      rw [MachineState.getMem_setMem_eq]
    · rw [BitVec.add_assoc, show (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact hl
    · rw [BitVec.add_assoc, show (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 from rfl,
        rd _ (Tactic.le_of_toNat (by omega))]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      have h := hret1_14.1
      rw [n3, n2, n1] at h
      exact own_next hs h (by omega)
  · have hpv := hret2_16
    unfold PostV VerifyWhirT.PostT at hpv
    obtain ⟨hT2, -, hP2⟩ := hpv
    obtain ⟨B4, -⟩ := base_call B3 hlim htr hro hret2_14 hret2_17 hret2_15 (fun a h => .inr h) keep2_1 hT2 hP2
    exact exit_ok env p i L hp hk hstk (by omega) hal hW hre _ _ ⟨⟨rfl, rfl, rfl, rfl⟩, B4⟩

/-- **From `sample` to the return** (step 59, pc 118). -/
theorem mid (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need nS nW nD nV : Nat} (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need) (hnD : 128 + nD ≤ need)
    (hnV : 128 + nV ≤ need)
    (hsa : Transcript.SampleT.specT env p L.sample.idx nS) (hpw : Field.PowersT.SpecT env p L.powers.idx nW)
    (hdot : HoldsT env p L.dot.idx nD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True)
      (Stop := AbortStop))
    (hvw : VerifyWhirT.specT env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hre : regs .x2 = top)
    (hpre : PreT env regs m) {q : Word} :
    ∀ R M, MInv env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ :=
  midA env p i L hp hL hnS hnW hsa hpw hstop hstk hal hW hre hpre
    (midB env p i L hp hL hnD hnV hdot hvw hstop hk hstk hal hW hnx hre hpre)

end Rv64mc.Proof.Whir.VerifyStackedOpeningT
