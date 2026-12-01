/-
  Rv64mc.Proof.WalkB.S1

  `walk`'s part `S1` with no abort (template labels 23 to 72), `WalkT.s1`'s proof with no abort accepted:
  `next_scalars(8)` by its contract with no abort, exactly eight elements unless `Err` and its heap use
  (`Table/BoolB2b2.nextScalarsWE`'s statement), the high limbs' loop, the length checks, `alloc(48)` by its contract
  under `Fits` (`Table/BoolB1a.allocW`'s statement), the six rows copied, `log_inv_rate`'s check, then `I73B`.

  The abort sites in this range are unreachable: the announced words are eight, so neither `announced[0]` (label 46,
  `panic_bounds_check`), `announced[1..7]` (48, `slice_index_fail`) nor `announced[7]` (68, `panic_bounds_check`)
  fails, and `alloc` returns a block at or above `NEXT`, never null (53, `handle_error`). The joins carry `TB` (the
  ground tag `None` from `next_scalars`' post, then kept: `alloc` and the rows' stores do not write the transcript),
  `BcB` (`bcB_keep`) and the eight elements' length; `NEXT` grows by `next_scalars`' `nsBudget` at eight (`c1a`) and
  `alloc`'s `55` bytes, within `k1` (`c1a_k1`).

  ## Main definitions

  * `c1a`, `NsWE`, `NsPreB`, `NsPostB`, `AlW`, `AlPre`, `ExtS`, `L35B`, `L46B`, `LoopIB`

  ## Main results

  * `c1a_k1`, `k1_wB`, `fit_ns`, `fit_al`, `end_al`, `streamPlaced_keep`, `nsSealedB`, `alSealed`, `set6_get`
  * `s1aB`, `s1loopB`, `s1cB`, `s1B`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.S1
import Rv64mc.Proof.Transcript.NextScalarsEB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT (TranscriptAtT OwnedT)
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf)
open Rv64mc.Proof.WalkT (Inv Goes Ctx I23 I73 X201 L35 L46 LoopI SclV Agree BcT BaseM Mem sp tr nsOut sclV_of_vecT
  shl4 outs3 outs2 fresh6 rate_of owned_of_live mem_call)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The budget of `S1` -/

/-- `next_scalars(8)`'s heap use, `nsBudget` at eight. -/
def c1a : Nat := 71 + (48 * 8 + 151) * 8

/-- `next_scalars(8)` and `alloc(48)` within `k1`. -/
theorem c1a_k1 : c1a + 55 ≤ k1 := by unfold c1a k1 cS1; norm_num

theorem k1_wB : k1 ≤ wB := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, hw⟩ := k_vals
  rw [h1, hw]; norm_num

theorem fit_ns {n0 n1 h c w : Nat} (h1 : n1 ≤ n0 + 0) (h2 : n0 + w ≤ h) (h3 : c + 55 ≤ w) : n1 + c ≤ h := by
  omega

theorem fit_al {n0 n1 h c w : Nat} (h1 : n1 ≤ n0 + c) (h2 : n0 + w ≤ h) (h3 : c + 55 ≤ w) : n1 + 55 ≤ h := by
  omega

theorem end_al {n0 n1 n2 c k : Nat} (h1 : n1 ≤ n0 + c) (h2 : n2 ≤ n1 + 55) (h3 : c + 55 ≤ k) : n2 ≤ n0 + k := by
  omega

/-! ## What the part keeps (as `S0`'s) -/

/-- The bytecode's facts kept by a memory agreeing below `NEXT` and at or above `top` (`S0.bcB_keep`). -/
private theorem bcB_keep {top : Word} {regs : Reg → Word} {M X : MachineState} (hB : BcB env top regs M)
    (hbc : BcT env M top (regs .x11)) (hA : Agree env top M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 8 = 0) : BcB env top regs X := by
  obtain ⟨⟨bc, hb⟩, hpos⟩ := hB
  obtain ⟨-, ha8, ho, hv, hbl⟩ := hbc
  have hh := hA.owned ho
  have h64 : (regs .x11).toNat + 64 < 2 ^ 64 := ho.2
  have ep : vecPtr X (regs .x11) = vecPtr M (regs .x11) := hA.word (o := 8) ho (by decide)
  have el : vecLen X (regs .x11) = vecLen M (regs .x11) := hA.word (o := 16) ho (by decide)
  have e24 : X.getMem (regs .x11 + 24#64) = M.getMem (regs .x11 + 24#64) := hA.word (o := 24) ho (by decide)
  refine ⟨⟨bc, Layout.BuildLayoutF.bytecodeAt_keep hb ha8 h64 hA.next fun x hx => ?_⟩, ?_⟩
  · rcases hx with h | h
    · exact hA.below x h
    · exact hh x h.1 (by simp only [Layouts.Bytecode.byteSize]; omega)
  rw [ep, el, e24]
  obtain ⟨hbuf, -, -⟩ := vecT_buf hv
  rcases hbuf with h0 | ⟨-, hL, -⟩
  · intro j _ hj
    omega
  refine Field.ESumBlocksB.PosW.keep hal hpos
    (fun j hj hjn => Bytecode.BlocksReprT.blocksW_of hbl hnx j hj hjn)
    (owned_of_live (by unfold Env.Live at hL; rw [Nat.mul_comm] at hL; exact hL))
    (fun b hb => hb.elim (hA.below b) (hA.above b)) hA.next (Nat.le_refl _)

/-- The proof's stream `Placed` at an agreeing memory (`S0.streamPlaced_of`). -/
private theorem streamPlaced_of {top q : Word} {M X : MachineState}
    (h : (M.getMem (q + 0x10#64)).toNat = 0 ∨
      Placed env M (M.getMem (q + 8#64)) (16 * (M.getMem (q + 0x10#64)).toNat))
    (hq : X.getMem (tr top + 328#64) = q) (ho : env.Owned M top q Layouts.Proof.byteSize)
    (hA : Agree env top M X) : StreamPlaced env X (tr top) := by
  unfold StreamPlaced
  rw [hq]
  have e8 : X.getMem (q + 8#64) = M.getMem (q + 8#64) := hA.word (o := 8) ho (by decide)
  have e16 : X.getMem (q + 0x10#64) = M.getMem (q + 0x10#64) := hA.word (o := 16) ho (by decide)
  rw [e8, e16]
  have := hA.next
  unfold Placed at h ⊢
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (by omega))
  · exact .inr (.inr h)

/-- **`StreamPlaced` kept** across a memory agreeing, the transcript's proof address kept. -/
theorem streamPlaced_keep {top q : Word} {M X : MachineState} (h : StreamPlaced env M (tr top))
    (hq : M.getMem (tr top + 328#64) = q) (hq' : X.getMem (tr top + 328#64) = q)
    (ho : env.Owned M top q Layouts.Proof.byteSize) (hA : Agree env top M X) : StreamPlaced env X (tr top) := by
  unfold StreamPlaced at h
  rw [hq] at h
  exact streamPlaced_of h hq' ho hA

/-! ## `next_scalars(8)` (44) -/

/-- `next_scalars`' contract with no abort, exactly `count` elements unless `Err`, and its heap use
    (`Table/BoolB2b2.nextScalarsWE`'s statement). -/
def NsWE (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat) : Prop :=
  HoldsT env p j need (Transcript.NextScalarsB.PreB env)
    (fun r m r' m' => Transcript.NextScalarsEB.PostE env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget r m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- `next_scalars(8)`'s arguments at `walk`'s call (step 27), sealed: the stack pointer, the slot `sp + 0x2c0`, the
    transcript, the count `8`, the memory `M1`. -/
@[irreducible] def NsPreB (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = (top + 18446744073709551056#64) ∧ r .x11 = tr top ∧ r .x12 = 8#64 ∧ M' = M1

/-- `next_scalars(8)`'s postcondition at `walk`'s call with no abort, sealed: `WalkT.NsPost`'s, no ground challenge
    waiting, unless `Err` eight elements, `NEXT` within `c1a`. -/
@[irreducible] def NsPostB (env : Env) (top : Word) (M1 : MachineState) (_r : Reg → Word) (_M : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  TranscriptAtT env M' (tr top) ∧ OwnedT env M' (sp top) (tr top) ∧
    M'.getMem (tr top + 328#64) = M1.getMem (tr top + 328#64) ∧
    (M'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      VecT env M' (top + 18446744073709551056#64) 16 ∧
        (M'.getMem (top + 18446744073709551056#64 + 16#64)).toNat = 8) ∧
    Ground M' (tr top) false ∧ (env.next M').toNat ≤ (env.next M1).toNat + c1a

/-- **`next_scalars(8)`'s contract at `walk`'s call with no abort**, from the transcript in the memory `M1` the call
    sees, no ground challenge waiting, its stream `Placed`, the heap holding `c1a`. -/
theorem nsSealedB {p : Lprog (Op Reg) Reg} {j needN : Nat} (hns : NsWE env p j needN)
    {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    (hG : Ground M1 (tr top) false) (hSP : StreamPlaced env M1 (tr top))
    (hfit : (env.next M1).toNat + c1a ≤ env.heapEnd.toNat) :
    HoldsT env p j needN (NsPreB top M1) (NsPostB env top M1) (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hb : ∀ r : Reg → Word, r .x12 = 8#64 → ∀ M, Transcript.NextScalarsB.nsBudget r M = c1a := fun r e M => by
    unfold Transcript.NextScalarsB.nsBudget c1a; rw [e]; rfl
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreB at hcp
    obtain ⟨e2, e10, e11, e12, rfl⟩ := hcp
    simp only [Layouts.Proof.byteSize] at hpO
    refine ⟨?_, by rw [e11]; exact hG, by rw [e11]; exact hSP, by unfold Fits; rw [hb r e12]; exact hfit⟩
    show Transcript.NextSafeT.PreT env r M' ∧ _
    unfold Transcript.NextSafeT.PreT
    rw [e10, e11, e2]
    simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]
    refine ⟨⟨hT, hO, .inr ⟨by omega, by omega⟩, by rw [es]; omega, .inr (by omega), ?_⟩,
      ⟨.inr (by omega), by omega⟩⟩
    unfold Apart; simp only [Layouts.Proof.byteSize]; rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NsPreB at hcp
    obtain ⟨e2, e10, e11, e12, eM⟩ := hcp
    obtain ⟨⟨⟨⟨h1, h2, h3, h4⟩, hGr⟩, hL⟩, hn⟩ := hP
    unfold NsPostB
    unfold Transcript.NextScalarsT.OkVec at h4
    unfold Transcript.NextScalarsEB.LenEq at hL
    rw [hb r e12, eM] at hn
    rw [e12] at hL
    rw [e10, e11, e2] at *
    rw [eM] at h3
    exact ⟨h1, h2, h3, fun hc => ⟨h4 hc, hL hc⟩, hGr, hn⟩

/-! ## The high limbs' loop -/

/-- What `S1`'s cuts add after `next_scalars`: `TB` within `c1a`, `BcB`, eight elements. -/
def ExtS (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  TB env top m c1a M ∧ BcB env top regs M ∧ (R .x18).toNat = 8

/-- The loop's head (step 35, pc 70) with no abort: `L35`, `ExtS`. -/
def L35B : Inv := fun env ret top regs m R M => L35 env ret top regs m R M ∧ ExtS env top regs m R M

/-- After the loop (step 46, pc 92) with no abort: `L46`, `ExtS`. -/
def L46B : Inv := fun env ret top regs m R M => L46 env ret top regs m R M ∧ ExtS env top regs m R M

/-- The loop's invariant with `k` scalars left, with no abort. -/
def LoopIB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LoopI env ret top regs m k R M ∧ ExtS env top regs m R M

/-- `S1` to the loop's head: `next_scalars(8)` with no abort, its tag. -/
theorem s1aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 1264 + needN ≤ need) (hns : NsWE env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 X201)
    (g70 : Goes env p i Q ret top rest regs m 70 L35B) : Goes env p i Q ret top rest regs m 46 I23B := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩, ⟨hG, hSP, hN0⟩, hbB⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := nsSealedB hns (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO) hG hSP
    (fit_ns hN0 hCB.fit (c1a_k1.trans k1_wB))
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = regs .x11 ∧
      R .x22 = regs .x12 := ⟨hR2, hR8, h19, h22⟩
  clear hR2 hR8 h19 h22
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  rv_introT hRR
  rv_symT hp stop [70, 402] with [hL, hlim] using [hns']
  · unfold NsPreB; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    have hpost := hret1_16
    unfold NsPostB at hpost
    obtain ⟨hT, hO, h328, hV, hG1, hN1⟩ := hpost
    obtain ⟨hB1, hA⟩ := BaseM.call hB hret1_14 (fun a ha => by have := nsOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim hT hO h328
  · exact g201 _ _ ⟨rfl, outs3 hB1.1 hC hlim⟩
  · obtain ⟨hV1, h8⟩ := hV hc
    have hS := sclV_of_vecT hV1
    simp only [(Runtime.SavedT.hdr_at top _ m1).2.2.2.1, (Runtime.SavedT.hdr_at top _ m1).2.2.2.2,
      BitVec.reduceAdd] at hS
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h8
    refine g70 _ _ ⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, rfl, hbc.keep hA⟩, hS, 0, by omega, ?_,
      by rw [Nat.mul_zero, Nat.add_zero]; rfl⟩, ⟨hG1, streamPlaced_keep hSP hB.2.2.2 (h328.trans hB.2.2.2) hpO hA,
        by omega⟩, bcB_keep hbB hbc hA hnx (by omega), h8⟩
    exact shl4 hS.1

/-- **The high limbs' loop** with no abort, from its head to step 46 or the `Err` exit. -/
theorem s1loopB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 X201)
    (g92 : Goes env p i Q ret top rest regs m 92 L46B) : Goes env p i Q ret top rest regs m 70 L35B := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  suffices h : ∀ k R M, LoopIB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩ by
    intro R M ⟨⟨hI, hS, j, hj, h10, h11⟩, hX⟩
    refine h ((R .x18).toNat - j) R M ⟨⟨hI, hS, by omega, ?_, by rw [h11]; congr 2; omega⟩, hX⟩
    rw [h10, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hS.1; omega)
  refine Total.loop (I := rvIsa) (LoopIB env ret top regs m) fun k R M hIB ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩, hS, hkn, h10, h11⟩, hX⟩ := hIB
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = regs .x11 ∧
      R .x22 = regs .x12 := ⟨hR2, hR8, h19, h22⟩
  clear hR2 hR8 h19 h22
  have hWM : Windows env top M := hW.after hB.1.2.1 hB.1.1.1
  have hcode := hB.1.2.1
  have hS1 := hS.1
  rcases hS.2 with h0 | ⟨hP1, hP2, hP3⟩
  · have e10 : R .x10 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h10]; simp; omega)
    have hRR' := And.intro e10 hRR
    clear hRR h10 h11 ih
    rv_introT hRR'
    rv_symT hp stop [70, 92, 402]
    · exact g92 _ _ ⟨⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS⟩, hX⟩
    all_goals first | exact absurd rfl hc | exact absurd rfl hc_1
  · have hP2' : (R .x21).toNat + 16 * (R .x18).toNat ≤ env.heapEnd.toNat := by omega
    clear hP2
    rv_introT hRR
    rv_symT hp stop [70, 92, 402]
    · exact g92 _ _ ⟨⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS⟩, hX⟩
    all_goals
      have hx : ¬ R .x10 = 0#64 := by first | exact hc_1 | exact hc
      have hk0 : k ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by rw [h10, h]; rfl))
    · rw [inWindow_iff, toNat_add_ofNat (by omega)]; have := hW.heapEnd_le; omega
    · refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS,
        show k - 1 ≤ (R .x18).toNat by omega, ?_, ?_⟩, hX⟩
      · show (R .x10 + 18446744073709551600#64).toNat = _
        rw [BitVec.toNat_add, h10, BitVec.toNat_ofNat]; omega
      · show (R .x11 + 16#64).toNat = (R .x21).toNat + 16 * ((R .x18).toNat - (k - 1))
        rw [toNat_add_ofNat (by omega)]; omega
    · exact g201 _ _ ⟨rfl, outs2 hB.1 hC hlim⟩

/-! ## The length checks, `alloc(48)`, the rows' copy -/

/-- `alloc`'s contract under `Fits` with its heap use (`Table/BoolB1a.allocW`'s statement). -/
def AlW (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat) : Prop :=
  HoldsT env p j need (fun regs m => AllocPre regs m ∧ Fits env Runtime.AllocB.allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m)

/-- `alloc(48)`'s argument at `walk`'s call (step 52), sealed: the size, the memory `M1`. -/
@[irreducible] def AlPre (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x10 = 48#64 ∧ M' = M1

/-- **`alloc(48)`'s contract at `walk`'s call**, the heap holding its `55` bytes. -/
theorem alSealed {p : Lprog (Op Reg) Reg} {j needA : Nat} (hal : AlW env p j needA) {M1 : MachineState}
    (hfit : (env.next M1).toNat + 55 ≤ env.heapEnd.toNat) :
    HoldsT env p j needA (AlPre M1)
      (fun r m r' m' => AllocPost env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 55) :=
  Isa.TContract.mono hal (fun _ _ r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => by
      unfold AlPre at hcp
      obtain ⟨e10, rfl⟩ := hcp
      refine ⟨⟨he, h2', h3', h4', ⟨by unfold AllocPre; rw [e10]; decide, ?_⟩, h6'⟩, hW'⟩
      unfold Fits Runtime.AllocB.allocBudget
      rw [e10]
      exact hfit)
    (fun _ _ r M' _ _ hpre ⟨⟨ha, hf, hst, hP, hn⟩, hc⟩ => by
      have hcp := hpre.1.2.2.2.2.1
      unfold AlPre at hcp
      unfold Runtime.AllocB.allocBudget at hn
      rw [hcp.1] at hn
      exact ⟨⟨ha, hf, hst, hP, hn⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- Six stores into a block of `48` bytes at `a` keep every word from `a + 48` on. -/
theorem set6_get {X : MachineState} {a b v0 v1 v2 v3 v4 v5 : Word} (hb : a.toNat + 48 ≤ b.toNat) :
    ((((((X.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).setMem (a + 24#64)
      v3).setMem (a + 32#64) v4).setMem (a + 40#64) v5).getMem b = X.getMem b := by
  have hb' := b.isLt
  have e : ∀ o, o ≤ 40 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o := fun o ho => toNat_add_ofNat (by omega)
  have ne : ∀ o, o ≤ 40 → b ≠ a + BitVec.ofNat 64 o := fun o ho => Tactic.ne_of_toNat (by rw [e o ho]; omega)
  rw [MachineState.getMem_setMem_ne (ne 40 (by omega)), MachineState.getMem_setMem_ne (ne 32 (by omega)),
    MachineState.getMem_setMem_ne (ne 24 (by omega)), MachineState.getMem_setMem_ne (ne 16 (by omega)),
    MachineState.getMem_setMem_ne (ne 8 (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

set_option rv_sym.heap true in
/-- `S1` from step 46 with no abort: the length checks (which pass: eight elements), `alloc(48)` (never null), the
    rows' copy, `log_inv_rate`'s check. -/
theorem s1cB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 1264 + needA ≤ need) (hal : AlW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 X201)
    (g146 : Goes env p i Q ret top rest regs m 146 I73B) : Goes env p i Q ret top rest regs m 92 L46B := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩, hS⟩, ⟨hG, hSP, hN⟩, hbB, h8⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hal' := alSealed hal (M1 := M) (fit_al hN hCB.fit (c1a_k1.trans k1_wB))
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = regs .x11 ∧
      R .x22 = regs .x12 := ⟨hR2, hR8, h19, h22⟩
  clear hR2 hR8 h19 h22
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hWM : Windows env top M := hW.after hB.1.2.1 hB.1.1.1
  have hW' : Windows env (top + 18446744073709550352#64) M := hWM.callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  have hS1 := hS.1
  rcases hS.2 with h0 | ⟨hP1, hP2, hP3⟩
  · omega
  have hP2' : (R .x21).toNat + 16 * (R .x18).toNat ≤ env.heapEnd.toNat := by omega
  rv_introT hRR
  rv_symT hp stop [146, 402, 1238, 1472, 1480, 1488] with [hL, hlim] using [hal']
  -- `announced[0]`: eight elements
  · exact absurd (congrArg BitVec.toNat hc) (by rw [h8]; decide)
  -- `announced[1..7]`: eight elements
  · exact absurd (BitVec.le_def.1 hc) (by rw [h8]; decide)
  · unfold AlPre; exact ⟨rfl, rfl⟩
  -- `alloc` returns a block at or above `NEXT`, not null
  · have h0 := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0
    have := hWM.next_ge
    omega
  -- `announced[7]`: eight elements
  · exact absurd (congrArg BitVec.toNat hc) (by rw [h8]; decide)
  all_goals
    obtain ⟨hB3, hA3⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_20 hret1_15 hlim
    have hm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
    have h48 : (r1 .x10).toNat + 48 = (env.next m1).toNat := hret1_18
    have hng := hWM.next_ge
    have hn3 := hret1_14.2.1
    have hF := fun (v0 v1 v2 v3 v4 v5 : Word) =>
      fresh6 (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) hB3 hA3 hpO hm hret1_16 (by omega)
        hlim
  · exact g201 _ _ ⟨rfl, outs2 (hF _ _ _ _ _ _).1.1 hC hlim⟩
  · obtain ⟨q1, q2⟩ := rate_of hc
    have hF6 := hF (M.getMem (R .x21 + 16#64)) (M.getMem (R .x21 + 32#64)) (M.getMem (R .x21 + 48#64))
      (M.getMem (R .x21 + 64#64)) (M.getMem (R .x21 + 80#64)) (M.getMem (R .x21 + 96#64))
    have enx : env.next ((((((m1.setMem (r1 .x10) (M.getMem (R .x21 + 16#64))).setMem (r1 .x10 + 8#64)
        (M.getMem (R .x21 + 32#64))).setMem (r1 .x10 + 16#64) (M.getMem (R .x21 + 48#64))).setMem (r1 .x10 + 24#64)
        (M.getMem (R .x21 + 64#64))).setMem (r1 .x10 + 32#64) (M.getMem (R .x21 + 80#64))).setMem (r1 .x10 + 40#64)
        (M.getMem (R .x21 + 96#64))) = env.next m1 := by
      unfold Env.next; exact set6_get (by omega)
    have etr' : (top + 18446744073709550504#64).toNat = top.toNat - 1112 := by tn
    have hGX : Ground ((((((m1.setMem (r1 .x10) (M.getMem (R .x21 + 16#64))).setMem (r1 .x10 + 8#64)
        (M.getMem (R .x21 + 32#64))).setMem (r1 .x10 + 16#64) (M.getMem (R .x21 + 48#64))).setMem (r1 .x10 + 24#64)
        (M.getMem (R .x21 + 64#64))).setMem (r1 .x10 + 32#64) (M.getMem (R .x21 + 80#64))).setMem (r1 .x10 + 40#64)
        (M.getMem (R .x21 + 96#64))) (tr top) false := by
      simp only [Ground] at hG ⊢
      rw [set6_get (by rw [etr']; omega), keep1_1 _ (BitVec.le_def.2 (by rw [etr', esp]; omega))]
      exact hG
    refine g146 _ _ ⟨⟨⟨rfl, rfl, hF6.1, WalkT.OpeningsT.keep hpM hpO hF6.2⟩, rfl, rfl, hbc.keep hF6.2,
      (show InWin env (r1 .x10) 48 from .inl ⟨by omega, by omega⟩), hret1_17, q1, q2⟩,
      ⟨hGX, streamPlaced_keep hSP hB.2.2.2 hF6.1.2.2.2 hpO hF6.2, ?_⟩, bcB_keep hbB hbc hF6.2 hnx (by omega), ?_⟩
    · rw [enx]; exact end_al hN hret1_19 c1a_k1
    · show env.Live _ (r1 .x10) 48
      unfold Env.Live; rw [enx]; omega

/-- **`S1B`**: `next_scalars(8)` with no abort, the high limbs' loop, the length checks, `alloc(48)`, the rows'
    copy, `log_inv_rate`'s check. -/
theorem s1B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA : Nat} (hnN : 1264 + needN ≤ need) (hnA : 1264 + needA ≤ need)
    (hns : NsWE env p L.nextScalars.idx needN) (hal : AlW env p L.alloc.idx needA) : S1B env p i need := by
  intro Q ret top rest regs m hstk h16 hW h2 hC hCB houts
  have g146 : Goes env p i Q ret top rest regs m 146 I73B := houts (146, I73B) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 X201 := houts (402, X201) (by simp)
  exact s1aB p i L hp hL hnN hns hstk h16 hW hC hCB g201
    (s1loopB p i L hp hstk (by omega) h16 hW hC g201
      (s1cB p i L hp hL hnA hal hstk h16 hW hC hCB g201 g146))

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s1B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s1B
