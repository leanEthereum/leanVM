/-
  Rv64mc.Proof.WalkT.S1

  `walk`'s part `S1` (template labels 23 to 72): `next_scalars(8)` into the slot `sp + 0x2c0` (`Err` stored into the
  result, `X201`), the loop checking each scalar's high limb is zero (labels 35 to 39, `Total.loop` on the scalars
  left), the length checks (panics), `alloc(48)` and the six rows copied into it, `log_inv_rate`'s check (`Err` into
  the result, `X201`), then `I73`. `next_scalars` is called through a sealed contract (`nsSealed`, shared with `S2`);
  the stores into the fresh block keep `BaseM` (`fresh_step`, `fresh6`).

  ## Main definitions

  * `NsPre`, `NsPost`, `SclV`, `L35`, `L46`, `LoopI`

  ## Main results

  * `nsOut`, `nsSealed`, `sclV_of_vecT`, `shl4`, `outs3`, `outs2`, `fresh_step`, `fresh6`, `rate_of`, `s1a`,
    `s1loop`, `s1c`, `s1`
-/

import Rv64mc.Proof.WalkT.KeepPre
import Rv64mc.Proof.Transcript.NextScalarsT
import Rv64mc.Gen.Tmpl.Verifier.Walk
import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Proof.Runtime.HaltT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `next_scalars`' arguments at `walk`'s calls (steps 27, 101), sealed: the stack pointer, the slot `sp + 0x2c0`,
    the transcript, the memory `M1`. -/
@[irreducible] def NsPre (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = (top + 18446744073709551056#64) ∧ r .x11 = tr top ∧ M' = M1

/-- `next_scalars`' postcondition at `walk`'s calls, sealed: the transcript kept `TranscriptAtT` and owned, its
    proof's address kept, the slot a `Vec<E>` unless `Err`. -/
@[irreducible] def NsPost (env : Env) (top : Word) (M1 : MachineState) (_r : Reg → Word) (_M : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  TranscriptAtT env M' (tr top) ∧ OwnedT env M' (sp top) (tr top) ∧
    M'.getMem (tr top + 328#64) = M1.getMem (tr top + 328#64) ∧
    (M'.getMem (top + 18446744073709551056#64) ≠ 18446744073709551615#64 →
      VecT env M' (top + 18446744073709551056#64) 16)

/-- What `next_scalars` may write at `walk`'s calls: the slot and the transcript. -/
theorem nsOut {top : Word} {r : Reg → Word} {M : MachineState} {a : Word} (hlim : 1264 ≤ top.toNat)
    (e10 : r .x10 = top + 18446744073709551056#64) (e11 : r .x11 = tr top)
    (h : NextScalar.Out Layouts.ResultVecE.byteSize r M a) :
    top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 536 ≤ top.toNat := by
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have et : (tr top).toNat = top.toNat - 1112 := by tn
  unfold NextScalar.Out InRange at h
  rw [e10, e11] at h
  simp only [Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at h
  rcases h with h | h | h
  · omega
  · omega
  · rw [h, toNat_add_ofNat (by omega)]; omega

/-- **`next_scalars`' contract at `walk`'s calls**, from the transcript in the memory `M1` the call sees. -/
theorem nsSealed {p : Lprog (Op Reg) Reg} {j needN : Nat} (hns : Transcript.NextScalarsT.specT env p j needN)
    {top : Word} {M1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize) :
    HoldsT env p j needN (NsPre top M1) (NsPost env top M1) (NextScalar.Out Layouts.ResultVecE.byteSize)
      (Stop := AbortStop) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    simp only [Layouts.Proof.byteSize] at hpO
    show Transcript.NextSafeT.PreT env r M' ∧ _
    unfold Transcript.NextSafeT.PreT
    rw [e10, e11, e2]
    simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]
    refine ⟨⟨hT, hO, .inr ⟨by omega, by omega⟩, by rw [es]; omega, .inr (by omega), ?_⟩,
      ⟨.inr (by omega), by omega⟩⟩
    unfold Apart; simp only [Layouts.Proof.byteSize]; rcases hpO.1 with h | h <;> omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NsPre at hcp
    obtain ⟨e2, e10, e11, rfl⟩ := hcp
    obtain ⟨h1, h2, h3, h4⟩ := hP
    unfold NsPost
    unfold Transcript.NextScalarsT.OkVec at h4
    rw [e10, e11, e2] at *
    exact ⟨h1, h2, h3, h4⟩

/-- A slice of `n` `E`s from `P`, as words: fewer than `2^63` bytes, and empty or below `NEXT`, in the heap window,
    8-byte aligned. -/
def SclV (env : Env) (M : MachineState) (P n : Word) : Prop :=
  n.toNat * 16 < 2 ^ 63 ∧
    (n.toNat = 0 ∨ (0x10000000 ≤ P.toNat ∧ P.toNat + 16 * n.toNat ≤ (env.next M).toNat ∧ P.toNat % 8 = 0))

/-- A `Vec<E>`'s pointer and length are `SclV`. -/
theorem sclV_of_vecT {M : MachineState} {a : Word} (h : VecT env M a 16) : SclV env M (vecPtr M a) (vecLen M a) := by
  obtain ⟨hb, hl, hc⟩ := vecT_buf h
  refine ⟨by omega, ?_⟩
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · exact .inl h0
  · unfold Env.Live at h2; exact .inr ⟨h1, by omega, h3⟩

/-- The high-limb loop's head (step 35, pc 70): `I23`, the scalars `SclV` (pointer `s5`, length `s2`), `j` of them
    checked: `16 (n - j)` bytes left (`a0`), the next one at `a1`. -/
def L35 : Inv := fun env ret top regs m R M =>
  I23 env ret top regs m R M ∧ SclV env M (R .x21) (R .x18) ∧
    ∃ j, j ≤ (R .x18).toNat ∧ R .x10 = BitVec.ofNat 64 (16 * ((R .x18).toNat - j)) ∧
      (R .x11).toNat = (R .x21).toNat + 16 * j

/-- After the loop (step 46, pc 92): `I23`, the scalars `SclV`. -/
def L46 : Inv := fun env ret top regs m R M => I23 env ret top regs m R M ∧ SclV env M (R .x21) (R .x18)

/-- `n <<< 4` is `16 n`, for `16 n < 2^63`. -/
theorem shl4 {n : Word} (h : n.toNat * 16 < 2 ^ 63) : n <<< 4 = BitVec.ofNat 64 (16 * (n.toNat - 0)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The three stores of an `Err` into the result** (`x10`'s first three words) keep `Mem`. -/
theorem outs3 {ret top : Word} {regs : Reg → Word} {m M : MachineState} {v0 v1 v2 : Word}
    (hM : Mem env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    Mem env ret top regs m
      (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2) := by
  have hw := hC.wS
  have hh := hC.hS
  unfold InWin at hw
  simp only [Layouts.ResultSummary.byteSize] at hw
  have hlay := env.layout
  have e : ∀ k, k < 80 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have o : ∀ k, k < 80 → Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk => by
    unfold Out InRange; rw [e k hk]; simp only [Layouts.ResultSummary.byteSize]; omega
  refine mem_out (mem_out (mem_out hM ⟨Nat.le_refl _, by simp only [Layouts.ResultSummary.byteSize]; omega⟩
    hh (by omega)) (o 8 (by omega)) (by rw [e 8 (by omega)]; omega) (by omega)) (o 16 (by omega))
    (by rw [e 16 (by omega)]; omega) (by omega)

/-- **The two stores of an `Err` into the result** keep `Mem`. -/
theorem outs2 {ret top : Word} {regs : Reg → Word} {m M : MachineState} {v0 v1 : Word}
    (hM : Mem env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    Mem env ret top regs m ((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1) := by
  have hw := hC.wS
  have hh := hC.hS
  unfold InWin at hw
  simp only [Layouts.ResultSummary.byteSize] at hw
  have hlay := env.layout
  have e : (regs .x10 + BitVec.ofNat 64 8).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  refine mem_out (mem_out hM ⟨Nat.le_refl _, by simp only [Layouts.ResultSummary.byteSize]; omega⟩
    hh (by omega)) ?_ (by rw [e]; omega) (by omega)
  unfold Out InRange; rw [e]; simp only [Layouts.ResultSummary.byteSize]; omega

/-- `S1` to the loop's head: `next_scalars(8)`, its tag. -/
theorem s1a (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 1264 + needN ≤ need) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 X201)
    (g70 : Goes env p i Q ret top rest regs m 70 L35) : Goes env p i Q ret top rest regs m 46 I23 := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := nsSealed hns (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO)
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
  · unfold NsPre; exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    have hpost := hret1_16
    unfold NsPost at hpost
    obtain ⟨hT, hO, h328, hV⟩ := hpost
    obtain ⟨hB1, hA⟩ := BaseM.call hB hret1_14 (fun a ha => by have := nsOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim hT hO h328
  · exact g201 _ _ ⟨rfl, outs3 hB1.1 hC hlim⟩
  · have hS := sclV_of_vecT (hV hc)
    simp only [(Runtime.SavedT.hdr_at top _ m1).2.2.2.1, (Runtime.SavedT.hdr_at top _ m1).2.2.2.2,
      BitVec.reduceAdd] at hS
    refine g70 _ _ ⟨⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA⟩, rfl, rfl, hbc.keep hA⟩, hS, 0, by omega, ?_,
      by rw [Nat.mul_zero, Nat.add_zero]; rfl⟩
    exact shl4 hS.1

/-- The loop's invariant with `k` scalars left. -/
def LoopI (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  I23 env ret top regs m R M ∧ SclV env M (R .x21) (R .x18) ∧ k ≤ (R .x18).toNat ∧
    (R .x10).toNat = 16 * k ∧ (R .x11).toNat = (R .x21).toNat + 16 * ((R .x18).toNat - k)

/-- **The high limbs' loop**, from its head to step 46 or the `Err` exit. -/
theorem s1loop (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 X201)
    (g92 : Goes env p i Q ret top rest regs m 92 L46) : Goes env p i Q ret top rest regs m 70 L35 := by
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
  suffices h : ∀ k R M, LoopI env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩ by
    intro R M ⟨hI, hS, j, hj, h10, h11⟩
    refine h ((R .x18).toNat - j) R M ⟨hI, hS, by omega, ?_, by rw [h11]; congr 2; omega⟩
    rw [h10, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hS.1; omega)
  refine Total.loop (I := rvIsa) (LoopI env ret top regs m) fun k R M hI ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩, hS, hkn, h10, h11⟩ := hI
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
    · exact g92 _ _ ⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS⟩
    all_goals first | exact absurd rfl hc | exact absurd rfl hc_1
  · have hP2' : (R .x21).toNat + 16 * (R .x18).toNat ≤ env.heapEnd.toNat := by omega
    clear hP2
    rv_introT hRR
    rv_symT hp stop [70, 92, 402]
    · exact g92 _ _ ⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS⟩
    all_goals
      have hx : ¬ R .x10 = 0#64 := by first | exact hc_1 | exact hc
      have hk0 : k ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by rw [h10, h]; rfl))
    · rw [inWindow_iff, toNat_add_ofNat (by omega)]; have := hW.heapEnd_le; omega
    · refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, hB, hpM⟩, rfl, rfl, hbc⟩, hS,
        show k - 1 ≤ (R .x18).toNat by omega, ?_, ?_⟩
      · show (R .x10 + 18446744073709551600#64).toNat = _
        rw [BitVec.toNat_add, h10, BitVec.toNat_ofNat]; omega
      · show (R .x11 + 16#64).toNat = (R .x21).toNat + 16 * ((R .x18).toNat - (k - 1))
        rw [toNat_add_ofNat (by omega)]; omega
    · exact g201 _ _ ⟨rfl, outs2 hB.1 hC hlim⟩

/-- **A store into what the function allocated** after `M0`, below `NEXT`: `BaseM` and the agreement with `M0`
    kept. -/
theorem fresh_step {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState} {a v : Word}
    (hB : BaseM env ret top regs m X) (hA : Agree env top M0 X)
    (hpO : env.Owned M0 top (regs .x13) Layouts.Proof.byteSize) (hm : (env.next m).toNat ≤ (env.next M0).toNat)
    (hlo : (env.next M0).toNat ≤ a.toNat) (hhi : a.toNat + 8 ≤ (env.next X).toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    BaseM env ret top regs m (X.setMem a v) ∧ Agree env top M0 (X.setMem a v) ∧
      env.next (X.setMem a v) = env.next X := by
  have hlay := env.layout
  have hnX : (env.next X).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  obtain ⟨hM0, hT, hO, h328⟩ := hB
  obtain ⟨hMem, hn⟩ := hM0.fresh (K := 104) slots (by omega) (by omega) hhi
  have hne : a ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (X.setMem a v).getMem b = X.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  have e : (tr top).toNat = top.toNat - 1112 := by tn
  have et : ∀ o, o < 360 → (tr top + BitVec.ofNat 64 o).toNat = top.toNat - 1112 + o :=
    fun o ho => by rw [toNat_add_ofNat (by omega)]; omega
  have hq1 : (regs .x13).toNat + 48 ≤ (env.next M0).toNat ∨ top.toNat ≤ (regs .x13).toNat := hpO.1
  have hq2 : (regs .x13).toNat + 48 < 2 ^ 64 := hpO.2
  have eq : ∀ o, o < 48 → (regs .x13 + BitVec.ofNat 64 o).toNat = (regs .x13).toNat + o :=
    fun o ho => toNat_add_ofNat (by omega)
  have k328 : (X.setMem a v).getMem (tr top + 328#64) = X.getMem (tr top + 328#64) :=
    ne _ (by rw [et 328 (by omega)]; omega)
  refine ⟨⟨hMem, hT.of_get (ne _ (by omega)) (ne _ (by rw [et 320 (by omega)]; omega)) k328 ?_ ?_,
    ⟨⟨by rw [hn]; exact hO.1.1, hO.1.2⟩, by rw [k328]; exact ⟨by rw [hn]; exact hO.2.1, hO.2.2⟩⟩, k328.trans h328⟩,
    hA.setMem hlo (by omega) hne, hn⟩
  · rw [h328]; exact ne _ (by rw [eq 8 (by omega)]; rcases hq1 with h | h <;> omega)
  · rw [h328]; exact ne _ (by rw [eq 16 (by omega)]; rcases hq1 with h | h <;> omega)

/-- `log_inv_rate`'s check passed: `v - 1 < 4`. -/
theorem rate_of {v : Word} (h : v + 18446744073709551615#64 < 4#64) : 1 ≤ v.toNat ∧ v.toNat ≤ 4 := by bv_omega

/-- **Six stores into a 48-byte block allocated after `M0`**: `BaseM` and the agreement with `M0` kept. -/
theorem fresh6 {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState} {a v0 v1 v2 v3 v4 v5 : Word}
    (hB : BaseM env ret top regs m X) (hA : Agree env top M0 X)
    (hpO : env.Owned M0 top (regs .x13) Layouts.Proof.byteSize) (hm : (env.next m).toNat ≤ (env.next M0).toNat)
    (hlo : (env.next M0).toNat ≤ a.toNat) (hhi : a.toNat + 48 ≤ (env.next X).toNat)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    BaseM env ret top regs m ((((((X.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).setMem (a + 24#64)
      v3).setMem (a + 32#64) v4).setMem (a + 40#64) v5) ∧
    Agree env top M0 ((((((X.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).setMem (a + 24#64)
      v3).setMem (a + 32#64) v4).setMem (a + 40#64) v5) := by
  have e : ∀ o, o ≤ 40 → (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    fun o ho => toNat_add_ofNat (by have := (env.next X).isLt; omega)
  obtain ⟨b0, a0, n0⟩ := fresh_step (v := v0) hB hA hpO hm hlo (by omega) hlim
  obtain ⟨b1, a1, n1⟩ := fresh_step (a := a + BitVec.ofNat 64 8) (v := v1) b0 a0 hpO hm (by rw [e 8 (by omega)]; omega)
    (by rw [e 8 (by omega), n0]; omega) hlim
  obtain ⟨b2, a2, n2⟩ := fresh_step (a := a + BitVec.ofNat 64 16) (v := v2) b1 a1 hpO hm
    (by rw [e 16 (by omega)]; omega) (by rw [e 16 (by omega), n1, n0]; omega) hlim
  obtain ⟨b3, a3, n3⟩ := fresh_step (a := a + BitVec.ofNat 64 24) (v := v3) b2 a2 hpO hm
    (by rw [e 24 (by omega)]; omega) (by rw [e 24 (by omega), n2, n1, n0]; omega) hlim
  obtain ⟨b4, a4, n4⟩ := fresh_step (a := a + BitVec.ofNat 64 32) (v := v4) b3 a3 hpO hm
    (by rw [e 32 (by omega)]; omega) (by rw [e 32 (by omega), n3, n2, n1, n0]; omega) hlim
  obtain ⟨b5, a5, -⟩ := fresh_step (a := a + BitVec.ofNat 64 40) (v := v5) b4 a4 hpO hm
    (by rw [e 40 (by omega)]; omega) (by rw [e 40 (by omega), n4, n3, n2, n1, n0]; omega) hlim
  exact ⟨b5, a5⟩

set_option rv_sym.heap true in
/-- `S1` from step 46: the length checks, `alloc(48)`, the rows' copy, `log_inv_rate`'s check. -/
theorem s1c (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needP needH needS : Nat} (hnA : 1264 + needA ≤ need) (hnP : 1264 + needP ≤ need)
    (hnH : 1264 + needH ≤ need) (hnS : 1264 + needS ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP) (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g201 : Goes env p i Q ret top rest regs m 402 X201)
    (g146 : Goes env p i Q ret top rest regs m 146 I73) : Goes env p i Q ret top rest regs m 92 L46 := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h19, h22, hbc⟩, hS⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x19 = regs .x11 ∧
      R .x22 = regs .x12 := ⟨hR2, hR8, h19, h22⟩
  clear hR2 hR8 h19 h22
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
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
  · have e18 : R .x18 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    have hRR' := And.intro e18 hRR
    clear hRR
    rv_introT hRR'
    rv_symT hp stop [146, 402] with [hL, hlim] using [hpb, hsf, hhe, hal']
  · have hP2' : (R .x21).toNat + 16 * (R .x18).toNat ≤ env.heapEnd.toNat := by omega
    rv_introT hRR
    rv_symT hp stop [146, 402] with [hL, hlim] using [hpb, hsf, hhe, hal']
    all_goals
      obtain ⟨hB3, hA3⟩ := hB.callKeep hpO hret3_14 (fun a ha => ha.elim) hret3_19 hret3_15 hlim
      have hm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
      have h48 : (r3 .x10).toNat + 48 = (env.next m3).toNat := hret3_18
      have hng := hWM.next_ge
      have hn3 := hret3_14.2.1
      have hF := fun (v0 v1 v2 v3 v4 v5 : Word) =>
        fresh6 (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) hB3 hA3 hpO hm hret3_16 (by omega)
          hlim
    · exact g201 _ _ ⟨rfl, outs2 (hF _ _ _ _ _ _).1.1 hC hlim⟩
    · obtain ⟨r1, r2⟩ := rate_of hc
      exact g146 _ _ ⟨⟨rfl, rfl, (hF _ _ _ _ _ _).1, OpeningsT.keep hpM hpO (hF _ _ _ _ _ _).2⟩, rfl, rfl,
        hbc.keep (hF _ _ _ _ _ _).2, (show InWin env (r3 .x10) 48 from .inl ⟨by omega, by omega⟩), hret3_17, r1, r2⟩

/-- **`S1`**: `next_scalars(8)`, the high limbs' loop, the length checks, the rows' copy, `log_inv_rate`'s check. -/
theorem s1 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needP needH needS : Nat} (hnN : 1264 + needN ≤ need) (hnA : 1264 + needA ≤ need)
    (hnP : 1264 + needP ≤ need) (hnH : 1264 + needH ≤ need) (hnS : 1264 + needS ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP) (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS) : S1 env p i need := by
  intro Q ret top rest regs m hstop hstk h16 hW h2 hC houts
  have g146 : Goes env p i Q ret top rest regs m 146 I73 := houts (146, I73) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 X201 := houts (402, X201) (by simp)
  exact s1a p i L hp hL hnN hns hstop hstk h16 hW hC g201
    (s1loop p i L hp hstk (by omega) h16 hW hC g201
      (s1c p i L hp hL hnA hnP hnH hnS hal hpb hhe hsf hstop hstk h16 hW hC g201 g146))

end Rv64mc.Proof.WalkT
