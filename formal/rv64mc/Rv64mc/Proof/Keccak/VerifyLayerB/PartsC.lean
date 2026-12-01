/-
  Rv64mc.Proof.Keccak.VerifyLayerB.PartsC

  The parts of `verify_layer`'s no-abort proof (`VerifyLayerB`) from the second `sumcheck` (instruction 215, `G3B`)
  to the second grind (instruction 348, `G6B`): `VerifyLayerT.PartsC`'s with the stop `False` and the callees' second
  contracts. Each invariant is `VerifyLayerT`'s and `XB` (`NEXT` within the running bound, the tag `0`) with the
  lengths `G6B` reads (`E7` from `eq_lane` on): the second `sumcheck` (`p430B`, its contract sealed in `sc_sealedB`:
  eleven rounds of count `4`, within `bSc2`), `t = next_scalars(3)` (`p460B`, `p472B`: exactly three elements),
  `eq_z` and `eq_lane` (`p490B`, `p504B`: six and five coordinates of `local`, its buffer `Placed`), the checked
  branch's zip (`p514B`, `p524B`, `lane_zip`: `25` chunks of `64` within the `1600` weights) and its sum (`p616B`),
  `t`'s bounds checks, refuted by its length `3`, and the products (`p620B` to `p666B`), the errors (`e570B`,
  `e578B`, `e856B`, `e858B`).

  ## Main definitions

  * `E7`, `G4B`, `G4bB`, `G5B`, `G5bB`, `G5cB`, `G5dB`, `LaneZ`, `G5zB`, `G7B`, `G7aB`, `G7bB`

  ## Main results

  * `p430B`, `p460B`, `p472B`, `p490B`, `p504B`, `p514B`, `p524B`, `p616B`
-/

import Rv64mc.Proof.Keccak.VerifyLayerB.Defs

namespace Rv64mc.Proof.Keccak.VerifyLayerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT (Ctx BaseM ClaimT G3 G4 G4b G5 G5b G5c G5d G5z G6 G7 G7a G7b MuV EzV ElV
  ZipM ZipOk MemZ CallZ base_call base_none base_out base_out3 base_slot' sponge_keep claim_dw claim_rd claim_rdc
  vec_keep3 vec_slice buf_win next_setMem_frame tag_keep vec_keep_call ns_frame_out ns_vec_out sret_vec_out
  sret_frame local_slices n_ok memZ slice_dw slot_apart)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- A register of a call's register file. -/
local macro "rv_reg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word read as before a call writing nothing of the caller's (`rd`). -/
local macro "kp" : tactic =>
  `(tactic| (try simp only [BitVec.add_assoc, BitVec.reduceAdd]
             exact rd _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- A callee's result slot (`SretOut`) as an `InRange` of its address. -/
local macro "sout " h:ident : tactic =>
  `(tactic| (simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    Layouts.Vec.byteSize] at $h:ident; exact $h:ident))

/-! ### Budgets and shared facts -/

/-- The budgets of this file's allocating calls, as numbers. -/
private theorem b_vals : bSc2 = 28805 ∧ bNs3 = 956 ∧ OpenB.eq6B = 545888 ∧ bEq5 = 453568 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Each allocating call's budget fits below `vlB` from its running bound. -/
private theorem bud_pc (n : Nat) : cE n + bSc2 ≤ vlB n ∧ cF n + bNs3 ≤ vlB n ∧ cG n + OpenB.eq6B ≤ vlB n ∧
    cH n + bEq5 ≤ vlB n := by
  simp only [vlB, cJ, cI, cH, cG, cF]
  omega

/-- A call's `Fits` from the running bound. -/
private theorem fit_pc {env : Env} {m M : MachineState} {c b n : Nat}
    (hX : (env.next M).toNat ≤ (env.next m).toNat + c) (hf : (env.next m).toNat + vlB n ≤ env.heapEnd.toNat)
    (hc : c + b ≤ vlB n) : (env.next M).toNat + b ≤ env.heapEnd.toNat := by
  omega

/-- `local`'s two slices `Placed`: its buffer of `11` elements is live. -/
private theorem local_placed {env : Env} {M X : MachineState} {q : Word} (hb : BufT env M 11#64 q 16)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    Runtime.WinB.Placed env X q 96 ∧ Runtime.WinB.Placed env X (q + 96#64) 80 := by
  rcases hb with h0 | ⟨-, hl, -⟩
  · exact absurd h0 (by decide)
  · unfold Env.Live at hl
    simp only [show (11#64 : Word).toNat = 11 from rfl] at hl
    have := (env.next X).isLt
    refine ⟨.inl (by omega), .inl ?_⟩
    rw [toNat_add_ofNat (by omega)]
    omega

/-- **The words `G6B` reads**, carried from `eq_lane` on: `XB` within `cI n`, the point's length `n` at `sp`, `mu`'s
    `16`, `eq_z`'s `64`, `eq_lane`'s `32`, `t`'s `3` in `s8`. -/
def E7 (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  XB env regs m (cI (nP regs m)) M ∧ (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16 ∧ (M.getMem (top + 18446744073709551024#64)).toNat = 64 ∧
    (M.getMem (top + 18446744073709551048#64)).toNat = 32 ∧ (R .x24).toNat = 3

/-- `E7` at a memory reading its four frame words as before, with `XB` there and `s8` kept. -/
private theorem e7_keep {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState} {R R' : Reg → Word}
    (h : E7 env top regs m R M) (hx : XB env regs m (cI (nP regs m)) X)
    (r0 : X.getMem (top + 18446744073709550896#64) = M.getMem (top + 18446744073709550896#64))
    (r1 : X.getMem (top + 18446744073709550976#64) = M.getMem (top + 18446744073709550976#64))
    (r2 : X.getMem (top + 18446744073709551024#64) = M.getMem (top + 18446744073709551024#64))
    (r3 : X.getMem (top + 18446744073709551048#64) = M.getMem (top + 18446744073709551048#64))
    (h24 : R' .x24 = R .x24) : E7 env top regs m R' X := by
  obtain ⟨-, h0, h1, h2, h3, h4⟩ := h
  exact ⟨hx, by rw [r0]; exact h0, by rw [r1]; exact h1, by rw [r2]; exact h2, by rw [r3]; exact h3,
    by rw [h24]; exact h4⟩

/-- `E7` across a call that keeps `NEXT` and the tag and writes nothing of the frame from `top - 720`. -/
private theorem e7_call {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState} {R R' : Reg → Word}
    (h : E7 env top regs m R M) (hn : (env.next X).toNat ≤ (env.next M).toNat + 0)
    (ht : X.getMem (regs .x11) = M.getMem (regs .x11)) (htop : 720 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → X.getMem a = M.getMem a) (h24 : R' .x24 = R .x24) :
    E7 env top regs m R' X := by
  have hx : XB env regs m (cI (nP regs m)) X := ⟨by have := h.1.1; omega, ht.trans h.1.2⟩
  exact e7_keep h hx (rd _ (by tn)) (rd _ (by tn)) (rd _ (by tn)) (rd _ (by tn)) h24

/-! ### The second `sumcheck` -/

/-- The second `sumcheck`'s call with its count, sealed. -/
@[irreducible] private def CallSB (top T E : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) :
    Prop :=
  r .x2 = top + 18446744073709550896#64 ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = T ∧ r .x15 = E ∧
    r .x16 = 11#64 ∧ r .x14 = 4#64 ∧ M' = M1

/-- **`sumcheck`'s second contract at the second call**, sealed: no ground challenge waiting, the stream `Placed`,
    the count `4`, `Fits` of `bSc2`. -/
private theorem sc_sealedB {env : Env} {p : Lprog (Op Reg) Reg} {j needS : Nat} {top T E : Word}
    {M1 : MachineState} (hsc : OpenB.ScW env p j needS) (hT1 : TranscriptAtT env M1 T) (hOt : OwnedT env M1 top T)
    (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hE : inWindow E (24 * 11) = true ∧ E.toNat % 8 = 0) (hg : M1.getMem T = 0#64)
    (hsp : StreamPlaced env M1 T) (hF : (env.next M1).toNat + bSc2 ≤ env.heapEnd.toNat) :
    HoldsT env p j needS (CallSB top T E M1)
      (fun regs m r' m' => (Transcript.SumcheckT.PostT env regs m r' m' ∧
        (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → m'.getMem (regs .x11) = 0#64)) ∧
        (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget regs m)
      Transcript.SumcheckT.Out := by
  have hlay := env.layout
  have hsp' : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hq : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallSB at hcp
  obtain ⟨e2, e10, e11, e15, e16, e14, eM⟩ := hcp
  subst eM
  obtain ⟨a1, a2⟩ := slot_apart (n := 40) hOt hnx1 hlim (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [e11]; exact hT1
  · rw [e11, e2]; exact hOt.mono (by rw [hsp']; omega)
  · rw [e10]; exact Or.inr ⟨by omega, by omega⟩
  · rw [e10, hq]; omega
  · rw [e10, e2]; exact ⟨Or.inr (by rw [hq, hsp']; omega), by omega⟩
  · rw [e10, e11]; exact a1
  · rw [e10, e11]; exact a2
  · rw [e15, e16]; exact .inr (by simpa using hE)
  · rw [e11]; exact hg
  · rw [e11]; exact hsp
  · rw [e14]; decide
  · simp only [Fits, Transcript.SumcheckB.scBudget, e16, e14, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    unfold bSc2 at hF
    omega

set_option rv_sym.heap true in
/-- `Err` of the second `sumcheck` into the result (`VerifyLayerT.e570`), to the return. -/
theorem e570B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x8 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h, fun h => absurd ?_ h⟩ <;>
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

/-- `G4`, `XB` within `cF n`, the point's length `n` in `s1`, `mu`'s `16`. -/
def G4B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G4 env ret top regs m R M ∧ XB env regs m (cF (nP regs m)) M ∧ (R .x9).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16

set_option rv_sym.heap true in
/-- The second `sumcheck` with no abort (`VerifyLayerT.p430`): eleven rounds of count `4`, no ground challenge
    waiting, the stream `Placed`, within `bSc2`. -/
theorem p430B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need) (hsc : OpenB.ScW env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hret : RetB env p i Q ret top rest regs m)
    (hok : ∀ R M, G4B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 460, ret, top⟩ :: rest, R, M⟩)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0) :
    ∀ R M, G3B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hv, hB, hmu⟩, hX0, h9, hml⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hsc' := sc_sealedB (M1 := M) hsc hB.2.1 hB.2.2.1 hB.1.1.2.1 hlim hW.top_le hal hst hX0.2
    (sp_at hCB hC hB hlim) (fit_pc hX0.1 hCB.fit (bud_pc _).1)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hmu (And.intro hX0 (And.intro h9 hml)))))
  clear hB hv hmu hst hX0 h9 hml hsc
  rv_symT hp stop [570, 460] with [hL, hlim] using [hsc']
  · unfold CallSB; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hB, hv, hmu, hX0, h9, hml⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_33 hret1_15 (fun a ha => by
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte, InRange] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact e570B env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · have hn1 := hret1_14.1
    obtain ⟨hV, hlen⟩ := hret1_30 hc
    have hv' := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 hV
    simp only [BitVec.reduceAdd] at hv'
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hlen
    have hO : OwnedT env M top (regs .x11) := hB.2.2.1
    have hN := hret1_32
    simp only [Transcript.SumcheckB.scBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN
    have hml' : (MachineState.getMem m1 (top + 18446744073709550976#64)).toNat = 16 := by
      rw [rd _ (by tn) (by
        simp only [Transcript.SumcheckT.Out]
        refine ns_frame_out (T := regs .x11) ?_ ?_ hO hnM hlim (by tn) (by tn) (.inl (by tn)) <;> rv_reg)]
      exact hml
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩,
      Runtime.DropSliceT.BufT.of_le hv'.1 hv'.2.2, hlen, rfl, hB1, ?_⟩,
      xb_call hX0 (by unfold bSc2; omega) (hret1_31 hc), h9, hml'⟩
    refine vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (ns_vec_out (T := regs .x11) ?_ ?_ hO hnM hlim (by decide) (.inl (by decide))) <;>
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]

/-- `G4b`, `XB` within `cF n`, the point's length `n` at `sp`, `mu`'s `16`. -/
def G4bB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G4b env ret top regs m R M ∧ XB env regs m (cF (nP regs m)) M ∧
    (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16

set_option rv_sym.heap true in
/-- The point's length and the claim's value into the frame (`VerifyLayerT.p460`). -/
theorem p460B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G4bB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G4B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 460, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hv, hl, h21, h8, hB, hmu⟩, hX0, h9, hml⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  rw [h21] at hl
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h21 h8))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro hmu (And.intro hX0 hml)))))
  clear hB hv hl hmu hX0 hml
  rv_symT hp stop [472] with [hlim]
  obtain ⟨hB, hv, hl, hmu, hX0, hml⟩ := hX.down
  refine hok _ _ ⟨?_, xb_store hC hB hlim (by decide) (xb_store hC hB hlim (by decide)
    (xb_store hC hB hlim (by decide) hX0)), ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
    rotate_left 2
    · exact base_slot' (base_slot' (base_slot' hB hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn)
        (by tn)) hC.tO hlim hnx (by tn) (by tn)
    rotate_left
    · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
      exact ⟨hv.1.mono (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _),
        hv.2.1, hv.2.2⟩
    · refine hl.mono ?_
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]
      exact le_refl _
    · exact vec_keep3 hmu
        (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _)
        (by simp (disch := decide) only [Transcript.getMem_setMem_off])
        (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
        (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact h9
  · simp (disch := decide) only [Transcript.getMem_setMem_off]
    exact hml

set_option rv_sym.heap true in
/-- `Err` of `next_scalars(3)` into the result (`VerifyLayerT.e578`), to the return. -/
theorem e578B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 578, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h, fun h => absurd ?_ h⟩ <;>
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

/-- `G5`, `XB` within `cG n`, the point's length `n` at `sp`, `mu`'s `16`, `t`'s `3` in `s8`. -/
def G5B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5 env ret top regs m R M ∧ XB env regs m (cG (nP regs m)) M ∧
    (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16 ∧ (R .x24).toNat = 3

set_option rv_sym.heap true in
/-- `t = next_scalars(3)` with no abort (`VerifyLayerT.p472`): no ground challenge waiting, the stream `Placed`,
    within `bNs3`; on `Ok` exactly three elements. -/
theorem p472B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 720 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hret : RetB env p i Q ret top rest regs m)
    (hok : ∀ R M, G5B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 490, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G4bB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h9, hv, hl, h21, h8, hB, hmu⟩, hX0, hsl, hml⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hspM := sp_at hCB hC hB hlim
  have hF := fit_pc hX0.1 hCB.fit (bud_pc (nP regs m)).2.1
  have hb3 := b_vals.2.1
  rw [h21] at hl
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 (And.intro h21 h8))))
  rv_introT hR
  have hX := PLift.up (And.intro hv (And.intro hl (And.intro hmu (And.intro hsl hml))))
  clear hv hl hmu hsl hml
  rv_symT hp stop [578, 490] with [hL, hlim] using [hns]
  any_goals first
    | exact hB.2.1.1.2.2.2
    | (simp only [Fits, Transcript.NextScalarsB.nsBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
  all_goals
    obtain ⟨hv, hl, hmu, hsl, hml⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_34 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact e578B env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl⟩, hB1⟩
  · have hn1 := hret1_14.1
    have hv' := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc)
    simp only [BitVec.reduceAdd] at hv'
    have hO : OwnedT env M top (regs .x11) := hB.2.2.1
    have hsp : MachineState.getMem m1 (top + 18446744073709550896#64) =
        M.getMem (top + 18446744073709550896#64) := by
      refine rd _ (by tn) (ns_frame_out (T := regs .x11) ?_ ?_ hO hnM hlim (by tn) (by tn) (.inl (by tn))) <;>
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have hmu' : MachineState.getMem m1 (top + 18446744073709550976#64) =
        M.getMem (top + 18446744073709550976#64) := by
      refine rd _ (by tn) (ns_frame_out (T := regs .x11) ?_ ?_ hO hnM hlim (by tn) (by tn) (.inl (by tn))) <;>
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have hN := hret1_33
    simp only [Transcript.NextScalarsB.nsBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN
    have h3 := hret1_32 hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h3
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, Runtime.DropSliceT.BufT.of_le hv'.1 hv'.2.2, hB1,
      ?_⟩, xb_call hX0 (d := bNs3) (by omega) hret1_31, by rw [hsp]; exact hsl, by rw [hmu']; exact hml, h3⟩
    · rw [hsp]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
    · refine vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
        (ns_vec_out (T := regs .x11) ?_ ?_ hO hnM hlim (by decide) (.inl (by decide))) <;>
        simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]

/-- `G5b`, `XB` within `cH n`, the point's length `n` at `sp`, `mu`'s `16`, `t`'s `3` in `s8`. -/
def G5bB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5b env ret top regs m R M ∧ XB env regs m (cH (nP regs m)) M ∧
    (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16 ∧ (R .x24).toNat = 3

set_option rv_sym.heap true in
/-- `eq_z = eq_kernel(local[..6])` with no abort (`VerifyLayerT.p490`): `local`'s buffer `Placed`, within `eq6B`. -/
theorem p490B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 720 + needK ≤ need) (hek : OpenB.EkW env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, G5bB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 504, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 490, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, hX0, hsl0, hml, h24⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  rw [h21] at hl
  have hsl := (local_slices hl hnM).1
  have hpl := (local_placed hl (le_refl _)).1
  have hF := fit_pc hX0.1 hCB.fit (bud_pc (nP regs m)).2.2.1
  unfold OpenB.eq6B at hF
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 h21)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hsl0
    hml))))))
  clear hB hv hl ht hmu hsl0 hml
  rv_symT hp stop [504] with [hL, hlim] using [hek]
  · simp only [Fits, Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  obtain ⟨hB, hv, hl, ht, hmu, hsl0, hml⟩ := hX.down
  have hO : OwnedT env M top (regs .x11) := hB.2.2.1
  have hn1 := hret1_14.1
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (sret_frame (c := 18446744073709551008#64) (s := 608) (by rv_reg) (by decide) (by decide)
      (by decide) (by omega) ha)) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (sret_frame
      (c := 18446744073709551008#64) (s := 608) (by rv_reg) (by decide) (by decide) (by decide) (by omega) ha))
  have hsp : MachineState.getMem m1 (top + 18446744073709550896#64) =
      M.getMem (top + 18446744073709550896#64) :=
    rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551008#64) (s := 608) (o := 720) (by rv_reg)
      (by decide) (by decide) (by omega) (le_refl _) (.inr (by decide)) _ (by tn) (by tn))
  have hmu' : MachineState.getMem m1 (top + 18446744073709550976#64) =
      M.getMem (top + 18446744073709550976#64) :=
    rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551008#64) (s := 608) (o := 656) (by rv_reg)
      (by decide) (by decide) (by omega) (by decide) (.inr (by decide)) _ (by tn) (by tn))
  have hg := keep1_2 _ (tag_lt hC hB htop) fun h => tag_notIn (c := 18446744073709551008#64) (n := 24) hC hB hlim
    (by decide) (by decide) (by sout h)
  have hN := hret1_24
  simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN
  refine hok _ _ ⟨?_, xb_call hX0 (d := OpenB.eq6B) (by unfold OpenB.eq6B; omega) (hg.trans hX0.2),
    by rw [hsp]; exact hsl0, by rw [hmu']; exact hml, h24⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, ht.mono hn1, hB1, ?_⟩, ?_, ?_⟩
  · rw [hsp]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551008#64) (s := 608) (by rv_reg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide)))
  · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · have h22 := hret1_22
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h22
    rw [h22]; decide

/-- `G5c` and `E7`. -/
def G5cB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5c env ret top regs m R M ∧ E7 env top regs m R M

set_option rv_sym.heap true in
/-- `eq_lane = eq_kernel(local[6..])` with no abort (`VerifyLayerT.p504`): `local[6..]`'s buffer `Placed`, within
    `bEq5`; its `32` elements. -/
theorem p504B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 720 + needK ≤ need) (hek : OpenB.EkW env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, G5cB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5bB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 504, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, hez, hzl⟩, hX0, hsl0, hml, h24⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  rw [h21] at hl
  have hsl := (local_slices hl hnM).2
  have hpl := (local_placed hl (le_refl _)).2
  have hF := fit_pc hX0.1 hCB.fit (bud_pc (nP regs m)).2.2.2
  unfold bEq5 at hF
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 h21)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hez
    (And.intro hzl (And.intro hsl0 hml))))))))
  clear hB hv hl ht hmu hez hzl hsl0 hml
  rv_symT hp stop [514] with [hL, hlim] using [hek]
  · simp only [Fits, Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  obtain ⟨hB, hv, hl, ht, hmu, hez, hzl, hsl0, hml⟩ := hX.down
  have hO : OwnedT env M top (regs .x11) := hB.2.2.1
  have hn1 := hret1_14.1
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (sret_frame (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide)
      (by decide) (by omega) ha)) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (sret_frame
      (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide) (by decide) (by omega) ha))
  have hsp : MachineState.getMem m1 (top + 18446744073709550896#64) =
      M.getMem (top + 18446744073709550896#64) :=
    rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551032#64) (s := 584) (o := 720) (by rv_reg)
      (by decide) (by decide) (by omega) (le_refl _) (.inr (by decide)) _ (by tn) (by tn))
  have hmu' : MachineState.getMem m1 (top + 18446744073709550976#64) =
      M.getMem (top + 18446744073709550976#64) :=
    rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551032#64) (s := 584) (o := 656) (by rv_reg)
      (by decide) (by decide) (by omega) (by decide) (.inr (by decide)) _ (by tn) (by tn))
  have hez' : MachineState.getMem m1 (top + 18446744073709551024#64) =
      M.getMem (top + 18446744073709551024#64) :=
    rd _ (by tn) (sret_vec_out (top := top) (c := 18446744073709551032#64) (s := 584) (o := 608) (by rv_reg)
      (by decide) (by decide) (by omega) (by decide) (.inr (by decide)) _ (by tn) (by tn))
  have hg := keep1_2 _ (tag_lt hC hB htop) fun h => tag_notIn (c := 18446744073709551032#64) (n := 24) hC hB hlim
    (by decide) (by decide) (by sout h)
  have hN := hret1_24
  simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hN
  have h22 := hret1_22
  simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h22
  refine hok _ _ ⟨?_, xb_call hX0 (d := bEq5) (by unfold bEq5; omega) (hg.trans hX0.2),
    by rw [hsp]; exact hsl0, by rw [hmu']; exact hml, by rw [hez']; exact hzl, by rw [h22]; decide, h24⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, ht.mono hn1, hB1, ?_⟩, ?_, ?_⟩
  · rw [hsp]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide)))
  · refine ⟨vec_keep_call 608 hez hn1 (by decide) (by decide) (by decide) (by omega) rd
      (sret_vec_out (c := 18446744073709551032#64) (s := 584) (by rv_reg) (by decide) (by decide) (by omega)
        (by decide) (.inr (by decide))), ?_⟩
    rw [hez']
    exact hzl
  · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩

/-- `G5d` and `E7`. -/
def G5dB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5d env ret top regs m R M ∧ E7 env top regs m R M

set_option rv_sym.heap true in
/-- `transcript.checked()` (`VerifyLayerT.p514`): to the grind (`G6B`), or the zip's loads (`G5dB`). -/
theorem p514B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hun : ∀ R M, G6B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G5dB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 524, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5cB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h9, hv, hl, h21, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, hE⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT := hB.2.1.2.1
  have hlT := hwT.lt
  have hd40 := claim_dw hC hW (c := 64#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro ht (And.intro hmu (And.intro hez
    (And.intro hel hE)))))))
  clear hB hv hl ht hmu hez hel hE
  rv_symT hp stop [696, 524] with [hlim]
  all_goals obtain ⟨hB, hv, hl, ht, hmu, hez, hel, hE⟩ := hX.down
  · exact hun _ _ ⟨⟨rfl, rfl, rfl, ht, hv, hB, hmu, hez, hel⟩, hE⟩
  · exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hv, hl, h21, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, rfl, rfl, rfl⟩, hE⟩

/-- **`E7` after the zip's stores.** -/
private theorem e7_zip {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {R R' : Reg → Word}
    {a b c d e : Word} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (h : E7 env top regs m R M) (h24 : R' .x24 = R .x24) :
    E7 env top regs m R' (ZipM M top a b c d e) := by
  refine e7_keep h ?_ ?_ ?_ ?_ ?_ h24
  · unfold ZipM
    exact xb_store hC hB hlim (by decide) (xb_store hC hB hlim (by decide) (xb_store hC hB hlim (by decide)
      (xb_store hC hB hlim (by decide) (xb_store hC hB hlim (by decide) (xb_store hC hB hlim (by decide)
      (xb_store hC hB hlim (by decide) (xb_store hC hB hlim (by decide) h.1)))))))
  all_goals simp (disch := decide) only [ZipM, Transcript.getMem_setMem_off]

/-- The lane sum's no-abort facts over the zip at `sp + 0xa0` (`ESumLaneB.LaneOk`). -/
def LaneZ (env : Env) (top : Word) (M : MachineState) : Prop :=
  ∀ r : Reg → Word, r .x10 = top + 18446744073709551056#64 → Field.ESumLaneB.LaneOk env r M

/-- **The zip's `LaneOk`**: `n` chunks of `64` within the `1600` weights (`n ≤ 25` from the code's choice), `eq_z`'s
    `64` elements, `eq_lane`'s first `n` elements `Placed`. -/
private theorem lane_zip {env : Env} {M : MachineState} {top wp wl elp ee n el : Word}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hw : wl.toNat = 1600)
    (hn : n.toNat ≤ el.toNat ∧ (n.toNat = 0 ∨ 64 * (n.toNat - 1) < wl.toNat))
    (hzl : (M.getMem (top + 18446744073709551024#64)).toNat = 64)
    (hel : el.toNat = 0 ∨ Runtime.WinB.Placed env M elp (16 * el.toNat)) :
    LaneZ env top (ZipM M top wp wl elp ee n) := by
  intro r h10
  have hN : env.next (ZipM M top wp wl elp ee n) = env.next M := by
    simp (disch := first | exact hlim | decide) only [ZipM, next_setMem_frame]
  unfold Field.ESumLaneB.LaneOk Runtime.WinB.Placed
  rw [h10, hN]
  simp (disch := decide) only [ZipM, BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq]
  rw [hzl]
  rcases Nat.eq_zero_or_pos n.toNat with h0 | hpos
  · exact .inl h0
  rcases hel with h0 | hp
  · omega
  refine .inr ⟨?_, rfl, ?_⟩
  · simp only [show (64#64 : Word).toNat = 64 from rfl]; omega
  · unfold Runtime.WinB.Placed at hp
    omega

/-- `G5z`, `E7` and `LaneZ`. -/
def G5zB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G5z env ret top regs m R M ∧ E7 env top regs m R M ∧ LaneZ env top M

set_option rv_sym.heap true in
/-- The zip's arguments into `sp + 0xa0` (`VerifyLayerT.p524`), with `LaneZ`. -/
theorem p524B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, G5zB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 616, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5dB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 524, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h23, h25, h9, hv, hl, -, ht, hB, hmu⟩, ⟨hez, hzl⟩, hel⟩, h15, h11, h12⟩, hE⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hd38 := claim_dw hC hW (c := 56#64) (by decide) (by decide)
  have hw : (R .x12).toNat = 1600 := by
    rw [h12, claim_rdc hB hC (by omega) (c := 64#64) (by decide)]; exact hCB.wl
  have hpe := vec_placed hel hnM (le_refl _)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpe
  rw [← h15, ← h11] at hpe
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro ht (And.intro hmu (And.intro hez (And.intro hzl
    (And.intro hel (And.intro hE hpe))))))))
  clear hB hv hl ht hmu hez hel hzl hE hpe
  rv_symT hp stop [616] with [hlim]
  all_goals obtain ⟨hB, hv, ht, hmu, hez, hzl, hel, hE, hpe⟩ := hX.down
  · have hn := n_ok (el := R .x15) (.inl ⟨hc, rfl⟩)
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, memZ hC hlim hW.top_le hal hB ht hv hmu hez hzl hel h15 h11 h12 hn⟩,
      e7_zip hC hB hlim hE rfl, lane_zip hlim hw hn hE.2.2.2.1 hpe⟩
  · have hn := n_ok (el := R .x15) (.inr (.inl ⟨rfl, hc⟩))
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, memZ hC hlim hW.top_le hal hB ht hv hmu hez hzl hel h15 h11 h12 hn⟩,
      e7_zip hC hB hlim hE rfl, lane_zip hlim hw hn hE.2.2.2.1 hpe⟩
  · have hn := n_ok (el := R .x15) (.inr (.inr ⟨BitVec.not_lt.2 hc, rfl⟩))
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, memZ hC hlim hW.top_le hal hB ht hv hmu hez hzl hel h15 h11 h12 hn⟩,
      e7_zip hC hB hlim hE rfl, lane_zip hlim hw hn hE.2.2.2.1 hpe⟩

/-- **The lane sum's second contract at its call**, sealed, from `ZipOk` and `LaneZ`. -/
private theorem zip_sealedB {env : Env} {p : Lprog (Op Reg) Reg} {j needZ : Nat} {top : Word} {M1 : MachineState}
    (hsl : SlW env p j needZ) (hz : ZipOk env top M1) (hl : LaneZ env top M1) :
    HoldsT env p j needZ (CallZ top M1)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) := by
  refine Isa.TContract.mono hsl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallZ at hcp
  obtain ⟨e2, e10, eM⟩ := hcp
  subst eM
  exact ⟨hz r e2 e10, hl r e10⟩

/-- `G7` and `E7`. -/
def G7B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G7 env ret top regs m R M ∧ E7 env top regs m R M

set_option rv_sym.heap true in
/-- The lane sum with no abort (`VerifyLayerT.p616`). -/
theorem p616B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needZ : Nat} (hnZ : 720 + needZ ≤ need)
    (hsl : SlW env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G7B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G5zB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 616, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h10, h8, h9, ht, hv, hB, hmu, hez, hel, hz⟩, hE, hlz⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hsl' := zip_sealedB hsl hz hlz
  have hR := And.intro h2 (And.intro h10 (And.intro h8 h9))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro ht (And.intro hmu (And.intro hez (And.intro hel
    hE))))))
  clear hB hv ht hmu hez hel hz hsl hE hlz
  rv_symT hp stop [620] with [hL, hlim] using [hsl']
  · unfold CallZ; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hB, hv, ht, hmu, hez, hel, hE⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  refine hok _ _ ⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩,
    e7_call hE hret1_16 (keep1_2 _ (tag_lt hC hB htop)) htop rd rfl⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

/-- `G7a` and `E7`. -/
def G7aB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G7a env ret top regs m R M ∧ E7 env top regs m R M

/-- `G7b` and `E7`. -/
def G7bB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G7b env ret top regs m R M ∧ E7 env top regs m R M

set_option rv_sym.heap true in
/-- `t[0]`'s bounds check (`VerifyLayerT.p620`), refuted by `t`'s length `3`. -/
theorem p620B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, G7aB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 622, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, hE⟩
  obtain ⟨h2, -, -, -, -, hB, -⟩ := id hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h24 := hE.2.2.2.2.2
  rv_introT h2
  have hX := PLift.up (And.intro hG hE)
  clear hG hB hE
  rv_symT hp stop [622] with [hL, hlim] using [hpb]
  obtain ⟨⟨-, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hE⟩ := hX.down
  exact hok _ _ ⟨⟨⟨rfl, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hc⟩, hE⟩

set_option rv_sym.heap true in
/-- `t[1]`'s and `t[2]`'s bounds checks (`VerifyLayerT.p638`), refuted by `t`'s length `3`. -/
theorem p638B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, G7bB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7aB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 638, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h0⟩, hE⟩
  obtain ⟨h2, -, -, -, -, hB, -⟩ := id hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h24 := hE.2.2.2.2.2
  rv_introT h2
  have hX := PLift.up (And.intro hG hE)
  clear hG hB hE
  rv_symT hp stop [650] with [hL, hlim] using [hpb]
  obtain ⟨⟨-, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hE⟩ := hX.down
  exact hok _ _ ⟨⟨⟨rfl, h8, h9, ht, hv, hB, hmu, hez, hel⟩, show 3 ≤ (R .x24).toNat by omega⟩, hE⟩

set_option rv_sym.heap true in
/-- `t[0]` times `kappa` (`VerifyLayerT.p622`), `E7` kept. -/
theorem p622B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G7aB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 638, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7aB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 622, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h0⟩, hE⟩
  obtain ⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hl1 : 1 ≤ (R .x24).toNat := by
    rcases Nat.eq_zero_or_pos (R .x24).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  have d0 := slice_dw (c := 0#64) ht hnM hW (by simp; omega) (by decide)
  have d8 := slice_dw (c := 8#64) ht hnM hW (by simp; omega) (by decide)
  rw [BitVec.add_zero] at d0
  obtain ⟨d0w, d0a⟩ := d0
  obtain ⟨d8w, d8a⟩ := d8
  have hR := And.intro h2 (And.intro h8 h9)
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez (And.intro hel
    hE))))))
  clear ht hv hB hmu hez hel hE
  rv_symT hp stop [638] with [hL, hlim] using [hmul]
  · exact d0w
  · exact d8w
  obtain ⟨ht, hv, hB, hmu, hez, hel, hE⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩, h0⟩,
    e7_call hE hret1_18 (keep1_2 _ (tag_lt hC hB htop)) htop rd rfl⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

set_option rv_sym.heap true in
/-- `(kappa + t[1]) * t[2]` (`VerifyLayerT.p650`), `E7` kept. -/
theorem p650B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G7B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 666, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7bB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h0⟩, hE⟩
  obtain ⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  obtain ⟨d1w, d1a⟩ := slice_dw (c := 16#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d2w, d2a⟩ := slice_dw (c := 24#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d3w, d3a⟩ := slice_dw (c := 32#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d4w, d4a⟩ := slice_dw (c := 40#64) ht hnM hW (by simp; omega) (by decide)
  have hR := And.intro h2 (And.intro h8 h9)
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez (And.intro hel
    hE))))))
  clear ht hv hB hmu hez hel hE
  rv_symT hp stop [666] with [hL, hlim] using [hmul]
  all_goals try first | exact d1w | exact d2w | exact d3w | exact d4w
  obtain ⟨ht, hv, hB, hmu, hez, hel, hE⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  refine hok _ _ ⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩,
    e7_call hE hret1_18 (keep1_2 _ (tag_lt hC hB htop)) htop rd rfl⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

set_option rv_sym.heap true in
/-- The layer check's `Err` (`VerifyLayerT.e856`), to the return. -/
theorem e856B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x11) hB hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b1 hC hlim (le_refl _) (by omega)
  exact hret _ _ ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h,
    fun h => absurd MachineState.getMem_setMem_eq h⟩

set_option rv_sym.heap true in
/-- The layer check's second `Err` (`VerifyLayerT.e858`), to the return. -/
theorem e858B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 858, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x11) hB hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b1 hC hlim (le_refl _) (by omega)
  exact hret _ _ ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h,
    fun h => absurd MachineState.getMem_setMem_eq h⟩

set_option rv_sym.heap true in
/-- The last product and the layer check (`VerifyLayerT.p666`): `Err` (428, 429) or the grind (`G6B`). -/
theorem p666B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetB env p i Q ret top rest regs m)
    (hok : ∀ R M, G6B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 666, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hE⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h8 h9)
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez (And.intro hel
    hE))))))
  clear ht hv hB hmu hez hel hE
  rv_symT hp stop [856, 858, 696] with [hL, hlim] using [hmul]
  all_goals obtain ⟨ht, hv, hB, hmu, hez, hel, hE⟩ := hX.down
  all_goals obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
  · exact e856B env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · exact e858B env p i L hp hlim hW hC hret _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · have hn1 := hret1_14.1
    refine hok _ _ ⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩,
      e7_call hE hret1_18 (keep1_2 _ (tag_lt hC hB htop)) htop rd rfl⟩
    · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
    · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
    · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
    · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

/-- **From the second `sumcheck` to the second grind with no abort** (instructions 215 to 348), the parts
    composed: `G3B` to `G6B`, every `Err` to the return. -/
theorem partsCB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needN needK needZ needM needP : Nat} (hnS : 720 + needS ≤ need)
    (hnN : 720 + needN ≤ need) (hnK : 720 + needK ≤ need) (hnZ : 720 + needZ ≤ need) (hnM : 720 + needM ≤ need)
    (hnP : 720 + needP ≤ need)
    (hsc : OpenB.ScW env p L.sumcheck.idx needS) (hns : NsW env p L.nextScalars.idx needN)
    (hek : OpenB.EkW env p L.eqKernel.idx needK)
    (hsl : SlW env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hret : RetB env p i Q ret top rest regs m)
    (hG6 : ∀ R M, G6B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G3B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h666 := p666B env p i L hp hL hnM hmul hstk hal hW hC hret hG6
  have h650 := p650B env p i L hp hL hnM hmul hstk hal hW hC h666
  have h638 := p638B env p i L hp hL hnP hpb hstop hstk hal hW h650
  have h622 := p622B env p i L hp hL hnM hmul hstk hal hW hC h638
  have h620 := p620B env p i L hp hL hnP hpb hstop hstk hal hW h622
  have h616 := p616B env p i L hp hL hnZ hsl hstk hal hW hC h620
  have h524 := p524B env p i L hp hlim hal hW hC hCB h616
  have h514 := p514B env p i L hp hlim hal hW hC hG6 h524
  have h504 := p504B env p i L hp hL hnK hek hstk hal hW hC hCB h514
  have h490 := p490B env p i L hp hL hnK hek hstk hal hW hC hCB h504
  have h472 := p472B env p i L hp hL hnN hns hstk hal hW hC hCB hret h490
  have h460 := p460B env p i L hp hlim hal hW hC h472
  exact p430B env p i L hp hL hnS hsc hstk hal hW hC hCB hret h460 hst

end Rv64mc.Proof.Keccak.VerifyLayerB
