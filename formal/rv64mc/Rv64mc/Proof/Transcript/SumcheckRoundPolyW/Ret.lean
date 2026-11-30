/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Ret

  The returns of `sumcheck_round_poly`'s functional proof: `SumcheckRoundPolyT`'s `err74`, `err128`, `err132` and
  `ok136` re-run with the functional postcondition (`PostKW`: `NextScalarsT.PostK` and `SumcheckRoundPoly.Post`,
  sealed as `PostS`). An `Err` return stores the niche `-1` into the slot's tag where the mirror's run fails
  (`hrun`); the `Ok` return copies the header at `sp` (a vector of the polynomial, `PolyAt`) into the slot, with the
  transcript at the mirror's last state.

  ## Main definitions

  * `R0`, `PostS`, `PostKW`, `PolyAt`

  ## Main results

  * `postS`, `polyAt_call`, `tr_slot`, `err132W`, `err74W`, `err128W`, `ok136W`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Calls
import Rv64mc.Proof.Whir.RingCoefficientsW.Fin

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs HdrV hdrV_sp)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

/-- The mirror's run from the entry's registers. -/
abbrev R0 (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) : Option (List E × Model.TState) :=
  (Model.TM.sumcheckRoundPoly (regs .x12).toNat claim eq).run t

/-- `SumcheckRoundPoly.Post`, sealed for the executor. -/
@[irreducible] def PostS (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SumcheckRoundPoly.Post env t claim eq regs m r' m'

theorem postS {env : Env} {t : Model.TState} {claim : E} {eq : Option E} {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} :
    PostS env t claim eq regs m r' m' ↔ SumcheckRoundPoly.Post env t claim eq regs m r' m' := by unfold PostS; rfl

/-- What the run gives: `PostK` (the sponge `SpongeT`, `OkVec`) and the functional postcondition. -/
def PostKW (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ PostS env t claim eq regs m r' m'

/-- The header at `sp` (`top - 176`) a vector of `poly`: its buffer holds the coefficients, its length theirs, its
    buffer allocated since the entry unless it has no capacity. -/
def PolyAt (env : Env) (m M : MachineState) (top : Word) (poly : List E) : Prop :=
  EListAt M (M.getMem (top + 18446744073709551448#64)) (poly.map Model.limbs) ∧
    poly.length = (M.getMem (top + 18446744073709551456#64)).toNat ∧
    (M.getMem (top + 18446744073709551440#64) = 0#64 ∨
      (env.next m).toNat ≤ (M.getMem (top + 18446744073709551448#64)).toNat)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`PolyAt` across a call** from `sp` whose `out` misses the header and lies at or above `NEXT`: the header in the
    frame, the buffer allocated (`VecT`) or empty. -/
theorem polyAt_call {env : Env} {m M X : MachineState} {top : Word} {poly : List E} {out : Word → Prop}
    (hP : PolyAt env m M top poly) (hV : VecT env M (top + 18446744073709551440#64) 16)
    (hf : env.Frame (top + 18446744073709551440#64) out M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hout : ∀ b, out b → (env.next M).toNat ≤ b.toNat ∧ (b.toNat < top.toNat - 176 ∨ top.toNat - 152 ≤ b.toNat)) :
    PolyAt env m X top poly := by
  have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have hk : Keeps M X (top + 18446744073709551440#64) 24 :=
    Env.Frame.keeps_above hf (by omega) (Nat.le_refl _) fun b hb h => by
      have := hout b h; unfold InRange at hb; omega
  have g : ∀ c : Nat, c + 8 ≤ 24 → X.getMem (top + 18446744073709551440#64 + BitVec.ofNat 64 c) =
      M.getMem (top + 18446744073709551440#64 + BitVec.ofNat 64 c) := fun c hc =>
    keeps_get hk (by omega) (by omega)
  have e8 : top + 18446744073709551448#64 = top + 18446744073709551440#64 + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : top + 18446744073709551456#64 = top + 18446744073709551440#64 + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc]; rfl
  have e0 : top + 18446744073709551440#64 = top + 18446744073709551440#64 + BitVec.ofNat 64 0 := by simp
  obtain ⟨he, hl, hc⟩ := hP
  obtain ⟨hb, -, hle⟩ := hdrV_sp hV
  refine ⟨?_, ?_, ?_⟩
  · rw [e8, g 8 (by decide), ← e8]
    rcases hb with h0 | ⟨-, hlv, -⟩
    · have : poly = [] := List.eq_nil_of_length_eq_zero (by rw [hl]; omega)
      subst this
      exact ⟨by have := he.1; simpa using this, fun k hk => absurd hk (by simp)⟩
    · refine he.keep (Env.Frame.keeps_live hf hnx ?_ fun b hb h => ?_)
      · unfold Env.Live at hlv ⊢; simp only [List.length_map, Layouts.E.byteSize]; omega
      · have := hout b h; unfold InRange at hb; unfold Env.Live at hlv
        simp only [List.length_map, Layouts.E.byteSize] at hb; omega
  · rw [e16, g 16 (by decide), ← e16]; exact hl
  · rw [e8, g 8 (by decide), ← e8, e0, g 0 (by decide), ← e0]; exact hc

/-- **The transcript across the three stores into the slot**, apart from it and its proof, in a caller's frame. -/
theorem tr_slot {env : Env} {M : MachineState} {top a s : Word} {t : Model.TState} {v0 v1 v2 : Word}
    (hT : TranscriptAt env M a t) (hs : InFrame top s 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hta : Apart s 24 a Layouts.Transcript.byteSize)
    (hpa : Apart s 24 (proofAddr M a) Layouts.Proof.byteSize) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) :
    TranscriptAt env (((M.setMem s v0).setMem (s + 8#64) v1).setMem (s + 16#64) v2) a t := by
  have hlay := env.layout
  have h8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by have := hs.2; omega)
  have h16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by have := hs.2; omega)
  have hs1 := hs.1
  unfold Apart at hta hpa
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hta hpa ha ⊢
  have nn : ∀ c : Word, s.toNat ≤ c.toNat → c ≠ env.nextAddr := fun c hc h => by rw [h] at hc; omega
  have hnn : ∀ (N : MachineState) (c v : Word), s.toNat ≤ c.toNat → env.next (N.setMem c v) = env.next N :=
    fun N c v hc => Tactic.next_setMem (nn c hc)
  have hk : ∀ (c : Word) (b : Word) (n : Nat) (N : MachineState) (v : Word), s.toNat ≤ c.toNat →
      c.toNat < s.toNat + 24 → (s.toNat + 24 ≤ b.toNat ∨ b.toNat + n ≤ s.toNat) → Keeps N (N.setMem c v) b n :=
    fun c b n N v h1 h2 h3 => Keeps.setMem fun h => by unfold InRange at h; omega
  refine hT.keep (by simpa using ha) ?_ ?_ ⟨?_, fun b hb => ?_⟩
  · exact (hk s a 360 M v0 (Nat.le_refl _) (by omega) (by omega)).trans
      ((hk _ a 360 _ v1 (by omega) (by omega) (by omega)).trans (hk _ a 360 _ v2 (by omega) (by omega) (by omega)))
  · exact (hk s _ 48 M v0 (Nat.le_refl _) (by omega) (by unfold proofAddr at hpa; omega)).trans
      ((hk _ _ 48 _ v1 (by omega) (by omega) (by unfold proofAddr at hpa; omega)).trans
        (hk _ _ 48 _ v2 (by omega) (by omega) (by unfold proofAddr at hpa; omega)))
  · rw [hnn _ _ _ (by omega), hnn _ _ _ (by omega), hnn _ _ _ (Nat.le_refl _)]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- The slot's tag `-1` after the three stores of an `Err` return: `Post`'s `none` branch. -/
theorem err_post {env : Env} {t : Model.TState} {claim : E} {eq : Option E} {regs r' : Reg → Word}
    {m M : MachineState} {v0 v1 v2 : Word} (hrun : R0 t claim eq regs = none) (h0 : v0 = 18446744073709551615#64)
    (hs : (regs .x10).toNat + 24 < 2 ^ 64) :
    PostS env t claim eq regs m r'
      (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2) := by
  dsimp only [R0] at hrun
  rw [postS, SumcheckRoundPoly.Post, hrun]
  simp only [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, BitVec.add_zero]
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
    MachineState.getMem_setMem_eq, h0]

set_option hygiene false in
/-- The goals left by a return after `Err` stored into the slot: `SumcheckRoundPolyT`'s `err_close`, and the
    functional postcondition by `err_post`. -/
local macro "err_closeW" : tactic => `(tactic| (
  have hlS := hwS.lt
  have hlT := hC.tT.2.1.lt
  have o : ∀ k : Nat, k < 24 → NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) :=
    fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by
      simp only [Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega⟩
  have n : ∀ k : Nat, k < 24 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
  have o0 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10) :=
    Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
  have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  first
  | exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  | exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.1
  | exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.2
  | exact fun h => absurd h10 h
  | exact fun h => absurd rfl h
  | exact err_post hrun h10 (by omega)
  | exact err_post hrun rfl (by omega)))

set_option rv_sym.heap true in
/-- `Err` into the slot from `next_scalars`' result (instruction 132), the return, where the run fails. -/
theorem err132W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hrun : R0 t claim eq regs = none) :
    ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h10, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals err_closeW

set_option rv_sym.heap true in
/-- `Err` into the slot from `next_scalar`'s result (instruction 74), the return, where the run fails. -/
theorem err74W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hrun : R0 t claim eq regs = none) :
    ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals err_closeW

set_option rv_sym.heap true in
/-- `Err` into the slot from `grind_check`'s result (instruction 128), the return, where the run fails. -/
theorem err128W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hrun : R0 t claim eq regs = none) :
    ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h10, hB⟩
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals err_closeW

/-- **The `Ok` return's functional postcondition**: the header at `sp` (a vector of `poly`) copied into the slot,
    the transcript at `t3` kept by the three stores. -/
theorem ok_post {env : Env} {t t3 : Model.TState} {claim : E} {eq : Option E} {poly : List E} {ret top : Word}
    {regs r' : Reg → Word} {m M : MachineState} (hrun : R0 t claim eq regs = some (poly, t3))
    (hC : Ctx env top regs m) (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m)
    (h2 : regs .x2 = top) (hB : BaseM env ret top regs m M) (hV : VecT env M (top + 18446744073709551440#64) 16)
    (hT : TranscriptAt env M (regs .x11) t3) (hP : PolyAt env m M top poly)
    (hlim : env.stackLimit.toNat ≤ top.toNat) :
    PostS env t claim eq regs m r'
      (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551440#64))).setMem (regs .x10 + 8#64)
        (M.getMem (top + 18446744073709551448#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709551456#64))) := by
  dsimp only [R0] at hrun
  rw [postS, SumcheckRoundPoly.Post, hrun]
  obtain ⟨hb, hcV, hlV⟩ := hdrV_sp hV
  obtain ⟨he, hl, hfr⟩ := hP
  obtain ⟨hTf, hSf, -, hta, hpa⟩ := hS
  rw [h2] at hTf hSf
  have hnx := hB.1.1.2.1
  have hq : proofAddr M (regs .x11) = proofAddr m (regs .x11) := hB.2.2.2
  rw [← hq] at hpa
  exact ⟨Whir.RingCoefficientsW.post_of hC.wS hC.oS hlim hb hcV hlV hfr hnx he hl,
    tr_slot hT hSf hlim hnx hta hpa hTf.2⟩

set_option rv_sym.heap true in
/-- `Ok` of the vector at `sp` into the slot (instruction 136), the return, where the run gives `poly` and `t3`. -/
theorem ok136W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {claim : E} {eq : Option E}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t claim eq) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧ VecT env M (top + 18446744073709551440#64) 16) ∧
      (∃ poly t3, R0 t claim eq regs = some (poly, t3) ∧ TranscriptAt env M (regs .x11) t3 ∧
        PolyAt env m M top poly) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV⟩, poly, t3, hrun, hT, hP⟩
  have hX : True → ∀ r', PostS env t claim eq regs m r'
      (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551440#64))).setMem (regs .x10 + 8#64)
        (M.getMem (top + 18446744073709551448#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709551456#64))) := fun _ _ =>
    ok_post hrun hC hS h2 hB hV hT hP (by omega)
  clear hrun hT hP hS
  obtain ⟨hb, hcV, hlV⟩ := hdrV_sp hV
  clear hV
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have o : ∀ k : Nat, k < 24 →
        NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by
        simp only [Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 24 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10) :=
      Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.1
  · exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.2
  · exact fun _ => NextScalarsT.vecT_stores hwS haS hb hcV hlV
  · exact hX trivial _

end Rv64mc.Proof.Transcript.SumcheckRoundPolyW
