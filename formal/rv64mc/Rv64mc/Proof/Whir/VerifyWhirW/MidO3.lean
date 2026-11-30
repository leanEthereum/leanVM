/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidO3

  At level `0`, the query's lanes in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 432 to 471), the twins of `VerifyWhirB.lo_okB`, `hs_okB`, `rs_okB` and `cp_okB`: from `A3F` to
  `LLF` through `L1F`, `L1bF` and `L2F`. The query's values (`LZ`) ride along, kept by every call and store
  (`lz_keep`: the calls write below their stack pointer or above `NEXT`, the stores hit neither the words at or
  above `top` nor the five spilled words); the copy starts with an empty buffer and the row's words at its slice.

  ## Main results

  * `sp_le_spill`, `lz_of_a3`, `lz_row`
  * `lo_okF`, `hs_okF`, `rs_okF`, `cp_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidO

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirB (A3B L1B L1bB L2B LLB LEB A5B RB kJ loN leafN rb_it glen_it xb_fit LOf FOf AlW
  leaf_le leaf_pos folds_le xl_get shl4 cap_ok RsW)
open Rv64mc.Proof.Whir.VerifyWhirT (QW IT QD it_call it_st)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq])

/-- The five spilled words lie above the stack pointer. -/
theorem sp_le_spill {top c : Word} (ht : 704 ≤ top.toNat)
    (hc : c = 18446744073709551208#64 ∨ c = 18446744073709551192#64 ∨ c = 18446744073709551184#64 ∨
      c = 18446744073709551176#64 ∨ c = 18446744073709551144#64) :
    (top + 18446744073709550912#64).toNat ≤ (top + c).toNat := by
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    (rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)

/-- **`A3F`'s values as `LZ`.** -/
theorem lz_of_a3 {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {fp : Word} {N0 lv j nw : Nat}
    {wp : Word} {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust}
    {basis : List E → Option E} {R : Reg → Word} {X : MachineState}
    (h : A3F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X) :
    ∃ ws, LZ env top regs lv j nw wp X0 G cfg basis ws R X := by
  obtain ⟨-, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b, nev,
    ⟨hQV, hnw, hArr, hRun, hbOf, hHi⟩, s128, s118, h24, h21, s110, s108, hnev, se8, h8⟩ := h
  exact ⟨words.getD j [], c, b, (qwOf lam qs).getD j 0,
    Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0), qs.getD j 0,
    ⟨s, rate, rest', al, rs, sub, nb, nr, high, op, ov, qs, lam, words, nev, hQV, hnw, hArr, hRun, hbOf, hHi, rfl,
      rfl, rfl, hnev, rfl⟩, ⟨s128, s118, s110, s108⟩, se8, h24, h21, h8⟩

set_option rv_sym.heap true in
/-- **The allocation with values** (steps 432 to 447): `lo_okB`, the values kept by `alloc`. -/
theorem lo_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 704 + needA ≤ need) (hnH : 704 + needH ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust}
    {basis : List E → Option E}
    (hok : ∀ R X, L1F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 896, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A3F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, X⟩ := by
  intro R X hA3
  obtain ⟨ws, hLZ⟩ := lz_of_a3 hA3
  obtain ⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI⟩, hRB, hg, hVF, hRW, hGL⟩, -⟩ := hA3
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have ha8 : X.getMem (top + 18446744073709551080#64) = 9223372036854775800#64 := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]
    exact hD.2.2.2.2.2.2.2.1.lv.w.2.2.2.2.2.2.2.2.2.2.2.2
  have hb0 : (env.next X).toNat + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1)) ≤
      env.heapEnd.toNat := xb_fit hRB.2.2
  have hW0 := hRW.2 j hjw
  have hWle : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat ≤ 128 :=
    hW0 ▸ leaf_le (folds_le _ lv (xl_get hRB.1).2.2.1).2
  have hR := And.intro h2 (And.intro h23 ha8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro hRB (And.intro hg (And.intro hVF (And.intro hRW (And.intro hGL
    hLZ)))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 hRB hg hVF hRW hGL hLZ
  rv_symT hp stop [896] with [hL, hlim] using [hal, hhe]
  · intro _ _ _ _ _ _; exfalso; rw [ha8] at hc; exact hc (cap_ok _ hWle)
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, hRB, hg, hVF, hRW, hGL, hLZ⟩ := hX.down
    have hlay := env.layout
    have e4 := shl4 _ hWle
  · exfalso
    have h0 := congrArg BitVec.toNat hc
    rw [e4, show (0#64 : Word).toNat = 0 from rfl, hW0] at h0
    exact absurd (by omega : leafN lv (FOf (LOf regs) lv) = 0) (Nat.pos_iff_ne_zero.1 leaf_pos)
  · rw [e4]; omega
  · unfold Runtime.AllocB.allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [e4, hW0]
    unfold loN at hb0
    generalize leafN lv (FOf (LOf regs) lv) = W at hb0 ⊢
    generalize kJ regs m lv (j + 1) = K at hb0
    omega
  · intro _ _ _ _ _ _; exfalso
    have := hret2_16
    rw [hc, show (0#64 : Word).toNat = 0 from rfl] at this
    have := hW.next_ge
    omega
  · have := hI.2.2.1
    have I1 := it_call hI hO0 hlim hret2_14 hret2_20 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha)
    have hb2 := hret2_19
    unfold Runtime.AllocB.allocBudget at hb2
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb2
    rw [e4, hW0] at hb2
    have R1 := rb_it (k' := loN (leafN lv (FOf (LOf regs) lv)) - (16 * leafN lv (FOf (LOf regs) lv) + 7) +
      kJ regs m lv (j + 1)) hRB hD hI I1 hret2_14.1 (by
        show _ ≤ _ + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1))
        unfold loN
        generalize leafN lv (FOf (LOf regs) lv) = W at hb2 ⊢
        generalize kJ regs m lv (j + 1) = K
        omega)
    have gr : Ground m2 (regs .x10) false := by
      unfold Ground at hg ⊢
      rw [keep2_1 _ (Tactic.le_of_toNat (by tn))]
      exact hg
    refine hok _ _ ⟨⟨⟨rfl, h9, h18, h27, h25, rfl, h26, h22, hjw, hjg, hD, I1, ?_, .inr ⟨rfl, ?_, ?_, ?_⟩⟩,
      R1, gr, hVF, hRW, glen_it hGL hI I1⟩, ws, lz_keep hLZ (fun a ha => keep2_1 a (Tactic.le_of_toNat (by tn)))
      (fun c hc => keep2_1 _ (Tactic.le_of_toNat (sp_le_spill (by omega) hc)))
      rfl rfl rfl⟩
    all_goals simp only [Tactic.rf]
    all_goals omega

set_option rv_sym.heap true in
/-- **The header with values** (steps 448 to 453): `hs_okB`, the values kept by four stores into the slot and
    `sp + 0x8`. -/
theorem hs_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, L1bF env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 908, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L1F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 896, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hcase⟩, hRB, hg, hVF, hRW, hGL⟩,
    ws, hLZ⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := h2
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have h704 : 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro h63 (And.intro hcase (And.intro hRB (And.intro hg
    (And.intro hVF (And.intro hRW (And.intro hGL hLZ))))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 h63 hcase hRB hg hVF hRW hGL hLZ
  rv_symT hp stop [908] with [hlim]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, h63, hcase, hRB, hg, hVF, hRW, hGL, hLZ⟩ := hX.down
  have hlay := env.layout
  have I1 := it_st (c := 18446744073709551400#64) (v := R .x11) hI hO0 hlim (by decide) (by decide)
  have I2 := it_st (c := 18446744073709550920#64) (v := R .x10) I1 hO0 hlim (by decide) (by decide)
  have I3 := it_st (c := 18446744073709551408#64) (v := R .x10) I2 hO0 hlim (by decide) (by decide)
  have I4 := it_st (c := 18446744073709551416#64) (v := 0#64) I3 hO0 hlim (by decide) (by decide)
  gen_mem
  rw [hXe] at I4
  have hnx : env.next X = env.next M := by
    rw [← hXe]
    repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
  have R4 := rb_it hRB hD hI I4 (by rw [hnx]) (by rw [hnx])
  have hhi : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a := fun a ha => by
    rw [← hXe]
    simp (disch := first | decide | assumption) only [VerifyWhirB.get_slot_hi]
  have gr : Ground X (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [hhi _ htr]
    exact hg
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 X
  simp only [BitVec.reduceAdd] at cX pX lX
  have ec : X.getMem (top + 18446744073709551400#64) = R .x11 := by rw [← hXe]; rd
  have ep : X.getMem (top + 18446744073709551408#64) = R .x10 := by rw [← hXe]; rd
  have el : X.getMem (top + 18446744073709551416#64) = 0#64 := by rw [← hXe]; rd
  have h11 : R .x11 = R .x23 := by
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    · exact h1
  refine hok _ _ ⟨⟨⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, I4, h63, ?_, by rw [cX, ec, h11]; rfl,
    by rw [lX, el], ?_⟩, rfl, rfl⟩, R4, gr, hVF, hRW, glen_it hGL hI I4⟩, ws, lz_keep hLZ hhi
    (fun c hc => by rw [← hXe]; rcases hc with rfl | rfl | rfl | rfl | rfl <;> rd) rfl rfl rfl⟩
  · refine VerifyWhirT.hdr_vecT hlim hW.top_le (by tn) (by tn) (by tn) ?_ (by rw [cX, ec, h11]; omega)
      (by rw [cX, lX, el]; simp)
    rw [cX, pX, ec, ep]
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, hlo, hhi, hal⟩
    · exact .inl (by rw [h1]; rfl)
    · refine .inr ⟨by have := hW.next_ge; have := hI.2.1; omega, ?_, hal⟩
      unfold Env.Live; rw [hnx, h1]; have := hI.2.2.1; omega
  · rw [cX, pX, ec, ep]
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, hlo, -⟩
    · exact .inl h1
    · exact .inr hlo

set_option rv_sym.heap true in
/-- **`reserve(len)` with values** (steps 454, 455): `rs_okB`, the values kept by `reserve`, which writes the
    header's two words. -/
theorem rs_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 704 + needR ≤ need) (hres : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust}
    {basis : List E → Option E}
    (hok : ∀ R X, L2F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 912, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L1bF env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 908, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩, h10,
    h11⟩, hRB, hg, hVF, hRW, hGL⟩, ws, hLZ⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hb0 : (env.next X).toNat + (loN (leafN lv (FOf (LOf regs) lv)) - (16 * leafN lv (FOf (LOf regs) lv) + 7) +
      kJ regs m lv (j + 1)) ≤ env.heapEnd.toNat := xb_fit hRB.2.2
  have hW0 := hRW.2 j hjw
  have hWle : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat ≤ 128 :=
    hW0 ▸ leaf_le (folds_le _ lv (xl_get hRB.1).2.2.1).2
  have hR := And.intro h2 (And.intro h10 h11)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro h63 (And.intro hcap (And.intro hlen (And.intro hfr
    (And.intro hRB (And.intro hg (And.intro hVF (And.intro hRW (And.intro hGL hLZ))))))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 h63 hcap hlen hfr hRB hg hVF hRW hGL hLZ
  rv_symT hp stop [912] with [hL, hlim] using [hres]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, h63, hcap, hlen, hfr, hRB, hg, hVF, hRW, hGL, hLZ⟩ :=
      hX.down
    have hlay := env.layout
    have hl0 : (vecLen X (top + 18446744073709551400#64)).toNat = 0 := by rw [hlen]; rfl
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV.2.2
  · obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 X
    simp only [BitVec.reduceAdd] at cX lX
    rw [← cX, ← lX, hl0, hcap, h23]
    omega
  · unfold Runtime.ReserveB.reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hcap, hl0, h23, hW0]
    unfold loN at hb0
    generalize leafN lv (FOf (LOf regs) lv) = W at hb0 ⊢
    generalize kJ regs m lv (j + 1) = K at hb0
    omega
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have I1 : IT env ret top regs m X0 m1 := it_call hI hO0 hlim hret1_14 hret1_27 hret1_15 (fun a ha => .inl (by
    simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
      Runtime.GrowOne.rvPtrAt_eq] at ha
    rcases ha with rfl | rfl
    · rw [e400]; unfold QW; omega
    · rw [BitVec.toNat_add, e400]; simp only [BitVec.toNat_ofNat]; unfold QW; omega)) keep1_1
  have hb1 := hret1_26
  unfold Runtime.ReserveB.reserveBudget at hb1
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb1
  rw [hcap, hl0, h23, hW0] at hb1
  have R1 := rb_it (k' := kJ regs m lv (j + 1)) hRB hD hI I1 hret1_14.1 (by
    unfold loN
    generalize leafN lv (FOf (LOf regs) lv) = W at hb1 ⊢
    generalize kJ regs m lv (j + 1) = K
    omega)
  -- the words `reserve` keeps: those not its header's capacity and pointer (`[top - 216, top - 200)`)
  have kp : ∀ a : Word, (top + 18446744073709550912#64).toNat ≤ a.toNat →
      (a.toNat < top.toNat - 216 ∨ top.toNat - 200 ≤ a.toNat) → m1.getMem a = X.getMem a := fun a h1 h2 => by
    refine keep1_1 _ (Tactic.le_of_toNat h1) fun ho => ?_
    simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
      Runtime.GrowOne.rvPtrAt_eq] at ho
    rcases ho with h | h
    · have := congrArg BitVec.toNat h; rw [e400] at this; omega
    · have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, e400] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hhi : ∀ a : Word, top.toNat ≤ a.toNat → m1.getMem a = X.getMem a := fun a ha =>
    kp a (by tn) (.inr (by omega))
  have gr : Ground m1 (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [hhi _ htr]
    exact hg
  obtain ⟨c1, p1⟩ := hret1_17 (by rw [hcap, hlen]; simp)
  refine hok _ _ ⟨⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, I1, h63,
    ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩, c1.trans hcap, hret1_16.trans hlen,
    by rw [c1, p1]; exact hfr⟩, R1, gr, hVF, hRW, glen_it hGL hI I1⟩, ws, lz_keep hLZ hhi
    (fun c hc => kp _ (sp_le_spill (by omega) hc) (by
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        (left; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))) rfl rfl rfl⟩

/-- **The row `ws` of `LZ`**: its words at the slice's pointer at the query's start, its length the slice's. -/
theorem lz_row {env : Env} {top : Word} {regs : Reg → Word} {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E} {ws : List Word}
    {R : Reg → Word} {M : MachineState} (h : LZ env top regs lv j nw wp X0 G cfg basis ws R M) (hj : j < nw) :
    WordsAt X0 (X0.getMem (wp + BitVec.ofNat 64 (16 * j))) ws ∧
      X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) = BitVec.ofNat 64 ws.length := by
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, words, -, -, hnw, hArr, -, -, -, hws, -⟩, -⟩ := h
  have hjw : j < words.length := hnw ▸ hj
  have hs := hArr j hjw
  unfold Merkle.SliceWordsAt at hs
  simp only [Layouts.SliceE.ptr, Layouts.SliceE.len, BitVec.add_zero] at hs
  rw [List.getD_eq_getElem _ _ hjw] at hws
  rw [← hws]
  exact hs

set_option rv_sym.heap true in
/-- **The copy's setup with values** (steps 456 to 471): `cp_okB`, the correction's second limb spilled at
    `sp + 0xb0`, the query's word in `x11`, the buffer empty. -/
theorem cp_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hlp : ∀ R X, LLF env ret top regs m fp N0 lv j nw wp X0 G cfg basis
      (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 944, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L2F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 912, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩, hRB, hg, hVF,
    hRW, hGL⟩, ws, hLZ⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hW0 := hRW.2 j hjw
  obtain ⟨hwsX0, hwl⟩ := lz_row hLZ hjw
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pV lV
  have hl0 : M.getMem (top + 18446744073709551416#64) = 0#64 := lV ▸ hlen
  have hR := And.intro h2 (And.intro h25 (And.intro h23 hl0))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have h704 : 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h63 (And.intro hV (And.intro hcap (And.intro hlen (And.intro hfr (And.intro hRB
    (And.intro hg (And.intro hVF (And.intro hRW (And.intro hGL hLZ)))))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h63 hV hcap hlen hfr hRB hg hVF hRW hGL hLZ
  rv_symT hp stop [944, 990] with [hlim]
  · exfalso
    have h0 := congrArg BitVec.toNat hc
    rw [hW0, show (0#64 : Word).toNat = 0 from rfl] at h0
    exact absurd h0 (Nat.pos_iff_ne_zero.1 leaf_pos)
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, h63, hV, hcap, hlen, hfr, hRB, hg, hVF, hRW, hGL, hLZ⟩ := hX.down
  have hlay := env.layout
  have I1 := it_st (c := 18446744073709551088#64) (v := R .x8) hI hO0 hlim (by decide) (by decide)
  have k0 : ∀ c : Word, (c = 18446744073709551400#64 ∨ c = 18446744073709551408#64 ∨
      c = 18446744073709551416#64) →
      (M.setMem (top + 18446744073709551088#64) (R .x8)).getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl) <;> rd
  have hn1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709551088#64) (R .x8))).toNat := by
    rw [Env.next_setMem_stack (by tn)]
  have hV1 := VerifyWhirT.vecT_of3 hV hn1 (k0 _ (.inl rfl)) (k0 _ (.inr (.inl rfl))) (k0 _ (.inr (.inr rfl)))
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  obtain ⟨-, -, cM1, pM1, lM1⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64
    (M.setMem (top + 18446744073709551088#64) (R .x8))
  simp only [BitVec.reduceAdd] at cM pM lM cM1 pM1 lM1
  have ec : vecCap (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
      vecCap M (top + 18446744073709551400#64) := by rw [cM1, cM, k0 _ (.inl rfl)]
  have ep : vecPtr (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
      vecPtr M (top + 18446744073709551400#64) := by rw [pM1, pM, k0 _ (.inr (.inl rfl))]
  have el : vecLen (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
      vecLen M (top + 18446744073709551400#64) := by rw [lM1, lM, k0 _ (.inr (.inr rfl))]
  have R1 := rb_it hRB hD hI I1 (by rw [Env.next_setMem_stack (by tn)]) (by rw [Env.next_setMem_stack (by tn)])
  have hhi : ∀ a : Word, top.toNat ≤ a.toNat →
      (M.setMem (top + 18446744073709551088#64) (R .x8)).getMem a = M.getMem a := fun a ha =>
    VerifyWhirB.get_slot_hi (by decide) h704 ha
  have gr : Ground (M.setMem (top + 18446744073709551088#64) (R .x8)) (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [hhi _ htr]
    exact hg
  obtain ⟨-, -, -, -, -, -, ⟨-, w2⟩, -⟩ := id hD
  have hn0 : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat ≠ 0 := fun h =>
    hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  obtain ⟨-, hrw, hra⟩ := (w2 j hjw).resolve_left hn0
  have hrl := hrw.lt
  have hr0 : 0x10000000 ≤ (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat := by
    have := hW.nextAddr_ge; unfold InWin at hrw; omega
  rw [h23] at h63 hcap
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := id hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq, hcap] at hb
  obtain ⟨-, hbl, -⟩ := hb.resolve_left hn0
  unfold Env.Live at hbl
  rw [pM] at hbl
  have s3 : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) <<< 3).toNat =
      8 * (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hwlen : ws.length = (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat := by
    rw [hwl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwsX0.1; omega)]
  refine hlp _ _ ⟨⟨⟨rfl, h9, h18, h27, h26, h22, h26, rfl, ?_, rfl, ?_, ?_, Nat.pos_of_ne_zero hn0, Nat.le_refl _,
    hrw, hra, hjw, hjg, hD, I1, h63, hV1, by rw [ec]; exact hcap, by rw [el]; exact hlen,
    by rw [ec, ep]; exact hfr⟩, R1, gr, hVF, hRW, glen_it hGL hI I1⟩, ws,
    lz_keep hLZ hhi (fun c hc => by rcases hc with rfl | rfl | rfl | rfl | rfl <;> rd) rfl rfl rfl, by rd; rfl, rfl,
    hwsX0, hwlen, ?_⟩
  · show _ = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)
    rw [hl0]; exact VerifyWhirT.cnt_eq _ hc h63
  · show (X0.getMem (wp + BitVec.ofNat 64 (16 * j)) + 18446744073709551608#64 +
      X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) <<< 3).toNat + 8 = _
    rw [BitVec.toNat_add, BitVec.toNat_add, s3, BitVec.toNat_ofNat]; omega
  · show (M.getMem (top + 18446744073709551408#64) + M.getMem (top + 18446744073709551416#64) <<< 4 +
      8#64).toNat + _ = _
    simp only [Tactic.rf]
    rw [ep, pM, hl0, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    have := hI.1.1.1.2.1
    omega
  · simp only [Tactic.rf, Nat.sub_self]; exact Runtime.EBufW.nil (BitVec.isLt _)

end Rv64mc.Proof.Whir.VerifyWhirW
