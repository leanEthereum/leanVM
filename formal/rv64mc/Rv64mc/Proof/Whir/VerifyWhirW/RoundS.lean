/-
  Rv64mc.Proof.Whir.VerifyWhirW.RoundS

  The round's scalars in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template steps 138
  to 163), the twin of `VerifyWhirB.gc_okB`: from `NInvF` to `SInvF`, the two `Err` exits to `XF`. `next_scalars`'
  `Err` (step 877) returns its payload, apart from `Ok`'s niche by `NInvF`; the table's four elements are loaded;
  `grind_check(7)` (`GrindCheck.spec`) fails exactly where the mirror's does, so its `Err` (step 670) ends a failing
  run, and its `Ok` leaves the transcript at the mirror's state, the run `afterGc`'s.

  ## Main definitions

  * `GcS`, `GcQ`, `GcF`

  ## Main results

  * `gcF_of`, `gcS_of`, `gcQ_read`, `slot_live`, `tbl_get`, `gc_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.RoundN
import Rv64mc.Proof.Whir.VerifyWhirB.RoundS
import Rv64mc.Spec.Transcript.GrindCheck

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirT (NInv SInv SM BaseM base_call fr_store sm_call sm_store ld_goals)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## `grind_check`'s functional form -/

/-- `grind_check`'s functional precondition, sealed for the executor. -/
@[irreducible] def GcS (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  GrindCheck.Pre env t regs m

/-- `grind_check`'s functional postcondition, sealed for the executor. -/
@[irreducible] def GcQ (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  GrindCheck.Post env t regs m r' m'

/-- **`grind_check` with no abort and its values**: `GcW` with the functional contract. -/
def GcF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (fun regs m => Transcript.GrindCheckB.PreBP env regs m ∧ GcS env t regs m)
    (fun regs m r' m' => (Transcript.GrindCheckB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0) ∧ GcQ env t regs m r' m') GrindCheck.Out

theorem gcF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : GcW env p i need)
    (hs : GrindCheck.spec env p i need) : GcF env p i need := by
  intro t; unfold GcS GcQ; exact hB.of_holds (hs t)

theorem gcS_of {env : Env} {t : Model.TState} {regs : Reg → Word} {m : MachineState}
    (h : GrindCheck.Pre env t regs m) : GcS env t regs m := by
  unfold GcS; exact h

/-- **`grind_check(7)`'s postcondition read**: where it returns `Ok`'s niche the mirror returns, at a state the
    transcript holds; elsewhere the mirror fails. -/
theorem gcQ_read {env : Env} {t : Model.TState} {r : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} {T : Word} (h : GcQ env t r m r' m') (h10 : r .x10 = T) (h11 : r .x11 = 7#64) :
    (r' .x10 ≠ 18446744073709551615#64 → (Model.TM.grindCheck 7).run t = none) ∧
      (r' .x10 = 18446744073709551615#64 → ∃ t', (Model.TM.grindCheck 7).run t = some ((), t') ∧
        TranscriptAt env m' T t') := by
  unfold GcQ GrindCheck.Post at h
  rw [h10, h11, show (7#64 : Word).toNat = 7 from rfl] at h
  refine ⟨fun hne => ?_, fun he => ?_⟩
  · rcases hr : (Model.TM.grindCheck 7).run t with _ | ⟨⟨⟩, t'⟩
    · rfl
    · rw [hr] at h; exact absurd h.1 hne
  · rcases hr : (Model.TM.grindCheck 7).run t with _ | ⟨⟨⟩, t'⟩
    · rw [hr] at h; exact absurd he h
    · rw [hr] at h; exact ⟨t', rfl, h.2⟩

/-- **The table's buffer is live**: `next_scalars(4)`'s `Ok` vector of four elements. -/
theorem slot_live {env : Env} {M : MachineState} {top : Word} (hV : VecT env M (nsTag top) 16)
    (h4 : (M.getMem (nsLen top)).toNat = 4) : (M.getMem (nsPtr top)).toNat + 64 ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hle⟩ := hV
  obtain ⟨c1, c2, c3, -, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  simp only [BitVec.reduceAdd] at c2 c5
  rw [c1, c2] at hb
  rw [c3, c5] at hle
  simp only [nsLen] at h4
  rcases hb with h0 | ⟨-, hl, -⟩
  · omega
  · unfold Env.Live at hl; simp only [nsPtr]; omega

/-- **The table's eight words** read from a memory keeping its `64` bytes: its four elements' limbs. -/
theorem tbl_get {M X : MachineState} {a : Word} {tbl : List E} (hel : EListAt M a (tbl.map Model.limbs))
    (hlen : tbl.length = 4)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 64 → X.getMem b = M.getMem b) :
    X.getMem a = (Model.limbs (tbl.getD 0 0)).1 ∧ X.getMem (a + 8#64) = (Model.limbs (tbl.getD 0 0)).2 ∧
      X.getMem (a + 16#64) = (Model.limbs (tbl.getD 1 0)).1 ∧
      X.getMem (a + 24#64) = (Model.limbs (tbl.getD 1 0)).2 ∧
      X.getMem (a + 32#64) = (Model.limbs (tbl.getD 2 0)).1 ∧
      X.getMem (a + 40#64) = (Model.limbs (tbl.getD 2 0)).2 ∧
      X.getMem (a + 48#64) = (Model.limbs (tbl.getD 3 0)).1 ∧
      X.getMem (a + 56#64) = (Model.limbs (tbl.getD 3 0)).2 := by
  have hX : EListAt X a (tbl.map Model.limbs) :=
    hel.keep fun b hb => hk b hb.1 (by
      have := hb.2; simp only [Layouts.E.byteSize, List.length_map, hlen] at this; omega)
  have g : ∀ k (hk : k < 4), X.getMem (a + BitVec.ofNat 64 (16 * k)) = (Model.limbs (tbl.getD k 0)).1 ∧
      X.getMem (a + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (tbl.getD k 0)).2 := fun k hk => by
    have e := hX.2 k (by simp [hlen, hk])
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat, Nat.add_zero] at e
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact e
  have g0 := g 0 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at g0
  exact ⟨g0.1, g0.2, (g 1 (by decide)).1, (g 1 (by decide)).2, (g 2 (by decide)).1, (g 2 (by decide)).2,
    (g 3 (by decide)).1, (g 3 (by decide)).2⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A word `a` that `grind_check` writes (`ha`) lies in the transcript. -/
local macro "gco" : tactic => `(tactic| (
  have o2' := o2
  simp only [Layouts.Transcript.byteSize] at o2'
  simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
    Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
  rcases ha with h | h
  · omega
  · rw [h, toNat_add_ofNat (by omega)]; omega))

-- One executor run (three branches past `grind_check`) and the functional continuation at its end.
set_option maxHeartbeats 380000 in
set_option rv_sym.heap true in
/-- **The round's scalars with values** (steps 138 to 163): `gc_okB` with the run: `next_scalars`' `Err` to the
    exit with its payload, the four scalars loaded, `grind_check(7)`, its `Err` to the exit, else `SInvF`. -/
theorem gc_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needP : Nat} (hnG : 704 + needG ≤ need) (hnP : 704 + needP ≤ need)
    (hgc : GcF env p L.grindCheck.idx needG) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv r : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, SInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, NInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 276, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩, h10, h14, h11, hV⟩, hRB, hg, h4, hGL⟩, s,
    rate, rest', c, al, rs, hRdF, h25, hc2, hErr, hOk, hrt⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hsp := hCB.sp
  have hP := PLift.up (And.intro hpre hsp)
  clear hpre hCB hsp
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  by_cases hz : M.getMem (nsTag top) = 18446744073709551615#64
  · -- `next_scalars`' `Err`: its payload to the exit
    obtain ⟨hGn, hPay⟩ := hErr hz
    subst hGn
    have hpay := hPay hz
    have h10' : R .x10 = 18446744073709551615#64 := h10.trans hz
    clear hz hErr hOk h10 h4 hV
    have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h10' (And.intro h14 h11))))
    rv_introT hR
    rv_symT hp stop [1250] with [hL, hlim]
    refine hexit _ _ ⟨rfl, hB, ?_⟩
    simp only [nsTag, BitVec.add_assoc, BitVec.reduceAdd] at hpay
    exact hpay
  obtain ⟨tbl, hlen, hel, tk, hGk, hTk⟩ := hOk hz
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h10 (And.intro h14 h11))))
  rv_introT hR
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h9 (And.intro hr
    (And.intro h18 (And.intro hlr (And.intro hV (And.intro hRB (And.intro hg (And.intro h4 hGL)))))))))))
  have hF := PLift.up (And.intro hRdF (And.intro h25 (And.intro hc2 (And.intro hz (And.intro hlen (And.intro hel
    (And.intro hGk (And.intro hTk hrt))))))))
  clear hLv hRd h27 h9 hr h18 hlr hV hRB hg h4 hGL hRdF h25 hc2 hErr hOk hz hlen hel hGk hTk hrt
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have hgc' := hgc tk
  rv_symT hp stop [1250, 328] with [hL, hlim] using [hgc', hpb]
  all_goals
    obtain ⟨hLv, hRd, h27, h9, hr, h18, hlr, hV, hRB, hg, h4, hGL⟩ := hX.down
    have hB := hLv.base
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact absurd hc hF.down.2.2.2.1
  -- the length below four: dead by `NInvB`'s four elements
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1; rw [hc] at e; exact absurd e (by decide)
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1; rw [hc] at e; exact absurd e (by decide)
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1
    have : (M.getMem (top + 18446744073709551248#64)).toNat ≤ 2 := BitVec.le_def.1 hc
    omega
  · intro _ _ _ _ _ _; exfalso; have e := h4 hc_1; rw [hc] at e; exact absurd e (by decide)
  all_goals try have H := ld_goals hV hnM hW hc_1 hc_4 hc
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact H.2.2.2.2.1
  · exact H.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  all_goals
    have e3 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 416 ∨ top.toNat ≤ x.toNat →
        (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem (top + 18446744073709551200#64)
          (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)).getMem x = M.getMem x := fun x hx => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hS3 := sm_store ⟨hR_1, hR_2, hR_3, h27, h9, hr, h18, hlr, hRd, hLv⟩ hO0 hlim hnx
    have h704 : 704 ≤ top.toNat := by omega
    have hn3 : env.next (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem
        (top + 18446744073709551200#64) (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)) =
        env.next M := by
      repeat rw [Env.next_setMem_stack (by tn)]
    have hH3 : HeapKept env M (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem
        (top + 18446744073709551200#64) (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)) :=
      ⟨by rw [hn3], fun b hb => e3 b (.inl (by omega))⟩
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e3 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e3 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e3 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · exact hg
  · exact sp_base hS3.2.2.2.2.2.2.base hP.down.1 hre hnx (by omega) hP.down.2
  · -- `grind_check(7)`'s functional precondition: the transcript kept by the three spills
    have o2' := o2
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o3
    have hq3 := e3 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    refine gcS_of ?_
    unfold GrindCheck.Pre
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    refine ⟨hF.down.2.2.2.2.2.2.2.1.keep o2 (fun b hb => e3 b (.inr (le_trans htr hb.1))) (fun b hb => e3 b ?_) hH3,
      ⟨by tn, o2⟩, ?_, by decide⟩
    · unfold InRange at hb
      simp only [Layouts.Proof.byteSize, Layouts.Transcript.proof] at hb
      rcases o3 with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    · unfold ProofSafe proofAddr
      simp only [Layouts.Transcript.proof]
      rw [show (BitVec.ofNat 64 328 : Word) = 328#64 from rfl, hq3]
      rcases o3 with h | h
      · exact .inl (by unfold Env.Live; rw [hn3]; simp only [Layouts.Proof.byteSize]; omega)
      · exact .inr (by tn)
  all_goals
    have hT5 : TranscriptAtT env m5 (regs .x10) :=
      ⟨⟨hret5_16, hret5_17, hret5_18, hret5_19⟩, hret5_20, hret5_21, hret5_22, hret5_23, hret5_24⟩
    have hS := sm_call hS3 hO0 hlim htr hro hret5_14 hret5_33 hret5_15 (fun a ha => by gco) keep5_1 hT5 hret5_29
    obtain ⟨hRdF, h25, hc2, -, hlen, hel, hGk, -, hrt⟩ := hF.down
    have hQ := gcQ_read (T := regs .x10) hret5_32
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
    rw [afterNs_eq, bind_assoc] at hGk
  · -- `grind_check`'s `Err`: the run fails
    have hGn : G = none := hGk.trans (run_none (hQ.1 hc))
    subst hGn
    refine hexit _ _ ⟨rfl, hS.2.2.2.2.2.2.base, ?_⟩
    exact hc
  obtain ⟨t', hrun, hT'⟩ := hQ.2 hc
  obtain ⟨-, rd1⟩ := base_call hS3.2.2.2.2.2.2.base hlim htr hro hret5_14 hret5_33 hret5_15
    (fun a ha => .inr (.inl (by gco))) keep5_1 hT5 hret5_29
  have hF3 : env.Frame top Tactic.F M (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem
      (top + 18446744073709551200#64) (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)) := by
    repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
    all_goals tn
  have hRB3 := rb_frame hRB hLv.g.1 hF3 (fun _ h => h.elim) (Nat.le_of_eq (by rw [hn3])) h704
    fun a _ _ h3 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  -- the round's locals across the spills and the call
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.1.2.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hP.down.1.2.2.2.2.2.1
  have hhd : ∀ a : Word, top.toNat - 392 ≤ a.toNat →
      (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem (top + 18446744073709551200#64)
        (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)).getMem a = M.getMem a := fun a h1 => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have hRdF3 := rdF_keep hRdF hLv.aV hLv.rV hLv.g.1 hH3 h704
    (fun a h1 _ => hhd a ((Nat.sub_le_sub_left (by decide) _).trans h1))
    (fun y h1 _ => e3 y (.inr (by omega))) hR8 (e3 (top + 18446744073709551024#64) (.inl (by tn)))
  have hLv3 := hS3.2.2.2.2.2.2
  have hnM3 : (env.next (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem
      (top + 18446744073709551200#64) (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27))).toNat ≤
      env.heapEnd.toNat := by rw [hn3]; exact hnM
  have k5 := fun (a : Word) (h1 : top.toNat - 704 ≤ a.toNat) (h2 : a.toNat < top.toNat) => rd1 a h1 fun ha => by
    have hin : InRange (regs .x10) Layouts.Transcript.byteSize a := by gco
    unfold InRange at hin; omega
  have hRdF5 := rdF_keep hRdF3 hLv3.aV hLv3.rV hLv3.g.1
    (HeapKept.of_frame hret5_14 hnM3 fun b hb => by
      have hin : InRange (regs .x10) Layouts.Transcript.byteSize b := by have ha := hb; gco
      rw [hn3]; unfold InRange at hin; omega) h704
    (fun a h1 h2 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
      have hin : InRange (regs .x10) Layouts.Transcript.byteSize a := by gco
      unfold InRange at hin; omega)
    (fun y h1 h2 => rd1 y (by omega) fun ha => by
      have hin : InRange (regs .x10) Layouts.Transcript.byteSize y := by gco
      unfold InRange at hin; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at hin hrT; omega) hR8
    (k5 (top + 18446744073709551024#64) (by tn) (by tn))
  have hc25 : m5.getMem (c2Slot top) = (Model.limbs c).2 := by
    have e : (c2Slot top).toNat = top.toNat - 392 := by tn
    rw [rd1 _ (by rw [e]; omega) fun ha => by
      have hin : InRange (regs .x10) Layouts.Transcript.byteSize (c2Slot top) := by gco
      unfold InRange at hin; rw [e] at hin; omega, hhd _ (by rw [e])]
    exact hc2
  -- the table's four elements, loaded through the spills
  have hlen4 : tbl.length = 4 := by rw [← hlen]; exact h4 hc_1
  have hlv := slot_live (hV hc_1) (h4 hc_1)
  have T := tbl_get hel hlen4 fun b h1 h2 => e3 b (.inl (by omega))
  refine hok _ _ ⟨⟨⟨rfl, rfl, hS⟩, rb_frame hRB3 hS3.2.2.2.2.2.2.g.1 hret5_14 (fun a ha => ?_) ?_ h704
    fun a h1 _ h3 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_, ?_⟩,
    s, rate, rest', c, al, rs, tbl, hRdF5, h25, hc25, T.1, T.2.1, T.2.2.1, T.2.2.2.1, T.2.2.2.2.1, T.2.2.2.2.2.1,
    T.2.2.2.2.2.2.1, T.2.2.2.2.2.2.2,
    runAt_some (f := fun _ => afterGc c tbl >>= kOf regs cfg basis lv r rate rest' s al rs) hGk hrun hT',
    (k5 (top + 18446744073709551088#64) (by tn) (by tn)).trans
      ((e3 (top + 18446744073709551088#64) (.inl (by tn))).trans hrt)⟩
  · have hin : InRange (regs .x10) Layouts.Transcript.byteSize a := by gco
    unfold InRange at hin; omega
  · rw [hn3]; have := hret5_31; omega
  · have hin : InRange (regs .x10) Layouts.Transcript.byteSize a := by gco
    unfold InRange at hin; omega
  · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m5
    obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at lX lM
    unfold GLen at hGL ⊢
    have e : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
    rw [lX, rd1 _ (by rw [e]; omega) fun ha => ?_,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; tn)), ← lM]
    · exact hGL
    · have o2' := o2
      simp only [Layouts.Transcript.byteSize] at o2'
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at ha
      rcases ha with h | h
      · rw [e] at h; omega
      · have h' := congrArg BitVec.toNat h
        rw [e, toNat_add_ofNat (by omega)] at h'; omega

end Rv64mc.Proof.Whir.VerifyWhirW
