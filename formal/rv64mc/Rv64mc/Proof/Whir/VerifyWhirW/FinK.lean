/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinK

  The final level past its query loop in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 757 to 772), the twins of `VerifyWhirB.f10_okB` and `f11_okB`: from `FinDefs.FCF` through `FK1F`
  to `FK2F`. The run is `fS`'s: `sumcheck(claim, 3, vec![None; mu])`, then `fT` (the test of `checked`).

  `vec![None; mu]` (`FkFeF`: `FeW` with `from_elem`'s functional partial contract) leaves `mu` copies of `None` at
  `sp + 0x228`; `sumcheck` (`FkScF`: `ScW` with its functional total contract with the error's payload)
  returns the challenges and the final claim in the slot `sp + 0x1e8` where the mirror's `TM.sumcheck` returns, its
  `Err` tag where it fails.

  The level's values (`FinV`, the folded scalars `FoldF`) and the run are kept by each call and spill: they write the
  frame's words at or above `top - 248` or below `top - 600`, fresh blocks and the transcript, which miss the heap
  below `NEXT`, the frame words `[top - 600, top - 248)` and the root (`fk_finV_keep`, `fk_fold_keep`).

  ## Main definitions

  * `FkFeS`, `FkFeQ`, `FkFeF`, `FkScS`, `FkScQ`, `FkScF`, `FK1F`, `FK2F`

  ## Main results

  * `fk_ofW`, `fkFeF_of`, `fkScF_ofE`, `fk_finV_keep`, `fk_fold_keep`, `fk_fold_live`, `fk_vec_live`, `fk_word_eq`,
    `fk_run_fS`, `f10_okF`, `f11_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirW.MidD
import Rv64mc.Proof.Whir.VerifyWhirW.After
import Rv64mc.Proof.Whir.VerifyWhirB.FinKB
import Rv64mc.Spec.Runtime.FromElemOpt
import Rv64mc.Spec.Transcript.SumcheckS
import Rv64mc.Proof.Transcript.SumcheckPE

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB FCB FK1B FK2B RB FVB FdB muOf LOf FOf FeW ScW fK1 fK2 feoN_eq scN_eq
  xb_fit sp_base rb_frame rb_stx fvb_keepK fdb_keep get_slot_hi feoN scN)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM fin_slot fin_call fr_out tr_frame hdrs_keep)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## The callees' functional forms -/

/-- **A no-abort contract and a windowed partial one give a no-abort contract with both postconditions**, under a
    precondition implying both. -/
theorem fk_ofW {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre P1 Pre' : (Reg → Word) → MachineState → Prop}
    {Post Q1 Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out Out' : (Reg → Word) → MachineState → Word → Prop}
    (ht : HoldsT env p f need Pre Post Out) (hw : HoldsW env p f need P1 Q1 Out')
    (hp : ∀ regs m, Pre' regs m → Pre regs m ∧ P1 regs m)
    (hq : ∀ regs m r' m', Post regs m r' m' → Q1 regs m r' m' → Post' regs m r' m') :
    HoldsT env p f need Pre' Post' Out :=
  (HoldsT.of_holds ht hw).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ =>
      ⟨⟨he, hs, hst, hn, ⟨(hp _ _ hP).1, ⟨(hp _ _ hP).2, he.2 ▸ hW⟩⟩, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq1, hq2⟩, hc⟩ => ⟨⟨ha, hf, hs, hq _ _ _ _ hq1 hq2.1⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `from_elem::<Option<E>>`'s functional precondition, sealed for the executor. -/
@[irreducible] def FkFeS (env : Env) (o : Option E) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromElemOpt.Pre env o regs m

/-- `from_elem::<Option<E>>`'s functional postcondition, sealed for the executor. -/
@[irreducible] def FkFeQ (o : Option E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  FromElemOpt.Post o regs m r' m'

/-- **`from_elem::<Option<E>>` with no abort and its values**: `FeW` with the functional partial contract. -/
def FkFeF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o, HoldsT env p i need (fun regs m => Runtime.FromElemOptB.FromElemOptPreB env regs m ∧ FkFeS env o regs m)
    (fun regs m r' m' => (Runtime.CloneT.ClonePostT env 24 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemOptB.feoBudget regs m) ∧ FkFeQ o regs m r' m')
    Spec.Runtime.SretVecOut

theorem fkFeF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : FeW env p i need)
    (hs : ∀ o, HoldsW env p i need
      (fun regs m => Runtime.FromElemOptT.FromElemOptPreT env regs m ∧ FromElemOpt.Pre env o regs m)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 24 regs m r' m' ∧ FromElemOpt.Post o regs m r' m')
      Spec.Runtime.SretVecOut) : FkFeF env p i need := fun o =>
  fk_ofW hB (hs o) (fun _ _ h => ⟨h.1, h.1.1, by have := h.2; unfold FkFeS at this; exact this⟩)
    fun _ _ _ _ h1 h2 => ⟨h1, by unfold FkFeQ; exact h2.2⟩

/-- `sumcheck`'s functional precondition, sealed for the executor. -/
@[irreducible] def FkScS (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Sumcheck.PreS env t claim eqs regs m

/-- `sumcheck`'s functional postcondition, sealed for the executor. -/
@[irreducible] def FkScQ (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Sumcheck.Post env t claim eqs regs m r' m'

/-- **`sumcheck` with no abort and its values**: `ScW` with the functional contract and the error's payload. -/
def FkScF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eqs, HoldsT env p i need
    (fun regs m => Transcript.SumcheckB.PreB env regs m ∧ FkScS env t claim eqs regs m)
    (fun regs m r' m' => ((Transcript.SumcheckB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget regs m) ∧
      FkScQ env t claim eqs regs m r' m') ∧ ErrPay m' (regs .x10))
    Transcript.SumcheckT.Out

/-- `FkScF` from `ScW` and `sumcheck`'s functional total contract with the error's payload (`SumcheckPE.FnE`, whose
    precondition `PreB` implies but for `Sumcheck.PreS`). -/
theorem fkScF_ofE {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : ScW env p i need)
    (hE : Transcript.SumcheckPE.FnE env p i need) : FkScF env p i need := fun t claim eqs =>
  (hB.and_both (hE t claim eqs)).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, hP, hal⟩, hw⟩ =>
      ⟨⟨he, hs', hst, hn, ⟨hP.1, hP.1.1, by have := hP.2; unfold FkScS at this; exact this⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hR⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨hR.1, by unfold FkScQ; exact hR.2.1.2⟩, hR.2.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-! ## The invariants -/

/-- **After `vec![None; mu]` with values** (step 763): `FK1B`; `FinV`; the folded scalars at `sp + 0x110`; the
    vector at `sp + 0x228` holds `mu` copies of `None`; the run `fS`'s. -/
def FK1F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FK1B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E),
    FinV env top regs cfg lv s rate rest c al rs M ∧
    FoldF M top (M.getMem (top + 18446744073709551184#64)) folded ∧
    Sumcheck.OptionsAt M (vecPtr M (top + 18446744073709551464#64)) (List.replicate (muOf regs lv) none) ∧
    RunAt env M (regs .x10) G (fS (lvd regs cfg basis lv rate rest s c al rs sub) folded)

/-- **After `sumcheck` with values** (step 773): `FK2B`; `RdF`; the folded scalars at `sp + 0x110`; on `Err` the
    run fails and the payload is not `Ok`'s niche, else the slot `sp + 0x1e8` holds the challenges `tail` and the
    final claim `cl` (at `sp + 0x200`, `0x208`), and the run is `fT`'s. -/
def FK2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FK2B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E),
    RdF env top regs cfg lv (FOf (LOf regs) lv) s rate rest al rs M ∧
    FoldF M top (M.getMem (top + 18446744073709551184#64)) folded ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ (tail : List E) (cl : E),
      (M.getMem (slLen top)).toNat = tail.length ∧ EListAt M (M.getMem (slPtr top)) (tail.map Model.limbs) ∧
      M.getMem (top + 18446744073709551424#64) = (Model.limbs cl).1 ∧
      M.getMem (top + 18446744073709551432#64) = (Model.limbs cl).2 ∧
      RunAt env M (regs .x10) G (fT (lvd regs cfg basis lv rate rest s c al rs sub) folded tail cl))

/-! ## The values kept -/

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **The final level's values kept** by a memory keeping the heap below `NEXT`, the frame words
    `[top - 600, top - 248)` and the root. -/
theorem fk_finV_keep {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv : Nat}
    {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E} {al : List E} {rs : List FoldRound}
    {M X : MachineState} (h : FinV env top regs cfg lv s rate rest c al rs M) (vA : VecT env M (hA top) 16)
    (vR : VecT env M (hR top) 32) (vG : VecT env M (hG top) 80) (hH : HeapKept env M X) (htop : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hrt : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 → X.getMem y = M.getMem y)
    (h8 : (regs .x15).toNat % 8 = 0) : FinV env top regs cfg lv s rate rest c al rs X := by
  obtain ⟨hRd, h1, h2⟩ := h
  refine ⟨rdF_keep hRd vA vR vG hH htop
    (fun a a1 a2 => hk a ((Nat.sub_le_sub_left (by decide) _).trans a1) a2) hrt h8
    (hk (top + 18446744073709551024#64) (by tn) (by tn)), ?_, ?_⟩
  · rw [hk _ (by unfold c1Slot; tn) (by unfold c1Slot; tn)]; exact h1
  · rw [hk _ (by unfold c2Slot; tn) (by unfold c2Slot; tn)]; exact h2

/-- **The folded scalars kept** by a memory keeping the heap below `NEXT` and their count's and pointer's words,
    their buffer below `NEXT`. -/
theorem fk_fold_keep {env : Env} {top : Word} {folded : List E} {M X : MachineState}
    (h : FoldF M top (M.getMem (top + 18446744073709551184#64)) folded) (hH : HeapKept env M X)
    (hl : (M.getMem (top + 18446744073709551184#64)).toNat + 16 * folded.length ≤ (env.next M).toNat)
    (k1 : X.getMem (top + 18446744073709551184#64) = M.getMem (top + 18446744073709551184#64))
    (k2 : X.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551192#64)) :
    FoldF X top (X.getMem (top + 18446744073709551184#64)) folded := by
  obtain ⟨h1, h2⟩ := h
  rw [k1]
  exact ⟨by rw [k2]; exact h1, h2.keep (hH.keeps (by
    unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; exact hl))⟩

/-- The folded scalars' buffer lies below `NEXT`: their count is `FdB`'s. -/
theorem fk_fold_live {env : Env} {top : Word} {regs : Reg → Word} {lv : Nat} {folded : List E} {M : MachineState}
    (h : FoldF M top (M.getMem (top + 18446744073709551184#64)) folded)
    (hd : FdB env top regs lv M (M.getMem (top + 18446744073709551184#64))) :
    (M.getMem (top + 18446744073709551184#64)).toNat + 16 * folded.length ≤ (env.next M).toNat := by
  have := h.1; have := hd.1; have := hd.2; omega

/-- A vector of positive length is live: its first `s * len` bytes lie below `NEXT`. -/
theorem fk_vec_live {env : Env} {M : MachineState} {a : Word} {s : Nat} (h : VecT env M a s)
    (h0 : 0 < (vecLen M a).toNat) : env.Live M (vecPtr M a) (s * (vecLen M a).toNat) := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb ⊢
    have := Nat.mul_le_mul_left s hl
    rw [Nat.mul_comm] at hb
    omega

/-- A word read as a number below `2^64` is that number's word. -/
theorem fk_word_eq {w : Word} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := w.isLt; omega)]

/-- **The run after the checks**: `sumcheck(claim, 3, vec![None; mu])`, then `fT`. -/
theorem fk_run_fS {regs : Reg → Word} {cfg : Model.WhirConfigRust} {basis : List E → Option E} {lv rate : Nat}
    {rest : List (ℕ × ℕ)} {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound}
    {sub : Model.SubspaceRust} {folded : List E} (hmu : LOf regs - al.length = muOf regs lv) :
    fS (lvd regs cfg basis lv rate rest s c al rs sub) folded =
      Model.TM.sumcheck c 3 (List.replicate (muOf regs lv) none) >>= fun x =>
        fT (lvd regs cfg basis lv rate rest s c al rs sub) folded x.1 x.2 := by
  show Model.TM.sumcheck c 3 (List.replicate (LOf regs - al.length) none) >>= _ = _
  rw [hmu]

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **`vec![None; mu]` with values** (steps 757 to 762): `f10_okB` with the `mu` copies of `None` read off
    `from_elem`'s functional contract. -/
theorem f10_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need) (hfe : FkFeF env p L.fromElemGlobal.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, FK1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FCF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, hS, h130, hF⟩, hRB, hgr, hVF, h25, hFd⟩, s, rate, rest', c, al, rs, sub, folded, hFV, hFo,
    hRun⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hG := hF.1.g.1
  have hfit : (env.next M).toNat + feoN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (feoN (muOf regs lv) + fK1 regs m lv) ≤ _ at hb
    generalize fK1 regs m lv = K at hb
    generalize feoN (muOf regs lv) = S at hb ⊢
    omega
  have hmu : (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := hVF.1
  have hfe' := hfe none
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro hRB (And.intro hgr (And.intro hVF
    (And.intro h25 (And.intro hFd hG))))))))
  have hZ := PLift.up (And.intro hFV (And.intro hFo hRun))
  clear hF hS h130 hB hRB hgr hVF h25 hFd hG hFV hFo hRun
  rv_symT hp stop [1526] with [hL, hlim] using [hfe']
  · unfold Fits
    rw [Env.next_setMem_stack (by tn), feoN_eq (by rg; exact hmu)]
    exact hfit
  · unfold FkFeS FromElemOpt.Pre
    rg
    have e1 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
    have e2 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    refine ⟨?_, ⟨.inr (by rw [e1, e2]; omega), by rw [e1]; simp only [Layouts.OptionE.byteSize]; omega⟩⟩
    simp only [OptionEAt, Layouts.OptionE.tagOffset, Layouts.OptionE.None.tag]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, MachineState.getMem_setMem_eq]
  obtain ⟨hF, hS, h130, hRB, hgr, hVF, h25, hFd, hG⟩ := hX.down
  obtain ⟨hFV, hFo, hRun⟩ := hZ.down
  have hB := hF.1.base
  have hlay := env.layout
  obtain ⟨hF0, n0⟩ := fin_slot (a := top + 18446744073709551368#64) (v := 0#64) hF hO0 hlim (by tn) (by tn)
    (.inr (.inr (.inr (by tn))))
  have V1 : VecT env m1 (top + 18446744073709551464#64) 24 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551464#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hF0.1.base hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, k2, rd⟩ := fin_call hF0 hO0 hlim htr hro hret1_14 hret1_26 hret1_15 (fun a ha => .inl (hout a ha))
    keep1_1 hT.1 hT.2
  have e1368 : (top + 18446744073709551368#64).toNat + 248 = top.toNat := by tn
  have kM : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => (rd a h1 h2).trans (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    kM a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have k1184 := kM (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := kM (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := kM (top + 18446744073709551216#64) (by omega) (by omega)
  have hn1 := hret1_24
  rw [feoN_eq (by rg; exact hmu)] at hn1
  have hn2 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rw [n0] at this; exact this
  have R0 := rb_stx (b := top + 18446744073709551368#64) (v := 0#64) hRB hG hlim hnM (by tn) (by tn)
    (.inr (.inr (by omega)))
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fK1 regs m lv) m1 := by
    refine rb_frame R0 hF0.1.g.1 hret1_14 (fun b hb => by have := hout b hb; omega) ?_ (by omega)
      fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    rw [n0]
    change _ ≤ _ + (feoN (muOf regs lv) + fK1 regs m lv)
    generalize fK1 regs m lv = K
    generalize feoN (muOf regs lv) = S at hn1 ⊢
    omega
  have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => kM a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  have g1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [k2 (regs .x10) (by omega) (fun ha => by have := hout _ ha; omega),
      get_slot_hi (by decide) (by omega) htr]
    exact hgr
  -- the values: the heap below `NEXT` and the words at or above `top` kept
  have kH : HeapKept env M m1 := ⟨hn2, fun b hb => by
    have hb' : b.toNat < (env.next M).toNat := hb
    rw [keep1_2 b (.inl (by rw [n0]; exact hb')) fun ha => by have := hout b ha; omega]
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))⟩
  have kT : ∀ y : Word, top.toNat ≤ y.toNat → m1.getMem y = M.getMem y := fun y hy =>
    (k2 y (by omega) fun ha => by have := hout y ha; omega).trans
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
  have hFV1 := fk_finV_keep hFV hF.1.aV hF.1.rV hG kH (by omega) k6 (fun y h1 _ => kT y (hro.trans h1))
    hP.down.2.2.2.2.2.1
  have hFo1 := fk_fold_keep hFo kH (fk_fold_live hFo hFd) k1184 k1192
  have hOp : Sumcheck.OptionsAt m1 (vecPtr m1 (top + 18446744073709551464#64))
      (List.replicate (muOf regs lv) none) := by
    have hq := hret1_25
    unfold FkFeQ FromElemOpt.Post at hq
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
    rw [hmu] at hq
    exact hq
  apply hok
  exact ⟨⟨⟨rfl, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, V1⟩, R1, g1,
    fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hn2, by rw [hret1_22]; exact hmu⟩,
    s, rate, rest', c, al, rs, sub, folded, hFV1, hFo1, hOp, runAt_call hRun hB.2.2.1 kH kT⟩

set_option rv_sym.heap true in
/-- **`sumcheck` with values** (steps 763 to 772) into the slot `sp + 0x1e8`, from the claim (`sp + 0x128`,
    `0x138`) and the `mu` copies of `None`: `f11_okB` with the run split at the call. -/
theorem f11_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 704 + needS ≤ need) (hsc : FkScF env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, FK2F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1546, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FK1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1526, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, hS, h130, hF, hV⟩, hRB, hgr, hVF, h25, hFd, hlen⟩, s, rate, rest', c, al, rs, sub, folded,
    hFV, hFo, hOp, tk, hGk, hTk⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hG := hF.1.g.1
  have hfit : (env.next M).toNat + scN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (scN (muOf regs lv) + fK2 regs m lv) ≤ _ at hb
    generalize fK2 regs m lv = K at hb
    generalize scN (muOf regs lv) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hx8 := hF.1.w.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 M
  rw [show (18446744073709551464#64 : Word) + 8#64 = 18446744073709551472#64 by decide] at pS
  rw [show (18446744073709551464#64 : Word) + 16#64 = 18446744073709551480#64 by decide] at lS
  have heq := VerifyWhirT.eq_of_vecT hV hnM hW
  rw [pS, lS] at heq
  have hmu : (M.getMem (top + 18446744073709551480#64)).toNat = muOf regs lv := by
    rw [← lS]; exact hlen
  have hmuL := md_mu_eq hRB hFV.1.2.1
  have hsum := VerifyWhirB.fin_sum hF hRB
  -- the functional precondition of `sumcheck`, at `M`
  have hSc : ∀ r : Reg → Word, r .x2 = top + 18446744073709550912#64 → r .x10 = top + 18446744073709551400#64 →
      r .x11 = regs .x10 → r .x12 = M.getMem (c1Slot top) → r .x13 = M.getMem (c2Slot top) →
      r .x15 = M.getMem (top + 18446744073709551472#64) → r .x16 = M.getMem (top + 18446744073709551480#64) →
      FkScS env tk c (List.replicate (muOf regs lv) none) r M := by
    intro r r2 r10 r11 r12 r13 r15 r16
    unfold FkScS Sumcheck.PreS
    have h0 : 0 < (vecLen M (top + 18446744073709551464#64)).toNat := by rw [hlen]; omega
    have hlv := fk_vec_live hV h0
    rw [pS, hlen] at hlv
    rw [pS] at hOp
    refine ⟨by rw [r11]; exact hTk, md_slot_1e8 r (by decide) hB.2.2.1 hlim htr hnM r2 r10 r11,
      by rw [r12]; exact hFV.2.1, by rw [r13]; exact hFV.2.2,
      ⟨by rw [r16, List.length_replicate]; exact fk_word_eq hmu, by rw [r15]; exact hOp⟩,
      .inl (by rw [r15, List.length_replicate]; exact hlv)⟩
  have hsc' := hsc tk c (List.replicate (muOf regs lv) none)
  rv_introT h2
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro hRB (And.intro hVF (And.intro h25
    (And.intro hFd hG)))))))
  have hZ := PLift.up (And.intro hFV (And.intro hFo (And.intro hGk hTk)))
  clear hF hS h130 hV hRB hVF h25 hFd hG hFV hFo hGk hTk hOp
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have htr' := htr
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 htr' hsp hgr
  rv_symT hp stop [1546] with [hL, hlim] using [hsc']
  · rg; exact hgr
  · rw [scN_eq (by rg; exact hmu) (by rg; rfl)]
    exact hfit
  · exact hSc _ (by rg) (by rg) (by rg; exact hx8) (by rg) (by rg) (by rg) (by rg)
  obtain ⟨hF, hS, h130, hRB, hVF, h25, hFd, hG⟩ := hX.down
  obtain ⟨hFV, hFo, hGk, -⟩ := hZ.down
  have hlay := env.layout
  rw [hx8] at hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23
  rw [hx8] at hret1_24 hret1_26 hret1_29 keep1_1 keep1_2
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hF1, rd2, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_35 hret1_15
    (fun a ha => VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret1_26 ha) keep1_1 hT1 hret1_29
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
  have hn1 := hret1_32
  rw [scN_eq (by rg; exact hmu) (by rg; rfl)] at hn1
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fK2 regs m lv) m1 := by
    refine rb_frame hRB hG hret1_14 (fun b hb => ?_) ?_ (by omega)
      fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    · rcases VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret1_26 hb with h | h
      · omega
      · simp only [InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h; omega
    · change _ ≤ _ + (scN (muOf regs lv) + fK2 regs m lv)
      generalize fK2 regs m lv = K
      generalize scN (muOf regs lv) = S at hn1 ⊢
      omega
  obtain ⟨-, -, -, -, lC⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m1
  rw [show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at lC
  have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  -- the values
  have kH : HeapKept env M m1 := ⟨hret1_14.1, fun b hb => by
    have hb' : b.toNat < (env.next M).toNat := hb
    refine keep1_2 b (.inl hb') fun ho => ?_
    rcases VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret1_26 ho with h | h
    · omega
    · simp only [InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h; omega⟩
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hFV1 := fk_finV_keep hFV hF.1.aV hF.1.rV hG kH (by omega) k6 (fun y h1 h2 => rd2 y (by omega) fun ho => by
      rcases VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret1_26 ho with h | h
      · omega
      · simp only [InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
        unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega)
    hP.down.2.2.2.2.2.1
  have hFo1 := fk_fold_keep hFo kH (fk_fold_live hFo hFd) k1184 k1192
  rw [fk_run_fS hmuL] at hGk
  have hQ := hret1_33
  unfold FkScQ Sumcheck.Post at hQ
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, show (3#64 : Word).toNat = 3 from rfl] at hQ
  have hF2 : (m1.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (slTag top)) ∧
      (m1.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ (tail : List E) (cl : E),
        (m1.getMem (slLen top)).toNat = tail.length ∧ EListAt m1 (m1.getMem (slPtr top)) (tail.map Model.limbs) ∧
        m1.getMem (top + 18446744073709551424#64) = (Model.limbs cl).1 ∧
        m1.getMem (top + 18446744073709551432#64) = (Model.limbs cl).2 ∧
        RunAt env m1 (regs .x10) G (fT (lvd regs cfg basis lv rate rest' s c al rs sub) folded tail cl)) := by
    rcases hrun : (Model.TM.sumcheck c 3 (List.replicate (muOf regs lv) none)).run tk with _ | ⟨⟨tail, cl⟩, t'⟩
    · rw [hrun] at hQ
      refine ⟨fun _ => ⟨hGk.trans (run_none hrun), hret1_34⟩, fun h => absurd ?_ h⟩
      simpa [Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag] using hQ
    · rw [hrun] at hQ
      obtain ⟨⟨ptr, cap, hv, -⟩, hE, hT'⟩ := hQ
      simp only [Layouts.VecEE.f0, BitVec.add_zero] at hv
      rw [hx8] at hT'
      have hRA : RunAt env m1 (regs .x10) G (fT (lvd regs cfg basis lv rate rest' s c al rs sub) folded tail cl) :=
        ⟨t', by rw [hGk, run_some hrun], hT'⟩
      have hne : m1.getMem (slTag top) ≠ 18446744073709551615#64 := vec_tag hv
      refine ⟨fun h => absurd h hne, fun _ => ⟨tail, cl, ?_, ?_, ?_, ?_, hRA⟩⟩
      · have hl := hv.len_eq
        have h1 := hv.len_le
        have h2 := hv.cap_lt
        rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl
        simp only [BitVec.reduceAdd] at hl
        rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_map]
      · have hp8 := hv.ptr_eq
        rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hp8
        simp only [BitVec.reduceAdd] at hp8
        rw [hp8]; exact hv.elems
      · have := hE.1
        simpa [Layouts.VecEE.f1, Layouts.E.c0, BitVec.add_assoc] using this
      · have := hE.2
        simpa [Layouts.VecEE.f1, Layouts.E.c1, BitVec.add_assoc] using this
  apply hok
  exact ⟨⟨⟨rfl, hx8, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, fun h => (hret1_30 h).1⟩, R1,
    fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hret1_14.1,
    fun h => by rw [← lC, (hret1_30 h).2]; exact hmu⟩, s, rate, rest', c, al, rs, sub, folded, hFV1.1, hFo1, hF2⟩

end Rv64mc.Proof.Whir.VerifyWhirW
