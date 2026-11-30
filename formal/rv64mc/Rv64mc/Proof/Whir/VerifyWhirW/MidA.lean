/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidA

  The non-final level's first three steps in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 260 to 284), the twins of `VerifyWhirB.ns1_okB`, `fh_okB` and `ns3_okB`: from `BMF` through
  `N1F` and `N2F` to `N3F`. The level's run after `Subspace::new` is the commit, then `mR` (`mTail`); the commit is
  `next_scalars(2)` (`NsF`'s contract at count `2`), then the ghost root, which the transcript in memory does not
  see (`transcriptAt_roots`), and `Digest::from_halves` of the two halves (`cAfter`, `runAt_cAfter`), whose
  contract (`FhW`) leaves the next root's bytes at `sp + 0x1c8`; then `next_scalars(F)` into the slot `sp + 0x1e8`.
  Each call writes only its frame, its slot (below the level's headers or at the slot `sp + 0x1e8`) and the
  transcript, so the level's values are kept (`vals_keep`); an `Err` of either `next_scalars` is the run's failure,
  its payload not `Ok`'s niche (`NsPay`), to the exit.

  ## Main definitions

  * `cAfter`, `N1F`, `N2F`

  ## Main results

  * `mTail_eq`, `runAt_cAfter`, `nsQ_readN`, `slot_ns1e8`, `pair_get`, `vals_keep`, `ns1_okF`, `fh_okF`, `ns3_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidA
import Rv64mc.Proof.Whir.VerifyWhirW.After

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BInv N1 N2 N3 of_binv nm_call pc_keep ld_goals_m tr_frame)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## The commit's run -/

section Model

open Model

/-- **The commit after `next_scalars(2)`**: the ghost root of the halves `hv`, the next root's bytes, then `mR`. -/
def cAfter (d : LvD) (hv : List E) : TM Unit :=
  (TM.ghostRoot (LeanVM.Protocol.KeccakHash.digestFromHalves (hv.getD 0 0, hv.getD 1 0))
      (d.mu - d.config.folds.getD (d.level + 1) 0 + d.config.logInvRates.getD (d.level + 1) 0)
      (2 * 2 ^ d.config.folds.getD (d.level + 1) 0) >>= fun _ =>
    Pure.pure (digestFromHalvesRust (limbs (hv.getD 0 0)) (limbs (hv.getD 1 0)))) >>= mR d

theorem mTail_eq (d : LvD) : mTail d = TM.nextScalars 2 >>= cAfter d := by
  unfold cAfter
  simp only [mTail, TM.commit, bind_assoc, pure_bind]

end Model

/-- **The run past the ghost root** is `mR`'s at the next root's bytes. -/
theorem runAt_cAfter {env : Env} {M : MachineState} {a : Word} {G : Option (Unit × Model.TState)} {d : LvD}
    {hv : List E} (h : RunAt env M a G (cAfter d hv)) :
    RunAt env M a G (mR d (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0)))) := by
  obtain ⟨tk, hG, ht⟩ := h
  exact ⟨_, hG.trans rfl, transcriptAt_roots ht _⟩

/-- **`next_scalars(n)`'s postcondition read**: the `Err` tag where the mirror fails, a fresh vector of its result
    and the transcript at its state where it returns. -/
theorem nsQ_readN {env : Env} {t : Model.TState} {r : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} {a T : Word} {n : Nat} (h : NsQ env t r m r' m') (h10 : r .x10 = a) (h11 : r .x11 = T)
    (h12 : (r .x12).toNat = n) :
    ((Model.TM.nextScalars n).run t = none → m'.getMem a = 18446744073709551615#64) ∧
      ∀ xs t', (Model.TM.nextScalars n).run t = some (xs, t') →
        Spec.Multilinear.FreshVecE env m m' a xs ∧ TranscriptAt env m' T t' := by
  unfold NsQ NextScalars.Post at h
  rw [h12, h10, h11] at h
  refine ⟨fun hn => ?_, fun xs t' hs => ?_⟩
  · rw [hn] at h
    simpa [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag] using h
  · rw [hs] at h; exact h

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`next_scalars`' arguments into the slot `sp + 0x1e8`**, as `SlotArgs` places them. -/
theorem slot_ns1e8 {env : Env} {top : Word} {regs : Reg → Word} {M : MachineState} (r : Reg → Word)
    (hO : OwnedT env M top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (r2 : r .x2 = top + 18446744073709550912#64)
    (r10 : r .x10 = top + 18446744073709551400#64) (r11 : r .x11 = regs .x10) :
    NextScalar.SlotArgs env Layouts.ResultVecE.byteSize r M := by
  have hlay := env.layout
  have hq : ProofSafe env M top (regs .x10) := hO.2.1
  have h1 := hO.1.2
  have e2 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have e10 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  unfold NextScalar.SlotArgs InFrame Apart
  rw [r2, r10, r11]
  simp only [Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 ⊢
  refine ⟨⟨by omega, h1⟩, ⟨by omega, by omega⟩, hq.imp_right fun h' => by omega, .inl (by omega), ?_⟩
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq; exact .inr (by omega)
  · exact .inl (by omega)

/-- **The two halves' words**: `next_scalars(2)`'s two elements' limbs. -/
theorem pair_get {M : MachineState} {a : Word} {hv : List E} (hel : EListAt M a (hv.map Model.limbs))
    (hlen : hv.length = 2) :
    Model.limbs (hv.getD 0 0) = (M.getMem a, M.getMem (a + 8#64)) ∧
      Model.limbs (hv.getD 1 0) = (M.getMem (a + 16#64), M.getMem (a + 24#64)) := by
  have g : ∀ k (hk : k < 2), Model.limbs (hv.getD k 0) = (M.getMem (a + BitVec.ofNat 64 (16 * k)),
      M.getMem (a + BitVec.ofNat 64 (16 * k + 8))) := fun k hk => by
    have e := hel.2 k (by simp [hlen, hk])
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat, Nat.add_zero] at e
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Prod.ext e.1.symm e.2.symm
  have g0 := g 0 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at g0
  exact ⟨g0, g 1 (by decide)⟩

set_option hygiene false in
/-- A word of the three headers, read through `hk`. -/
local macro "hdw" : tactic => `(tactic| (
  apply hk <;> simp only [VerifyWhirW.hA, VerifyWhirW.hG, VerifyWhirW.hR, BitVec.add_assoc, BitVec.reduceAdd] <;>
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega))

/-- **The level's values kept** by a memory keeping the heap below `NEXT`, the frame words `[top - 704, top - 248)`
    (the rates' pointer, the claim's second limb, the subspace, the three headers) and the root. -/
theorem vals_keep {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv : Nat}
    {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E} {al : List E} {rs : List FoldRound}
    {nb : Nat} {sub : Model.SubspaceRust} {M X : MachineState}
    (hC : LvC env top regs cfg lv s rate rest c al rs nb M) (hS : SubF env top regs al sub M)
    (vA : VecT env M (hA top) 16) (vR : VecT env M (hR top) 32) (vG : VecT env M (hG top) 80)
    (hH : HeapKept env M X) (htop : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hrt : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 → X.getMem y = M.getMem y)
    (h8 : (regs .x15).toNat % 8 = 0) :
    LvC env top regs cfg lv s rate rest c al rs nb X ∧ SubF env top regs al sub X := by
  obtain ⟨hRd, hc2, hBB⟩ := hC
  obtain ⟨ca, pa, -⟩ := hdr_eq (M := M) (X := X) (a := hA top) (by hdw) (by hdw) (by hdw)
  obtain ⟨cr, pr, -⟩ := hdr_eq (M := M) (X := X) (a := hR top) (by hdw) (by hdw) (by hdw)
  obtain ⟨cg, pg, -⟩ := hdr_eq (M := M) (X := X) (a := hG top) (by hdw) (by hdw) (by hdw)
  have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  refine ⟨⟨rdF_keep hRd vA vR vG hH htop
    (fun a h1 h2 => hk a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2) hrt h8
    (hk _ (by unfold rpSlot; tn) (by unfold rpSlot; tn)), ?_, ?_⟩,
    hS.1, subAt_keep hS.2 hH (by omega) fun b h1 h2 => hk b (by omega) (by omega)⟩
  · rw [hk _ (by unfold c2Slot; tn) (by unfold c2Slot; tn)]; exact hc2
  · unfold BufBelow at hBB ⊢
    rw [ca, pa, cr, pr, cg, pg]
    exact hBB

set_option hygiene false in
/-- `next_scalars`' out into the slot `sp + 0x1e8` (`ha`), as `nm_call` takes it. -/
local macro "nsout" : tactic => `(tactic| (
  simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
    Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha ⊢
  rw [e400] at ha
  rcases ha with h | h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩
  · have h26 := hret1_26
    simp only [Layouts.Transcript.byteSize] at h26
    subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩))

/-! ## The invariants between the calls -/

/-- **After `next_scalars(2)` with values** (step 265): `N1B` and `ns1_okB`'s side facts; `LvC`, `SubF`, `x25`,
    the block length in `x8`; on `Err` the run fails and the payload is not `Ok`'s niche, else the slot holds the
    halves and the run is `cAfter`'s. -/
def N1F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  (N1B env ret top regs m fp N0 lv R X ∧ (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
    (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat),
    LvC env top regs cfg lv s rate rest c al rs nb X ∧ SubF env top regs al sub X ∧ R .x25 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧
    (X.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay X (slTag top)) ∧
    (X.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ hv : List E,
      (X.getMem (slLen top)).toNat = hv.length ∧ EListAt X (X.getMem (slPtr top)) (hv.map Model.limbs) ∧
      RunAt env X (regs .x10) G (cAfter (lvd regs cfg basis lv rate rest s c al rs sub) hv))

/-- **After the next root with values** (step 279): `N2B` and `fh_okB`'s side facts; `LvC`, `SubF`, `x25`; the
    next root at `sp + 0x1c8`; the block length in `x8`; the run `mR`'s. -/
def N2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  (N2B env ret top regs m fp N0 lv R X ∧ (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
    (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
    (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv) ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)),
    LvC env top regs cfg lv s rate rest c al rs nb X ∧ SubF env top regs al sub X ∧ R .x25 = (Model.limbs c).1 ∧
    DigestAt X (top + 18446744073709551368#64) nr ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧
    RunAt env X (regs .x10) G (mR (lvd regs cfg basis lv rate rest s c al rs sub) nr)

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **`next_scalars(2)` with values** (steps 260 to 264) into the slot `sp + 0x1e8`, from `BMF`: `ns1_okB` with the
    level's run split at the call. -/
theorem ns1_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, N1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, BMF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨hBI, hXL, hg, hal, hXB, hGL⟩, -⟩, s, rate, rest', c, al, rs, sub, hC, hS, h25, hx8, tk, hGk, hTk⟩
  have hrl : (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfull, -⟩ := hBI
    rw [hfull]; exact (xl_get hXL).2.2.2.1
  have hx9 : (R .x9).toNat = leafN lv (FOf (LOf regs) lv) := by
    have hLv := (of_binv hBI).2.2.lv
    have hRd := (of_binv hBI).2.1
    obtain ⟨-, -, -, -, -, -, h10, h9, -⟩ := hBI
    obtain ⟨-, -, hlvL, hcap, -, -, -⟩ := xl_get hXL
    have hlen := DeriveConfigW.length_foldsOf (LOf regs)
    have hL30 : LOf regs ≤ 30 := (DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1).2.1
    have hF46 := folds_le (LOf regs) lv hlvL
    have e144 : M.getMem (top + 18446744073709551144#64) = BitVec.ofNat 64 (FOf (LOf regs) lv) := by
      apply BitVec.eq_of_toNat_eq
      rw [← hRd.2, hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h9, h10, hLv.w.1, e144]
    exact leaf_word (by omega) hF46.1 hF46.2
  have hmu : (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (vecLen M (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen M (top + 18446744073709551256#64)).toNat = muOf regs lv + 1 := by
    have hLv := (of_binv hBI).2.2.lv
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h27, h200, -, hl232, -, -, hl256, -⟩ := hBI
    obtain ⟨-, -, hlvL, -, -, -, -⟩ := xl_get hXL
    have hfs := fold_sum hlvL (DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1).1
    have h0 : (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := by
      rw [h200, hLv.w.2.2.2.2.2.2.2.2.1, BitVec.toNat_sub]
      change _ = (regs .x11).toNat - (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv)
      have := (regs .x11).isLt
      have hal' : (vecLen M (top + 18446744073709551296#64)).toNat =
          aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv := hal
      rw [hal']
      change (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv) + 2 ≤ (regs .x11).toNat at hfs
      omega
    exact ⟨h0, by rw [hl232, h0], by rw [hl256, h0]⟩
  obtain ⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN⟩ := of_binv hBI
  clear hBI
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have h704 : 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hb2 : (env.next M).toNat + nsN 2 ≤ env.heapEnd.toNat := by
    have hb := xb_fit hXB
    rw [midK_eq] at hb
    generalize kH regs m lv = P at hb
    generalize nsN 2 = S at hb ⊢
    omega
  have hSl := fun r r2 r10 r11 => slot_ns1e8 (M := M) (regs := regs) r hB.2.2.1 hlim htr hnM r2 r10 r11
  have hn := hns tk
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 hw8)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hXL (And.intro hal (And.intro hXB (And.intro hmu (And.intro hx9 (And.intro hrl hGL)))))))))))
  have hF := PLift.up (And.intro hC (And.intro hS (And.intro h25 (And.intro hx8 (And.intro hGk hTk)))))
  clear hN hRd h26 h22 h27 hXL hal hXB hmu hx9 hrl hGL hC hS h25 hx8 hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 hsp hg
  rv_symT hp stop [530] with [hL, hlim] using [hn]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hg
  · unfold Fits
    rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)]
    exact hb2
  all_goals try (
    refine nsS_of ⟨by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hw8]
                      exact hF.down.2.2.2.2.2,
      hSl _ (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hw8)⟩)
  rw [hw8] at *
  obtain ⟨hN, hRd, h26, h22, h27, hXL, hal, hXB, hmu, hx9, hrl, hGL⟩ := hX.down
  obtain ⟨hC, hS, h25, hx8, hGk, -⟩ := hF.down
  have hlay := env.layout
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have hG := hN.lv.g.1
  have hout : ∀ a, NextScalar.Out Layouts.ResultVecE.byteSize (updReg (Tactic.rf (R Reg.x0) L.s13.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551400#64) (regs Reg.x10) (2#64) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16)
      (R Reg.x17) (R Reg.x18) (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24)
      (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1060#64))
      M a →
      (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by nsout
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call hN hRd hO0 hlim htr hro hret1_14 hret1_36 hret1_15 hout keep1_1 hT1
    hret1_29
  have hn1 := hret1_33
  rw [nsN_eq (k := 2) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)] at hn1
  -- the level's values kept by the call
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hH1 : HeapKept env M m1 := HeapKept.of_frame hret1_14 hnM fun b hb => by
    rcases hout b hb with h | h
    · omega
    · unfold InRange at h; omega
  have hV1 := vals_keep hC hS hN.lv.aV hN.lv.rV hG hH1 h704
    (fun a h1 h2 => rd1 a h1 fun ho => by
      rcases hout a ho with h | h
      · omega
      · unfold InRange at h; omega)
    (fun y h1 h2 => rd1 y (by omega) fun ho => by
      rcases hout y ho with h | h
      · omega
      · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega)
    hP.down.2.2.2.2.2.1
  rw [mTail_eq] at hGk
  have hQ := nsQ_readN (a := top + 18446744073709551400#64) (T := regs .x10) (n := 2) hret1_34
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)
  have hF1 : (m1.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (slTag top)) ∧
      (m1.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ hv : List E,
        (m1.getMem (slLen top)).toNat = hv.length ∧ EListAt m1 (m1.getMem (slPtr top)) (hv.map Model.limbs) ∧
        RunAt env m1 (regs .x10) G (cAfter (lvd regs cfg basis lv rate rest' s c al rs sub) hv)) := by
    rcases hrun : (Model.TM.nextScalars 2).run tk with _ | ⟨xs, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (run_none hrun), hret1_35⟩, fun h => absurd (hQ.1 hrun) h⟩
    · obtain ⟨⟨ptr, cap, hv, -⟩, hT'⟩ := hQ.2 xs t' hrun
      refine ⟨fun h => absurd h (vec_tag hv), fun _ => ⟨xs, ?_, ?_, runAt_some
        (f := cAfter (lvd regs cfg basis lv rate rest' s c al rs sub)) hGk hrun hT'⟩⟩
      · have hl := hv.len_eq
        have := hv.len_le
        have := hv.cap_lt
        rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl
        simp only [BitVec.reduceAdd] at hl
        rw [hl, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by simp at *; omega)]
      · have hp8 := hv.ptr_eq
        rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hp8
        simp only [BitVec.reduceAdd] at hp8
        rw [hp8]; exact hv.elems
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, hRd1, hN1,
    hret1_30⟩, ?_, hret1_31,
    fun h => by
      have := hret1_32 h
      rwa [show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 by
        rw [BitVec.add_assoc]; rfl] at this,
    ⟨by rw [len_keep (FH (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.2.1,
    by rw [len_keep (FH (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2.2⟩,
    by unfold GLen; rw [len_keep (FH (18446744073709551320#64 + 16#64) (by decide) (by decide))]
       exact hGL⟩,
    by rw [FH _ (by decide) (by decide)]; exact hmu.1, hx9,
    by rw [len_keep (FH (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hrl⟩,
    s, rate, rest', c, al, rs, sub, _, hV1.1, hV1.2, h25, hx8, hF1⟩
  refine rb_frame ⟨hXL, hal, hXB⟩ hG hret1_14 (fun b ha => ?_) ?_ (by omega) fun a h1 h2 h3 => ?_
  · rcases hout b ha with h | h
    · omega
    · unfold InRange at h; omega
  · rw [midK_eq]
    exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
  · clear hn1 hb2
    refine rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    rcases hout a ha with h | h
    · omega
    · unfold InRange at h; omega

set_option rv_sym.heap true in
/-- **The next root with values** (steps 265 to 278): `fh_okB` with the run: `next_scalars`' `Err` to the exit with
    its payload, the two halves loaded, `Digest::from_halves` into `sp + 0x1c8` the root `cAfter` reads. -/
theorem fh_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needP : Nat} (hnF : 704 + needF ≤ need) (hnP : 704 + needP ≤ need)
    (hfh : FhW env p L.fromHalves.idx needF) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N2F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN, hV⟩, hRB, hg, hl2, hmu, hGL⟩, hw, hx9, hrl⟩, s, rate,
    rest', c, al, rs, sub, nb, hC, hS, h25, hx8, hErr, hOk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have h704 : 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27 (And.intro hV
    (And.intro hRB (And.intro hg (And.intro hl2 (And.intro hmu (And.intro hw (And.intro hx9
    (And.intro hrl hGL)))))))))))))
  have hF := PLift.up (And.intro hC (And.intro hS (And.intro h25 (And.intro hx8 (And.intro hErr hOk)))))
  clear hN hRd h26 h22 h27 hV hB hRB hg hl2 hmu hw hx9 hrl hGL hC hS h25 hx8 hErr hOk
  rv_symT hp stop [1250, 558] with [hL, hlim] using [hfh, hpb]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV, hRB, hg, hl2, hmu, hw, hx9, hrl, hGL⟩ := hX.down
    have hB := hN.lv.base
    have hlay := env.layout
  · obtain ⟨-, -, -, -, hErr, -⟩ := hF.down
    obtain ⟨hGn, hPay⟩ := hErr hc
    rw [hGn] at hexit
    refine hexit _ _ ⟨rfl, hB, ?_⟩
    have hpay := hPay hc
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hpay
    exact hpay
  -- the length checks' panics: two elements
  · intro _ _ _ _ _ _; have h := hl2 hc_1; rw [hc] at h; exact absurd h (by decide)
  · intro _ _ _ _ _ _; have h := hl2 hc_1; rw [hc] at h; exact absurd h (by decide)
  all_goals have H := ld_goals_m hV hnM hW hc_1 hc_2 hc
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact H.2.2.2.2.1
  · exact H.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2
  have e368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hout : ∀ a, Spec.Hash.DigestFromHalves.Out (updReg (Tactic.rf (R Reg.x0) L.s14.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551368#64) (M.getMem (M.getMem (top + 18446744073709551408#64)))
      (M.getMem (M.getMem (top + 18446744073709551408#64) + 8#64))
      (M.getMem (M.getMem (top + 18446744073709551408#64) + 16#64))
      (M.getMem (M.getMem (top + 18446744073709551408#64) + 24#64)) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18)
      (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25) (R Reg.x26)
      (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1116#64)) M a →
      top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat := fun a ha => by
    simp only [Spec.Hash.DigestFromHalves.Out, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte, toNat_alignToDword, e368, Layouts.Digest.byteSize] at ha
    omega
  have hT := tr_frame hB hO0 (by tn) (by omega) hret3_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call hN hRd hO0 hlim htr hro hret3_14 hret3_19 hret3_15
    (fun a ha => .inl (hout a ha)) keep3_1 hT.1 hT.2
  -- the values: the halves, the next root, the level's values and the run kept
  obtain ⟨hC, hS, h25, hx8, -, hOk⟩ := hF.down
  obtain ⟨hv, hlen, hel, hRun⟩ := hOk hc_1
  have hv2 : hv.length = 2 := by rw [← hlen]; exact hl2 hc_1
  obtain ⟨pg0, pg1⟩ := pair_get hel hv2
  have hH3 : HeapKept env M m3 := HeapKept.of_frame hret3_14 hnM fun b hb => by have := hout b hb; omega
  have hV3 := vals_keep hC hS hN.lv.aV hN.lv.rV hN.lv.g.1 hH3 h704
    (fun a h1 h2 => rd1 a h1 fun ha => by have := hout a ha; omega)
    (fun y h1 h2 => rd1 y (by omega) fun ha => by have := hout y ha; omega) hP.down.2.2.2.2.2.1
  have hR3 := runAt_cAfter (runAt_call hRun hB.2.2.1 hH3 fun y hy =>
    rd1 y (by omega) fun ha => by have := hout y ha; omega)
  have hD3 : DigestAt m3 (top + 18446744073709551368#64)
      (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))) := by
    refine ⟨by simp [Model.digestFromHalvesRust, Model.length_toLeBytes], ?_⟩
    rw [pg0, pg1]; exact hret3_16
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, hRd1, hN1⟩,
    rb_frame hRB hN.lv.g.1 hret3_14 (fun b hb => by have := hout b hb; omega) (by omega) (by omega)
      fun a h1 h2 h3 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
        have := hout a ha; omega,
    by unfold Ground; rw [keep3_1 _ (Tactic.le_of_toNat (by tn)) fun ha => by have := hout _ ha; omega]; exact hg,
    ⟨by rw [len_keep (FH (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.1,
    by rw [len_keep (FH (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2⟩,
    by unfold GLen; rw [len_keep (FH (18446744073709551320#64 + 16#64) (by decide) (by decide))]
       exact hGL⟩,
    by rw [FH _ (by decide) (by decide)]; exact hw, hx9,
    by rw [len_keep (FH (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hrl⟩,
    s, rate, rest', c, al, rs, sub, nb, _, hV3.1, hV3.2, h25, hD3, hx8, hR3⟩

set_option rv_sym.heap true in
/-- **`next_scalars(fold_count)` with values** (steps 279 to 284) into the slot `sp + 0x1e8`: `ns3_okB` with `mR`'s
    run split at the call, the next root kept. -/
theorem ns3_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, N3F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N2F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN⟩, hRB, hg, hmu, hGL⟩, hw, hx9, hrl⟩, s, rate, rest', c, al,
    rs, sub, nb, nr, hC, hS, h25, hD, hx8, tk, hGk, hTk⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have h704 : 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hF : (M.getMem (top + 18446744073709551144#64)).toNat = FOf (LOf regs) lv := by
    rw [← hRd.2]; exact (xl_get hRB.1).2.2.2.1
  have hbF : (env.next M).toNat + nsN (FOf (LOf regs) lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (nsN (FOf (LOf regs) lv) + kR regs m lv) ≤ _ at hb
    generalize kR regs m lv = P at hb
    generalize nsN (FOf (LOf regs) lv) = S at hb ⊢
    omega
  have hSl := fun r r2 r10 r11 => slot_ns1e8 (M := M) (regs := regs) r hB.2.2.1 hlim htr hnM r2 r10 r11
  have hn := hns tk
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 hw8)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hRB (And.intro hmu (And.intro hw (And.intro hx9 (And.intro hrl hGL))))))))))
  have hZ := PLift.up (And.intro hC (And.intro hS (And.intro h25 (And.intro hD (And.intro hx8
    (And.intro hGk hTk))))))
  clear hN hRd h26 h22 h27 hRB hmu hw hx9 hrl hGL hC hS h25 hD hx8 hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 hsp hg
  rv_symT hp stop [570] with [hL, hlim] using [hn]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hg
  · rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hF)]
    exact hbF
  all_goals try (
    refine nsS_of ⟨by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hw8]
                      exact hZ.down.2.2.2.2.2.2,
      hSl _ (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hw8)⟩)
  rw [hw8] at *
  obtain ⟨hN, hRd, h26, h22, h27, hRB, hmu, hw, hx9, hrl, hGL⟩ := hX.down
  obtain ⟨hC, hS, h25, hD, hx8, hGk, -⟩ := hZ.down
  have hlay := env.layout
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call hN hRd hO0 hlim htr hro hret1_14 hret1_36 hret1_15 (fun a ha => by nsout)
    keep1_1 hT1 hret1_29
  have hn1 := hret1_33
  rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hF)] at hn1
  -- the level's values and the next root kept by the call
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hH1 : HeapKept env M m1 := HeapKept.of_frame hret1_14 hnM fun b ha => by
    have hd : (top.toNat ≤ b.toNat + 248 ∧ b.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize b := by nsout
    rcases hd with h | h
    · omega
    · unfold InRange at h; omega
  have rd2 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 216 → m1.getMem a = M.getMem a :=
    fun a h1 h2 => rd1 a h1 fun ha => by
      have hd : (top.toNat - 216 ≤ a.toNat ∧ a.toNat < top.toNat - 192) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize a := by nsout
      rcases hd with h | h
      · omega
      · unfold InRange at h; omega
  have hV1 := vals_keep hC hS hN.lv.aV hN.lv.rV hN.lv.g.1 hH1 h704
    (fun a h1 h2 => rd2 a h1 (by omega))
    (fun y h1 h2 => rd1 y (by omega) fun ha => by
      have hd : (top.toNat ≤ y.toNat + 248 ∧ y.toNat + 104 < top.toNat) ∨
          InRange (regs .x10) Layouts.Transcript.byteSize y := by nsout
      rcases hd with h | h
      · omega
      · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega)
    hP.down.2.2.2.2.2.1
  have e368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
  have hD1 : DigestAt m1 (top + 18446744073709551368#64) nr :=
    Transcript.digest_keep hD fun y h1 h2 => rd2 y (by rw [toNat_alignToDword, e368] at h1; omega)
      (by rw [e368] at h2; omega)
  have hQ := nsQ_readN (a := top + 18446744073709551400#64) (T := regs .x10) (n := FOf (LOf regs) lv) hret1_34
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hF)
  have hF1 : (m1.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (slTag top)) ∧
      (m1.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ high : List E,
        (m1.getMem (slLen top)).toNat = high.length ∧ EListAt m1 (m1.getMem (slPtr top)) (high.map Model.limbs) ∧
        RunAt env m1 (regs .x10) G (mH (lvd regs cfg basis lv rate rest' s c al rs sub) nr high)) := by
    rcases hrun : (Model.TM.nextScalars (FOf (LOf regs) lv)).run tk with _ | ⟨xs, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (run_none hrun), hret1_35⟩, fun h => absurd (hQ.1 hrun) h⟩
    · obtain ⟨⟨ptr, cap, hv, -⟩, hT'⟩ := hQ.2 xs t' hrun
      refine ⟨fun h => absurd h (vec_tag hv), fun _ => ⟨xs, ?_, ?_, runAt_some
        (f := mH (lvd regs cfg basis lv rate rest' s c al rs sub) nr) hGk hrun hT'⟩⟩
      · have hl := hv.len_eq
        have := hv.len_le
        have := hv.cap_lt
        rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl
        simp only [BitVec.reduceAdd] at hl
        rw [hl, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by simp at *; omega)]
      · have hp8 := hv.ptr_eq
        rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hp8
        simp only [BitVec.reduceAdd] at hp8
        rw [hp8]; exact hv.elems
  refine hok _ _ ⟨⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1,
    hret1_30⟩, ?_, hret1_31,
    fun h => by
      have := hret1_32 h
      rw [show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 by
        rw [BitVec.add_assoc]; rfl] at this
      exact this.trans hF,
    ⟨by rw [len_keep (FH (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.1,
    by rw [len_keep (FH (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2⟩,
    by unfold GLen; rw [len_keep (FH (18446744073709551320#64 + 16#64) (by decide) (by decide))]
       exact hGL⟩,
    by rw [FH _ (by decide) (by decide)]; exact hw, hx9,
    by rw [len_keep (FH (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hrl⟩,
    s, rate, rest', c, al, rs, sub, nb, nr, hV1.1, hV1.2, h25, hD1, hx8, hF1⟩
  refine rb_frame hRB hN.lv.g.1 hret1_14 (fun b ha => ?_) ?_ (by omega) fun a h1 h2 h3 => ?_
  · have hd : (top.toNat ≤ b.toNat + 248 ∧ b.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize b := by nsout
    rcases hd with h | h
    · omega
    · unfold InRange at h; omega
  · exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
  · clear hn1 hbF
    refine rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    have hd : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := by nsout
    rcases hd with h | h
    · omega
    · unfold InRange at h; omega

end Rv64mc.Proof.Whir.VerifyWhirW
