/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinA

  The final level's first three calls in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 649 to 693), the twins of `VerifyWhirB.f1_okB`, `f2_okB` and `f3_okB`: from `MidDefs.BFF` (its
  values with the block length in `x8`) through `Fi1F` and `Fi2F` to `Fi3F`, each `Err` exit to `XF`. The level's run
  after `Subspace::new` is `next_scalars(2^mu + F)`, then `fG` (`fTail_eq`): `next_scalars` (`NsF`) returns the
  folded scalars where the mirror does, its `Err` tag where it fails (its payload `NsPay`'s); `grind_check(17)`
  (`GcF`) fails exactly where the mirror's does; `sample_queries(q)` (`SqFE`) returns the positions at the block
  length `x8` holds. The claim's first limb moves from `x25` to `x21` (step 649), which every call keeps.

  The level's values (`LvC`, `SubF`) are kept by each call and spill: they write the frame's slot `sp + 0x1e8`, the
  spill `sp + 0x118` and the transcript, which miss the heap below `NEXT`, the frame words `[top - 392, top - 248)`
  and the root (`vals_keep`). The folded scalars lie below `NEXT` (`Fi2B`'s `FdB`), so the heap keeps them.

  ## Main definitions

  * `Fi1F`, `Fi2F`, `Fi3F`

  ## Main results

  * `fa_cnt`, `fa_vals_keepN`, `fa_vals`, `fa_run_fG`, `fa_run_fQ`, `f1_okF`, `f2_okF`, `f3_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirW.MidA
import Rv64mc.Proof.Whir.VerifyWhirW.MidD
import Rv64mc.Proof.Whir.VerifyWhirB.FinAB

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB BInvB Fi1B Fi2B Fi3B RB GcW muOf qOf leafN LOf FOf aOf cN finK fA fS
  rb_frame sp_base xb_fit q_pos qs_bound fin_last folds_le fold_sum leaf_word xl_get finK_eq one_shl_eq cnt_word
  live_of_vecT spill_scr nsN_eq sqN_eq len_keep)
open Rv64mc.Proof.Whir.VerifyWhirT (BInv F1Inv F2Inv F3Inv FinM fin_call fin_slot hdrs_keep)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## The invariants -/

/-- **After `next_scalars(2^mu + F)` with values** (step 659): `Fi1B`; `LvC`, `SubF`; the claim's first limb in
    `x21`; the block length in `x8`; on `Err` the run fails and the payload is not `Ok`'s niche, else the slot holds
    the folded scalars and the run is `fG`'s. -/
def Fi1F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Fi1B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat),
    LvC env top regs cfg lv s rate rest c al rs nb M ∧ SubF env top regs al sub M ∧ R .x21 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ folded : List E,
      (M.getMem (slLen top)).toNat = folded.length ∧ EListAt M (M.getMem (slPtr top)) (folded.map Model.limbs) ∧
      RunAt env M (regs .x10) G (fG (lvd regs cfg basis lv rate rest s c al rs sub) folded))

/-- **After the grind with values** (step 669): `Fi2B`; `LvC`, `SubF`, `x21`, `x8`; the folded scalars at `x23`;
    unless `grind_check` returned `Ok`'s niche in `x10` the run fails, else it is `fQ`'s. -/
def Fi2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Fi2B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (folded : List E),
    LvC env top regs cfg lv s rate rest c al rs nb M ∧ SubF env top regs al sub M ∧ R .x21 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧ FoldF M top (R .x23) folded ∧
    (R .x10 ≠ 18446744073709551615#64 → G = none) ∧
    (R .x10 = 18446744073709551615#64 →
      RunAt env M (regs .x10) G (fQ (lvd regs cfg basis lv rate rest s c al rs sub) folded))

/-- **After `sample_queries` with values** (step 694): `Fi3B`; `LvC`, `SubF`, `x21`, `x8`; the folded scalars at
    `x23`; on `Err` the run fails and the payload is not `Ok`'s niche, else the slot holds the queries (live) and the
    run is `fM`'s. -/
def Fi3F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Fi3B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (folded : List E),
    LvC env top regs cfg lv s rate rest c al rs nb M ∧ SubF env top regs al sub M ∧ R .x21 = (Model.limbs c).1 ∧
    R .x8 = (lvd regs cfg basis lv rate rest s c al rs sub).blockLength ∧ FoldF M top (R .x23) folded ∧
    (M.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay M (slTag top)) ∧
    (M.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ qs : List (BitVec 64),
      SV env WordsAt 8 M (M.getMem (slTag top)) (M.getMem (slPtr top)) (M.getMem (slLen top)) 0 qs ∧
      RunAt env M (regs .x10) G (fM (lvd regs cfg basis lv rate rest s c al rs sub) folded qs))

/-! ## The values -/

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **The folded scalars' count** is the mirror's, `2^mu + F`. -/
theorem fa_cnt {env : Env} {top fp : Word} {regs : Reg → Word} {N0 lv k : Nat} {M : MachineState}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E} {rate : Nat} {rest : List (ℕ × ℕ)}
    {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust}
    (hRB : RB env top regs fp N0 lv (FOf (LOf regs) lv) k M) (hA : EVecF M (VerifyWhirW.hA top) al)
    (hmu : muOf regs lv < 64) :
    2 ^ (((lvd regs cfg basis lv rate rest s c al rs sub).logN -
        (lvd regs cfg basis lv rate rest s c al rs sub).alphas.length) % 64) +
      (lvd regs cfg basis lv rate rest s c al rs sub).foldCount = cN regs lv := by
  show 2 ^ ((LOf regs - al.length) % 64) + FOf (LOf regs) lv = _
  rw [md_mu_eq hRB hA, Nat.mod_eq_of_lt hmu]

set_option hygiene false in
/-- A word of the three headers, read through `hk`. -/
local macro "hdw" : tactic => `(tactic| (
  apply hk <;> simp only [VerifyWhirW.hA, VerifyWhirW.hG, VerifyWhirW.hR, BitVec.add_assoc, BitVec.reduceAdd] <;>
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega))

/-- **The level's values kept** by a memory keeping the heap below `NEXT`, the frame words `[top - 392, top - 248)`
    (the claim's second limb, the subspace, the three headers), the rates' pointer and the root: `vals_keep` for parts
    that spill below `top - 392`. -/
theorem fa_vals_keepN {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv : Nat}
    {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E} {al : List E} {rs : List FoldRound}
    {nb : Nat} {sub : Model.SubspaceRust} {M X : MachineState}
    (hC : LvC env top regs cfg lv s rate rest c al rs nb M) (hS : SubF env top regs al sub M)
    (vA : VecT env M (VerifyWhirW.hA top) 16) (vR : VecT env M (VerifyWhirW.hR top) 32)
    (vG : VecT env M (VerifyWhirW.hG top) 80) (hH : HeapKept env M X) (htop : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 392 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hrt : ∀ y : Word, (regs .x15).toNat ≤ y.toNat → y.toNat < (regs .x15).toNat + 32 → X.getMem y = M.getMem y)
    (h8 : (regs .x15).toNat % 8 = 0) (h70 : X.getMem (rpSlot top) = M.getMem (rpSlot top)) :
    LvC env top regs cfg lv s rate rest c al rs nb X ∧ SubF env top regs al sub X := by
  obtain ⟨hRd, hc2, hBB⟩ := hC
  obtain ⟨ca, pa, -⟩ := hdr_eq (M := M) (X := X) (a := VerifyWhirW.hA top) (by hdw) (by hdw) (by hdw)
  obtain ⟨cr, pr, -⟩ := hdr_eq (M := M) (X := X) (a := VerifyWhirW.hR top) (by hdw) (by hdw) (by hdw)
  obtain ⟨cg, pg, -⟩ := hdr_eq (M := M) (X := X) (a := VerifyWhirW.hG top) (by hdw) (by hdw) (by hdw)
  have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  refine ⟨⟨rdF_keep hRd vA vR vG hH htop
    (fun a h1 h2 => hk a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2) hrt h8 h70, ?_, ?_⟩,
    hS.1, subAt_keep hS.2 hH (by omega) fun b h1 h2 => hk b (by omega) (by omega)⟩
  · rw [hk _ (by unfold c2Slot; tn) (by unfold c2Slot; tn)]; exact hc2
  · unfold BufBelow at hBB ⊢
    rw [ca, pa, cr, pr, cg, pg]
    exact hBB

/-- **The level's values kept** across a call of the final level from the frame (`fin_call`'s two readings): `LvC`
    and `SubF`, through the heap below `NEXT`, the frame words below `top - 248` and the root, which the call does
    not write. -/
theorem fa_vals {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    {cfg : Model.WhirConfigRust} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E} {al : List E}
    {rs : List FoldRound} {nb : Nat} {sub : Model.SubspaceRust} {out' : Word → Prop}
    (hC : LvC env top regs cfg lv s rate rest c al rs nb M) (hS : SubF env top regs al sub M)
    (hF : FinM env ret top regs m lv M) (hH : HeapKept env M X) (htop : 704 ≤ top.toNat)
    (hro : top.toNat ≤ (regs .x15).toNat) (hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize)
    (h8 : (regs .x15).toNat % 8 = 0)
    (hout : ∀ a, out' a → (top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x10) Layouts.Transcript.byteSize a)
    (rd2 : ∀ a : Word, top.toNat - 704 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a)
    (rd : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a) :
    LvC env top regs cfg lv s rate rest c al rs nb X ∧ SubF env top regs al sub X :=
  vals_keep hC hS hF.1.aV hF.1.rV hF.1.g.1 hH htop
    (fun a h1 h2 => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2)
    (fun y h1 h2 => rd2 y ((Nat.sub_le _ _).trans (hro.trans h1)) fun ho => by
      rcases hout y ho with h | h
      · omega
      · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega) h8

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **The final level's `next_scalars` with values** (steps 649 to 658): `f1_okB` with the level's run split at the
    call, the claim's first limb moved to `x21`. -/
theorem f1_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, Fi1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1318, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, BFF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨hBB, hfin⟩, s, rate, rest', c, al, rs, sub, hC, hS, h25c, hbl, tk, hGk, hTk⟩
  have hlast := fin_last hBB hfin
  obtain ⟨hBI, hXL, hg, hal, hXB, -⟩ := hBB
  obtain ⟨h2, -, -, h18, h11, -, h10, h9, -, h26, h22, hfull, h27, h200, hV1, hl1, -, hV2, hl2, -, hRd, hLv⟩ := hBI
  obtain ⟨-, -, hlvL, hcap, -, -, -⟩ := xl_get hXL
  have hlen := DeriveConfigW.length_foldsOf (LOf regs)
  have hadm := DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1
  have hL30 : LOf regs ≤ 30 := hadm.2.1
  have hF46 := folds_le (LOf regs) lv hlvL
  have hrl : (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv := by rw [hfull]; exact hcap
  have hF : (X.getMem (top + 18446744073709551144#64)).toNat = FOf (LOf regs) lv := by rw [← hRd.2]; exact hcap
  have hx9 : (R .x9).toNat = leafN lv (FOf (LOf regs) lv) := by
    have e144 : X.getMem (top + 18446744073709551144#64) = BitVec.ofNat 64 (FOf (LOf regs) lv) := by
      apply BitVec.eq_of_toNat_eq
      rw [hF, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h9, h10, hLv.w.1, e144]
    exact leaf_word (by omega) hF46.1 hF46.2
  have hmu0 : (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := by
    have hfs := fold_sum hlvL hadm.1
    rw [h200, hLv.w.2.2.2.2.2.2.2.2.1, BitVec.toNat_sub]
    change _ = (regs .x11).toNat - (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv)
    have := (regs .x11).isLt
    have hal' : (vecLen X (top + 18446744073709551296#64)).toNat =
        aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv := hal
    rw [hal']
    change (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv) + 2 ≤ (regs .x11).toNat at hfs
    omega
  have hmuL : muOf regs lv ≤ 30 := by unfold muOf; omega
  have hcnt : ((1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat) + R .x11).toNat =
      cN regs lv := cnt_word hmu0 hmuL (by rw [h11]; exact hF) hF46.2
  have h25 : (1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat : Word) =
      BitVec.ofNat 64 (2 ^ muOf regs lv) := one_shl_eq hmu0 (by omega)
  have hmu : (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv :=
    ⟨hmu0, by rw [hl1, hmu0], by rw [hl2, hmu0], hrl⟩
  have hcN := fa_cnt (cfg := cfg) (basis := basis) (rate := rate) (rest := rest') (s := s) (c := c) (rs := rs)
    (sub := sub) ⟨hXL, hal, hXB⟩ hC.1.2.1 (by omega)
  rw [fTail_eq, hcN] at hGk
  have hB := hLv.base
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
  have hbN : (env.next X).toNat + VerifyWhirB.nsN (cN regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hXB
    rw [finK_eq] at hb
    generalize fA regs m lv = P at hb
    generalize VerifyWhirB.nsN (cN regs lv) = S at hb ⊢
    omega
  have hSl := fun r r2 r10 r11 => slot_ns1e8 (M := X) (regs := regs) r hB.2.2.1 hlim htr hnM r2 r10 r11
  have hn := hns tk
  have hP := PLift.up hpre
  clear hpre
  have hx18 : R .x18 = BitVec.ofNat 64 lv := by rw [h18, ← hfin]; exact hLv.w.1
  have hx8 := hLv.w.2.2.2.2.2.2.2.2.2.2.2.1
  rv_introT h2
  have hX := PLift.up (And.intro (And.intro hLv (And.intro hV1 hV2)) (And.intro hx18 (And.intro h26
    (And.intro h22 (And.intro h27 (And.intro hXL (And.intro hal (And.intro hXB (And.intro hmu hx9)))))))))
  have hZ := PLift.up (And.intro hC (And.intro hS (And.intro h25c (And.intro hbl (And.intro hGk hTk)))))
  clear hLv hV1 hV2 hx18 h26 h22 h27 h18 hfin hXL hal hXB hmu hx9 hC hS h25c hbl hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 hsp hg
  rv_symT hp stop [1318] with [hL, hlim] using [hn]
  · rg; exact hg
  · rw [nsN_eq (by rg; exact hcnt)]
    exact hbN
  all_goals try (
    refine nsS_of ⟨by rg; rw [hx8]; exact hZ.down.2.2.2.2.2,
      hSl _ (by rg) (by rg) (by rg; exact hx8)⟩)
  rw [hx8] at *
  obtain ⟨hF, hx18, h26, h22, h27, hXL, hal, hXB, hmu, hx9⟩ := hX.down
  obtain ⟨hC, hS, h25c, hbl, hGk, -⟩ := hZ.down
  have hlay := env.layout
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  have hout : ∀ a, NextScalar.Out Layouts.ResultVecE.byteSize (updReg (Tactic.rf (R Reg.x0) L.s39.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551400#64) (regs Reg.x10)
      (1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat + R Reg.x11) (R Reg.x13) (R Reg.x14)
      (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (R Reg.x19) (regs Reg.x10) (R Reg.x25) (R Reg.x22) (R Reg.x23)
      (R Reg.x24) (1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat) (R Reg.x26) (R Reg.x27)
      (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 2636#64)) X a →
      (top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩
  obtain ⟨hF1, rd2, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_36 hret1_15 hout keep1_1 hT1 hret1_29
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = X.getMem a :=
    fun a h1 h2 _ _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (by omega) hk _ (.inr (.inr rfl))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      m1.getMem (top + c) = X.getMem (top + c) := fun c h1 h2 => by
    have e := VerifyWhirT.fr_toNat_f (c := c) (by omega : 704 ≤ top.toNat) h1
    exact rd _ (by omega) (by omega)
  have hn1 := hret1_33
  rw [nsN_eq (by rg; exact hcnt)] at hn1
  -- the level's values kept by the call; the folded scalars from `next_scalars`' contract
  have hH1 : HeapKept env X m1 := HeapKept.of_frame hret1_14 hnM fun b hb => by
    rcases hout b hb with h | h
    · omega
    · unfold InRange at h; omega
  have hV := fa_vals hC hS hF hH1 h704 hro hP.down.2.2.2.2.2.2.2.1 hP.down.2.2.2.2.2.1 hout rd2 rd
  have hQ := nsQ_readN (a := top + 18446744073709551400#64) (T := regs .x10) (n := cN regs lv) hret1_34
    (by rg) (by rg) (by rg; exact hcnt)
  have hF2 : (m1.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (slTag top)) ∧
      (m1.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ folded : List E,
        (m1.getMem (slLen top)).toNat = folded.length ∧
        EListAt m1 (m1.getMem (slPtr top)) (folded.map Model.limbs) ∧
        RunAt env m1 (regs .x10) G (fG (lvd regs cfg basis lv rate rest' s c al rs sub) folded)) := by
    rcases hrun : (Model.TM.nextScalars (cN regs lv)).run tk with _ | ⟨xs, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (run_none hrun), hret1_35⟩, fun h => absurd (hQ.1 hrun) h⟩
    · obtain ⟨⟨ptr, cap, hv, -⟩, hT'⟩ := hQ.2 xs t' hrun
      refine ⟨fun h => absurd h (vec_tag hv), fun _ => ⟨xs, ?_, ?_, runAt_some
        (f := fG (lvd regs cfg basis lv rate rest' s c al rs sub)) hGk hrun hT'⟩⟩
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
  refine hok _ _ ⟨⟨⟨rfl, hx8, hx18, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, hF1, hret1_30⟩,
    ?_, hret1_31,
    ⟨by rw [kF _ (by decide) (by decide)]; exact hmu.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hmu.2.2.2⟩,
    h25, hx9, fun h => by
      have := hret1_32 h
      rw [show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 by
        rw [BitVec.add_assoc]; rfl] at this
      exact this.trans hcnt⟩, s, rate, rest', c, al, rs, sub, _, hV.1, hV.2, h25c, hbl, hF2⟩
  refine rb_frame ⟨hXL, hal, hXB⟩ hF.1.g.1 hret1_14 (fun b hb => ?_) ?_ (by omega)
    fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  · rcases hout b hb with h | h
    · omega
    · unfold InRange at h; omega
  · rw [finK_eq]
    exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))

/-! ## The run past the grind and `sample_queries` -/

section Run

variable (d : LvD) (folded : List E) (t : Model.TState)

theorem fa_run_fG_none (h : (Model.TM.grindCheck 17).run t = none) : (fG d folded).run t = none := by
  unfold fG; exact run_none h

theorem fa_run_fG {t' : Model.TState} (h : (Model.TM.grindCheck 17).run t = some ((), t')) :
    (fG d folded).run t = (fQ d folded).run t' := by
  unfold fG; rw [run_some h]

theorem fa_run_fQ_none
    (h : (Model.sampleQueriesRust d.blockLength (d.config.queries.getD d.level 0)).run t = none) :
    (fQ d folded).run t = none := by
  unfold fQ; exact run_none h

theorem fa_run_fQ {qs : List (BitVec 64)} {t' : Model.TState}
    (h : (Model.sampleQueriesRust d.blockLength (d.config.queries.getD d.level 0)).run t = some (qs, t')) :
    (fQ d folded).run t = (fM d folded qs).run t' := by
  unfold fQ; rw [run_some h]

end Run

set_option rv_sym.heap true in
/-- **The final level's scalars checked with values** (steps 659 to 668): `f2_okB` with the run: `next_scalars`'
    `Err` to the exit with its payload, the count spilled, `grind_check(17)` (`GcF`) at the run's state. -/
theorem f2_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need) (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fi2F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1338, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1318, ret, top⟩ :: rest, R, X⟩ := by
  intro R M ⟨⟨⟨h2, h20, h18, h27, h26, h22, hF, hV⟩, hRB, hg, hFV, h25, hx9, hcn⟩, s, rate, rest', c, al, rs, sub,
    nb, hC, hS, h21, hbl, hErr, hOk⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  by_cases hz : M.getMem (slTag top) = 18446744073709551615#64
  · -- `next_scalars`' `Err`: its payload to the exit
    obtain ⟨hGn, hPay⟩ := hErr hz
    subst hGn
    have hpay := hPay hz
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hpay hz
    clear hErr hOk hC hS h21 hbl hPay hpre hV hRB hg hFV h25 hx9 hcn
    have hR := And.intro h2 h20
    rv_introT hR
    clear h18 h27 h26 h22
    rv_symT hp stop [1250, 1328] with [hL, hlim]
    · exact hexit _ _ ⟨rfl, hB, hpay⟩
    · exact absurd hz hc
  obtain ⟨folded, hfl, hfe, tk, hGk, hTk⟩ := hOk hz
  clear hErr hOk
  have hgc' := hgc tk
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h20
  rv_introT hR
  have hX := PLift.up (And.intro hF (And.intro hV (And.intro h18 (And.intro h27 (And.intro h26 (And.intro h22
    (And.intro hRB (And.intro hg (And.intro hFV (And.intro h25 (And.intro hx9 hcn)))))))))))
  have hZ := PLift.up (And.intro hC (And.intro hS (And.intro h21 (And.intro hbl (And.intro hfl (And.intro hfe
    (And.intro hGk hTk)))))))
  clear hF hV h18 h27 h26 h22 hRB hg hFV h25 hx9 hcn hC hS h21 hbl hfl hfe hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 1338] with [hL, hlim] using [hgc']
  all_goals
    obtain ⟨hF, hV, h18, h27, h26, h22, hRB, hg, hFV, h25, hx9, hcn⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact absurd hc hz
  all_goals
    have hsl := fin_slot (a := top + 18446744073709551192#64) (v := M.getMem (top + 18446744073709551416#64)) hF hO0
      hlim (by tn) (by tn) (.inr (.inl ⟨by tn, by tn⟩))
    have e1 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 424 ∨ top.toNat ≤ x.toNat →
        (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))).getMem x =
          M.getMem x := fun x hx =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e1 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e1 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e1 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  · exact hg
  · exact sp_base hsl.1.1.base hP.down hre hnx (by omega) hCB.sp
  · have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hP.down.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have trM := tr_keep hZ.down.2.2.2.2.2.2.2 ha360 htr hB.2.2.1.2.1
      (by rw [hsl.2]) fun b hb => e1 b (hb.imp (fun h => by omega) fun h => by omega)
    refine gcS_of ⟨by rg; exact trM, by rg; exact ⟨by rw [e704]; omega, by simpa using ha360⟩,
      by rg; exact (hsl.1.1.base.2.2.1.2.1).imp_right fun h => le_trans (by rw [e704]; omega) h, by rg; decide⟩
  obtain ⟨hF1, n1⟩ := hsl
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have o2' := o2
  simp only [Layouts.Transcript.byteSize] at o2'
  have hgo : ∀ a, GrindCheck.Out (updReg (Tactic.rf (R Reg.x0) L.s40.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (regs Reg.x10) (17#64) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18)
      (18446744073709551615#64) (regs Reg.x10) (R Reg.x21) (R Reg.x22) (M.getMem (top + 18446744073709551408#64))
      (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1
      (L.base + 2676#64)) (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))) a →
      InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h
    · exact ⟨by omega, by omega⟩
    · subst h; rw [toNat_add_ofNat (by omega)]; exact ⟨by omega, by omega⟩
  obtain ⟨hF2, rd, rd3⟩ := fin_call hF1 hO0 hlim htr hro hret1_14 hret1_33 hret1_15 (fun a ha => .inr (hgo a ha))
    keep1_1 hT1 hret1_29
  have hno : ∀ a : Word, a.toNat < top.toNat → ¬ GrindCheck.Out (updReg (Tactic.rf (R Reg.x0) L.s40.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (regs Reg.x10) (17#64) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18)
      (18446744073709551615#64) (regs Reg.x10) (R Reg.x21) (R Reg.x22) (M.getMem (top + 18446744073709551408#64))
      (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1
      (L.base + 2676#64)) (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))) a :=
    fun a ha h => by have := hgo a h; unfold InRange at this; omega
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have kS : ∀ a : Word, a.toNat ≠ top.toNat - 424 →
      (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))).getMem a = M.getMem a :=
    fun a ha => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 h3 _ =>
    (rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) (hno a (h2.trans_le (Nat.sub_le _ _)))).trans
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 (VerifyWhirT.spill_in (by rw [e]; exact e1192))))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      c ≠ 18446744073709551192#64 → m1.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e := VerifyWhirT.fr_toNat_f (c := c) (by omega : 704 ≤ top.toNat) h1
    rw [rd _ (by omega) (hno _ (by omega))]
    refine kS _ fun h => h3 (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inr (.inr rfl))
  have hS := VerifyWhirT.sliceE_of_vecT (hV hc) hnM
  have hcN := hcn hc
  have hlv := live_of_vecT (hV hc)
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  have k1192 : m1.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551416#64) :=
    (rd _ (by omega) (hno _ (by omega))).trans MachineState.getMem_setMem_eq
  rw [pS, lS, show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide,
    show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at hS hlv
  rw [← k1192] at hS
  have hcp : 0 < cN regs lv := by have := Nat.two_pow_pos (muOf regs lv); unfold cN; omega
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rwa [n1] at this
  have hF1' : env.Frame top Tactic.F M
      (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))) :=
    VerifyWhirT.fr_store (Env.Frame.refl hnM) (by tn) (by tn)
  have h704 : 704 ≤ top.toNat := by omega
  have hRB1 := rb_frame (k' := fA regs m lv) hRB hF.1.g.1 hF1' (fun _ h => h.elim) (Nat.le_of_eq (by rw [n1])) h704
    fun a _ _ h3 => kS a fun e => h3 (spill_scr e h704)
  have hb31 : (env.next m1).toNat ≤ (env.next M).toNat := by simpa using hret1_31
  have hbd := hlv (by rw [hcN]; exact Nat.pos_iff_ne_zero.1 hcp)
  -- the values: kept by the spill and the call; the grind's verdict from its contract
  obtain ⟨hC, hS', h21, hbl, hfl, hfe, hGk, hTk⟩ := hZ.down
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have hH2 := HeapKept.of_frame hret1_14 (by rw [n1]; exact hnM) fun a ha => by
    have := hgo a ha; unfold InRange at this; rw [n1]; omega
  have hHk : HeapKept env M m1 := ⟨hn1, fun b hb =>
    (hH2.2 b (by rw [n1]; exact hb)).trans (e1 b (.inl (by omega)))⟩
  have hVk := fa_vals_keepN hC hS' hF.1.aV hF.1.rV hF.1.g.1 hHk h704
    (fun a h1 h2 => (rd3 a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2).trans
      (kS a (by omega)))
    (fun y h1 h2 => (rd y ((Nat.sub_le _ _).trans (hro.trans h1)) fun ho => by
      have := hgo y ho; unfold InRange at this; unfold Apart at hrT
      simp only [Layouts.Transcript.byteSize] at this hrT; omega).trans (kS y (by omega)))
    hP.down.2.2.2.2.2.1
    ((rd3 (top + 18446744073709551024#64) (by tn) (by tn)).trans (kS _ (by tn)))
  have hQ := md_gcQ_read17 (T := regs .x10) hret1_32 (by rg) (by rg)
  have hbd' : (M.getMem (slPtr top)).toNat + 16 * (folded.map Model.limbs).length ≤ (env.next M).toNat := by
    rw [List.length_map, ← hfl]; exact hbd
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, h18, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, hS, hF2⟩,
    rb_frame hRB1 hF1.1.g.1 hret1_14 (fun b hb => by have := hgo b hb; unfold InRange at this; omega)
      (by rw [n1]; exact Nat.add_le_add_right hb31 _) h704
      fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) (hno a (h2.trans_le (Nat.sub_le _ _))),
    ⟨by rw [kF _ (by decide) (by decide) (by decide)]; exact hFV.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide) (by decide))]; exact hFV.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide) (by decide))]; exact hFV.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide) (by decide))]
         exact hFV.2.2.2⟩,
    h25, hx9, ⟨by rw [k1192]; exact hcN, by rw [hcN] at hbd; exact hbd.trans hn1⟩⟩,
    s, rate, rest', c, al, rs, sub, nb, folded, hVk.1, hVk.2, h21, hbl,
    ⟨by rw [k1192]; exact hfl, md_elist_below hfe (.inr hbd') hHk⟩,
    fun h => hGk.trans (fa_run_fG_none _ _ _ (hQ.1 h)), fun h => ?_⟩
  obtain ⟨t', hrun, hT'⟩ := hQ.2 h
  exact ⟨t', hGk.trans (fa_run_fG _ _ _ hrun), hT'⟩

set_option rv_sym.heap true in
/-- **The final level's queries sampled with values** (steps 669 to 693): `f3_okB` with the run: `grind_check`'s `Err`
    to the exit (the run fails), `sample_queries(q)` (`SqFE`) at the block length in `x8` (not zero) and
    `derive_config`'s count, the run past it (`fM`'s) or the `Err` tag and its payload. -/
theorem f3_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needP : Nat} (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hsq : SqFE env p L.sampleQueries.idx needS) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fi3F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1388, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi2F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1338, ret, top⟩ :: rest, R, X⟩ := by
  intro R M ⟨⟨⟨h2, h19, h20, h18, h27, h26, h22, hS, hF⟩, hRB, hFV, h25, hx9, hFd⟩, s, rate, rest', c, al, rs, sub,
    nb, folded, hC, hS', h21, hbl, hFo, hErr, hOk⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  by_cases hz : R .x10 = 18446744073709551615#64
  swap
  · -- `grind_check`'s `Err`: the run fails, the verdict to the exit
    have hGn := hErr hz
    subst hGn
    clear hErr hOk hC hS' h21 hbl hFo hpre hRB hFV h25 hx9 hFd hS
    have hR := And.intro h2 (And.intro h19 (And.intro h20 h18))
    rv_introT hR
    clear h27 h26 h22
    rv_symT hp stop [1250, 1362] with [hL, hlim]
    all_goals first | exact absurd hc hz | exact hexit _ _ ⟨rfl, hB, hc⟩
  obtain ⟨tk, hGk, hTk⟩ := hOk hz
  clear hErr hOk
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hx8 := hF.1.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ := hF.1.w.2.2.2.2.2.2.2.1
  have hlv := hF.1.w.2.1
  have hql := hF.1.w.2.2.1
  have hlvL := (xl_get hRB.1).2.2.1
  have hq0 := q_pos hQ hlvL
  have hqw : (M.getMem (M.getMem (top + 18446744073709551104#64) + BitVec.ofNat 64 lv <<< 3)).toNat =
      qOf regs lv := by
    obtain ⟨qs, hqs, hqll, hd⟩ := hQ
    have hlt : lv < (qs.map (BitVec.ofNat 64)).length := by
      rw [List.length_map]; rw [← hql, hqll] at hlv; simp only [BitVec.toNat_ofNat] at hlv
      exact lt_of_lt_of_le hlv (Nat.mod_le _ _)
    rw [VerifyWhirT.shl3_eq, Spec.Whir.DataWords.getMem hd hs0 hlt, List.getElem_map]
    rw [List.length_map] at hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (qs_bound hqs _ (List.getElem_mem hlt)).2]
    simp only [qOf, VerifyWhirB.qsOf, hqs, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hbS : (env.next M).toNat + VerifyWhirB.sqN (qOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (VerifyWhirB.sqN (qOf regs lv) + VerifyWhirB.fS regs m lv) ≤ _ at hb
    generalize VerifyWhirB.fS regs m lv = P at hb
    generalize VerifyWhirB.sqN (qOf regs lv) = S at hb ⊢
    omega
  have hsq' := hsq tk
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 (And.intro h20 (And.intro h18 hz)))
  rv_introT hR
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h27 (And.intro h26 (And.intro h22 (And.intro hRB
    (And.intro hFV (And.intro h25 (And.intro hx9 hFd)))))))))
  have hZ := PLift.up (And.intro hC (And.intro hS' (And.intro h21 (And.intro hbl (And.intro hFo
    (And.intro hGk hTk))))))
  clear hF hS h27 h26 h22 hRB hFV h25 hx9 hFd hC hS' h21 hbl hFo hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have htr' := htr
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 htr' hsp
  rv_symT hp stop [1250, 1388] with [hL, hlim] using [hsq', hpb]
  all_goals
    obtain ⟨hF, hS, h27, h26, h22, hRB, hFV, h25, hx9, hFd⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  all_goals try
    have hj : lv < (M.getMem (top + 18446744073709551112#64)).toNat := by
      have := BitVec.lt_def.1 hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlv.trans (BitVec.isLt _))] at this
    have hq := VerifyWhirT.q_ld hW hQ hj
    first | exact hq.1 | exact hq.2
  · intro _ _ _ _ _ _
    exfalso
    have := BitVec.le_def.1 hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlv.trans (BitVec.isLt _)), hql] at this
    omega
  · rw [sqN_eq (by rg; exact hqw)]
    exact hbS
  all_goals try (
    first
      | refine md_sqS_of (by rg; rw [hx8]; exact hZ.down.2.2.2.2.2.2)
          (md_slot_1e8 _ (by decide) hB.2.2.1 hlim htr hnM (by rg) (by rg) (by rg; exact hx8))
      | (rw [hZ.down.2.2.2.1]; exact md_bl_ne _))
  rw [hx8] at *
  have hT1 : TranscriptAtT env m2 (regs .x10) :=
    ⟨⟨hret2_16, hret2_17, hret2_18, hret2_19⟩, hret2_20, hret2_21, hret2_22, hret2_23, hret2_24⟩
  obtain ⟨hF1, rd2, rd⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_35 hret2_15
    (fun a ha => VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret2_26 ha) keep2_1 hT1 hret2_29
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m2.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk _ (.inr (.inr rfl))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e := VerifyWhirT.fr_toNat_f (c := c) (by omega : 704 ≤ top.toNat) h1
    exact rd _ (by omega) (by omega)
  have k1192 := kF 18446744073709551192#64 (by decide) (by decide)
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := hret2_14.1
  have hb2 := hret2_32
  rw [sqN_eq (by rg; exact hqw)] at hb2
  obtain ⟨-, -, -, -, le2⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m2
  simp only [BitVec.reduceAdd] at le2
  -- the values: kept by the call; the queries from `sample_queries`' contract
  obtain ⟨hC, hS', h21, hbl, hFo, hGk, -⟩ := hZ.down
  have h704 : 704 ≤ top.toNat := by omega
  have hH2 : HeapKept env M m2 := HeapKept.of_frame hret2_14 hnM fun a ha => by
    rcases VerifyWhirT.slot_out (top := top) (tr := regs .x10) (by decide) (by omega) rfl rfl hret2_26 ha with h | h
    · omega
    · unfold InRange at h; omega
  have hVk := fa_vals (rd2 := rd2) (rd := rd) hC hS' hF hH2 h704 hro hP.down.2.2.2.2.2.2.2.1 hP.down.2.2.2.2.2.1
    (fun a ha => VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret2_26 ha)
  have hqq : (lvd regs cfg basis lv rate rest' s c al rs sub).config.queries.getD
      (lvd regs cfg basis lv rate rest' s c al rs sub).level 0 = qOf regs lv := by
    show cfg.queries.getD lv 0 = _
    simp only [qOf, VerifyWhirB.qsOf, md_cfg_queries hcfg, Option.getD_some]
  have hQ := md_sqQ_read (a := top + 18446744073709551400#64) (T := regs .x10)
    (bl := (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength)
    (q := (lvd regs cfg basis lv rate rest' s c al rs sub).config.queries.getD
      (lvd regs cfg basis lv rate rest' s c al rs sub).level 0) hret2_33 (by rg) (by rg)
    (by rg; exact hbl) (by rg; rw [hqq]; exact hqw)
  have hF3 : (m2.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m2 (slTag top)) ∧
      (m2.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ qs : List (BitVec 64),
        SV env WordsAt 8 m2 (m2.getMem (slTag top)) (m2.getMem (slPtr top)) (m2.getMem (slLen top)) 0 qs ∧
        RunAt env m2 (regs .x10) G (fM (lvd regs cfg basis lv rate rest' s c al rs sub) folded qs)) := by
    rcases hrun : (Model.sampleQueriesRust (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength
      ((lvd regs cfg basis lv rate rest' s c al rs sub).config.queries.getD
        (lvd regs cfg basis lv rate rest' s c al rs sub).level 0)).run tk with _ | ⟨qs, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (fa_run_fQ_none _ _ _ hrun), hret2_34⟩, fun h => absurd (hQ.1 hrun) h⟩
    obtain ⟨⟨ptr, cap, hv, hf⟩, hT'⟩ := hQ.2 qs t' hrun
    refine ⟨fun h => absurd h (md_vecAt_tag hv), fun h => ⟨qs, ?_, t', hGk.trans (fa_run_fQ _ _ _ hrun), hT'⟩⟩
    have hl := hv.len_eq
    have hle := hv.len_le
    have hlt := hv.cap_lt
    rw [(hret2_30 h).2] at hl
    have hl' := congrArg BitVec.toNat hl
    have hz64 : qs.length < 2 ^ 64 := lt_of_le_of_lt hle (lt_trans hlt (by decide))
    rw [hqw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64] at hl'
    have e8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
      rw [BitVec.add_assoc]; rfl
    have e16 : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
      rw [BitVec.add_assoc]; rfl
    have := md_sv_of_fresh (sz := 8) hv hf (by omega) (nb := 0) (Nat.zero_le _)
    rw [e8, e16] at this
    exact this
  have hfb : (R .x23).toNat + 16 * (folded.map Model.limbs).length ≤ (env.next M).toNat := by
    rw [List.length_map, ← hFo.1, hFd.1]; exact hFd.2
  refine hok _ _ ⟨⟨⟨rfl, rfl, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, by rw [k1192]; exact hS, hF1,
      fun h => (hret2_30 h).1⟩,
    rb_frame hRB hF.1.g.1 hret2_14 (fun b hb => ?_) ?_ (by omega) fun a h1 h2 _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2,
    ⟨by rw [kF _ (by decide) (by decide)]; exact hFV.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hFV.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hFV.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hFV.2.2.2⟩,
    h25, rfl, hx9, ⟨by rw [k1192]; exact hFd.1, le_trans hFd.2 hn2⟩,
    fun h => ⟨hret2_31 (by rw [hqw]; omega) h, by rw [← le2, (hret2_30 h).2]; exact hqw⟩⟩,
    s, rate, rest', c, al, rs, sub, nb, folded, hVk.1, hVk.2, h21, hbl,
    ⟨by rw [k1192]; exact hFo.1, md_elist_below hFo.2 (.inr hfb) hH2⟩, hF3.1, hF3.2⟩
  · rcases VerifyWhirT.slot_out (top := top) (tr := regs .x10) (by decide) (by omega) rfl rfl hret2_26 hb with h | h
    · omega
    · unfold InRange at h; omega
  · change _ ≤ _ + (VerifyWhirB.sqN (qOf regs lv) + VerifyWhirB.fS regs m lv)
    generalize VerifyWhirB.fS regs m lv = P
    generalize VerifyWhirB.sqN (qOf regs lv) = S at hb2 ⊢
    omega

end Rv64mc.Proof.Whir.VerifyWhirW
