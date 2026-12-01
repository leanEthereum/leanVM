/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinP2

  The final level's glued loop in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template
  steps 824 to 848), the twins of `VerifyWhirB.f15_okB`, `f16_okB` and `gloopB`: from `FinDefs.GLF` (`n` claims left)
  through `GEF` (the claim's `evaluate` returned) back to `GLF` with one claim fewer, or on to `Fc3F` past the last,
  or to `XF` on `evaluate`'s `Err`.

  **Per claim** `g = glued[j]`, `j = glued.len() - n`: `GluedWeight::evaluate` (`GwF`: `GwW` with its functional total
  contract) at the point's tail `(alphas ++ tail)[fold_start..]` (`fp_gw_pre`: the claim's words are the model's, its
  numbers below `2^64` by `WG`'s `GSmall`), its result at the slot `sp + 0x1e8` (`ResultEAt`); its `Err` the run's
  failure (`fp_term_none`) with its payload, not `Ok`'s niche, in `x25`. Else `E::mul(g.scalar, value)` XORed into the
  weight is the fold's next step (`terminal_take_succ`, `fp_term_succ`); past the last claim the fold is the whole
  `terminalWeightRust` (`fp_term_all`), and the run `fP`'s is `fR`'s at it (`fp_fP_some`).

  The values (`TailV`, the point) are kept by both calls, which write the slot, fresh blocks below `sp` or nothing at
  all at or above the stack pointer (`fp_tailV_keep`, `fp_pt_keep`).

  ## Main definitions

  * `fpGwS`, `fpGwQ`, `GwF`, `GEF`

  ## Main results

  * `gwF_of`, `fp_term_succ`, `fp_term_none`, `fp_term_all`, `fp_fP_none`, `fp_fP_some`, `fp_gw_pre`,
    `fp_tailV_keep`, `fp_pt_keep`, `f15_okF`, `f16_okF`, `gloopF`, `glueF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinP

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB (GLB Fc3B FVB FdB ChB X25 GBud GOk GwW MeW muOf LOf FOf aOf cN glen gSum gwN
  gwN_of_words gwBudget_eq gOk_of_words gSum_mono gsum_keep gsum_keep_le gl_keep len80_lt fvals_keep buf_frame
  fold_sum)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM FinM GwPre fin_call tr_frame fr_out hdrs_keep dec80 inc80 glued_live
  own_lower ownSlice_mono shl_w)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## `GluedWeight::evaluate`'s functional form -/

/-- `evaluate`'s functional precondition, sealed for the executor. -/
@[irreducible] def fpGwS (env : Env) (g : Model.GluedWeightRust) (x : List E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  GluedWeightEvaluate.Pre env g x regs m

/-- `evaluate`'s functional postcondition, sealed for the executor. -/
@[irreducible] def fpGwQ (g : Model.GluedWeightRust) (x : List E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  GluedWeightEvaluate.Post g x regs m r' m'

/-- **`GluedWeight::evaluate` with no abort and its value**: `GwW` with the functional contract. -/
def GwF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ g x, HoldsT env p i need
    (fun r m => (GwPre env r m ∧ (m.getMem (r .x11) = 18446744073709551615#64 → m.getMem (r .x11 + 24#64) = r .x13) ∧
        (m.getMem (r .x11) ≠ 18446744073709551615#64 →
          InducedWeightB.PlacedS env m (m.getMem (r .x11 + 8#64)) (m.getMem (r .x11 + 16#64)) 8 ∧
          InducedWeightB.PlacedS env m (m.getMem (r .x11 + 32#64)) (m.getMem (r .x11 + 40#64)) 16) ∧
        Fits env GluedWeightEvaluateB.gwBudget r m) ∧ fpGwS env g x r m)
    (fun regs m r' m' => (True ∧ (env.next m').toNat ≤ (env.next m).toNat + GluedWeightEvaluateB.gwBudget regs m) ∧
      fpGwQ g x regs m r' m')
    (Spec.Whir.SretOut Layouts.ResultE.byteSize)

/-- `GwF` from `GwW` and `GluedWeightEvaluateW.FnT` (unfolded). -/
theorem gwF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : GwW env p i need)
    (hs : ∀ g x, HoldsT env p i need
      (fun regs m => GluedWeightEvaluateT.PreT env regs m ∧ GluedWeightEvaluate.Pre env g x regs m)
      (GluedWeightEvaluate.Post g x) (Spec.Whir.SretOut Layouts.ResultE.byteSize) (Stop := AbortStop)) :
    GwF env p i need := by
  intro g x
  unfold fpGwS fpGwQ
  have hB' : HoldsT env p i need
      (fun r m => GwPre env r m ∧ (m.getMem (r .x11) = 18446744073709551615#64 → m.getMem (r .x11 + 24#64) = r .x13) ∧
        (m.getMem (r .x11) ≠ 18446744073709551615#64 →
          InducedWeightB.PlacedS env m (m.getMem (r .x11 + 8#64)) (m.getMem (r .x11 + 16#64)) 8 ∧
          InducedWeightB.PlacedS env m (m.getMem (r .x11 + 32#64)) (m.getMem (r .x11 + 40#64)) 16) ∧
        Fits env GluedWeightEvaluateB.gwBudget r m)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + GluedWeightEvaluateB.gwBudget regs m)
      (Spec.Whir.SretOut Layouts.ResultE.byteSize) := by
    unfold GwPre; exact hB
  exact (hB'.and_both (hs g x)).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, ⟨hP, hA⟩, hal⟩, hw⟩ =>
      ⟨⟨he, hs', hst, hn, ⟨hP, by have := hP.1; unfold GwPre at this; exact this, hA⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-! ## The terminal weight one claim at a time -/

section Model

open Model

variable {basis : List E → Option E} {F : Nat} {gs : List GluedClaimRust} {pt : List E} {w0 w : E} {j : Nat}
  {g : GluedClaimRust}

/-- **Claim `j` evaluated to `v`**: the fold over the first `j + 1` claims. -/
theorem fp_term_succ (h : (gs.take j).foldlM (terminalFold pt) w0 = some w) (hj : gs[j]? = some g) {v : E}
    (he : g.weight.evaluate (pt.drop g.foldStart) = some v) :
    (gs.take (j + 1)).foldlM (terminalFold pt) w0 = some (w + g.scalar * v) := by
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  rw [terminal_take_succ _ _ _ hjl, h]
  simp only [Option.bind_some, terminalFold, he, Option.bind_eq_bind, Option.pure_def]

/-- **Claim `j`'s evaluation failing** fails the terminal weight. -/
theorem fp_term_none (h : (gs.take j).foldlM (terminalFold pt) w0 = some w) (hj : gs[j]? = some g)
    (he : g.weight.evaluate (pt.drop g.foldStart) = none) (hb : basis (pt.drop F ++ pt.take F) = some w0) :
    terminalWeightRust basis F gs pt = none := by
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have h1 : (gs.take (j + 1)).foldlM (terminalFold pt) w0 = none := by
    rw [terminal_take_succ _ _ _ hjl, h]
    simp only [Option.bind_some, terminalFold, he, Option.bind_eq_bind, Option.bind_none]
  rw [terminalWeightRust_eq_take, hb, Option.bind_some, List.take_length, ← List.take_append_drop (j + 1) gs,
    List.foldlM_append, h1]
  rfl

/-- **Past the last claim** the fold is the terminal weight. -/
theorem fp_term_all (h : (gs.take gs.length).foldlM (terminalFold pt) w0 = some w)
    (hb : basis (pt.drop F ++ pt.take F) = some w0) : terminalWeightRust basis F gs pt = some w := by
  rw [terminalWeightRust_eq_take, hb, Option.bind_some, h]

/-- **`fP` fails where the terminal weight does.** -/
theorem fp_fP_none {d : LvD} {folded tail : List E} {cl : E} {tk : TState}
    (h : terminalWeightRust d.basis (d.config.folds.getD 0 0) d.s.glued (d.alphas ++ tail) = none) :
    (fP d folded tail cl).run tk = none := by
  simp only [fP, h, TM.ofOption]
  rfl

/-- **`fP` is `fR` at the terminal weight.** -/
theorem fp_fP_some {d : LvD} {folded tail : List E} {cl wt : E} {tk : TState}
    (h : terminalWeightRust d.basis (d.config.folds.getD 0 0) d.s.glued (d.alphas ++ tail) = some wt) :
    (fP d folded tail cl).run tk = (fR d folded tail cl wt).run tk := by
  simp only [fP, h, TM.ofOption]
  rfl

end Model

/-! ## `evaluate`'s precondition -/

/-- **`evaluate`'s functional precondition** at the claim `g` at `a` (its words the model's, `GOk`, its numbers small)
    and the point `pt` at `q` (`L` elements, live): the slot and the claim owned, the point's tail from `fold_start`
    as the code passes it (`q + (fold_start << 4)`, `y - fold_start` with `y = L`). -/
theorem fp_gw_pre {env : Env} {M : MachineState} {regs : Reg → Word} {a q y : Word} {L A : Nat}
    {g : Model.GluedClaimRust} {pt : List E}
    (hga : GluedClaimAt env M a g) (hok : GOk env M L A a)
    (hsm : g.foldStart < 2 ^ 64 ∧ ∀ ml qs qw, g.weight = .queries ml qs qw → ml < 64)
    (hpt : EListAt M q (pt.map Model.limbs)) (hlv : env.Live M q (16 * pt.length)) (hlen : pt.length = L)
    (hAL : A ≤ L) (hy : y.toNat = L)
    (h10 : env.Owned M (regs .x2) (regs .x10) 24) (h11 : env.Owned M (regs .x2) (regs .x11) 56)
    (e11 : regs .x11 = a) (e12 : regs .x12 = q + M.getMem (a + 72#64) <<< 4)
    (e13 : regs .x13 = y - M.getMem (a + 72#64)) :
    GluedWeightEvaluate.Pre env g.weight (pt.drop g.foldStart) regs M := by
  obtain ⟨-, hfs, hw⟩ := hga
  have hfs' : M.getMem (a + 72#64) = BitVec.ofNat 64 g.foldStart := hfs
  have hfn : (M.getMem (a + 72#64)).toNat = g.foldStart := by
    rw [hfs', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsm.1]
  have hfA := hok.1
  have hq := hpt.1
  simp only [List.length_map, Layouts.E.byteSize] at hq
  unfold Env.Live at hlv
  have e16 : (q + BitVec.ofNat 64 (16 * g.foldStart)).toNat = q.toNat + 16 * g.foldStart :=
    toNat_add_ofNat (by omega)
  have e12' : regs .x12 = q + BitVec.ofNat 64 (16 * g.foldStart) := by
    rw [e12, shl_w, hfn]; rfl
  refine ⟨h10, h11, e11 ▸ hw, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e13, List.length_map, List.length_drop, hlen]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hfn, hy]; omega), hfn, hy, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  · rw [e12', List.map_drop]; exact Multilinear.OwnSliceT.EListAt.drop hpt _
  · unfold Env.Live
    rw [e12', e16, List.length_drop, hlen]
    simp only [Layouts.E.byteSize]
    rw [hlen] at hlv
    omega
  · cases hg : g.weight with
    | ood point =>
      rw [hg] at hw
      obtain ⟨ht, ptr, cap, hv, -⟩ := hw
      have h0 : M.getMem a = 18446744073709551615#64 := by
        simpa [Layouts.GluedWeight.tagOffset, Layouts.GluedWeight.Ood.tag] using ht
      have h24 := hok.2.1 h0
      have hl : M.getMem (a + 24#64) = BitVec.ofNat 64 (point.map Model.limbs).length := by
        have := hv.len_eq; rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this; exact this
      have hle := hv.len_le
      have hcl := hv.cap_lt
      simp only [List.length_map] at hl hle
      rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hfn] at h24
      show point.length = (pt.drop g.foldStart).length
      rw [List.length_drop, hlen]
      omega
    | queries ml qs qw => exact hsm.2 ml qs qw hg

/-! ## The values kept -/

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **`TailV` kept** by a memory keeping the heap below `NEXT`, the frame words below `top - 248` and the words at or
    above `top`, the challenges' and the claim's registers kept. -/
theorem fp_tailV_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {cfg : Model.WhirConfigRust}
    {lv : Nat} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {al : List E} {rs : List FoldRound}
    {folded tail : List E} {cl : E} {R R' : Reg → Word} {M X : MachineState}
    (h : TailV env top regs cfg lv s rate rest al rs folded tail cl R M) (hF : FinM env ret top regs m lv M)
    (hFd : FdB env top regs lv M (M.getMem (top + 18446744073709551184#64))) (hCh : ChB env top regs lv M (R .x23))
    (hH : HeapKept env M X) (htop : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hrt : ∀ y : Word, top.toNat ≤ y.toNat → X.getMem y = M.getMem y) (hro : top.toNat ≤ (regs .x15).toNat)
    (h8 : (regs .x15).toNat % 8 = 0) (e23 : R' .x23 = R .x23) (e18 : R' .x18 = R .x18) (e21 : R' .x21 = R .x21) :
    TailV env top regs cfg lv s rate rest al rs folded tail cl R' X := by
  obtain ⟨hRd, ⟨hc, hfe⟩, htl, hte, h18, h21, hal⟩ := h
  have e1184 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := by tn
  have e1192 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
  have e1000 : (top + 18446744073709551000#64).toNat = top.toNat - 616 := by tn
  have k1184 := hk (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := hk (top + 18446744073709551192#64) (by omega) (by omega)
  have k1000 := hk (top + 18446744073709551000#64) (by omega) (by omega)
  have hfd := hFd.2
  have hfc := hFd.1
  have hch := hCh.2
  have hcm := hCh.1
  refine ⟨rdF_keep hRd hF.1.aV hF.1.rV hF.1.g.1 hH htop
    (fun a a1 a2 => hk a ((Nat.sub_le_sub_left (by decide) _).trans a1) a2)
    (fun y h1 _ => hrt y (hro.trans h1)) h8 (hk (top + 18446744073709551024#64) (by tn) (by tn)),
    ⟨by rw [k1192]; exact hc, by
      rw [k1184]
      refine hfe.keep (hH.keeps ?_)
      unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; omega⟩, by rw [k1000]; exact htl, by
      rw [e23]
      refine hte.keep (hH.keeps ?_)
      unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; omega, by rw [e18]; exact h18,
    by rw [e21]; exact h21, hal⟩

/-- **The point kept**, live, by a memory keeping the heap below `NEXT`. -/
theorem fp_pt_keep {env : Env} {M X : MachineState} {q : Word} {pt : List E}
    (h : EListAt M q (pt.map Model.limbs)) (hl : env.Live M q (16 * pt.length)) (hH : HeapKept env M X) :
    EListAt X q (pt.map Model.limbs) ∧ env.Live X q (16 * pt.length) :=
  ⟨h.keep (hH.keeps (by simpa only [List.length_map, Layouts.E.byteSize] using hl)), hH.live hl⟩

/-! ## The glued loop -/

/-- **A glued claim evaluated, with values** (pc 1670), `n` claims left counting it, the claim `g` the
    `glued.len() - n`-th: `GLB` with it evaluated; `TailV`; the point, live; `w0`; the first `glued.len() - n`
    claims folded into `w` (`x20`/`x24`); the claim's scalar in `x26`/`x27`; `evaluate`'s result at the slot
    `sp + 0x1e8`; the run `fP`'s. -/
def GEF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  GLB env ret top regs m lv n ((vecLen M (hG top)).toNat - n + 1) R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded tail : List E) (cl w0 w : E) (g : Model.GluedClaimRust),
    TailV env top regs cfg lv s rate rest al rs folded tail cl R M ∧
    EListAt M (R .x9) ((al ++ tail).map Model.limbs) ∧ env.Live M (R .x9) (16 * (al ++ tail).length) ∧
    basis ((al ++ tail).drop (F0Of cfg) ++ (al ++ tail).take (F0Of cfg)) = some w0 ∧
    (s.glued.take ((vecLen M (hG top)).toNat - n)).foldlM (terminalFold (al ++ tail)) w0 = some w ∧
    R .x20 = (Model.limbs w).1 ∧ R .x24 = (Model.limbs w).2 ∧
    s.glued[(vecLen M (hG top)).toNat - n]? = some g ∧
    R .x26 = (Model.limbs g.scalar).1 ∧ R .x27 = (Model.limbs g.scalar).2 ∧
    ResultEAt M (slTag top) (g.weight.evaluate ((al ++ tail).drop g.foldStart)) ∧
    RunAt env M (regs .x10) G (fP (lvd regs cfg basis lv rate rest s c al rs sub) folded tail cl)

set_option rv_sym.heap true in
/-- **A glued claim evaluated with values** (steps 824 to 834): `f15_okB` with `evaluate`'s result read off its
    functional contract at the claim and the point's tail. -/
theorem f15_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needW needF : Nat} (hnW : 704 + needW ≤ need) (hnF : 704 + needF ≤ need)
    (hgw : GwF env p L.evaluate.idx needW) (hsif : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv n : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hok : ∀ R X, GEF env ret top regs m lv n G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1670, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, GLF env ret top regs m lv n G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, hn, hnl, h8, h22, hC, hO, hS, hF⟩, hV, h25, hFd, hCh, h19, hGO, hGB⟩, s, rate, rest', c, al, rs,
    sub, folded, tail, cl, w0, w, hTV, hpt, hlv, hb, hfold, h20, h24, hRun⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hd : glen top M - n < glen top M := by unfold glen; omega
  have hGe := hF.1.g.2 _ hd
  have hGk := hGO _ hd
  rw [← h22] at hGe hGk
  have hgw0 := hGe.1
  have hga0 := hGe.2.1
  have hLv := hF.1
  have hadm := DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1
  have hfs := fold_sum (show lv < (foldsOf (LOf regs)).length by omega) hadm.1
  have hfsL : (M.getMem (R .x22 + 72#64)).toNat ≤ (R .x19).toNat := by
    have := hGk.1; rw [h19]; change _ ≤ (regs .x11).toNat at hfs ⊢; omega
  have hbud : (env.next M).toNat + gwN M (R .x22) ≤ env.heapEnd.toNat := by
    have e := gSum_mono (X := M) (p := vecPtr M (top + 18446744073709551320#64)) (show glen top M - n + 1 ≤ glen top M
      by unfold glen; omega)
    unfold GBud at hGB
    simp only [gSum] at e
    rw [← h22] at e
    change _ + _ + gSum _ _ (glen top M) ≤ _ + gSum _ _ (glen top M - n) at hGB
    generalize gSum M (vecPtr M (top + 18446744073709551320#64)) (glen top M) = A at hGB e
    generalize gSum M (vecPtr M (top + 18446744073709551320#64)) (glen top M - n) = B at hGB e
    generalize gwN M (R .x22) = C at e ⊢
    generalize VerifyWhirB.mleN (muOf regs lv) = D at hGB
    omega
  -- the claim and the point
  have hWG := hTV.1.2.2.2.2.2.1
  obtain ⟨⟨hgl, hgs⟩, -, -, -⟩ := wg_get hWG
  have hjl : (vecLen M (hG top)).toNat - n < s.glued.length := by rw [← hgl]; unfold glen at hd; exact hd
  have hga : GluedClaimAt env M (R .x22) (s.glued[(vecLen M (hG top)).toNat - n]) := h22 ▸ hgs _ hjl
  have hsmg := wg_small hWG _ (List.getElem_mem hjl)
  have hlen : (al ++ tail).length = LOf regs := by
    rw [List.length_append, hTV.2.2.2.2.2.2, ← hTV.2.2.1, hCh.1]; unfold muOf; omega
  have hgj := List.getElem?_eq_getElem hjl
  generalize s.glued[(vecLen M (hG top)).toNat - n] = g at hga hsmg hgj
  have hgwF := hgw g.weight ((al ++ tail).drop g.foldStart)
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hn (And.intro hnl
    (And.intro h8 (And.intro h22 (And.intro hGe (And.intro hV (And.intro h25 (And.intro hFd (And.intro hCh
    (And.intro h19 (And.intro hGO (And.intro hGB (And.intro hGk (And.intro hfsL hbud))))))))))))))))))
  have hZ := PLift.up (And.intro hTV (And.intro hpt (And.intro hlv (And.intro hb (And.intro hfold (And.intro h20
    (And.intro h24 (And.intro hRun (And.intro hgj (And.intro hga (And.intro hsmg (And.intro hlen hfs))))))))))))
  clear hF hS hC hO hB hn hnl h8 hGe h22 hV h25 hFd hCh h19 hGO hGB hGk hfsL hbud hLv hTV hpt hlv hb hfold h20 h24
    hRun hjl hgj hga hsmg hlen hfs hWG hgl hgs
  rv_symT hp stop [1670] with [hL, hlim] using [hgwF, hsif]
  all_goals
    obtain ⟨hF, hS, hC, hO, hn, hnl, h8, h22, hGe, hV, h25, hFd, hCh, h19, hGO, hGB, hGk, hfsL, hbud⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · intro _ _ _ _ _ _
    exfalso
    exact absurd hfsL (by have := BitVec.lt_def.1 hc; omega)
  · unfold GwPre GluedWeightEvaluateT.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      reduceCtorEq, ite_false]
    have htl := hW.top_le
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    have hgl := glued_live hF.1.g.1 hn hnl
    rw [← h22] at hgl
    have hw := hGe.1
    unfold Runtime.MemsetT.InWin at hw
    have hle := BitVec.le_def.1 hc
    have hd := hO.drop hle
    rw [← BitVec.toNat_sub_of_le hc, show (BitVec.ofNat 64 (16 * (M.getMem (R Reg.x22 + 72#64)).toNat) : Word) =
      M.getMem (R Reg.x22 + 72#64) <<< 4 by rw [shl_w]; rfl] at hd
    refine ⟨.inr ⟨by omega, by omega⟩, by omega, ⟨.inr (by omega), by omega⟩, VerifyWhirT.inWin_mono hGe.1 (by decide),
      hGe.2.1, ⟨.inl (by omega), by omega⟩, hd, fun h => own_lower (hGe.2.2.1 h) (by omega), hGe.2.2.2⟩
  · intro h
    have e := hGk.2.1 h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hc]
    omega
  · exact fun h => ⟨(hGk.2.2 h).1, (hGk.2.2 h).2.1⟩
  · rw [gwBudget_eq]
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact hbud
  · obtain ⟨-, hpt, hlv, -, -, -, -, -, -, hga, hsmg, hlen, hfs⟩ := hZ.down
    unfold fpGwS
    have htl := hW.top_le
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    have hgl := glued_live hF.1.g.1 hn hnl
    rw [← h22] at hgl
    have hnx := env.heapEnd.isLt
    have hnM := hB.1.1.2.1
    have h10 : env.Owned M (top + 18446744073709550912#64) (top + 18446744073709551400#64) 24 :=
      ⟨.inr (by omega), by omega⟩
    have h11 : env.Owned M (top + 18446744073709550912#64) (R .x22) 56 := ⟨.inl (by omega), by omega⟩
    exact fp_gw_pre hga hGk hsmg hpt hlv hlen (by omega) h19 (by rg; exact h10) (by rg; exact h11) (by rg)
      (by rg) (by rg)
  have hout := fun a (ha : InRange (top + 18446744073709551400#64) Layouts.ResultE.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hB hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, rd2, rd⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_18 hret2_15 (fun a ha => .inl (hout a ha))
    keep2_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m2.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk' _ (.inr (.inl rfl))
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := hret2_14.1
  obtain ⟨kV, kFd, kCh, k184⟩ := fvals_keep (regs := regs) (lv := lv) (by omega) hn2 rd
  have hbuf := buf_frame hF.1.g.1 hret2_14 fun b hb => by have := hout b hb; omega
  have hgs := gsum_keep hF.1.g.1 lG pG hbuf
  have hb2 := hret2_16
  rw [gwBudget_eq] at hb2
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb2
  -- the values
  obtain ⟨hTV, hpt, hlv, hb, hfold, h20, h24, hRun, hgj, hga, -, -, -⟩ := hZ.down
  have hnM := hB.1.1.2.1
  have kH : HeapKept env M m2 := HeapKept.of_frame hret2_14 hnM fun b hb => by have := hout b hb; omega
  have kT : ∀ y : Word, top.toNat ≤ y.toNat → m2.getMem y = M.getMem y := fun y hy =>
    rd2 y (by omega) fun ha => by have := hout y ha; omega
  have hq := hret2_17
  unfold fpGwQ GluedWeightEvaluate.Post at hq
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  have hsc := hga.1
  simp only [EAt, Layouts.GluedClaim.scalar, Layouts.E.c0, Layouts.E.c1] at hsc
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc] at hsc
  have hptK := fp_pt_keep hpt hlv kH
  refine hok _ _ ⟨⟨⟨rfl, hn, by rw [lG]; exact hnl, h8, by rw [pG, lG]; exact h22, by rw [k1000]; exact hC,
    ownSlice_mono hO hn2, by rw [k1184, k1192]; exact hS, hF1⟩, kV hV, h25, by rw [k184]; exact kFd _ hFd,
    kCh _ hCh, h19, fun j hj => ?_, ?_⟩, s, rate, rest', c, al, rs, sub, folded, tail, cl, w0, w, g,
    fp_tailV_keep hTV hF hFd hCh kH (by omega) rd kT hro hP.down.2.2.2.2.2.1 rfl rfl rfl, hptK.1, hptK.2, hb,
    by rw [lG]; exact hfold, h20, h24, by rw [lG]; exact hgj, hsc.1, hsc.2, hq,
    runAt_call hRun hB.2.2.1 kH kT⟩
  · rw [lG] at hj
    rw [pG]
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hF.1.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq] at hb
    have hlc := hF.1.g.1.2.2
    have hjc : j < (vecCap M (top + 18446744073709551320#64)).toNat := by
      have : (vecLen M (top + 18446744073709551320#64)).toNat ≤ (vecCap M (top + 18446744073709551320#64)).toNat :=
        hlc
      omega
    rcases hb with hb | ⟨-, hb, -⟩
    · omega
    unfold Env.Live at hb
    have hnx := env.heapEnd.isLt
    have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
        (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
    refine gOk_of_words (hGO j hj) hn2 (Nat.le_refl _) fun c hc _ => hbuf _ ?_ ?_
    · rw [toNat_add_ofNat (by omega), e]; omega
    · rw [toNat_add_ofNat (by omega), e]; omega
  · unfold GBud at hGB ⊢
    rw [hgs, lG, gsum_keep_le hF.1.g.1 pG hbuf (by omega)]
    simp only [gSum]
    rw [← h22]
    · generalize gSum M (vecPtr M (top + 18446744073709551320#64)) (vecLen M (top + 18446744073709551320#64)).toNat
        = A at hGB ⊢
      generalize gSum M (vecPtr M (top + 18446744073709551320#64))
        ((vecLen M (top + 18446744073709551320#64)).toNat - n) = B at hGB ⊢
      generalize gwN M (R .x22) = C at hb2 ⊢
      generalize VerifyWhirB.mleN (muOf regs lv) = D at hGB ⊢
      omega

/-- **The weight's next step as the code computes it**: the product's limbs XORed into the weight's. -/
theorem fp_xor (w a b : E) :
    (Model.eMul (Model.limbs a) (Model.limbs b)).1 ^^^ (Model.limbs w).1 = (Model.limbs (w + a * b)).1 ∧
      (Model.eMul (Model.limbs a) (Model.limbs b)).2 ^^^ (Model.limbs w).2 = (Model.limbs (w + a * b)).2 := by
  rw [Model.eMul_eq, xor_fst, xor_snd, add_comm]; exact ⟨rfl, rfl⟩

set_option rv_sym.heap true in
/-- **A glued claim folded in with values** (steps 835 to 848): `f16_okB` with `evaluate`'s `Err` the run's failure
    (its payload in `x25`), else its value times the claim's scalar XORed into the weight, the fold's next step: back
    to `GLF` with one claim fewer, or past the last claim to `Fc3F` at the terminal weight. -/
theorem f16_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need)
    (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv n : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hback : ∀ R X, GLF env ret top regs m lv (n - 1) G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, Fc3F env ret top regs m lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, GEF env ret top regs m lv n G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1670, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, hn, hnl, h8, h22, hC, hO, hS, hF⟩, hV, h25, hFd, hCh, h19, hGO, hGB⟩, s, rate, rest', c, al, rs,
    sub, folded, tail, cl, w0, w, g, hTV, hpt, hlv, hb, hfold, h20, h24, hgj, h26, h27, hq, hRun⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hgl : (vecLen M (hG top)).toNat = s.glued.length := (wg_get hTV.1.2.2.2.2.2.1).1.1
  have hq' := hq
  simp only [slTag] at hq'
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hn (And.intro hnl
    (And.intro h22 (And.intro hV (And.intro h25 (And.intro hFd (And.intro hCh (And.intro h19 (And.intro hGO
    hGB)))))))))))))
  have hZ := PLift.up (And.intro hTV (And.intro hpt (And.intro hlv (And.intro hb (And.intro hfold (And.intro h20
    (And.intro h24 (And.intro hgj (And.intro h26 (And.intro h27 (And.intro hq' (And.intro hRun hgl))))))))))))
  clear hF hS hC hO hB hn hnl h22 hV h25 hFd hCh h19 hGO hGB hTV hpt hlv hb hfold h20 h24 hgj h26 h27 hq hq' hRun hgl
  rv_symT hp stop [1250, 1648, 1698] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hF, hS, hC, hO, hn, hnl, h22, hV, h25, hFd, hCh, h19, hGO, hGB⟩ := hX.down
    obtain ⟨hTV, hpt, hlv, hb, hfold, h20, h24, hgj, h26, h27, hq, hRun, hgl⟩ := hZ.down
    have hB := hF.1.base
    have hlay := env.layout
    have e0 : top + 18446744073709551400#64 + BitVec.ofNat 64 0 = top + 18446744073709551400#64 := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have e8 : top + 18446744073709551400#64 + BitVec.ofNat 64 8 = top + 18446744073709551408#64 := by
      rw [BitVec.add_assoc]; rfl
    have e16 : top + 18446744073709551408#64 + BitVec.ofNat 64 8 = top + 18446744073709551416#64 := by
      rw [BitVec.add_assoc]; rfl
  · -- `evaluate`'s `Err`: the run fails, `x25` its payload
    rcases hr : g.weight.evaluate ((al ++ tail).drop g.foldStart) with _ | v
    · rw [hr] at hq
      simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.f0, e0, e8] at hq
      obtain ⟨tk, hG, -⟩ := hRun
      have hGn : G = none := by rw [hG]; exact fp_fP_none (fp_term_none hfold hgj hr hb)
      subst hGn
      exact hexit _ _ ⟨rfl, hB, hq.2⟩
    · rw [hr] at hq
      simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, e0] at hq
      exact absurd hq.1 hc
  all_goals
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun _ h => h.elim
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
    have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a :=
      fun a h1 h2 _ _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
    have hbuf := buf_frame hF.1.g.1 hret1_14 fun _ h => h.elim
    obtain ⟨kV, kFd, kCh, kGO, kGB⟩ := gl_keep (by omega) hF.1.g.1 hret1_14.1 (by have := hret1_18; omega) rd lG pG
      hbuf hV hFd hCh hGO hGB (by simp only [glen, hG]; omega)
    have h80 := len80_lt hF.1.g.1
    rw [dec80 hn] at hc
    -- the values: `evaluate` returned `v`, the weight's next step
    have kH : HeapKept env M m1 := HeapKept.of_frame hret1_14 hB.1.1.2.1 fun _ h => h.elim
    have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have kT : ∀ y : Word, top.toNat ≤ y.toNat → m1.getMem y = M.getMem y := fun y hy =>
      keep1_1 y (Tactic.le_of_toNat (by rw [e704]; omega))
    have hTV1 := fp_tailV_keep hTV hF hFd hCh kH (by omega) rd kT hro hP.down.2.2.2.2.2.1 rfl rfl rfl
    have hpt1 := fp_pt_keep hpt hlv kH
    obtain ⟨tk, hGt, hTk⟩ := runAt_call hRun hB.2.2.1 kH kT
    obtain ⟨v, hr⟩ : ∃ v, g.weight.evaluate ((al ++ tail).drop g.foldStart) = some v := by
      rcases hr : g.weight.evaluate ((al ++ tail).drop g.foldStart) with _ | v
      · rw [hr] at hq
        simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, e0] at hq
        rw [hc_1] at hq
        exact absurd hq.1 (by decide)
      · exact ⟨v, rfl⟩
    rw [hr] at hq
    simp only [ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.f0, e0, EAt, Layouts.E.c0, Layouts.E.c1,
      e8, e16, BitVec.add_zero] at hq
    obtain ⟨-, hv1, hv2⟩ := hq
    have hstep := fp_term_succ hfold hgj hr
    have hprod : Model.eMul (R Reg.x26, R Reg.x27)
        (M.getMem (top + 18446744073709551408#64), M.getMem (top + 18446744073709551416#64)) =
          Model.limbs (g.scalar * v) := by
      rw [h26, h27, hv1, hv2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]
    have hx : (Model.limbs (g.scalar * v)).1 ^^^ R .x20 = (Model.limbs (w + g.scalar * v)).1 ∧
        (Model.limbs (g.scalar * v)).2 ^^^ R .x24 = (Model.limbs (w + g.scalar * v)).2 := by
      rw [h20, h24, xor_fst, xor_snd, add_comm]; exact ⟨rfl, rfl⟩
  · -- back to the head, one claim fewer
    have hn1 : 0 < n - 1 := by
      rcases Nat.eq_zero_or_pos (n - 1) with h | h
      · exact absurd (by rw [h]) hc
      · exact h
    have e1 : (vecLen M (top + 18446744073709551320#64)).toNat - (n - 1) =
        (vecLen M (top + 18446744073709551320#64)).toNat - n + 1 := by omega
    apply hback
    refine ⟨⟨⟨rfl, hn1, by rw [lG]; omega, dec80 hn, ?_, by rw [k1000]; exact hC, ownSlice_mono hO hret1_14.1,
      by rw [k1184, k1192]; exact hS, hF1⟩, kV, h25, kFd, kCh, h19, kGO, ?_⟩, s, rate, rest', c, al, rs, sub, folded,
      tail, cl, w0, w + g.scalar * v, hTV1, hpt1.1, hpt1.2, hb, ?_, ?_, ?_, ⟨tk, hGt, hTk⟩⟩
    · show R Reg.x22 + 80#64 = _
      rw [h22, BitVec.add_assoc, inc80, pG, lG, e1]
    · simp only [hG] at kGB ⊢
      rw [lG, e1]
      exact kGB
    · simp only [hG] at hstep ⊢
      rw [lG, e1]; exact hstep
    · simp only [Tactic.rf_get_x20]; rw [hprod]; exact hx.1
    · simp only [Tactic.rf_get_x24]; rw [hprod]; exact hx.2
  · -- past the last claim: the terminal weight
    have hn1 : n = 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    have hall : Model.terminalWeightRust basis (F0Of cfg) s.glued (al ++ tail) = some (w + g.scalar * v) := by
      refine fp_term_all ?_ hb
      simp only [hG] at hgl hstep
      rw [hn1, Nat.sub_add_cancel (show 1 ≤ (vecLen M (top + 18446744073709551320#64)).toNat by omega), hgl]
        at hstep
      exact hstep
    apply hpast
    refine ⟨⟨⟨rfl, by rw [k1000]; exact hC, by rw [k1184, k1192]; exact hS, hF1⟩, kV, h25, kFd, kCh, ?_⟩,
      s, rate, rest', c, al, rs, sub, folded, tail, cl, w + g.scalar * v, hTV1, hall, ?_, ?_,
      ⟨tk, by rw [hGt]; exact fp_fP_some hall, hTk⟩⟩
    · unfold GBud at kGB
      simp only [hG] at kGB
      rw [lG, hn1, Nat.sub_add_cancel (by omega)] at kGB
      omega
    · simp only [Tactic.rf_get_x20]; rw [hprod]; exact hx.1
    · simp only [Tactic.rf_get_x24]; rw [hprod]; exact hx.2

/-- **The glued loop with values** (head pc 1648): `Total.loop` over the claims left, `f15_okF` then `f16_okF`. -/
theorem gloopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needW needF needE : Nat} (hnW : 704 + needW ≤ need) (hnF : 704 + needF ≤ need)
    (hnE : 704 + needE ≤ need) (hgw : GwF env p L.evaluate.idx needW)
    (hsif : Aborts env p L.sliceIndexFail.idx needF) (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R X, Fc3F env ret top regs m lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X n, GLF env ret top regs m lv n G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun n R M => GLF env ret top regs m lv n G cfg basis R M)
    fun n R M hI ih => by
      have hn := hI.1.1.2.1
      exact f15_okF env p i L hp hL hnW hnF hgw hsif hstk h16 hW hre hpre hlast
        (f16_okF env p i L hp hL hnE hmul hstk h16 hW hre hpre hexit
          (fun R' M' h' => ih (n - 1) R' M' (by omega) h') hpast) R M hI
  exact fun R M n h => key n R M h

/-- **The glued loop and the terminal evaluation with values**: from `GLF` at pc 1648 to `XF`, `gloopF` then
    `f17_okF`. -/
theorem glueF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needW needF needE needM : Nat} (hnW : 704 + needW ≤ need) (hnF : 704 + needF ≤ need)
    (hnE : 704 + needE ≤ need) (hnM : 704 + needM ≤ need) (hgw : GwF env p L.evaluate.idx needW)
    (hme : MeF env p L.multilinearEvalE.idx needM) (hsif : Aborts env p L.sliceIndexFail.idx needF)
    (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X n, GLF env ret top regs m lv n G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩ :=
  gloopF env p i L hp hL hnW hnF hnE hgw hsif hmul hstk h16 hW hre hpre hlast hexit
    (f17_okF env p i L hp hL hnM hnF hnE hme hsif hmul hstk h16 hW hre hpre hexit)

end Rv64mc.Proof.Whir.VerifyWhirW
