/-
  Rv64mc.Proof.WalkC.S7EB

  The second sub-part of `walk`'s combined part `S7E` (template labels 559 to 569, `pa1E`): `WalkB.pa1X`'s run from
  `J559E`. With no committed outputs (`s9` the niche), the openings have none (`outputs_none`) and the claims are
  `F585`'s as they are; with room, `J569E` is `J559E`'s facts; when full, `grow_one` moves the claims to a fresh
  buffer and `F541S` is re-established for it (`f541S_grow`).

  ## Main definitions

  * `J569E`, `F585`, `J585E`

  ## Main results

  * `outputs_none`, `f585_none`, `pa1E`
-/

import Rv64mc.Proof.WalkC.S7EGrow
import Rv64mc.Proof.WalkC.S5Row

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J559s J569s J585 R7 K st7 rd_ne rd_eq x192_out X192 I541 GoPre
  GoPost base_call_k off_ne ClaimsV layS_keep_b w3_keep_b H5 Rl push6 push_w push_okS mul48')
open Rv64mc.Proof.WalkW (InvW Gh GhOk Rest FrF CCs kRing slot lay)
open Rv64mc.Proof.WalkB (J559X J569X J585X GoPreX GoPostX goSealedX k6_kA kA_k7 fit7 cG7 kA RelB TB tb_of lay_toNat PO)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The joins at labels 569 and 585 -/

/-- **Step 1138**, before the push: `J569X` with `F541S`, `Regs559`, `s9` not the niche and `Cp559`. -/
def J569E : InvW := fun bc pi pf env ret top regs m R M =>
  J569X env ret top regs m R M ∧ F541S env bc pi pf top M ∧ Regs559 top R M ∧ R .x25 ≠ 18446744073709551615#64 ∧
    Cp559 top R M

/-- **The claims with the outputs' claim** (pointer `sp + 0x3d0`, length `s6`), the openings at `slot`, the rest
    `kRing` of them. -/
def F585 (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (claims : List ColumnClaim) (openings : Model.KeccakOpenings) (ks : ℕ)
    (tk : Model.TState),
    Rest env bc pi pf top M (Model.TM.streamPosition >>= fun ke =>
      kRing g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus claims openings ks ke) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧
      CCs env M (M.getMem (top + 18446744073709551328#64)) (R .x22) (claims ++ WalkW.outClaims openings) ∧
      OpeningsAt env M (slot top) openings

/-- **Step 1170**, before `ring_switch`: `J585X` with `F585` and `Cp559`. -/
def J585E : InvW := fun bc pi pf env ret top regs m R M =>
  J585X env ret top regs m R M ∧ F585 env bc pi pf top R M ∧ Cp559 top R M

/-! ## No committed outputs -/

/-- The openings' outputs' capacity word, `slot + 48`. -/
theorem slot48 (top : Word) :
    slot top + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs + BitVec.ofNat 64 Layouts.Vec.cap =
    top + 18446744073709551104#64 := by
  unfold slot; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl

/-- **Openings whose outputs' capacity word is the niche have none.** -/
theorem outputs_none {M : MachineState} {top : Word} {o : Model.KeccakOpenings} (h : OpeningsAt env M (slot top) o)
    (hn : M.getMem (top + 18446744073709551104#64) = 18446744073709551615#64) : o.outputs = none := by
  cases ho : o.outputs with
  | none => rfl
  | some pw =>
    exfalso
    have o3 := h.2.2
    simp only [ho] at o3
    obtain ⟨⟨ptr, cap, hV, -⟩, -⟩ := o3
    have e := hV.cap_eq
    have hc := hV.cap_lt
    unfold vecCap at e
    rw [slot48, hn] at e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- **`F585` with no committed outputs**: `F541S`'s claims, of length `s6`. -/
theorem f585_none {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {R : Reg → Word}
    {M : MachineState} (h : F541S env bc pi pf top M) (hr : Regs559 top R M) (hn : R .x25 = 18446744073709551615#64) :
    F585 env bc pi pf top R M := by
  obtain ⟨g, bus, claims, o, ks, tk, hR, hG, hF, hCC, hO, -, -⟩ := h
  have hon := outputs_none hO (hr.1.symm.trans hn)
  refine ⟨g, bus, claims, o, ks, tk, hR, hG, hF, ?_, hO⟩
  rw [hr.2.2.2.2.2, WalkW.outClaims, hon]
  simpa using hCC

/-! ## The claims moved by `grow_one` -/

/-- **Claims moved within a memory**: their words read at `q'` as at `q`, the new buffer live. -/
theorem ccs_moved {Y : MachineState} {q q' l : Word} {cs : List ColumnClaim} (hc : CCs env Y q l cs)
    (hw : ∀ j, j < l.toNat → ∀ o, o + 8 ≤ 48 → o % 8 = 0 →
      Y.getMem (q' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
        Y.getMem (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o))
    (hlv : q'.toNat + 48 * l.toNat ≤ (env.next Y).toNat) : CCs env Y q' l cs := by
  have hlen := ccs_len hc
  refine ⟨⟨hc.1.1, fun k hk => ccAt_reloc (hc.1.2 k hk) (fun o ho ho8 => ?_) (fun _ _ => rfl) (Nat.le_refl _)⟩, ?_⟩
  · simp only [Layouts.ColumnClaim.byteSize]
    exact hw k (by omega) o (by omega) ho8
  · unfold Env.Live; simp only [Layouts.ColumnClaim.byteSize]; omega

/-- A live vector's buffer lies below a range starting at or above `NEXT`. -/
theorem bufApart_of_live {M : MachineState} {a : Word} {xs : List (Word × Word)} {n lo hi : Nat}
    (h : LiveVecAt env Layouts.E.byteSize EListAt M a xs) (hn : xs.length = n) (hlo : (env.next M).toNat ≤ lo) :
    BufApart M a n lo hi := by
  subst hn
  obtain ⟨ptr, cap, hV, hl⟩ := h
  unfold Env.Live at hl
  unfold BufApart
  rw [hV.ptr_eq]
  exact .inr (.inl (by omega))

/-- **`F541S` across `grow_one`**: the claims moved into a fresh buffer `(c', q')` (`GrownW`), the memory kept below
    `NEXT`, at and above `top` and on the frame but the header's two words. -/
theorem f541S_grow {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top : Word}
    {regs : Reg → Word} {m M X : MachineState} (hC : Ctx env top regs m)
    (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (h : F541S env bc pi pf top M)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hnX : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hq' : (env.next M).toNat ≤ (X.getMem (top + 18446744073709551328#64)).toNat)
    (hbel : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a)
    (hfr : ∀ a : Word, top.toNat - 1264 ≤ a.toNat → a ≠ top + 18446744073709551320#64 →
      a ≠ top + 18446744073709551328#64 → X.getMem a = M.getMem a)
    (hg : GrownW top (M.getMem (top + 18446744073709551336#64)) M X)
    (hbuf : BufT env X (X.getMem (top + 18446744073709551320#64)) (X.getMem (top + 18446744073709551328#64)) 48) :
    F541S env bc pi pf top X := by
  have hlay := env.layout
  have htl := top.isLt
  obtain ⟨g, bus, claims, o, ks, tk, ⟨hR, hT⟩, hG, hF, hCC, hO, hRob, -⟩ := h
  have nh : ∀ b : Word, (b.toNat < top.toNat - 296 ∨ top.toNat - 280 ≤ b.toNat) →
      b ≠ top + 18446744073709551320#64 ∧ b ≠ top + 18446744073709551328#64 := fun b hb =>
    ⟨Tactic.ne_of_toNat (by tn), Tactic.ne_of_toNat (by tn)⟩
  have kf : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 296 ∨ top.toNat - 280 ≤ b.toNat) →
      X.getMem b = M.getMem b := fun b h1 h2 => hfr b h1 (nh b h2).1 (nh b h2).2
  have hA : WalkT.Agree env top M X := ⟨hn, hbel, fun b hb => kf b (by omega) (.inr (by omega))⟩
  have k280 : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551336#64) :=
    kf _ (by tn) (.inr (by tn))
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  -- the claims' count and the new buffer
  obtain ⟨hlt, hw⟩ := hg
  have hc0 : (X.getMem (top + 18446744073709551320#64)).toNat ≠ 0 := by omega
  have hlv : (X.getMem (top + 18446744073709551328#64)).toNat + 48 * (X.getMem (top + 18446744073709551320#64)).toNat
      ≤ (env.next X).toNat := by
    rcases hbuf with h0 | ⟨-, hl, -⟩
    · omega
    · unfold Env.Live at hl; omega
  -- the claims at the old buffer, in a memory `Keep7` to `X` outside the new spare capacity
  have hold : ∀ Y, Keep7 env top X Y ((X.getMem (top + 18446744073709551328#64)).toNat +
      48 * (X.getMem (top + 18446744073709551336#64)).toNat) ((X.getMem (top + 18446744073709551328#64)).toNat +
      48 * (X.getMem (top + 18446744073709551320#64)).toNat) →
      FrF env bc top Y g ∧ CCs env Y (M.getMem (top + 18446744073709551328#64))
        (M.getMem (top + 18446744073709551336#64)) claims ∧ ∀ b : Word, b.toNat < (env.next M).toNat →
          Y.getMem b = M.getMem b := by
    intro Y ⟨y1, y2, y3, y4, y5⟩
    have yb : ∀ b : Word, b.toNat < (env.next M).toNat → Y.getMem b = M.getMem b := fun b hb =>
      (y3 b (by omega) (.inl (by omega))).trans (hbel b hb)
    refine ⟨(hRob Y ⟨by omega, y2, fun b hb _ => yb b hb, fun b hb => (y4 b hb).trans (hA.above b hb),
      fun b hb => (y5 b hb).trans (kf b (by unfold FrW at hb; omega) (by unfold FrW at hb; omega))⟩).1,
      (hRob Y ⟨by omega, y2, fun b hb _ => yb b hb, fun b hb => (y4 b hb).trans (hA.above b hb),
      fun b hb => (y5 b hb).trans (kf b (by unfold FrW at hb; omega) (by unfold FrW at hb; omega))⟩).2, yb⟩
  have moved : ∀ Y, Keep7 env top X Y ((X.getMem (top + 18446744073709551328#64)).toNat +
      48 * (X.getMem (top + 18446744073709551336#64)).toNat) ((X.getMem (top + 18446744073709551328#64)).toNat +
      48 * (X.getMem (top + 18446744073709551320#64)).toNat) →
      FrF env bc top Y g ∧ CCs env Y (X.getMem (top + 18446744073709551328#64))
        (X.getMem (top + 18446744073709551336#64)) claims := by
    intro Y hY
    obtain ⟨hF', hC', yb⟩ := hold Y hY
    have hlen := ccs_len hC'
    have hql := hC'.2
    unfold Env.Live at hql
    simp only [Layouts.ColumnClaim.byteSize] at hql
    refine ⟨hF', ?_⟩
    rw [k280]
    refine ccs_moved hC' (fun j hj o ho ho8 => ?_) (by have := hY.1; omega)
    have e1 : ∀ x : Word, x.toNat + 48 * (j + 1) ≤ 2 ^ 64 →
        (x + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o).toNat = x.toNat + 48 * j + o := fun x hx => by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have hj' : j < (M.getMem (top + 18446744073709551336#64)).toNat := hj
    have hqM := hCC.2
    have lenM := ccs_len hCC
    unfold Env.Live at hqM
    simp only [Layouts.ColumnClaim.byteSize] at hqM
    have := (env.next M).isLt
    have := (env.next X).isLt
    have e280 := congrArg BitVec.toNat k280
    rw [hY.2.2.1 _ (by rw [e1 _ (by omega)]; omega) (.inl (by rw [e1 _ (by omega)]; omega)),
      hw j hj' o ho ho8, yb _ (by rw [e1 _ (by omega)]; omega)]
  have hFX := (moved X (Keep7.refl hnX)).1
  have hCX := (moved X (Keep7.refl hnX)).2
  have hes : (slot top).toNat = top.toNat - 560 := by unfold slot; tn
  have hes' : (top + 18446744073709551056#64).toNat = top.toNat - 560 := hes
  have kp : ∀ k, k + 16 ≤ 88 →
      vecPtr X (slot top + BitVec.ofNat 64 k) = vecPtr M (slot top + BitVec.ofNat 64 k) := fun k hk' => by
    have e1 : (slot top + BitVec.ofNat 64 k).toNat = top.toNat - 560 + k := by rw [toNat_add_ofNat (by omega), hes]
    have e2 : (slot top + BitVec.ofNat 64 k + BitVec.ofNat 64 Layouts.Vec.ptr).toNat = top.toNat - 560 + k + 8 := by
      rw [toNat_add_ofNat (by rw [e1]; simp only [Layouts.Vec.ptr]; omega), e1]
    unfold vecPtr
    exact kf _ (by rw [e2]; omega) (.inl (by rw [e2]; omega))
  refine ⟨g, bus, claims, o, ks, tk, ⟨hR, ?_⟩, hG, hFX, hCX, ?_, moved, ?_⟩
  · refine trAt_keepE hC hAl hB hlim hT hn (fun b hb => hbel b (by omega)) hA.above
      fun b h1 h2 => kf b (by omega) (.inl (by omega))
  · exact openingsAt_keep hO ⟨hn, hbel⟩ (by omega) fun b hb => kf b (by unfold InRange at hb; omega)
      (.inl (by unfold InRange at hb; omega))
  · obtain ⟨o1, o2, o3⟩ := hO
    refine ⟨(bufApart_of_live o1 (by simp) hq').keep (kp _ (by decide)),
      (bufApart_of_live o2 (by simp) hq').keep (kp _ (by decide)), ?_⟩
    revert o3
    cases o.outputs with
    | none => intro _; trivial
    | some pw => intro o3; exact (bufApart_of_live o3.1 (by simp) hq').keep (kp _ (by decide))

/-! ## Labels 559 to 569 -/

theorem pa1E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut) :
    PartC env p i need 1118 J559E [(1138, J569E), (1170, J585E)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g569 : Goes env p i Q ret top rest regs m 1138 (J569E bc pi pf) := houts (1138, J569E) (by simp)
  have g585 : Goes env p i Q ret top rest regs m 1170 (J585E bc pi pf) := houts (1170, J585E) (by simp)
  clear houts hF
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hH, h70, h14, hpt, hs, h25⟩, h13, hb7⟩, hFS, hRg, hCp⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x14 = 18446744073709551615#64 := ⟨hR, h14⟩
  clear hR h14
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hfit : (env.next M).toNat + cG7 ≤ env.heapEnd.toNat := fit7 hb7.1.2.2 hCB.fit kA_k7
  have h159 : (R .x22).toNat ≤ 159 := by obtain ⟨-, l, bc', -, -, -, -, -, ⟨h, -⟩⟩ := hb7; exact h.1
  have hgo' := goSealedE (ret := ret) hgo hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt (And.intro hs (And.intro h25
    (And.intro hb7 (And.intro hfit (And.intro hFS (And.intro hRg hCp))))))))))
  replace hC := fun (_ : True) => hC
  replace hAl := fun (_ : True) => hAl
  clear hB hO hR7 hpt hs h25 hb7 hfit hCB hFS hRg hCp
  rv_introT hR'
  rv_symT hp stop [1138, 1170] with [hL, hlim] using [hgo']
  · obtain ⟨hB, hO, hR7, hpt, hs, -, hb7, -, hFS, hRg, hCp⟩ := hX.down
    refine g585 _ _ ⟨⟨⟨⟨rfl, hR8, hB, hO⟩, hR7, h0, hpt, hs⟩, h13, hb7.mono k6_kA
      fun _ _ _ _ ⟨⟨h1, h2, h3⟩, _⟩ => ⟨⟨by rw [Tactic.rf_get_x22]; omega, h2⟩, h3⟩⟩, ?_, ?_⟩
    · exact f585_none hFS hRg hc
    · simpa only [Cp559, Tactic.rf_get_x12, Tactic.rf_get_x13] using hCp
  · obtain ⟨hB, hO, hR7, hpt, hs, h25, hb7, -, hFS, hRg, hCp⟩ := hX.down
    have hle := hR7.2.2.2.1
    refine g569 _ _ ⟨⟨⟨⟨rfl, hR8, hB, hO⟩, hR7, Nat.lt_of_le_of_ne hle fun e => hc (BitVec.eq_of_toNat_eq e), hH,
      h70, hpt, hs, h25 hc_1⟩, h13, hb7.mono k6_kA fun _ _ _ _ ⟨ha, hpo⟩ => ⟨ha, hpo hc_1⟩⟩, hFS, ?_, hc_1, ?_⟩
    · simpa only [Regs559, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25] using hRg
    · simpa only [Cp559, Tactic.rf_get_x12, Tactic.rf_get_x13] using hCp
  · obtain ⟨hB, hO, hR7, -, -, -, -, hfit, -⟩ := hX.down
    unfold GoPreX GoPre
    exact ⟨⟨rfl, rfl, hB, hO, hR7, hc⟩, h159, hfit⟩
  · obtain ⟨hB0, -, -, hpt, ⟨c, hs⟩, h25, hb7, -, hFS, hRg, hCp⟩ := hX.down
    have hmM : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB0.2.2.2
    unfold GoPostE at hret1_16
    obtain ⟨hret1_16, hGW⟩ := hret1_16
    unfold GoPostX at hret1_16
    obtain ⟨hgp, hgn, hgc⟩ := hret1_16
    unfold GoPost at hgp
    obtain ⟨bB, bO, bR, blt, bn, bfr, bnx, bk⟩ := hgp
    have k : ∀ c : Word, c ≠ 18446744073709551320#64 → c ≠ 18446744073709551328#64 →
        top.toNat - 1264 ≤ (top + c).toNat → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c h1 h2 h3 => bk _ h3 (off_ne h1) (off_ne h2)
    have k70 := k 18446744073709550464#64 (by decide) (by decide) (by tn)
    have k430 := k 18446744073709551424#64 (by decide) (by decide) (by tn)
    have k438 := k 18446744073709551432#64 (by decide) (by decide) (by tn)
    have k440 := k 18446744073709551440#64 (by decide) (by decide) (by tn)
    have k448 := k 18446744073709551448#64 (by decide) (by decide) (by tn)
    have k450 := k 18446744073709551456#64 (by decide) (by decide) (by tn)
    have k60 := k 18446744073709550448#64 (by decide) (by decide) (by tn)
    have nb : ∀ b : Word, b.toNat < top.toNat - 560 →
        b ≠ top + 18446744073709551320#64 ∧ b ≠ top + 18446744073709551328#64 := fun b hb =>
      ⟨Tactic.ne_of_toNat (by tn), Tactic.ne_of_toNat (by tn)⟩
    have nt : ∀ b : Word, top.toNat ≤ b.toNat →
        b ≠ top + 18446744073709551320#64 ∧ b ≠ top + 18446744073709551328#64 := fun b hb =>
      ⟨Tactic.ne_of_toNat (by tn), Tactic.ne_of_toNat (by tn)⟩
    have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
    have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
      rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
    have ea := lay_toNat (top := top) (by omega)
    have hf' : H5 env top regs m m1 (m1.getMem (top + 18446744073709551320#64))
        (m1.getMem (top + 18446744073709551328#64)) :=
      hH.reloc hmM bfr bn bnx (fun b hb' => bk b (by omega) (nt b hb').1 (nt b hb').2)
        fun b hb' => by
          have hb2 : top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 560 := by
            rcases hb' with h | h | h
            · exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.sub_le_sub_left (by decide) _)⟩
            · exact ⟨(Nat.sub_le_sub_left (by decide) _).trans h.1,
                Nat.lt_of_lt_of_le h.2 (Nat.sub_le_sub_left (by decide) _)⟩
            · exact ⟨(Nat.sub_le_sub_left (by decide) _).trans h.1, h.2⟩
          exact bk b ((Nat.sub_le_sub_left (by decide) _).trans hb2.1) (nb b hb2.2).1 (nb b hb2.2).2
    have hr : RelB env top M m1 (M.getMem (top + 18446744073709551320#64))
        (M.getMem (top + 18446744073709551328#64)) :=
      ⟨bn, fun b hb' _ => bnx b hb', fun b hb' => bk b (by omega) (nt b hb').1 (nt b hb').2,
        fun b hb' => by unfold InRange at hb'; rw [ea] at hb'
                        exact bk b (by omega) (nb b (by omega)).1 (nb b (by omega)).2⟩
    have htb : TB env top m kA m1 :=
      tb_of (hC trivial) h328 hb7.1 bn (fun b hb' => bnx b (by omega))
        (fun b hb' => bk b (by omega) (nt b hb').1 (nt b hb').2)
        (bk _ (by rw [etr]; omega) (nb _ (by rw [etr]; omega)).1 (nb _ (by rw [etr]; omega)).2)
        (bk _ (by rw [e328]; omega) (nb _ (by rw [e328]; omega)).1 (nb _ (by rw [e328]; omega)).2)
        (by have := hb7.1.2.2; unfold kA; omega)
    refine g569 _ _ ⟨⟨⟨⟨rfl, hR8, bB, bO⟩, bR, blt, hf', by rw [k70]; exact h70, ?_, ⟨c, hs.mono bn⟩, ?_⟩, h13,
      hb7.reloc hr (.inr (.inr bfr)) htb k60 fun l _ _ _ ⟨⟨h1, h2, h3⟩, hpo⟩ => ⟨⟨h1, hgc l h2, ?_⟩, ?_⟩⟩, ?_, ?_, hc_1,
      ?_⟩
    · rw [k440, k448, k450]; exact hpt.mono bn
    · rw [k430, k438]; exact (h25 hc_1).mono bn
    · rw [k450]; exact h3
    · unfold PO; rw [k438]; exact hpo hc_1
    · rw [hRg.2.2.2.2.2] at hGW
      exact f541S_grow (hC trivial) (hAl trivial) hB0 hlim hFS bn bB.1.1.2.1 bfr bnx
        (fun a h1 h2 h3 => bk a h1 h2 h3) hGW bR.2.2.1
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hRg
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [k _ (by decide) (by decide) (by tn)]; exact r1
      · rw [k _ (by decide) (by decide) (by tn)]; exact r2
      · rw [k _ (by decide) (by decide) (by tn)]; exact r3
      · rw [k _ (by decide) (by decide) (by tn), k _ (by decide) (by decide) (by tn)]; exact r4
      · rw [k _ (by decide) (by decide) (by tn), k _ (by decide) (by decide) (by tn)]; exact r5
      · rw [k _ (by decide) (by decide) (by tn)]; exact r6
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hCp
      unfold Cp559
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [k _ (by decide) (by decide) (by tn), k _ (by decide) (by decide) (by tn)]; exact c1
      · rw [k _ (by decide) (by decide) (by tn), k _ (by decide) (by decide) (by tn)]; exact c2
      · rw [k _ (by decide) (by decide) (by tn), k _ (by decide) (by decide) (by tn)]; exact c3
      · rw [k _ (by decide) (by decide) (by tn)]; exact c4
      · rw [k _ (by decide) (by decide) (by tn)]; exact c5


end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.pa1E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.pa1E
