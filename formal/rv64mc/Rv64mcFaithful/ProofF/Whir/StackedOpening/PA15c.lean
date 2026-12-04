import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15I

/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA15c

  **A15c** (labels 1686 to 1704, 1779 to 1782, 2049): `2^μ` stored, `queries[ℓ]` read (the bounds check's 2123 is
  dead), `sample_queries`, to `N1705` on `Ok`; on `Err` to the join `E2050`.

  ## Main results

  * `a15c_r1`, `a15c_r2`
-/

namespace Rv64mc.ProofF.Whir.StackedOpening.A15

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.ProofF.Shared (nextScalarsFail grindFail)

open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-! ## `queries[ℓ]` (labels 1686 to 1693) -/

/-- **Before `sample_queries`** (label 1694): `2^μ` in `0x1e0`, `queries[ℓ]` in `x13`. -/
def N1694 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t fo bRd bSub bFo, fo.length = nF X cfg ℓ al ∧ Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t ∧
    PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t ∧
    LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) (P0 X cfg ℓ al + collectP (nF X cfg ℓ al)) r M ∧
    Tr X M t ∧ RdAt X M (foldOf cfg ℓ) rs bRd ∧ SubspaceAtH M (X.at_ 0x220) sub bSub ∧ FoAt X r M fo bFo ∧
    F15 X cfg ℓ s c al rs sub M ∧ M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    r .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ)) ∧ r .x20 = blOf X.logN (rateOf cfg ℓ) al ∧
    r .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0)

/-- **The reads of labels 1687 to 1693**: `|folds| - 1 < |queries|`, and `queries[ℓ]`'s word, in a window and
aligned. -/
theorem q15_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {r : Reg → Word} {M : MachineState} {top : Word}
    {bV bS bR bF : List Hole} (hOk : LvOk X cfg ℓ) (hV : VFr X cfg sc r M bV bS bR bF)
    (hF : F15 X cfg ℓ s c al rs sub M) (hW : WindowsH X.env top M) :
    (M.getMem (X.sp + 96#64)).toNat < (M.getMem (X.sp + 128#64)).toNat ∧
      inWindow (M.getMem (X.sp + 152#64) + M.getMem (X.sp + 96#64) <<< 3) 8 = true ∧
      (M.getMem (X.sp + 152#64) + M.getMem (X.sp + 96#64) <<< 3).toNat % 8 = 0 ∧
      M.getMem (M.getMem (X.sp + 152#64) + M.getMem (X.sp + 96#64) <<< 3) =
        BitVec.ofNat 64 (cfg.queries.getD ℓ 0) ∧
      (M.getMem (X.sp + 152#64) + M.getMem (X.sp + 96#64) <<< 3, BitVec.ofNat 64 (cfg.queries.getD ℓ 0)) ∈
        X.env.data := by
  have hCf := hV.2.2.2.2
  have hb := foldsSum_le hOk
  have hql := hOk.2.2.1
  have hlt : ℓ < cfg.queries.length := hql ▸ hOk.2.2.2
  have hdat := hCf.2.2.1 ℓ hlt
  have e60 : M.getMem (X.sp + 96#64) = BitVec.ofNat 64 ℓ := by
    rw [show X.sp + 96#64 = X.at_ 0x60 from rfl, hCf.2.2.2.2.1, ← hF.2.1]
  have hsh : M.getMem (X.sp + 96#64) <<< 3 = BitVec.ofNat 64 (8 * ℓ) := by
    rw [e60]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show ℓ < 2 ^ 64 by omega)]
    omega
  rw [hsh, show X.sp + 152#64 = X.at_ 0x98 from rfl]
  rw [← List.getD_eq_getElem _ 0 hlt] at hdat
  refine ⟨?_, (hW.data_ok _ hdat).1, (hW.data_ok _ hdat).2, ?_, hdat⟩
  · rw [e60, show X.sp + 128#64 = X.at_ 0x80 from rfl, hF.2.2.2.1.1.2.1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hlt
  · exact X.env.static_data M hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hdat

/-- **`N1694` from the state after the store** of label 1686. -/
theorem n1694_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {t : Model.TState} {fo : List E}
    {bRd bSub bFo : List Hole} {r r' : Reg → Word} {M M2 : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hfl : fo.length = nF X cfg ℓ al)
    (hRs : Rest X (afterGr X cfg sc ℓ s c al rs sub fo) t) (hPRs : PRest X (afterGrFail X cfg sc ℓ s c al rs sub fo) t)
    (hN : LvN X cfg sc ℓ al s.glued s.currentRoot (bRd ++ bSub ++ bFo) (P0 X cfg ℓ al + collectP (nF X cfg ℓ al))
      r M)
    (hTr : Tr X M t) (hRd : RdAt X M (foldOf cfg ℓ) rs bRd) (hSub : SubspaceAtH M (X.at_ 0x220) sub bSub)
    (hFo : FoAt X r M fo bFo) (hF : F15 X cfg ℓ s c al rs sub M)
    (hk : FrameW (fun a => X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat) M M2)
    (hsl : ∀ o, o + 8 ≤ 0x380 → o ≠ 0x1e0 → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (w1e0 : M2.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)))
    (r2 : r' .x2 = X.sp) (r8 : r' .x8 = r .x8) (r24 : r' .x24 = r .x24)
    (r23 : r' .x23 = BitVec.ofNat 64 X.env.alloc.heap) (r25 : r' .x25 = X.regs .x10)
    (r18 : r' .x18 = BitVec.ofNat 64 (leafWordsOf ℓ (foldOf cfg ℓ))) (r20 : r' .x20 = blOf X.logN (rateOf cfg ℓ) al)
    (r13 : r' .x13 = BitVec.ofNat 64 (cfg.queries.getD ℓ 0)) :
    N1694 X cfg sc ℓ s c al rs sub r' M2 := by
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ≠ 0x1e0 := by decide
  obtain ⟨hN', hT', hag⟩ := lvN_stores hlo hae hP hN hTr hk (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2) r2 hc
  have hk6 : ∀ q ∈ [0x220, 0x228, 0x230, 0x238, 0x240, 0x248], q + 8 ≤ 0x380 ∧ q ≠ 0x1e0 := by decide
  have hk8 : ∀ q ∈ f15Slots, q + 8 ≤ 0x380 ∧ q ≠ 0x1e0 := by decide
  refine ⟨t, fo, bRd, bSub, bFo, hfl, hRs, hPRs, hN', hT',
    RdAt.agree hRd (hsl _ (by decide) (by decide)) (hsl _ (by decide) (by decide)) (hsl _ (by decide) (by decide))
      (fun b hb => hag b (by simp [hb])),
    sub_agree hSub (fun q hq => hsl q (hk6 q hq).1 (hk6 q hq).2) (fun b hb => hag b (by simp [hb])),
    ⟨?_, r8.trans hFo.2⟩, f15_keep hF (fun q hq => hsl q (hk8 q hq).1 (hk8 q hq).2), w1e0, r23, r25, r18, r20, r13⟩
  rw [hsl _ (by decide) (by decide), r24]
  exact body_agree hFo.1 fun b hb => hag b (by simp [hb])

set_option rv_sym.heap true in
/-- **`2^μ` stored, `queries[ℓ]` read** (labels 1686 to 1693): to `N1694`; 2123 is dead. -/
theorem a15c_r1 (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub (hH : Hyp env p i L n need X Q ret top)
    (k1694 : ∀ r M, N1694 X cfg sc ℓ s c al rs sub r M → AtV p i Q ret top rest 3388 r M) (r : Reg → Word)
    (M : MachineState) (hC : N1686 X cfg sc ℓ s c al rs sub r M) : AtV p i Q ret top rest 3372 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨t, fo, bRd, bSub, bFo, hfl, hRs, hPRs, hN, hTr, hRd, hSb, hFo, hF, e23, e25, -, -, e18, e20, e19⟩ := hC
  obtain ⟨hOk, -, bV, bS, bR, bF, bA, bG, hV, -⟩ := id hN
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hWM : WindowsH X.env top M := hW.after hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hal16 := F.al
  obtain ⟨hlt, hqw, hqa, hq, hdat⟩ := q15_of hOk hV hF hWM
  have hR := And.intro h2 (And.intro e23 (And.intro e25 (And.intro e18 (And.intro e20 e19))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3388, 4246]
  · exfalso
    simp only [BitVec.le_def] at hc
    omega
  · exact hqw
  · have hae := F.hae
    have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
    have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
    have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
    refine k1694 _ _ (n1694_of hlo hae hP hfl hRs hPRs hN hTr hRd hSb hFo hF
      (fw_store (fun _ _ => rfl) (at_stack hlo hhi2 (o := 480) (by decide))) (fun o ho hn => ?_)
      (by simp only [MachineState.code_setMem]) (MachineState.getMem_setMem_eq ..) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..) ((Tactic.rf_get_x13 ..).trans ?_))
    · unfold Ctx.at_
      exact sm_off (by omega) (by omega) hn
    · exact X.env.static_data _ (EnvH.static_setMem_stack hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (at_stack hlo hhi2 (o := 480) (by decide)).1) _ hdat

end Rv64mc.ProofF.Whir.StackedOpening.A15
