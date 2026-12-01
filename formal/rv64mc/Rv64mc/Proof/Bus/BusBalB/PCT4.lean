/-
  Rv64mc.Proof.Bus.BusBalB.PCT4

  The side loop's tail with no abort, its last part (template labels 836 to 842) and the whole tail: `BusBalT.SideE6`'s
  `ee_ok`, the push of the side's total into room for it, with `BXT` turned into the next side's head facts
  (`pushB`): the pushed words lie in the totals' buffer, at or above the placements' bound and apart from every piece
  of the forms, so the layout's facts, the forms as Model values (now below `NEXT`, at the next side's bounds,
  `FB_next`) and the frame words stay; `DMem`'s `Pieces` after the push (`BusBalT.push_mem`) gives `LayW (k + 1)`.
  Then `LInvB (k + 1)` at label 477 (`NEXT` within `cA + cB + (k + 1) cS`, `tail_fit`) or `OInvB` at 843 (within
  `bbB`, `tail_bb`; `oinvB_of`). `tailB_ok` chains the tail's parts from the join (`TlInvB`, label 794).

  ## Main definitions

  * `PushX`

  ## Main results

  * `txb_mono`, `pushB`, `eeB`, `tailB_ok`
-/

import Rv64mc.Proof.Bus.BusBalB.PCT3

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx FR BKeep DMem Pieces EQInv LInv OInv StP fsep_congr push_mem push_at linv_of
  csep_of tot_np)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `TXB` within a larger budget. -/
theorem txb_mono {regs : Reg → Word} {m M : MachineState} {c c' : Nat} (h : TXB env regs m c M) (hc : c ≤ c') :
    TXB env regs m c' M :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left hc _)⟩

/-- **The next side's head facts** beside `LInv`, at `Y`, `NEXT` within `c`. -/
def PushX (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (c k : Nat) (Y : MachineState) : Prop :=
  TXB env regs m c Y ∧ ValLenW top Y ∧ DepthW top Y ∧ PtLenW top Y ∧ LayW env top regs m Y (k + 1) ∧ SideX top Y ∧
    FormsH env top m Y (k + 1)

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **After the push**: `BXT` at side `k` gives the next side's head facts, with `DMem`'s `Pieces` after it. -/
theorem pushB {c k j : Nat} {M1 M : MachineState} {t1 t2 t3 u a b W0 : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hD : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hk : k < (vecCap M (top + 18446744073709551104#64)).toNat)
    (hu : u = vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4)
    (hXT : BXT env top regs m c k j M) (hj : j ≤ (shp k).length)
    (hP1 : Pieces env top W0 (StP top M u a b (BitVec.ofNat 64 (k + 1)))
      (vecPtr (StP top M u a b (BitVec.ofNat 64 (k + 1))) (FHt top))
      (vecLen (StP top M u a b (BitVec.ofNat 64 (k + 1))) (FHt top)).toNat (k + 1)) :
    PushX env top regs m c k (StP top M u a b (BitVec.ofNat 64 (k + 1))) := by
  obtain ⟨⟨hG, hcB⟩, hV, hDp, hPt, ⟨l, bc, W, hL, hI, hR, hB, hPL, hWN, hF, hTo⟩, hX, h6, Wf, hWf, hFm⟩ := hXT
  obtain ⟨hBm, -, -, -, -, -, -, M0, -, -, -, -, hP⟩ := hD
  have hlay := env.layout
  have hnx := hBm.1.1.2.1
  have hgT := hC.hT
  have hT := hP.2.2
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := id hT.1
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  have hc0 : (vecCap M (top + 18446744073709551104#64)).toNat ≠ 0 := by omega
  obtain ⟨-, hpl, -⟩ := h3.resolve_left hc0
  unfold Env.Live at hpl
  have hWP := hTo.resolve_left hc0
  have hs : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  set P := vecPtr M (top + 18446744073709551104#64) with hPdef
  have eu : u.toNat = P.toNat + 16 * k := by rw [hu, BitVec.toNat_add, hs]; omega
  have eu8 : (u + 8#64).toNat = u.toNat + 8 := toNat_add_ofNat (by omega)
  have e290 : (top + 18446744073709551120#64).toNat = top.toNat - 496 := by tn
  set Y := StP top M u a b (BitVec.ofNat 64 (k + 1)) with hY
  have hNY : env.next Y = env.next M := by
    rw [hY, StP, GkrT.next_set (.inr (by omega)), GkrT.next_set (.inl (by omega)),
      GkrT.next_set (.inl (by omega))]
  have rY : ∀ x : Word, (x.toNat < u.toNat ∨ u.toNat + 16 ≤ x.toNat) → x.toNat ≠ top.toNat - 496 →
      Y.getMem x = M.getMem x := fun x h1 h2 => by
    rw [hY, StP, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have fr : ∀ {lo hi : Nat}, top.toNat - 1152 ≤ lo → (hi ≤ top.toNat - 496 ∨ top.toNat - 488 ≤ lo) →
      FR lo hi M Y := fun h1 h2 x hx1 hx2 => rY x (.inr (by omega)) (by omega)
  have kF : BKeep top M Y := ⟨fr (by omega) (.inl (by omega)), fr (by omega) (.inl (by omega)),
    fr (by omega) (.inl (by omega)), fr (by omega) (.inr (by omega))⟩
  have hlowW : ∀ x : Word, x.toNat < W.toNat → Y.getMem x = M.getMem x := fun x hx =>
    rY x (.inl (by omega)) (by omega)
  have hkP : ∀ c : Word, BusBalT.FPiece M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat c →
      Y.getMem c = M.getMem c := fun c hc => by
    have hlt := (hP.1.1 c hc).2
    refine rY c ?_ (by omega)
    by_contra hin
    exact tot_np hT hc0 (b := c) (by unfold InRange; rw [← hPdef]; omega) hc
  have hg : Y.getMem (regs .x12) = M.getMem (regs .x12) := rY _ (.inr (by omega)) (by omega)
  have hn : (env.next M).toNat ≤ (env.next Y).toNat := by rw [hNY]
  obtain ⟨hB', hP'⟩ := blm_keep hB hPL kF hlowW (by omega)
  have hFY := (fsep_congr hF hP.2.1 hn hkP).1
  obtain ⟨k1, k2, k3, k4⟩ := kF
  have hFp : vecPtr Y (FHt top) = vecPtr M (FHt top) := by
    rw [vecPtr_eq, vecPtr_eq]; exact k4 _ (by tn) (by tn)
  have hFl : vecLen Y (FHt top) = vecLen M (FHt top) := by
    rw [vecLen_eq, vecLen_eq]; exact k4 _ (by tn) (by tn)
  have hPY : vecPtr Y (top + 18446744073709551104#64) = P := by
    rw [vecPtr_eq, rY _ (.inr (by rw [toNat_add_ofNat (by tn)]; tn)) (by rw [toNat_add_ofNat (by tn)]; tn)]; rfl
  refine ⟨⟨by unfold Transcript.TranscriptOkB.Ground at hG ⊢; rw [hg]; exact hG, by rw [hNY]; exact hcB⟩, ?_, ?_,
    ?_, ⟨l, bc, W, hL, hI, hR, hB', hP', by rw [hNY]; exact hWN, pieces_rebase hP1 ?_ (.inr ?_)⟩,
    fun i hi => ?_, by rw [hFl]; exact h6, ?_⟩
  · unfold ValLenW at hV ⊢; rw [k1 _ (by tn) (by tn)]; exact hV
  · unfold DepthW at hDp ⊢; rw [k3 _ (by tn) (by tn)]; exact hDp
  · unfold PtLenW at hPt ⊢; rw [k2 _ (by tn) (by tn), k3 _ (by tn) (by tn)]; exact hPt
  · rw [hFp, hFl]; exact hFY
  · rw [hPY]; exact hWP
  · obtain ⟨x1, x2⟩ := hX i hi
    have e : ∀ c, c ≤ 216 → (top + 18446744073709551192#64 + BitVec.ofNat 64 c).toNat = top.toNat - 424 + c :=
      fun c hc => by rw [toNat_add_ofNat (by tn)]; tn
    have r : ∀ c, c ≤ 216 → Y.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) =
        M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) := fun c hc =>
      k4 _ (by rw [e c hc]; omega) (by rw [e c hc]; omega)
    have e16 : top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i) + 16#64 =
        top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, by rw [r _ (by omega)]; exact x2⟩
    rw [vecLen_eq, e16, r _ (by omega), ← e16, ← vecLen_eq]; exact x1
  · rw [hFp]
    exact formsM_mono (formsM_pieces hFm hWf hn fun c hc => hkP c (by rw [h6]; exact hc)) fun o s => FB_next hj

set_option rv_sym.heap true in
/-- **The push and the next side with no abort** (labels 836 to 842): `LInvB (k + 1)` at label 477, or `OInvB` at
    843. -/
theorem eeB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hhead : k + 1 < 3 → ∀ R M, LInvB env ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : k = 2 → ∀ R M, OInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EQInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h26, hk, hD, hS, hX⟩, j, hj, hXT⟩
  have hlim := hstk
  obtain ⟨hu1, hu2, hu8⟩ := push_at hW hk3 hD hk
  generalize hu : vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4 = u at h26 hu1 hu2 hu8
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 (k + 1) ∧
      R .x26 = u := ⟨h2, h8, h23, h26⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hX (And.intro hk hu))))
  have hZ := PLift.up (And.intro hXT hj)
  clear h2 h8 h23 h26 hD hS hX hk hu hXT hj
  rv_introT hR
  rv_symT hp stop [954, 1686] with [hlim, h16, hu1, hu2, hu8]
  all_goals
    obtain ⟨hD, hS, hX, hk, hu⟩ := hY.down
    obtain ⟨hXT, hj⟩ := hZ.down
    obtain ⟨b, hF, ⟨M0, hm0, hS0, hCl0, hFc, hP⟩, hCl, -, hv⟩ :=
      push_mem (a := R .x10) (b := R .x11) hC hlim hk3 hD hS hX hk hu.symm
    have hPX := pushB hC hlim hD hk hu.symm hXT hj hP
  · have hk1 : k + 1 < 3 := by
      have : k + 1 ≠ 3 := fun h => hc (by rw [h])
      omega
    obtain ⟨hT, hV, hDp, hPt, hLW, hSX, hFH⟩ := hPX
    refine hhead hk1 _ _ ⟨?_, txb_mono hT (tail_fit hj), hV, hDp, hPt, hLW, hSX, hFH⟩
    exact linv_of rfl rfl rfl rfl hS.2.2.2.2.2.2.1 hk1 b hF (by rw [hv]; exact hX.2.2) ⟨M0, hm0, hS0, hCl0, hFc, hP⟩
  · have hk2 : k = 2 := by
      have h := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at h
      omega
    refine hexit hk2 _ _ (oinvB_of ?_ (txb_mono hPX.1 (tail_bb hk3 hj)) hPX.2.2.2.2.2.2.1 hPX.2.2.2.2.2.2.2)
    exact ⟨rfl, rfl, b, hCl, hF.2.2.2.1, hF.2.1.1, hF.2.2.2.2.2.2.2.1, hP.2.1, hP.2.2.1,
      csep_of hlim hF.2.2.2.2.2.2.2.2.2.2.2 hCl0 hFc hP⟩

/-- **The side loop's tail with no abort**, function `i` of `p` with `need` bytes of stack: from the join (`TlInvB`,
    label 794, pc 1588) to the next side's head (`LInvB (k + 1)`, label 477, pc 954) or the loop's exit (`OInvB`,
    label 843, pc 1686). -/
theorem tailB_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU nG : Nat} (hnU : 1152 + nU ≤ need) (hnG : 1152 + nG ≤ need)
    (hsum : SumW env p L.sumChainIntoIterEIntoIterE.idx nU) (hgo : GoEW env p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hhead : k + 1 < 3 → ∀ R M, LInvB env ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : k = 2 → ∀ R M, OInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hpush := edB env p i L hp hlim h16 hW k M1 t1 t2 t3 (eeB env p i L hp hlim h16 hW hC k M1 t1 t2 t3 hhead hexit)
  exact eaB env p i L hp hL hnU hsum hstk h16 hW hC k M1 t1 t2 t3
    (ebB env p i L hp hlim hW k M1 t1 t2 t3 (ecB env p i L hp hL hnG hgo hstk h16 hW hC hCB k M1 t1 t2 t3 hpush)
      hpush)

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.pushB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.pushB

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.tailB_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.tailB_ok
