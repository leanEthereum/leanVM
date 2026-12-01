/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailLoopNx

  `build_layout` (function 45)'s placements loop: `next` (pc 822 to 830), as `BuildLayoutT.nx_ok` with the values.
  From the loop's head `PRF k`, `next` reads kappa `k` and gives `PNF k`: at the slice's end (`k = |ks|`) tag `2`
  and the residual kept; else the cursor and the count advanced, and `Model.placementRust offsets (ks[k], k)`'s
  outcome: its error as tag `2` and `28` in the residual, a value `o` at `sp + 0x1a0` with the residual kept.

  ## Main definitions

  * `NxOutF`, `PNF`

  ## Main results

  * `nxF_sealed`, `nx_okF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailLoopDefs

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (ElemsAt UsizesAt OptPlacementAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.BuildLayoutT (SF Fr Kb hPl up1 NxPre NxPost NxOut iterT_upd)
open Rv64mc.Proof.Layout.StackF (OptU64At)
open Rv64mc.Proof.Layout.PlacementNextT (IterT StackObj)
open Rv64mc.Proof.Layout.PlacementNextF (ExtraF FunF ResF)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`next`'s functional contract at label 414**, from `NxPre` and `ExtraF` to `NxPost` and `FunR`. -/
theorem nxF_sealed {p : Lprog (Op Reg) Reg} {j needN : Nat} {top : Word} (hnx : NextR env p j needN)
    (offs : List (Option (BitVec 64))) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needN (fun r M => NxPre env top r M ∧ ExtraF env offs r M)
      (fun r M r' M' => NxPost top r M r' M' ∧ FunR offs r M M') (NxOut top) (Stop := AbortStop) := by
  have q1 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : top + 18446744073709551288#64 + 16#64 = top + 18446744073709551304#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono (nxr_sealed hnx offs)
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', ⟨hcp, hx⟩, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ⟨?_, hx⟩, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP, hR⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold NxPre at hcp
    obtain ⟨r2, r10, r11, -, hI⟩ := hcp
    unfold PlacementNextT.PreT StackObj
    rw [r2, r10, r11, q1, q2]
    exact ⟨⟨by omega, by omega⟩, by omega, hI⟩
  · have hcp := hpre.1.2.2.2.2.1.1
    unfold NxPre at hcp
    obtain ⟨-, r10, r11, w32, -⟩ := hcp
    refine ⟨⟨ha, ⟨hf.1, hf.2.1, fun a hna => hf.2.2 a fun hw => hna ?_⟩, hst, ?_, hR⟩, hc⟩
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        unfold PlacementNextT.OutT at h
        rw [r10, r11, e16, e32, w32] at h
        exact h
    · unfold NxPost
      unfold PlacementNextT.PostT at hP
      rw [r10, r11, e8] at hP
      exact hP

/-- `ks`, `offsets` and `placementRust offsets` of the run. -/
abbrev offsB (bc : BytecodeRust) (regs : Reg → Word) (rows : List (BitVec 64)) : List (Option (BitVec 64)) :=
  (stackRust (ksB bc regs rows)).1

/-- **`next`'s outcome at kappa `k`**, at `M`: the end, or the cursor and the count advanced and
    `Model.placementRust`'s error or value. -/
def NxOutF (top : Word) (ks : List Nat) (offs : List (Option (BitVec 64))) (kp : Word) (k : Nat)
    (M : MachineState) : Prop :=
  (k = ks.length ∧ M.getMem (top + 18446744073709551488#64) = 2#64 ∧
      M.getMem (top + 18446744073709551384#64) = 18446744073709551615#64) ∨
    ∃ hk : k < ks.length,
      (placementRust offs (ks[k], k) = none ∧ M.getMem (top + 18446744073709551488#64) = 2#64 ∧
          M.getMem (top + 18446744073709551384#64) = 28#64) ∨
        ∃ o, placementRust offs (ks[k], k) = some o ∧ OptPlacementAt M (top + 18446744073709551488#64) o ∧
          M.getMem (top + 18446744073709551384#64) = 18446744073709551615#64 ∧
          M.getMem (top + 18446744073709551288#64) = kp + BitVec.ofNat 64 (8 * (k + 1)) ∧
          M.getMem (top + 18446744073709551304#64) = BitVec.ofNat 64 (k + 1)

/-- **Past `next`** (label 415, pc 830) at kappa `k`: `PRF k`'s state but the iterator (kept unless the tag is `2`),
    the cursor, the count and the residual, which `NxOutF` gives. -/
def PNF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl M1 ME kp q cap ps, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    R .x9 = 2#64 ∧ SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M1 ∧
    Fr env ret top regs m M1 M ∧ XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows) ∧
    VecT env M (hPl top) 24 ∧
    ((vecCap M (hPl top)).toNat = 0 ∨ (env.next M1).toNat ≤ (vecPtr M (hPl top)).toNat) ∧
    R .x22 = vecPtr M (hPl top) ∧ R .x21 = vecLen M (hPl top) ∧ R .x8 = BitVec.ofNat 64 (24 * (R .x21).toNat) ∧
    M.getMem (top + 18446744073709551320#64) = top + 18446744073709551384#64 ∧
    (M.getMem (top + 18446744073709551488#64) ≠ 2#64 →
      IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64)) ∧
    R .x18 = BitVec.ofNat 64 (lbOf bc.len) ∧ R .x20 = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps ∧
    R .x23 = BitVec.ofNat 64 (stackRust (ksB bc regs rows)).2 ∧
    VD env top (ksB bc regs rows) M1 ME kp q cap ∧ Hi top ME M ∧ k ≤ (ksB bc regs rows).length ∧
    ((ksB bc regs rows).zipIdx.take k).mapM (placementRust (offsB bc regs rows)) = some ps ∧
    ps.length = k ∧ (R .x21).toNat = k ∧ ArrayAt 24 OptPlacementAt M (R .x22) ps ∧
    NxOutF top (ksB bc regs rows) (offsB bc regs rows) kp k M

set_option rv_sym.heap true in
/-- **`next`** (pc 822 to 830) at kappa `k`, with the values. -/
theorem nx_okF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 544 + needN ≤ need) (hnx : NextR env p L.next.idx needN)
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (k : Nat)
    (h830 : ∀ R M, PNF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PRF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hc, hp', hl, M1, ME, kp, q, cap, ps, r2, r19, r24, r9, hSF, hF01, hFr, hX, hV, hVf, r22,
    r21, r8, hw, hIt, r18, r20, r23, hD, hH, hkl, hcur, hcnt, hres, hps, hpl, hk21, hA⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hnxS := nxF_sealed (top := top) hnx (offsB bc regs rows) hlim htl h16
  replace hSF := fun _ : True => hSF
  replace hF01 := fun _ : True => hF01
  replace hX := fun _ : True => hX
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hVf := fun _ : True => hVf
  replace hIt := fun _ : True => hIt
  replace hw := fun _ : True => hw
  replace hD := fun _ : True => hD
  replace hH := fun _ : True => hH
  replace hcur := fun _ : True => hcur
  replace hcnt := fun _ : True => hcnt
  replace hres := fun _ : True => hres
  replace hps := fun _ : True => hps
  replace hA := fun _ : True => hA
  have q488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := top_sub rfl (by omega)
  have q304 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := top_sub rfl (by omega)
  have q312 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := top_sub rfl (by omega)
  have q320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
  have q384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
  have e8 : (top + 18446744073709551288#64 + 8#64) = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : (top + 18446744073709551288#64 + 16#64) = top + 18446744073709551304#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : (top + 18446744073709551288#64 + 24#64) = top + 18446744073709551312#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : (top + 18446744073709551288#64 + 32#64) = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  have hl544 : 544 ≤ top.toNat := by omega
  have hP1 := (hFr trivial).get
  have hD0 := hD trivial
  have hend := hD0.fin (hH trivial) hl544 h16
  have hkb : kp.toNat + 8 * (ksB bc regs rows).length ≤ (env.next M1).toNat := hD0.2.1
  have hNl := (env.next M1).isLt
  rv_introT r2
  rv_symT hp stop [830] with [hL, hnN] using [hnxS]
  · unfold NxPre
    exact ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x11], hw trivial,
      hIt trivial⟩
  · refine extraF_of (s := top + 18446744073709551488#64) (it := top + 18446744073709551288#64)
      (by rw [up1, Tactic.rf_get_x10]) (by rw [up1, Tactic.rf_get_x11]) (by omega) ?_ ?_ ?_ ?_
    · rw [e32, hw trivial, q384]; omega
    · rw [e32, hw trivial, q384]; omega
    · rw [e8, hend, toNat_add_ofNat (by omega)]; omega
    · rw [e24]; exact hD0.vecAt' (hFr trivial) (hH trivial) hl544 h16
  have hno : ∀ a : Word, NxOut top (fun _ => 0#64) M a → (top.toNat - 128 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 320) ∨
      (top.toNat - 312 ≤ a.toNat ∧ a.toNat < top.toNat - 304) ∨
      (top.toNat - 232 ≤ a.toNat ∧ a.toNat < top.toNat - 224) := fun a => by
    unfold NxOut InRange; rw [q488, q288, q304, q384]; omega
  obtain ⟨F1, rd1⟩ := Fr.call hlim (hFr trivial) hret1_14 (fun a ha => by have := hno a ha; omega)
    (fun a ha ho => keep1_1 a ha ho) hret1_18 hret1_15
  have rd1' : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat % 8 = 0 → a.toNat < top.toNat - 128 →
      a.toNat ≠ top.toNat - 328 → a.toNat ≠ top.toNat - 312 → a.toNat ≠ top.toNat - 232 →
      MachineState.getMem m1 a = M.getMem a := fun a h1 h2 h3 h4 h5 h6 =>
    rd1 a h1 fun ho => by have := hno a ho; omega
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  have hHq : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
  have hH8 : (hPl top + 8#64).toNat = top.toNat - 168 := by rw [toNat_add_ofNat (by omega), hHq]; omega
  have hH16 : (hPl top + 16#64).toNat = top.toNat - 160 := by rw [toNat_add_ofNat (by omega), hHq]; omega
  have k0 := rd1' (hPl top) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k8 := rd1' (hPl top + 8#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k16 := rd1' (hPl top + 16#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ec : vecCap m1 (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, vecCap_eq, k0]
  have ep : vecPtr m1 (hPl top) = vecPtr M (hPl top) := by rw [vecPtr_eq, vecPtr_eq, k8]
  have el : vecLen m1 (hPl top) = vecLen M (hPl top) := by rw [vecLen_eq, vecLen_eq, k16]
  have hV1 : VecT env m1 (hPl top) 24 := CloneFormsT.vecT_copy (hV trivial) (hV trivial).1 (by omega) hn1 k0 k8 k16
  have hw1 := rd1' (top + 18446744073709551320#64) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  -- the placements kept
  have hA1 : ArrayAt 24 OptPlacementAt m1 (R .x22) ps := by
    have hb := (FormReprT.vecT_buf (hV trivial)).1
    have hlen : (vecLen M (hPl top)).toNat = ps.length := by rw [← r21, hk21, hpl]
    rcases hb with h0 | ⟨-, h2, -⟩
    · intro j hj; omega
    · unfold Env.Live at h2
      rw [hlen, ← r22] at h2
      refine arr_keep (hA trivial) (by have := (env.next M).isLt; omega) fun j hj => keep1_2 _ (.inl ?_) ?_
      · rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega
      · intro ho
        have := hno _ ho
        rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)] at this
        have := hM.1.2.1
        have := env.layout
        omega
  have hH1 : Hi top ME m1 := (hH trivial).of_nx rd1'
  -- `next`'s outcome
  have hNV := nxv_of hret1_17 (s := top + 18446744073709551488#64) (it := top + 18446744073709551288#64)
    (by rw [up1, Tactic.rf_get_x10]) (by rw [up1, Tactic.rf_get_x11])
  unfold NxV at hNV
  rw [e8, e16, e32, hw trivial, hres trivial, hcur trivial, hend, hcnt trivial] at hNV
  have hk64 : 8 * k < 2 ^ 64 := by omega
  have ecur : (kp + BitVec.ofNat 64 (8 * k)).toNat = kp.toNat + 8 * k := toNat_add_ofNat (by omega)
  have eend : (kp + BitVec.ofNat 64 (8 * (ksB bc regs rows).length)).toNat = kp.toNat + 8 * (ksB bc regs rows).length :=
    toNat_add_ofNat (by omega)
  have hout : NxOutF top (ksB bc regs rows) (offsB bc regs rows) kp k m1 ∧
      (MachineState.getMem m1 (top + 18446744073709551488#64) ≠ 2#64 →
        IterT env m1 (top + 18446744073709551072#64) (top + 18446744073709551488#64)
          (top + 18446744073709551288#64)) := by
    rcases Nat.lt_or_ge k (ksB bc regs rows).length with hlt | hge
    · have hne : kp + BitVec.ofNat 64 (8 * k) ≠ kp + BitVec.ofNat 64 (8 * (ksB bc regs rows).length) := fun h => by
        have := congrArg BitVec.toNat h; rw [ecur, eend] at this; omega
      obtain ⟨hc1, hR, hK⟩ := hNV.2 hne
      have hkap := hD0.kappa (hFr trivial) hlt
      have hcn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      unfold ResF at hR
      rw [hkap, hcn] at hR hK
      have hz : (ksB bc regs rows).zipIdx.length = (ksB bc regs rows).length := List.length_zipIdx
      cases hpl' : placementRust (offsB bc regs rows) ((ksB bc regs rows)[k], k) with
      | none =>
        rw [hpl'] at hR
        exact ⟨.inr ⟨hlt, .inl ⟨hpl', hR.1, hR.2⟩⟩, fun h => absurd hR.1 h⟩
      | some o =>
        rw [hpl'] at hR
        have hres1 := hK (by rw [hpl']; exact Option.some_ne_none o)
        have htag : MachineState.getMem m1 (top + 18446744073709551488#64) ≠ 2#64 := by
          cases o with
          | none =>
            simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at hR
            rw [hR]; decide
          | some pl =>
            simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at hR
            rw [hR.1]; decide
        unfold NxPost at hret1_16
        obtain ⟨hlt', hcur'⟩ := hret1_16.resolve_left htag
        have hm := (hIt trivial).2.2.2.2.1
        rw [e8] at hm
        refine ⟨.inr ⟨hlt, .inr ⟨o, hpl', hR, hres1, ?_, ?_⟩⟩, fun _ => ?_⟩
        · rw [hcur', hcur trivial, cur_succ kp k]
        · rw [hc1, cnt_succ k]
        · refine iterT_upd (hIt trivial) (fun a h1 h3 h4 h5 h6 => rd1' a ?_ h4 ?_ ?_ ?_ ?_) (.inr ⟨?_, hcur'⟩) hn1
          · rw [top_sub (k := 544) rfl (by omega)] at h1; exact h1
          · rw [q288] at h3; omega
          · rw [q288] at h5; exact h5
          · rw [q288] at h6; omega
          · rw [q288] at h3; omega
          · rw [e8]; exact hlt'
    · have hk : k = (ksB bc regs rows).length := by omega
      subst hk
      obtain ⟨h1, -, h3⟩ := hNV.1 rfl
      exact ⟨.inl ⟨rfl, h1, h3⟩, fun h => absurd h1 h⟩
  refine h830 _ _ ⟨M0, MT, B, hc, hp', hl, M1, ME, kp, q, cap, ps, by rw [Tactic.rf_get_x2],
    by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial,
    hF01 trivial, F1, hX trivial, hV1, ?dj, ?g22, ?g21, ?g8, ?gw, hout.2, by rw [Tactic.rf_get_x18, r18],
    by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x23, r23], hD0, hH1, hkl, hps trivial, hpl,
    by rw [Tactic.rf_get_x21, hk21], by rw [Tactic.rf_get_x22]; exact hA1, hout.1⟩
  case dj => rw [ec, ep]; exact hVf trivial
  case g22 => rw [Tactic.rf_get_x22, ep, r22]
  case g21 => rw [Tactic.rf_get_x21, el, r21]
  case g8 => rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8]
  case gw => rw [hw1]; exact hw trivial

end Rv64mc.Proof.Layout.BuildLayoutF
