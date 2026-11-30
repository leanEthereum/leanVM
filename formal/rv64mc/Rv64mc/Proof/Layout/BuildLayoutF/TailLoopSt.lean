/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailLoopSt

  `build_layout` (function 45)'s placements loop: the store of placement `k` (labels 401 to 410, pc 802 to 822), as
  `BuildLayoutT.st_ok` with the values. From `PSF k` (the buffer with room, `Model.placementRust`'s value `o` at
  `sp + 0x1a0`) to the loop's head `PRF (k + 1)`, the placements `ps ++ [o]`.

  ## Main definitions

  * `PSF`

  ## Main results

  * `Hi.of_st`, `Hi.of_dr`, `st_okF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailLoopNx

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (ElemsAt UsizesAt OptPlacementAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.BuildLayoutT (SF Fr Kb hPl up1 iterT_upd vecT_of)
open Rv64mc.Proof.Layout.PlacementNextT (IterT)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- `Hi` across the placement's store, which writes in the frame only the length at `sp + 0x180`. -/
theorem Hi.of_st {top : Word} {M1 M M' : MachineState} (h : Hi top M1 M)
    (rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 160 → M'.getMem a = M.getMem a) :
    Hi top M1 M' := by
  refine h.step fun a h1 h2 h3 h4 h5 => rd a ?_ ?_
  · exact le_trans (Nat.sub_le_sub_left (by decide) _) h1
  · exact Nat.ne_of_lt (lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))

/-- `Hi` across `do_reserve_and_handle`, which writes in the frame only the placements' capacity and pointer. -/
theorem Hi.of_dr {top : Word} {M1 M M' : MachineState} (h : Hi top M1 M)
    (rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 176 → a.toNat ≠ top.toNat - 168 →
      M'.getMem a = M.getMem a) : Hi top M1 M' := by
  refine h.step fun a h1 h2 h3 h4 h5 => rd a ?_ ?_ ?_
  · exact le_trans (Nat.sub_le_sub_left (by decide) _) h1
  · exact Nat.ne_of_lt (lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))
  · exact Nat.ne_of_lt (lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))

/-- **At placement `k`'s store** (label 401, pc 802): as `BuildLayoutT.PS`, `Fr` from label 338's `M1`, the
    values of `PRF k`, the cursor and the count past kappa `k`, and `Model.placementRust`'s value `o` at
    `sp + 0x1a0`, the placements' `mapM` of the first `k + 1` kappas `ps ++ [o]`. -/
def PSF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl M1 ME kp q cap ps o, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    R .x9 = 2#64 ∧ SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M1 ∧
    Fr env ret top regs m M1 M ∧ XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows) ∧
    VecT env M (hPl top) 24 ∧ (env.next M1).toNat ≤ (vecPtr M (hPl top)).toNat ∧
    R .x22 = vecPtr M (hPl top) ∧ R .x21 = vecLen M (hPl top) ∧ (R .x21).toNat < (vecCap M (hPl top)).toNat ∧
    R .x8 = BitVec.ofNat 64 (24 * (R .x21).toNat) ∧
    M.getMem (top + 18446744073709551320#64) = top + 18446744073709551384#64 ∧
    IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64) ∧
    R .x18 = BitVec.ofNat 64 (lbOf bc.len) ∧ R .x20 = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps ∧
    R .x23 = BitVec.ofNat 64 (stackRust (ksB bc regs rows)).2 ∧
    VD env top (ksB bc regs rows) M1 ME kp q cap ∧ Hi top ME M ∧ k < (ksB bc regs rows).length ∧
    M.getMem (top + 18446744073709551288#64) = kp + BitVec.ofNat 64 (8 * (k + 1)) ∧
    M.getMem (top + 18446744073709551304#64) = BitVec.ofNat 64 (k + 1) ∧
    M.getMem (top + 18446744073709551384#64) = 18446744073709551615#64 ∧
    ((ksB bc regs rows).zipIdx.take (k + 1)).mapM (placementRust (offsB bc regs rows)) = some (ps ++ [o]) ∧
    ps.length = k ∧ (R .x21).toNat = k ∧ ArrayAt 24 OptPlacementAt M (R .x22) ps ∧
    OptPlacementAt M (top + 18446744073709551488#64) o

set_option rv_sym.heap true in
/-- **Placement `k`'s store** (pc 802 to 822), with the values. -/
theorem st_okF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (k : Nat)
    (h822 : ∀ R M, PRF env top ret regs m bc rows (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PSF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hc, hp', hl, M1, ME, kp, q, cap, ps, o, r2, r19, r24, r9, hSF, hF01, hFr, hX, hV, hP0, r22,
    r21, hlt, r8, hw, hIt, r18, r20, r23, hD, hH, hkl, hcur, hcnt, hres, hps, hpl, hk21, hA, ho⟩
  have htl := hW.top_le
  have hM := hFr.mem
  have hnM := hM.1.2.1
  have hlay := env.layout
  obtain ⟨-, -, hcap⟩ := FormReprT.vecT_buf hV
  have hb := PairFormT.vecT_bufCap hV
  have hc0 : (vecCap M (hPl top)).toNat ≠ 0 := by omega
  obtain ⟨g1, g2, g3⟩ := hb.resolve_left hc0
  unfold Env.Live at g2
  have hx8 : (R .x8).toNat = 24 * (R .x21).toNat := by rw [r8, BitVec.toNat_ofNat]; omega
  have hA' : (R .x22 + R .x8).toNat = (vecPtr M (hPl top)).toNat + 24 * (R .x21).toNat := by
    rw [BitVec.toNat_add, hx8, r22]; omega
  have hroom : (vecPtr M (hPl top)).toNat + 24 * (R .x21).toNat + 24 ≤ (env.next M).toNat := by
    have := Nat.mul_le_mul_left 24 (show (R .x21).toNat + 1 ≤ (vecCap M (hPl top)).toNat by omega)
    omega
  have hal : (R .x22 + R .x8).toNat % 8 = 0 := by rw [hA']; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hSF := fun _ : True => hSF
  replace hF01 := fun _ : True => hF01
  replace hX := fun _ : True => hX
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hIt := fun _ : True => hIt
  replace hD := fun _ : True => hD
  replace hH := fun _ : True => hH
  replace hps := fun _ : True => hps
  replace hA := fun _ : True => hA
  replace ho := fun _ : True => ho
  rv_introT r2
  rv_symT hp stop [822] with [_hL]
  have a8 : (R .x22 + R .x8 + 8#64).toNat = (R .x22 + R .x8).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (R .x22 + R .x8 + 16#64).toNat = (R .x22 + R .x8).toNat + 16 := toNat_add_ofNat (by omega)
  have q456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := top_sub rfl (by omega)
  have hP1 := (hFr trivial).get.1
  obtain ⟨F1, n1⟩ := Fr.fresh hlim (a := R .x22 + R .x8 + 16#64) (v := M.getMem (top + 18446744073709551504#64))
    (by omega) (by omega) (hFr trivial)
  obtain ⟨F2, n2⟩ := Fr.fresh hlim (a := R .x22 + R .x8 + 8#64) (v := M.getMem (top + 18446744073709551496#64))
    (by omega) (by rw [n1]; omega) F1
  obtain ⟨F3, n3⟩ := Fr.fresh hlim (a := R .x22 + R .x8) (v := M.getMem (top + 18446744073709551488#64))
    (by omega) (by rw [n2, n1]; omega) F2
  have F4 := Fr.slot hlim (c := 18446744073709551456#64) (v := R .x21 + 1#64) (by decide) (by decide) F3
  -- the new placement, before the length's store
  have hnew : OptPlacementAt ((((M.setMem (R .x22 + R .x8 + 16#64) (M.getMem (top + 18446744073709551504#64))).setMem
      (R .x22 + R .x8 + 8#64) (M.getMem (top + 18446744073709551496#64))).setMem
      (R .x22 + R .x8) (M.getMem (top + 18446744073709551488#64))).setMem
      (top + 18446744073709551456#64) (R .x21 + 1#64)) (R .x22 + R .x8) o := by
    refine opt_copy (ho trivial) ?_ ?_ ?_
    · rw [get_ne (by omega), MachineState.getMem_setMem_eq]
    · rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq, BitVec.add_assoc]; rfl
    · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq,
        BitVec.add_assoc]; rfl
  have hold : ∀ j, j < 3 * ps.length → ((((M.setMem (R .x22 + R .x8 + 16#64)
      (M.getMem (top + 18446744073709551504#64))).setMem
      (R .x22 + R .x8 + 8#64) (M.getMem (top + 18446744073709551496#64))).setMem
      (R .x22 + R .x8) (M.getMem (top + 18446744073709551488#64))).setMem
      (top + 18446744073709551456#64) (R .x21 + 1#64)).getMem (R .x22 + BitVec.ofNat 64 (8 * j)) =
        M.getMem (R .x22 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    have r22' : (R .x22).toNat = (vecPtr M (hPl top)).toNat := by rw [r22]
    have e : (R .x22 + BitVec.ofNat 64 (8 * j)).toNat = (R .x22).toNat + 8 * j := toNat_add_ofNat (by omega)
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  generalize hM1 : (((M.setMem (R .x22 + R .x8 + 16#64) (M.getMem (top + 18446744073709551504#64))).setMem
      (R .x22 + R .x8 + 8#64) (M.getMem (top + 18446744073709551496#64))).setMem
      (R .x22 + R .x8) (M.getMem (top + 18446744073709551488#64))).setMem
      (top + 18446744073709551456#64) (R .x21 + 1#64) = M1' at F4 hnew hold
  have nM1 : env.next M1' = env.next M := by rw [← hM1, BuildLayoutT.next_slot hlim (by decide), n3, n2, n1]
  have rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 160 → M1'.getMem a = M.getMem a := by
    intro a h1 h2
    rw [← hM1, get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have rdc : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat ≠ 18446744073709551456 →
      M1'.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact rd _ (by omega) (by omega)
  have l16 : M1'.getMem (top + 18446744073709551456#64) = R .x21 + 1#64 := by
    rw [← hM1, MachineState.getMem_setMem_eq]
  have hl1 : (R .x21 + 1#64).toNat = (R .x21).toNat + 1 := toNat_add_ofNat (by omega)
  have eH8 : hPl top + 8#64 = top + 18446744073709551448#64 := by rw [BitVec.add_assoc]; rfl
  have eH16 : hPl top + 16#64 = top + 18446744073709551456#64 := by rw [BitVec.add_assoc]; rfl
  have c0 : M1'.getMem (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, rdc _ (by decide) (by decide)]
  have p8 : M1'.getMem (hPl top + 8#64) = vecPtr M (hPl top) := by
    rw [vecPtr_eq, eH8, rdc _ (by decide) (by decide)]
  have v16 : M1'.getMem (hPl top + 16#64) = R .x21 + 1#64 := by rw [eH16, l16]
  have ec : vecCap M1' (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, c0]
  have ep : vecPtr M1' (hPl top) = vecPtr M (hPl top) := by rw [vecPtr_eq, p8]
  have el : vecLen M1' (hPl top) = R .x21 + 1#64 := by rw [vecLen_eq, v16]
  have hq1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hq2 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hlen : ps.length = (R .x21).toNat := by omega
  have hArr : ArrayAt 24 OptPlacementAt M1' (R .x22) (ps ++ [o]) := by
    refine arr_snoc (arr_keep (hA trivial) (by rw [r22]; omega) hold) ?_
    rw [hlen, ← r8]
    exact hnew
  refine h822 _ _ ⟨M0, MT, B, hc, hp', hl, M1, ME, kp, q, cap, ps ++ [o], by rw [Tactic.rf_get_x2],
    by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial,
    hF01 trivial, F4, hX trivial, ?vt, ?dj, ?g22, ?g21, ?g8, ?gw, ?it, by rw [Tactic.rf_get_x18, r18],
    by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x23, r23], hD trivial, (hH trivial).of_st rd, by omega,
    by rw [rdc _ (by decide) (by decide)]; exact hcur, by rw [rdc _ (by decide) (by decide)]; exact hcnt,
    by rw [rdc _ (by decide) (by decide)]; exact hres, hps trivial, by simp [hpl], ?g21', ?arr⟩
  case vt =>
    have hH' : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
    have hH'' : (top + 18446744073709551440#64).toNat = top.toNat - 176 := hH'
    have hw24 : InWin env (hPl top) 24 := .inr ⟨by omega, by omega⟩
    exact vecT_of hw24 (by omega) c0 p8 v16 (hb.mono (by rw [nM1])) (by omega) hcap
  case dj => right; rw [ep]; exact hP0
  case g22 => rw [Tactic.rf_get_x22, ep, r22]
  case g21 => rw [Tactic.rf_get_x21, el]
  case g8 =>
    rw [Tactic.rf_get_x8, Tactic.rf_get_x21, hl1]
    apply BitVec.eq_of_toNat_eq
    have := Nat.mul_le_mul_left 24 (show (R .x21).toNat + 1 ≤ (vecCap M (hPl top)).toNat by omega)
    rw [BitVec.toNat_add, hx8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  case gw => rw [rdc _ (by decide) (by decide)]; exact hw
  case it =>
    refine iterT_upd (hIt trivial) (fun a h1 h2 _ _ _ => rd a (by omega) (by omega)) (.inl ?_) (by rw [nM1])
    exact rdc _ (by decide) (by decide)
  case g21' => rw [Tactic.rf_get_x21, hl1]; omega
  case arr => rw [Tactic.rf_get_x22]; exact hArr

end Rv64mc.Proof.Layout.BuildLayoutF
