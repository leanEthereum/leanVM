/-
  Rv64mc.Proof.Layout.ExtendTrustedFLoop

  `Vec<BusBlock>::extend_trusted`'s functional contract (`ExtendTrustedF.SpecF`): the body after the clone
  (`bodyF`, the new `BusBlock`'s six stores), the loop (`loopF`, each source cloned by `CloneFormsF`'s functional
  contract), `reserve`'s effect on the old blocks' six words (`after_reserve_kw6`) and the entry (`totalF`), as
  `ExtendTrustedKeepT`'s with the values of `ExtendTrustedF`.

  ## Main definitions

  * `LInvF`

  ## Main results

  * `bodyF`, `loopF`, `after_reserve_kw6`
  * `totalF`
-/

import Rv64mc.Proof.Layout.ExtendTrustedF

namespace Rv64mc.Proof.Layout.ExtendTrustedF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Layout (FormIn ElemsAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.CloneFormsT (es)
open Rv64mc.Proof.Layout.SpecExtendFormT (keepF)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairT (Apart KeptOrFresh)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn coordsIn_move)
open Rv64mc.Proof.Layout.ExtendTrustedT (cnt InFoot FootApart BlocksT bufHi PreT PostT OutT MemOk Args Buf MInv
  LRegs LInv XRegs saved saved_get saved_ok slots_keep exit_post blk_mem call_mem word_of_grown cnt_toNat
  after_reserve VecFormT.foot_lt VecFormT.buf_lt InFoot.of_eq)
open Rv64mc.Proof.Layout.ExtendTrustedKeepT (KW Kept PostKT Buf.old)
open Rv64mc.Gen.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

/-- The loop's head with `KW6` and the new `BusBlock`s' values. -/
def LInvF (env : Env) (fss : List (List Form)) (m : MachineState) (top ret : Word) (regs : Reg → Word)
    (P1 C1 : Word) (N1 k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env m top ret regs P1 C1 N1 k R M ∧ KW6 m (regs .x10) P1 M ∧
    DoneV env fss m regs P1 N1 (cnt regs m - (k + 1)) M

set_option rv_sym.heap true in
/-- **After the clone** (instruction 92): `ExtendTrustedKeepT.body` with the values. -/
theorem bodyF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fss : List (List Form)}
    (hk : ∀ r' m', HoldsT.post env (PostF env fss) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hAF : ArgsF env fss m top regs) {P1 C1 : Word}
    {N1 j k : Nat} (hB : Buf env m regs P1 C1 N1)
    (h78 : 0 < k → ∀ R M, LInvF env fss m top ret regs P1 C1 N1 (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LRegs top regs m R → j + k + 1 = cnt regs m →
      (R .x22).toNat = (m.getMem (regs .x11)).toNat + 16 + 24 * j →
      (R .x23).toNat = P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j) → MInv env m top ret regs P1 C1 N1 j M →
      KW6 m (regs .x10) P1 M → DoneV env fss m regs P1 N1 j M →
      VecFormT env M (top + 18446744073709551480#64) →
      ExtendTrustedT.FootIn M (top + 18446744073709551480#64) N1 (env.next M).toNat →
      (∃ lo hi : Word, N1 ≤ lo.toNat ∧ hi.toNat ≤ (env.next M).toNat ∧
        CoordsIn lo hi M (top + 18446744073709551480#64) fss[j]!) →
      R .x24 = m.getMem (m.getMem (regs .x11 + 16#64)) → R .x25 = m.getMem (m.getMem (regs .x11 + 24#64)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hjk h22 h23 hM hK hd hS hSf hSv hu hw
  have hlay := env.layout
  have hA := hAF.1
  have hl := hAF.2.1
  have hjF : j < fss.length := by omega
  have hex := exitF hp hL hk hAF hB
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have h144 : 144 ≤ top.toNat := by omega
  obtain ⟨hP1, hP2, hP8⟩ := hB.pos (by omega)
  have hroom := hB.2.1
  have hAw : R .x23 = P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + j)) :=
    BitVec.eq_of_toNat_eq (by rw [h23, toNat_add_ofNat (by omega)])
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have hs8 : top + 18446744073709551480#64 + 8#64 = top + 18446744073709551488#64 := by rw [BitVec.add_assoc]; rfl
  have hs16 : top + 18446744073709551480#64 + 16#64 = top + 18446744073709551496#64 := by
    rw [BitVec.add_assoc]; rfl
  have hcM : M.code = m.code := hM.1.2.2.2
  have hnM := hM.1.2.1.2.1
  have hN1 := hM.2.2.2.1
  have hsl := hA.src_lt (by omega)
  have hz : M.getMem (m.getMem (regs .x11 + 32#64) + 72#64) = m.getMem (m.getMem (regs .x11 + 32#64) + 0x48#64) :=
    cap_keep hAF hM.1.2.1 hAF.2.2.2.2.2
  have e22 : (R .x22 + 24#64).toNat = (m.getMem (regs .x11)).toNat + 16 + 24 * (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR18, hR19, hR26, hR27⟩ := id hR
  have hAe : (R .x23).toNat + 48 ≤ env.heapEnd.toNat := by omega
  have hA0 : 0x10000000 ≤ (R .x23).toNat := by omega
  have w8 : (R .x23 + 8#64).toNat = (R .x23).toNat + 8 := toNat_add_ofNat (by omega)
  have w16 : (R .x23 + 16#64).toNat = (R .x23).toNat + 16 := toNat_add_ofNat (by omega)
  have w24 : (R .x23 + 24#64).toNat = (R .x23).toNat + 24 := toNat_add_ofNat (by omega)
  have w32 : (R .x23 + 32#64).toNat = (R .x23).toNat + 32 := toNat_add_ofNat (by omega)
  have w40 : (R .x23 + 40#64).toNat = (R .x23).toNat + 40 := toNat_add_ofNat (by omega)
  have hK6 : ∀ v0 v1 v2 v3 v4 v5 : Word, KW6 m (regs .x10) P1
      ((((((M.setMem (R .x23) v0).setMem (R .x23 + 8#64) v1).setMem (R .x23 + 16#64) v2).setMem (R .x23 + 24#64)
        v3).setMem (R .x23 + 32#64) v4).setMem (R .x23 + 40#64) v5) := fun _ _ _ _ _ _ =>
    KW6.six hK (by omega) (by have := env.heapEnd.isLt; omega)
  obtain ⟨hM6, hN6⟩ := blk_mem (u := R .x24) (w := R .x25)
    (z := M.getMem (m.getMem (regs .x11 + 32#64) + 72#64)) hA h144 hB (by omega) hM hS hSf hAw
  obtain ⟨lo, hi, hlo, hhi, hc⟩ := hSv
  have hd6 := blk_vals (A := R .x23) (S := top + 18446744073709551480#64) (u := R .x24) (w := R .x25)
    (z := M.getMem (m.getMem (regs .x11 + 32#64) + 72#64)) hAw (by omega) hN1 (by rw [e136]; omega)
    (by rw [e136]; omega) hjF hd (by rw [getElem!_pos fss j hjF] at hc; exact hc) hlo hhi hN6 hu hw hz
  simp only [M6of] at hd6
  rw [hs8, hs16] at hM6 hd6
  have hd6' : True → DoneV env fss m regs P1 N1 (j + 1) ((((((M.setMem (R .x23)
      (M.getMem (top + 18446744073709551480#64))).setMem (R .x23 + 8#64)
      (M.getMem (top + 18446744073709551488#64))).setMem (R .x23 + 16#64)
      (M.getMem (top + 18446744073709551496#64))).setMem (R .x23 + 24#64) (R .x24)).setMem
      (R .x23 + 32#64) (R .x25)).setMem (R .x23 + 40#64) (M.getMem (m.getMem (regs .x11 + 32#64) + 72#64))) :=
    fun _ => hd6
  clear hK hd hd6 hc hu hw hz hAF
  rv_introT hR
  rv_symT hp stop [78, 118] with [hL]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e22, hR18]; omega)) hc
      · exact h
    clear hc
    have hjn : cnt regs m - (k - 1 + 1) = j + 1 := by omega
    exact h78 hk0 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, hR18, hR19, rfl, rfl⟩, j + 1, by omega, e22,
      by show (R .x23 + 48#64).toNat = _; rw [toNat_add_ofNat (by omega), h23]; omega, hM6⟩, hK6 _ _ _ _ _ _,
      by rw [hjn]; exact hd6' trivial⟩
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e22, hR18] at this; omega
    clear hc
    have hj1 : j + 1 = cnt regs m := by omega
    have hdv := hd6' trivial
    rw [hj1] at hM6 hdv
    exact hex _ _ ⟨rfl, rfl, rfl, rfl⟩ hR19 hM6 (hK6 _ _ _ _ _ _) hdv

set_option rv_sym.heap true in
/-- **The loop**, from its head (instruction 78) to the return: `ExtendTrustedKeepT.loop` with the values, each
    source cloned by `CloneFormsF`'s functional contract. -/
theorem loopF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 144 + needC ≤ need)
    (hcl : CloneFormsF.SpecF env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fss : List (List Form)}
    (hk : ∀ r' m', HoldsT.post env (PostF env fss) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hAF : ArgsF env fss m top regs) {P1 C1 : Word} {N1 : Nat}
    (hB : Buf env m regs P1 C1 N1) :
    ∀ k R M, LInvF env fss m top ret regs P1 C1 N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvF env fss m top ret regs P1 C1 N1) fun k R M hI ih => ?_
  have hlay := env.layout
  have h78 : 0 < k → ∀ R M, LInvF env fss m top ret regs P1 C1 N1 (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := fun hk0 R' M' h => ih (k - 1) R' M'
    (by omega) h
  obtain ⟨⟨hR, j, hjk, h22, h23, hM⟩, hK, hd⟩ := hI
  rw [show cnt regs m - (k + 1) = j by omega] at hd
  have hA := hAF.1
  have hl := hAF.2.1
  have hjF : j < fss.length := by omega
  obtain ⟨hstk, hW, h16, -, -, -, -, -, -, -, -, -, -, -, w20, a20, w21, a21, w9, a9⟩ := id hA
  have := hW.nextAddr_ge
  have h144 : 144 ≤ top.toNat := by omega
  have hsl := hA.src_lt (by omega)
  have hbd := bodyF hp hL hk hAF hB h78 (j := j)
  obtain ⟨hs, es'⟩ := hA.srcM (j := j) (by omega) hM.1.2.1
  obtain ⟨lo, hi, hc, hhi⟩ := src_vals hAF hjF hM.1.2.1
  have hu := cap_keep hAF hM.1.2.1 hAF.2.2.2.1
  have hw := cap_keep hAF hM.1.2.1 hAF.2.2.2.2.1
  have e16 : R .x22 = m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 16#64 :=
    BitVec.eq_of_toNat_eq (by rw [h22, toNat_add_ofNat (by omega), es']; omega)
  have e8 : R .x22 + 18446744073709551608#64 = m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h22, toNat_add_ofNat (by omega), es']
    simp only [BitVec.toNat_ofNat]
    omega
  have hSrc : ∀ rr : Reg → Word, rr .x12 = M.getMem (R .x22) →
      rr .x11 = M.getMem (R .x22 + 18446744073709551608#64) → CloneFormsF.SrcIn env fss[j] lo hi rr M := by
    intro rr r12 r11
    obtain ⟨q, cap, hv, hb⟩ := hc
    unfold CloneFormsF.SrcIn
    rw [r12, r11]
    have hlen := hv.len_eq
    have hle := hv.len_le
    have hcl := hv.cap_lt
    rw [vecLen_eq] at hlen
    rw [e8, ← vecPtr_eq, hv.ptr_eq, e16, hlen]
    refine ⟨by rw [BitVec.toNat_ofNat]; omega, hv.elems, hhi⟩
  have hBt : BufT env M (M.getMem (R .x22)) (M.getMem (R .x22 + 18446744073709551608#64)) 24 := by
    rw [e8, e16]; exact (vecT_buf hs.1).1
  have hFt : FormsT env M (M.getMem (R .x22 + 18446744073709551608#64)) (M.getMem (R .x22)).toNat := by
    rw [e8, e16]; exact hs.2
  have hcM : M.code = m.code := hM.1.2.2.2
  have hSt : env.Static M := hM.1.2.2.1
  have hnM := hM.1.2.1.2.1
  have hsw := hs.1.1
  have hsa : (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat % 8 = 0 := hs.1.2.1.2.1
  unfold InWin at hsw
  simp only [Layouts.Vec.byteSize] at hsw
  have hW1 := hW.heapEnd_le
  have ws8 : inWindow (R .x22 + 18446744073709551608#64) 8 = true ∧
      (R .x22 + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [e8, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have ws16 : inWindow (R .x22) 8 = true ∧ (R .x22).toNat % 8 = 0 := by
    rw [e16, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  obtain ⟨ws8a, ws8b⟩ := ws8
  obtain ⟨ws16a, ws16b⟩ := ws16
  have hSrc' : True → ∀ rr : Reg → Word, rr .x12 = M.getMem (R .x22) →
      rr .x11 = M.getMem (R .x22 + 18446744073709551608#64) → CloneFormsF.SrcIn env fss[j] lo hi rr M :=
    fun _ => hSrc
  have hvals : True → DoneV env fss m regs P1 N1 j M ∧ R .x20 = m.getMem (regs .x11 + 16#64) ∧
      R .x21 = m.getMem (regs .x11 + 24#64) ∧
      M.getMem (m.getMem (regs .x11 + 16#64)) = m.getMem (m.getMem (regs .x11 + 16#64)) ∧
      M.getMem (m.getMem (regs .x11 + 24#64)) = m.getMem (m.getMem (regs .x11 + 24#64)) :=
    fun _ => ⟨hd, hR.2.2.2.1, hR.2.2.2.2.1, hu, hw⟩
  clear hsw hsa hs hd hc hSrc hu hw hAF ih h78 hk
  have hR' := hR
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR18, hR19, hR26, hR27⟩ := hR'
  rv_introT hR
  have hN1 := hM.2.2.2.1
  rv_symT hp stop [92] with [hL] using [hcl fss[j]]
  · exact ws8a
  · exact ws16a
  · exact hFt
  · exact CloneFormsF.srcEx_intro (hSrc' trivial _ rfl rfl)
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  obtain ⟨hM1, hn1⟩ := call_mem hA h144 hB (by omega) hM hret1_14 hret1_15 hret1_28 (fun b hb => by
    obtain ⟨h1, h2⟩ := hb
    change (top + 18446744073709551480#64).toNat ≤ b.toNat at h1
    change b.toNat < (top + 18446744073709551480#64).toNat + 24 at h2
    omega) keep1_2
  obtain ⟨hd, h20, h21, hu, hw⟩ := hvals trivial
  have hlow : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
    keep1_2 b (.inl hb) fun hb' => by
      obtain ⟨h1, -⟩ := hb'
      change (top + 18446744073709551480#64).toNat ≤ b.toNat at h1
      omega
  have hK1 := hK.keep_low hB hN1 fun b hb1 hb2 => hlow b hb2
  obtain ⟨hP1, hP2, hP8⟩ := hB.pos (by omega)
  have hroom := hB.2.1
  have hd1 := hd.mono (by omega) hN1 hlow hn1
  have hv : VecFormT env m1 (top + 18446744073709551480#64) :=
    ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, by rw [hret1_22]; exact hret1_24⟩
  have hfoot : ExtendTrustedT.FootIn m1 (top + 18446744073709551480#64) N1 (env.next m1).toNat := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | ⟨i', hi', h1, h2⟩
    · rw [hret1_22] at h2
      rcases hret1_23 with h0 | ⟨h3, h4⟩
      · omega
      · omega
    · rw [hret1_22] at hi'
      have := hret1_25 i' hi'; omega
  refine hbd _ _ ⟨rfl, rfl, rfl, rfl, rfl, hR18, hR19, rfl, rfl⟩ hjk h22 h23 hM1 hK1 hd1 hv hfoot
    ⟨env.next M, env.next m1, hN1, le_rfl, by rw [getElem!_pos fss j hjF]; exact hret1_27⟩ ?_ ?_
  · exact hu
  · exact hw

end Rv64mc.Proof.Layout.ExtendTrustedF
