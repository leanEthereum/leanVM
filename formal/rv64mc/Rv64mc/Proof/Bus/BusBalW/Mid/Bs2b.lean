/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Bs2b

  The bytecode's check (instructions 318 to 364) of `verify_bus_balance` with values: `BusBalT.bs2b_ok`'s run over
  the calls' functional contracts (`ekF_sealed` at the challenges, `dtF_sealed` at the kernel and the weights,
  `E::mul`'s `EMul.Post`, `evX_sealed` at the bytecode point with the ghost `ghostBc`), from `S2F` to `BInvF`, or to
  an error's start (132, 1796, 1800) with the mirror failing (`afterVal`'s `av_*`).

  ## Main results

  * `bs2b_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Bs2bLem
import Rv64mc.Proof.Bus.BusBalW.Mid.Bs2a
import Rv64mc.Proof.Bytecode.EvaluateW.Model

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BS2Inv BInv BcApart FR FSlot EkPre DtPre EvPre EkPost DtPost EvPost
  slot_al base_none heap_keep keep_low keep_bc keep_lay bres ar_b2 binv_mem)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- What `bs2b_okF`'s paths share after `E::mul`: the three calls' posts, `dot`'s value. -/
local macro "bs2b_chainF" : tactic => `(tactic| (
  unfold EkPostF EkPost at hret1_16
  unfold DtPostF DtPost at hret2_16
  simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret1_16
  obtain ⟨⟨hB1, hK1, hH1, -, -⟩, -⟩ := hret1_16
  obtain ⟨⟨hB2, hK2, hH2⟩, hPL⟩ := hret2_16
  obtain ⟨d, hd, hd10, hd11⟩ := Multilinear.DotLenT.dotRust_some hPL
  obtain ⟨hB3, hk3⟩ := base_none hCX.down.tO hB2 hlim hret3_14 hret3_18 hret3_15 keep3_1
  obtain ⟨hG, hT, hpf, hMV, s1, s2, c1, c2, b1, b2, hpl, hpE, hpL, hbcp, hlb, hA, hchk, hng⟩ := hVX.down
  rw [hchk] at hc_1
  have hck := chk_true hc_1))

theorem xo_zero {x y z w : Word} (h : (x ^^^ y ||| z ^^^ w) = 0#64) : x = y ∧ z = w := by
  have h1 : x ^^^ y = 0#64 ∧ z ^^^ w = 0#64 := by
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have := congrArg (fun b => b.getLsbD i) h <;>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this ⊢ <;>
      revert this <;> cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> cases w.getLsbD i <;>
      decide
  exact ⟨by simpa using h1.1, by simpa using h1.2⟩

theorem fr_of_fkeep {top : Word} {X Y : MachineState} {lo hi : Nat}
    (hl : top.toNat - 552 ≤ lo) (hK : BusBalT.FKeep top lo hi X Y) : FR (top.toNat - 992) (top.toNat - 552) X Y :=
  fun x h1 h2 => hK x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1) (Nat.lt_of_lt_of_le h2 (Nat.sub_le _ _))
    (.inl (Nat.lt_of_lt_of_le h2 hl))

theorem slot_out {top b : Word} {n : Nat} (ht : 1152 ≤ top.toNat) (hn : n ≤ 24)
    (h : InRange (top + 18446744073709551176#64) n b) :
    (top + 18446744073709550464#64).toNat ≤ b.toNat ∧ b.toNat < top.toNat := by
  unfold InRange at h
  have e1 : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
  have e2 : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  rw [e1] at h
  rw [e2]
  clear e1 e2
  exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩

theorem limbs_inj' {x y : E} (h1 : (Model.limbs x).1 = (Model.limbs y).1) (h2 : (Model.limbs x).2 = (Model.limbs y).2) :
    x = y := by
  have h := congrArg Model.ofLimbsW (Prod.ext h1 h2)
  rwa [Model.ofLimbsW_limbs, Model.ofLimbsW_limbs] at h

theorem len16 {n : Nat} (h : BitVec.ofNat 64 n = 16#64) (hn : n < 2 ^ 64) : n = 16 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  exact this

set_option rv_sym.heap true in
/-- **The bytecode's check, with values**: `BInvF`, or an error's start (132, 1796, 1800) with the mirror
    failing. -/
theorem bs2b_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needD needM needE : Nat} (hnK : 1152 + needK ≤ need) (hnD : 1152 + needD ≤ need)
    (hnM : 1152 + needM ≤ need) (hnE : 1152 + needE ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hdt : Multilinear.DotLenT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hev : Bytecode.EvaluateW.FnT env p L.bytecode_Evaluate.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, BInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S2F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 636, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  intro R M ⟨⟨⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hSl⟩, hV⟩,
    v, share, pt, c, bv, tc, hG, ⟨hT, hpf⟩, hMV, s1, s2, c1, c2, b1, b2, hpl, hpE, hpL, hbcp, hlb⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := by omega
  have hbc := bcApart_of hA
  have hek' := ekF_sealed (ret := ret) hek hC.tO hlim hW.top_le pt
  have hdt' := dtF_sealed (ret := ret) hdt hC.tO hlim (Model.eqKernelRust pt) v.weights
  have hev' := evX_sealed (ret := ret) hev hC hbc hlim hW.top_le
    (Model.evaluateRust a.bc (v.point.take a.l.logBytecode ++ pt)) (v.point.take a.l.logBytecode ++ pt)
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 4#64 := ⟨h2, h8, h22, h23, h9⟩
  have hwT : InWin env (regs .x12) 360 := hB.2.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hchk : M.getByte (regs .x12 + 352#64) = boolByte tc.checked := hT.checked
  have hng := next_grow hCl.2 hMV.2.1 (claimsOf_length a.l v)
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hSl hV))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20
    (And.intro h21 h25))))))
  have hVX := PLift.up (And.intro hG (And.intro hT (And.intro hpf (And.intro hMV (And.intro s1 (And.intro s2
    (And.intro c1 (And.intro c2 (And.intro b1 (And.intro b2 (And.intro hpl (And.intro hpE (And.intro hpL
    (And.intro hbcp (And.intro hlb (And.intro hA (And.intro hchk hng)))))))))))))))))
  clear hB h2 h8 h22 h23 hC h18 h24 h26 h27 h20 h21 h25 h9 hCm hCl hSl hV hG hT hpf hMV s1 s2 c1 c2 b1 b2 hpl hpE
    hpL hbcp hlb hA hchk hng
  rv_introT hR
  rv_symT hp stop [728, 132, 1796, 1800] with [hL, hlim, hwT, hwL, haL, hwS, haS] using [hek', hdt', hem, hev']
  · obtain ⟨hB, ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩, hCl, -, hV⟩ := hX.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    obtain ⟨hG, hT, hpf, hMV, s1, s2, -, -, -, -, -, -, -, hbcp, -, -, hchk, -⟩ := hVX.down
    rw [hchk] at hc
    exact hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl,
      hV⟩, v, share, _, tc, hG.trans (av_unchecked (chk_false hc)), ⟨hT, hpf⟩, hMV, s1, s2, hbcp⟩
  · obtain ⟨hB, -, -, hSl, -⟩ := hX.down
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hpl, hpE, hpL, -⟩ := hVX.down
    unfold EkPreF EkPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, hSl, hB⟩, ⟨by rw [List.length_map, hpl], hpE⟩,
      hpL.resolve_left (by rw [hpl]; decide)⟩
  · unfold EkPostF EkPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, hK1, hH1, hV1, hl1⟩, hFr⟩ := hret1_16
    obtain ⟨hB, ⟨-, hWv, hWl, -⟩, -⟩ := hX.down
    obtain ⟨-, -, -, hMV, -, -, -, -, -, -, hpl, -⟩ := hVX.down
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1
    have hWl' := hWl
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl1 hWl
    simp only [BitVec.reduceAdd] at hl1 hWl
    have hv1 := GkrT.vecOk_of hV1
    have hw1 := (GkrT.vecOk_of hWv).mono hret1_14.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hw1
    have hkv : Kv env top M m1 := kv_of (fr_of_fkeep (by omega) hK1)
      (heap_keep hCX.down (by omega) hB hB1 hH1) hret1_14.1
    have hW1 := hMV.1.1
    have hlw := hMV.2.2.2.2.2.2.2.1
    obtain ⟨ptr, cap, hVa, -⟩ := hFr
    have ep := hVa.ptr_eq
    have el := hVa.len_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at ep
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at el
    simp only [BitVec.reduceAdd] at ep el
    have ewp : vecPtr M (top + 18446744073709550920#64) = M.getMem (top + 18446744073709550928#64) := by
      rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
    have ewl : vecLen M (top + 18446744073709550920#64) = M.getMem (top + 18446744073709550936#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; simp only [BitVec.reduceAdd]
    unfold DtPreF DtPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, by rw [hl1]; rfl, hWl, ⟨_, hv1⟩, ⟨_, hw1⟩, hB1⟩, ⟨el, by rw [ep]; exact hVa.elems⟩,
      ⟨by rw [← ewl]; exact hW1.1, by rw [← ewp]; exact elist_keep hW1.2 hlw hkv⟩, ?_, ?_⟩
    · rw [Bytecode.EvaluateW.length_eqKernelRust, hpl]; decide
    · refine len16 ?_ (by simpa only [List.length_map] using len_lt hW1.2)
      have h := hW1.1.symm.trans hWl'
      rwa [List.length_map] at h
  · bs2b_chainF
    rw [hd10, hd11, c1, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc
    refine herr 132 (by unfold ErrPc; omega) _ _ ⟨⟨rfl, rfl, hB3, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
    exact hG.trans (av_claim_ne hck hd fun h => hc (by rw [h]))
  · bs2b_chainF
    rw [hd10, hd11, c2, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc
    refine herr 132 (by unfold ErrPc; omega) _ _ ⟨⟨rfl, rfl, hB3, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
    exact hG.trans (av_claim_ne hck hd fun h => hc (by rw [h]))
  · bs2b_chainF
    have hB := hX.down.1
    have hv := GkrT.vecOk_of hX.down.2.2.2.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    have eq144 := keep_lay hCX.down (by omega) hB3 (k := 144) (by decide)
    obtain ⟨-, ab, ob, -, -⟩ := hCX.down.lay.2.2.2.2.2.2.2
    have hbcAt := hA.1.1.2.1.bytecode
    have hq : (m.getMem (regs .x11 + 144#64)).toNat + 64 < 2 ^ 64 := by
      have h1 := hbcAt.iv.2.1
      have h2 := hbcAt.iv.1
      have h3 := ob.2
      simp only [Layouts.Bytecode.fiat_shamir_iv, Layouts.Digest.byteSize, Layouts.Layout.bytecode] at h1 h2 h3 ⊢
      rw [toNat_add_ofNat (by omega)] at h1
      omega
    have hlo3 : ∀ b : Word, b.toNat < (env.next M).toNat → m3.getMem b = M.getMem b := fun b hb => by
      rw [hk3 b (.inl (by omega)), heap_keep hCX.down (by omega) hB1 hB2 hH2 b (by omega),
        heap_keep hCX.down (by omega) hB hB1 hH1 b hb]
    obtain ⟨bptr, bcap, hbv, hbl⟩ := hbcp
    have ebp := hbv.ptr_eq
    have ebl := hbv.len_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at ebp
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at ebl
    simp only [BitVec.reduceAdd] at ebp ebl
    have hK3 : HeapKept env M m3 := ⟨by omega, hlo3⟩
    have hn3 : (env.next m).toNat + 32 ≤ (env.next m3).toNat := by omega
    unfold EvPreX EvPreG EvPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, reduceCtorEq, ite_false]
    rw [eq144]
    refine ⟨ghostBc m3 (m.getMem (regs .x11 + 144#64)) a.bc, ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      rfl, ⟨_, hv.mono (by omega)⟩, hB3⟩, ⟨ebl, by rw [ebp]; exact Spec.Transcript.keepEList hK3 hbv.elems hbl⟩,
      ?_, ?_, ?_, hA.2.1⟩, ghostBc_eval _ _ _ _⟩
    · rw [ebp]
      have := hK3.live hbl
      simpa only [List.length_map, Layouts.E.byteSize] using this
    · exact ghostBc_at hbcAt ab hq hB3.1.1.1 fun x hx => hx.elim (fun h => keep_low hCX.down (by omega) hB3 h)
        fun h => keep_bc hCX.down hbc (by omega) hB3 h.1 (by omega)
    · exact bc_owned ob hq (by tn) hn3
  · bs2b_chainF
    unfold EvPostX EvPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨⟨hB4, hK4, hH4⟩, hRes⟩ := hret4_16
    rw [hd10, hd11, c1, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc_2
    rw [hd10, hd11, c2, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc_3
    have hceq : c = d * bv := limbs_inj' hc_2 hc_3
    cases he : Model.evaluateRust a.bc (v.point.take a.l.logBytecode ++ pt) with
    | none =>
      rw [he] at hRes
      unfold ResultEAt at hRes
      simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] at hRes
      rw [hRes.1] at hc_4
      exact absurd hc_4 (by decide)
    | some e =>
      rw [he] at hRes
      unfold ResultEAt EAt at hRes
      simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, Layouts.E.c0,
        Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hRes
      obtain ⟨-, e1, e2⟩ := hRes
      have hne : e ≠ bv := fun h => hc (by rw [e1, e2, b1, b2, h]; simp)
      refine herr 1796 (by unfold ErrPc; omega) _ _ ⟨⟨rfl, rfl, hB4, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
      exact hG.trans (av_eval_ne hck hd hceq he hne)
  · bs2b_chainF
    unfold EvPostX EvPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨⟨hB4, hK4, hH4⟩, hRes⟩ := hret4_16
    rw [hd10, hd11, c1, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc_2
    rw [hd10, hd11, c2, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc_3
    have hceq : c = d * bv := limbs_inj' hc_2 hc_3
    have hB := hX.down.1
    obtain ⟨-, hCm, hCl, -, hV⟩ := hX.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    obtain ⟨x1, x2⟩ := xo_zero hc
    have heb : Model.evaluateRust a.bc (v.point.take a.l.logBytecode ++ pt) = some bv := by
      cases he : Model.evaluateRust a.bc (v.point.take a.l.logBytecode ++ pt) with
      | none =>
        rw [he] at hRes
        unfold ResultEAt at hRes
        simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] at hRes
        rw [hRes.1] at hc_4
        exact absurd hc_4 (by decide)
      | some e =>
        rw [he] at hRes
        unfold ResultEAt EAt at hRes
        simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, Layouts.E.c0,
          Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hRes
        obtain ⟨-, e1, e2⟩ := hRes
        rw [limbs_inj' (e1.symm.trans (x1.trans b1)) (e2.symm.trans (x2.trans b2))]
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1 hK4
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hF : FR (top.toNat - 992) (top.toNat - 552) M m4 := by
      intro x h1 h2
      obtain ⟨c1', c2', c3'⟩ := ar_b2 ht h1 h2
      rw [hK4 x c1' c2' (.inl c3'), keep3_1 x (BitVec.le_def.2 (by rw [hsp]; exact c1')),
        hK2 x c1' c2' (.inr (Nat.zero_le _)), hK1 x c1' c2' (.inl c3')]
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have hlo : ∀ b : Word, b.toNat < (env.next M).toNat → m4.getMem b = M.getMem b := fun b hb => by
      rw [heap_keep hCX.down (by omega) hB3 hB4 hH4 b (by omega), hk3 b (.inl (by omega)),
        heap_keep hCX.down (by omega) hB1 hB2 hH2 b (by omega), heap_keep hCX.down (by omega) hB hB1 hH1 b hb]
    obtain ⟨⟨hL3, hWv, hWl, hPt, hVa, hMe⟩, hCl', hV'⟩ := binv_mem hlim hCm hCl hV hF hlo (by omega)
    have hs1 : env.stackLimit.toNat ≤ (top + 18446744073709550464#64).toNat := by rw [hsp]; omega
    have hs2 : (top + 18446744073709550464#64).toNat ≤ top.toNat := by rw [hsp]; omega
    have hT1 := tr_call hA hx2 hCX.down hs1 hs2 hB hT hret1_14 fun b hb => slot_out (n := 24) ht (by decide) (by
      simpa only [Spec.Whir.SretOut, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize]
        using hb)
    have hT2 := tr_call hA hx2 hCX.down hs1 hs2 hB1 hT1 hret2_14 fun b hb => hb.elim
    have hT3 := tr_call hA hx2 hCX.down hs1 hs2 hB2 hT2 hret3_14 fun b hb => hb.elim
    have hT4 := tr_call hA hx2 hCX.down hs1 hs2 hB3 hT3 hret4_14 fun b hb => slot_out (n := 24) ht (by decide) (by
      simpa only [Spec.Whir.SretOut, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] using hb)
    exact hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, hB4, hL3, hWv, hWl, hPt, hVa, hMe,
      hCl', hV'⟩, v, share, _, tc, hG.trans (av_ok hck hd hceq heb), ⟨hT4, hpf⟩,
      midV_keep hMV (kv_of hF hlo (by omega)) ht, by rw [hF _ (by tn) (by tn)]; exact s1,
      by rw [hF _ (by tn) (by tn)]; exact s2,
      evec_kv hbcp ⟨by omega, hlo⟩ (hF _ (by tn) (by tn)) (hF _ (by tn) (by tn)) (hF _ (by tn) (by tn))⟩
  · bs2b_chainF
    unfold EvPostX EvPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨⟨hB4, hK4, hH4⟩, hRes⟩ := hret4_16
    rw [hd10, hd11, c1, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc_2
    rw [hd10, hd11, c2, b1, b2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq] at hc_3
    have hceq : c = d * bv := limbs_inj' hc_2 hc_3
    have heb : Model.evaluateRust a.bc (v.point.take a.l.logBytecode ++ pt) = none := by
      cases he : Model.evaluateRust a.bc (v.point.take a.l.logBytecode ++ pt) with
      | none => rfl
      | some e =>
        rw [he] at hRes
        unfold ResultEAt at hRes
        simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, BitVec.add_zero] at hRes
        exact absurd hRes.1 hc
    refine herr 1800 (by unfold ErrPc; omega) _ _ ⟨⟨rfl, rfl, bres hCX.down hlim (k := 8) (by decide) hB4,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => .inr rfl⟩, ?_⟩
    exact hG.trans (av_eval_none hck hd hceq heb)

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.bs2b_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.bs2b_okF
