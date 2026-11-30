module

public import X86.Pilot.NodeAggChild29
import all X86.Pilot.NodeAggWalksChild2
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 653 to 663

Walk `wC653`: with sums, `memcpy(ptr + 16 len, sums, 16 n)` (the sums' block at 24); back at 663: `L663` from
`T663`, the copied elements by `memcpy`'s bytes (`c653Ok`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

theorem sc4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide

theorem shl4 (x : BitVec 64) (hx : x.toNat < 2 ^ 59) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, sc4, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The sums of children `≤ i`. -/
theorem sumsOf_succ {ss : List (List (BitVec 128))} {i : Nat} {s : List (BitVec 128)} (h : ss[i]? = some s) :
    sumsOf (ss.take (i + 1)) = sumsOf (ss.take i) ++ (List.replicate s.length 0 ++ s) := by
  rw [List.take_add_one, h]
  simp [sumsOf]

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **The sums' copy** (653 to 663). -/
theorem c653Ok : C653Ok F k K Kc D := by
  intro hp hc m hpre i st hA
  obtain ⟨hi0, ⟨L, hr15, hroom⟩⟩ := hA.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hkc := hc.kc
  have hwf := envB (k := k) hpre hB 663
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 663) D0 st.data := by match_with using [D0] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 663
  have n1024 : lenAt st.data.dmem (fa m 336) = 1024 := len336 L.sv L.n336
  have h13 : (EB k m st 663).regs .r13 = BitVec.ofNat 64 1024 := by
    rw [show (EB k m st 663).regs .r13 = _ from L.r13, n1024]
  ok_split wC653_ok with k0 bx0 sp0 ww0 rg0 k1 bx1 dx1 si1 di1 sp1 l24 ww1 rg1
  refine walk_then hp wC653 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · exfalso
    have c : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((EB k m st 663).regs .r13) ((EB k m st 663).regs .r13))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [h13] at c
    exact absurd c (by decide)
  -- The call.
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32)]) :=
    frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp1).trans (eval_ptr rfl 24)
  have V := L.s280.1
  have V6 := L.s336.1
  have hle := V.le
  have hle6 := V6.le
  have hc0 : capAt st.data.dmem (fa m 280) ≠ 0 := by omega
  have hc6 : capAt st.data.dmem (fa m 336) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := V.own hc0
  obtain ⟨-, -, p3, p4, -, -⟩ := V6.own hc6
  have cap280 := V.capOk
  unfold NoWrap at o4 p4
  have hfr := newBlk_fr L.s280.2
  have hfr6 := newBlk_fr L.s336.2
  simp only [blkR, blkAt, ite_eq_right hc0] at hfr
  simp only [blkR, blkAt, ite_eq_right hc6] at hfr6
  have lw : (word st.data.dmem (fa m 296)).toNat = lenAt st.data.dmem (fa m 280) := by unfold lenAt; rw [fa_add]
  have hdi : st1.data.regs.get64 .rdi =
      ptrAt st.data.dmem (fa m 280) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (fa m 280)) := by
    refine (reg_of hm1 di1).trans ?_
    show BinOp.apply .add .W64 ((EB k m st 663).load 0 320 8)
      (BinOp.apply .shl .W64 ((EB k m st 663).load 0 328 8) (BitVec.ofNat 64 4)) = _
    rw [ld 288 320 rfl (by omega), ld 296 328 rfl (by omega), shl4 _ (by rw [lw]; omega), lw, addBB]
    unfold PushKit.ptrAt; rw [fa_add]
  have hsi : st1.data.regs.get64 .rsi = ptrAt st.data.dmem (fa m 336) :=
    (reg_of hm1 si1).trans ((ld 24 56 rfl (by omega)).trans L.w24)
  have hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 16384 := by
    refine (reg_of hm1 dx1).trans ?_
    show BinOp.apply .shl .W64 ((EB k m st 663).regs .r13) (BitVec.ofNat 64 4) = _
    rw [h13]; decide
  have S := sep280 (L.sep : VSepX _ _ _ _ _ _ _).1
  have a63 := S.1 (by simp only [blkR, blkAt, ite_eq_right hc6]; omega)
    (by simp only [blkR, blkAt, ite_eq_right hc0]; omega)
  simp only [blkR, blkAt, ite_eq_right hc0, ite_eq_right hc6] at a63
  unfold Apart at a63
  have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
  have hzn : (Memcpy.zone st1.data).toNat = (R0 m).toNat + 24 - 40 := by
    unfold Memcpy.zone
    rw [show rspOf st1.data = _ from hsp1, toNat_below (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  obtain ⟨zM, zN, -⟩ := win_kept hpre hk01 (b := Memcpy.zone st1.data) (n := 48) (by omega) (by omega)
  obtain ⟨zM0, -, -⟩ := win_kept hpre (Kept.refl _) (b := Memcpy.zone st1.data) (n := 48) (by omega) (by omega)
  have ed : Memcpy.dst st1.data =
      ptrAt st.data.dmem (fa m 280) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (fa m 280)) :=
    hdi
  have es : Memcpy.src st1.data = ptrAt st.data.dmem (fa m 336) := hsi
  have el : Memcpy.len st1.data = 16384 := by unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hdx]; rfl
  have edn : (ptrAt st.data.dmem (fa m 280) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (fa m 280))).toNat =
      (ptrAt st.data.dmem (fa m 280)).toNat + 16 * lenAt st.data.dmem (fa m 280) := toNat_add_ofNat _ _ (by omega)
  have dfr : ∀ t < 16384, m.dmem.get? (ptrAt st.data.dmem (fa m 280) +
      BitVec.ofNat 64 (16 * lenAt st.data.dmem (fa m 280)) + BitVec.ofNat 64 t) = none := fun t ht => by
    rw [add3]; exact hfr _ (by omega)
  have hPre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, zM, zN, ?_, ?_, ?_, hm1.df.trans (hB.df.trans hpre.df)⟩
    · rw [ed, el]; exact fun t ht => by rw [add3]; exact hk1 _ (o3 _ (by omega))
    · rw [ed, el]; unfold NoWrap; omega
    · rw [es, el]; exact fun t ht => hk1 _ (p3 _ (by omega))
    · rw [es, el]; unfold NoWrap; omega
    · rw [ed, es, el]; unfold Apart; omega
    · rw [ed, el]; exact apart_fresh dfr zM0 (by unfold NoWrap; omega) (by omega) (by omega)
    · rw [es, el]; exact apart_fresh (fun t ht => hfr6 t (by omega)) zM0 (by unfold NoWrap; omega) (by omega)
        (by omega)
    · rw [show rspOf st1.data = _ from hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf hpc1 hc.mc hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hby, -, hfm, hsav⟩ := hq
  rw [ed, es, el] at hby
  rw [ed, el] at hfm
  have T : T663 F K m i st.data.dmem st2.data.dmem 1024 := ⟨hi, hB.ko, L.mem, L.vp, L.s280,
    by have := hroom; rw [n1024] at this; exact this, by decide, L.s336, L.sep,
    (hf1.trans hfm).mono fun q hq => by
      rcases hq with hq | hq | hq
      · exact .inr (At653C.limX hpre hq)
      · exact .inl hq
      · refine .inr ?_
        have zn : NoWrap (Memcpy.zone st1.data) 40 := by unfold NoWrap; omega
        rw [inRange_iff zn, hzn] at hq
        omega,
    hk1.trans hsav.2.1⟩
  have kw : ∀ o, o + 8 ≤ 1376 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    T.kw hpre ho
  have H280 := (T.s280T hpre).2
  obtain ⟨N6, -, E336⟩ := T.s336T hpre
  have l3 : lenAt st2.data.dmem (fa m 336) = lenAt st.data.dmem (fa m 336) := lenAt_of_vecV E336
  have p336 : ptrAt st2.data.dmem (fa m 336) = ptrAt st.data.dmem (fa m 336) := by
    unfold PushKit.ptrAt; rw [fa_add]; exact kw (336 + 8) (by omega)
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_new hpre hB T.hf
    (fun q hq => by
      rcases hq with hq | ⟨a, b⟩
      · exact .inr (.inr (in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr L.s280.2) (T.dst_in hq)))
      · exact .inl ⟨a, by omega⟩)
    T.hk (hsav.2.2.trans hm1.df) (by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g])
    fun q _ => T.lv hpre q
  -- The copied elements.
  have dM2 : Mapped st2.data.dmem (ptrAt st.data.dmem (fa m 280) +
      BitVec.ofNat 64 (16 * lenAt st.data.dmem (fa m 280))) 16384 := fun t ht => by
    rw [add3]; exact T.hk _ (o3 (16 * lenAt st.data.dmem (fa m 280) + t) (by omega))
  have sM1 : Mapped st1.data.dmem (ptrAt st.data.dmem (fa m 336)) 16384 := fun t ht => hk1 _ (p3 _ (by omega))
  have hB6 : List.map ((fun t => word128 st2.data.dmem (ptrAt st.data.dmem (fa m 280) + BitVec.ofNat 64 (16 * t))) ∘
      fun x => lenAt st.data.dmem (fa m 280) + x) (List.range 1024) = vecV st.data.dmem (fa m 336) := by
    unfold vecV elV
    rw [n1024]
    refine List.map_congr_left fun t ht => ?_
    have := List.mem_range.mp ht
    show word128 st2.data.dmem (ptrAt st.data.dmem (fa m 280) +
      BitVec.ofNat 64 (16 * (lenAt st.data.dmem (fa m 280) + t))) = _
    have w : ∀ o, o + 8 ≤ 16 → word st2.data.dmem (ptrAt st.data.dmem (fa m 280) +
        BitVec.ofNat 64 (16 * (lenAt st.data.dmem (fa m 280) + t)) + BitVec.ofNat 64 o) =
        word st.data.dmem (ptrAt st.data.dmem (fa m 336) + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) := by
      intro o ho
      rw [add3, add3, show 16 * (lenAt st.data.dmem (fa m 280) + t) + o = 16 * lenAt st.data.dmem (fa m 280) +
        (16 * t + o) by omega, ← add3, word_of_bytesOf hby sM1 dM2 (o := 16 * t + o) (by omega)]
      exact hf1.word fun j hj hx => by
        have := lim_some hpre (by decide) hx
        rw [add3, hfr6 _ (by omega)] at this
        exact absurd this (by decide)
    unfold word128
    have w0 := w 0 (by omega)
    rw [BitVec.add_zero, BitVec.add_zero] at w0
    rw [w 8 (by omega), w0]
  have e280 : elV st2.data.dmem (ptrAt st2.data.dmem (fa m 280))
      (lenAt st2.data.dmem (fa m 280) + lenAt st2.data.dmem (fa m 336)) = sumsOf ((cSumsM F m).take (i + 1)) := by
    have hl : (vecV st.data.dmem (fa m 336)).length = 1024 := by simpa [vecV, elV] using n1024
    have z := L.z280
    rw [n1024] at z
    have hlow := elV_sameB (n := lenAt st.data.dmem (fa m 280)) fun u hu => T.low hpre u (by omega)
    unfold elV at hlow
    rw [H280.2.1, H280.2.2, l3, n1024, sumsOf_succ L.sv, hl, ← List.append_assoc, ← z, ← hB6]
    unfold elV
    rw [List.range_add, List.map_append, List.map_map, hlow]
    rfl
  refine ⟨hpc2, hB2, hi0, ⟨⟨(hsav.1 .rbp rfl).trans ((reg_all hm1 k1 (q := .rbp) (by simp)).trans L.lw.rbp),
    (hsav.1 .r12 rfl).trans ((reg_all hm1 k1 (q := .r12) (by simp)).trans L.lw.r12), ?_,
    (kw 40 (by omega)).trans L.lw.w40, (kw 56 (by omega)).trans L.lw.w56, (kw 64 (by omega)).trans L.lw.w64⟩,
    ?_, (hsav.1 .r13 rfl).trans ((reg_all hm1 k1 (q := .r13) (by simp)).trans (L.r13.trans (by rw [l3]))),
    (hsav.1 .r14 rfl).trans ((reg_all hm1 k1 (q := .r14) (by simp)).trans L.r14),
    (hsav.1 .r15 rfl).trans ((reg_all hm1 k1 (q := .r15) (by simp)).trans (hr15.trans (kw 336 (by omega)).symm)),
    (kw 16 (by omega)).trans L.w16,
    (kw 24 (by omega)).trans (L.w24.trans p336.symm), (T.mkw hpre).1, (T.vpT hpre).1, (T.s280T hpre).1,
    by rw [H280.2.2, capAt_move H280, l3]; exact hroom, e280, N6, T.sepT hpre, L.n336, L.sl⟩⟩
  · rw [kw 8 (by omega), kw 312 (by omega)]; exact L.lw.w8
  · refine (hsav.1 .rbx rfl).trans ((reg_of hm1 bx1).trans ?_)
    show (EB k m st 663).load 0 328 8 = _
    rw [ld 296 328 rfl (by omega), H280.2.2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, lw.symm, Nat.mod_eq_of_lt (BitVec.isLt _)]
end

end X86.Pilot.NodeAggChild
