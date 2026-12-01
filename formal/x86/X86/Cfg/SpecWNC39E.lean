module

public import X86.Pilot.NC39E
public import X86.Cfg.SpecWNC39Kit
public import X86.Cfg.SpecWXTac
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWFieldMul

/-!
# `eq_sums`' fold block task, every step's writes confined: the terms

The pilot's `cstep`, `tstep`, `t160Ok` over `wstepX Alloc.Reg (NC39Iface.Wt m)`: the walks write the frame's words
(`wtG`), `field::mul` nothing.
-/

namespace X86.Pilot.NC39ECall

open X86.Sym X86.Cfg X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39EKit
open X86.Pilot.NC39EWalks X86.Pilot.NC39EKit2 X86.Pilot.NC39EVals X86.Alloc X86.AllocModel
open X86.Pilot.F128Inv (redK redK_eval)
open X86.Pilot.NC39Model

@[expose] public section

theorem e196_w : allWithin (run code jumps cutsE 196 S196) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **The reduction and `field::mul`**: from the reduction's head to `field::mul`'s return. -/
theorem cstepW {k : Nat} (hp : Placed code k) (hmul : SpecWX Alloc.Reg (Labels.label mulL) FieldMul.Pre FieldMul.Wt
      FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} (st : MachineState)
    (hR : R196 k m b i h t p st) : Eventually (wstepX Alloc.Reg (NC39Iface.Wt m)) (A244 k m b i h t p) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hH := hR.hc
  have hBk := hH.rw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  have hhL : h < hiL m := Nat.lt_of_lt_of_le hH.hlt (h1_le m i)
  have hRh := hpre.hC
  have hRi := hpre.hiC
  have hho : 16 * h + 16 ≤ 16 * hiL m := by omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmH : Mapped st.data.dmem (hP m) 24 := hRh.map.of_kept hB.cf.kept
  have hmI : Mapped st.data.dmem (hiP m + BitVec.ofNat 64 (16 * h)) 16 := (hRi.map.of_kept hB.cf.kept).shift hho
  have hnI : NoWrap (hiP m + BitVec.ofNat 64 (16 * h)) 16 := hRi.nw.shift hho (by decide)
  have aGH : Apart (G m) 336 (hP m) 24 := ro_apartG hpre hRh
  have aGI : Apart (G m) 336 (hiP m + BitVec.ofNat 64 (16 * h)) 16 :=
    (ro_apartG hpre hRi).part hnG hRi.nw hho (by decide) (by decide)
  have aHI : Apart (hP m) 24 (hiP m + BitVec.ofNat 64 (16 * h)) 16 :=
    hpre.hhi.part hRh.nw hRi.nw hho (by decide) (by decide)
  let E := Env.ofMachine st.data [(G m, 336), (hP m, 24), (hiP m + BitVec.ofNat 64 (16 * h), 16)] (fun _ => 0)
    (Host.addrOf (k + 244)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmH, hRh.nw⟩, ⟨hmI, hnI⟩, trivial⟩ (by simp [E, aGH, aGI, aHI])
  have hh64 : h < 2 ^ 64 := by have := (hiLW m).isLt; unfold hiL at hhL; omega
  have hw248 : E.load 0 248 8 = BitVec.ofNat 64 h := by
    rw [load_eq (r := 0) rfl hmG (by decide)]; exact hR.sv.w248
  have hw176 : E.load 0 176 8 = hP m := by
    rw [load_eq (r := 0) rfl hmG (by decide)]; exact hH.rw.w176
  have hw16 : E.load 0 16 8 = p := by
    rw [load_eq (r := 0) rfl hmG (by decide)]; exact hBk.acc.ptr
  have hhp : E.load 1 8 8 = hiP m := by
    rw [load_eq (r := 1) rfl hmH (by decide), ro_word hpre hb hB.frame hRh (by decide)]; rfl
  have hhl : E.load 1 16 8 = hiLW m := by
    rw [load_eq (r := 1) rfl hmH (by decide), ro_word hpre hb hB.frame hRh (by decide)]; rfl
  have hm : Match E S196 st.data := by
    have h0 : Match E (init [336, 24, 16] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hBk.rg.r12.trans (eval_ptr rfl 264).symm,
        hBk.rg.r13.trans (eval_ptr rfl 80).symm, hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := hP m) (n := 24) rfl]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hw176
    · rw [Env.base_eq (b := hiP m + BitVec.ofNat 64 (16 * h)) (n := 16) rfl]
      show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (E.load 0 248 8) (BitVec.ofNat 64 4)) = _
      rw [hhp, hw248, shl4, add_eq, ofNat_toNat_lt hh64]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
  have hi0 : E.load 2 0 8 = word m.dmem (hiP m + BitVec.ofNat 64 (16 * h)) := by
    rw [load_eq (r := 2) rfl hmI (by decide), BitVec.add_zero, ro_word hpre hb hB.frame hRi (by omega)]
  have hi1 : E.load 2 8 8 = word m.dmem (hiP m + BitVec.ofNat 64 (16 * h + 8)) := by
    rw [load_eq (r := 2) rfl hmI (by decide), add_off, ro_word hpre hb hB.frame hRi (by omega)]
  ok_split e196_reg with hdi hsi hcx hdx hbp h14 h15 hkp hsp h12 h13
  ok_split e196_mem with hra hww hrg
  refine walk_thenWX hp e196 hwf ?_
    (allWithin_box e196 e196_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hR.pc hm ⟨fun _ ⟨_, hc, _⟩ =>
        ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · simp only [AllOf, Stop.RetOk, E, Env.ofMachine_ret, and_self]
  · exfalso
    have h1 : (SBool.not (SBool.cmp .ult .W64 (.load 0 248 8) (.load 1 16 8))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hw248, hhl, Bool.not_eq_true'] at h1
    have h2 : ¬(BitVec.ofNat 64 h < hiLW m) := fun hl => by
      rw [BitVec.ult_eq_decide] at h1
      simp only [decide_eq_false_iff_not] at h1
      exact h1 hl
    apply h2
    rw [BitVec.lt_def, ofNat_toNat_lt hh64]
    exact hhL
  · have hf1 : SameOutside st.data.dmem st1.data.dmem (FrL m [(8, 16), (48, 96), (264, 272)]) :=
      frL_walk hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hBk.ge hBk.lt hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 hsp).trans (eval_ptr rfl 8)
    have hr12 : st1.data.regs.get64 .r12 = G m + BitVec.ofNat 64 264 := (reg_of hm1 h12).trans (eval_ptr rfl 264)
    have hr13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 80 := (reg_of hm1 h13).trans (eval_ptr rfl 80)
    have hkm1 : Kept m.dmem st1.data.dmem := hB.cf.kept.trans hk1
    have hP : FieldMul.Pre st1.data := by
      refine ⟨hpre.tC.map.of_kept hkm1, hpre.tC.nw, hpre.tAl, ?_, ?_, ?_⟩
      · rw [hsp1]; exact (hmG.shift (by decide)).of_kept hk1
      · rw [hsp1]; exact hnG.shift (by decide) (by decide)
      · rw [hsp1]; exact (ro_apartG hpre hpre.tC).symm.part hpre.tC.nw hnG (by decide) (by decide) (by decide)
    have htbl : word128 st1.data.dmem FieldMul.tableAddr = word128 m.dmem FieldMul.tableAddr := by
      unfold word128
      rw [ro_word hpre hb hB1.frame hpre.tC (o := 8) (by decide), ro_word0 hpre hb hB1.frame hpre.tC (by decide)]
    have hEa : E.regs .rax = uw m h t (cnt m h t) 1 0 := hR.rax
    have hE8 : E.regs .r8 = uw m h t (cnt m h t) 1 1 := hR.r8
    have hEd : E.regs .rdx = uw m h t (cnt m h t) 0 0 := hR.rdx
    have hE9 : E.regs .r9 = uw m h t (cnt m h t) 0 1 := hR.r9
    have hprod : FieldMul.prod st1.data = prod m h t := by
      unfold FieldMul.prod FieldMul.a FieldMul.b prod hiV rowV
      simp only [reg]
      rw [htbl, reg_of hm1 hsi, reg_of hm1 hdi, reg_of hm1 hcx, reg_of hm1 hdx, redK_eval, redK_eval]
      show mulF128 _ (pair (E.load 2 8 8) (E.load 2 0 8)) (pair (ReduceMap.red64 (E.regs .rax) (E.regs .r8))
        (ReduceMap.red64 (E.regs .rdx) (E.regs .r9))) = _
      rw [hi0, hi1, hEa, hE8, hEd, hE9]
      unfold word128
      rw [add_off]
    have hcf1 := hB1.cf
    refine CallFrame.stepWX hcf1 hpc1 hmul hP
      (fun _ h => h.elim) (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
      hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
    have hf2 : SameOutside st.data.dmem st2.data.dmem (FrL m [(8, 16), (48, 96), (264, 272)]) :=
      fun q hq => by rw [hd2]; exact hf1 q hq
    have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2.1
    have hrg2 : Rg m st2.data := ⟨rsp_back hsp1 hsp2, (hcs2 .r12 rfl).trans hr12, (hcs2 .r13 rfl).trans hr13⟩
    have ht64 : t < 2 ^ 64 := by
      have := hR.t2
      have := (nW m).isLt
      unfold nz nA at *
      omega
    refine ⟨hpc2, hc_keepF hpre hH hf2 (by decide) (by decide) (by decide) (by decide)
        (hsv2.2.2.trans hm1.df) hk2 hrg2, sv_keepF hpre hR.sv hf2 (by decide),
      (fwd_keepF hpre hf2 (by decide) (by decide)).trans hR.w216, hR.t2, hR.hit, ?_, ?_, ?_, ?_, ?_, ?_,
      vt_keepF hpre hBk.acc.blk hR.vals hf2 (by decide)⟩
    · rw [hcs2 .rbx rfl, reg_all hm1 hkp (q := .rbx) (by simp)]; exact hR.rbx
    · rw [hcs2 .rbp rfl, reg_of hm1 hbp]; exact hw248
    · rw [hcs2 .r14 rfl, reg_of hm1 h14]; exact hw176
    · rw [hcs2 .r15 rfl, reg_of hm1 h15]
      show BinOp.apply .add .W64 (E.load 0 16 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r15)
        (BitVec.ofNat 64 4)) = _
      rw [hw16, hR.r15, shl4, add_eq, ofNat_toNat_lt ht64]
    · exact hax.trans (by rw [hprod])
    · exact hdx2.trans (by rw [hprod])
  · exfalso
    have h : ReduceMap.flagC.eval E = false := hc.1
    rw [ReduceMap.flag_set] at h
    exact absurd h (by decide)

end

end X86.Pilot.NC39ECall

namespace X86.Pilot.NC39ETurn

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39EKit
open X86.Pilot.NC39EWalks X86.Pilot.NC39EKit2 X86.Pilot.NC39EVals X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem e160_w : allWithin (run code jumps cutsE 160 S160E) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **A term's turn**: the next term's, or the reduction's head past the last. -/
theorem tstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i h t j : Nat} {p : BitVec 64}
    (st : MachineState) (hT : T160 k m b i h t j p st) :
    Eventually (wstepX Alloc.Reg (NC39Iface.Wt m)) (fun st' => T160 k m b i h t (j + 1) p st' ∨ R196 k m b i h t p st')
        st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hH := hT.hc
  have hBk := hH.rw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  have ht2 := hT.t2
  have hj2 := hT.j2
  have hit := hT.hit
  have htL : t < colL m := Nat.lt_of_lt_of_le ht2 (Nat.min_le_left _ _)
  have hjL : j < loL m := Nat.lt_of_lt_of_le hj2 (Nat.min_le_left _ _)
  have hjC : z0 m h + j < clt m t := by
    have := Nat.lt_of_lt_of_le hj2 (Nat.min_le_right _ _)
    omega
  have hcnt : cnt m h t < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (word m.dmem (lP m + BitVec.ofNat 64 16)).isLt
  have hcP : 0 < clt m t := by omega
  have hRc := hpre.colsC t htL hcP
  have hRl := hpre.loC
  have hlo : 16 * j + 16 ≤ 16 * loL m := by omega
  have hco : 8 * (z0 m h + j) + 8 ≤ 8 * clt m t := by omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmL : Mapped st.data.dmem (loP m + BitVec.ofNat 64 (16 * j)) 16 := (hRl.map.of_kept hB.cf.kept).shift hlo
  have hnL : NoWrap (loP m + BitVec.ofNat 64 (16 * j)) 16 := hRl.nw.shift hlo (by decide)
  have hmC : Mapped st.data.dmem (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 :=
    (hRc.map.of_kept hB.cf.kept).shift hco
  have hnC : NoWrap (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 := hRc.nw.shift hco (by decide)
  have aGL : Apart (G m) 336 (loP m + BitVec.ofNat 64 (16 * j)) 16 :=
    (ro_apartG hpre hRl).part hnG hRl.nw hlo (by decide) (by decide)
  have aGC : Apart (G m) 336 (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 :=
    (ro_apartG hpre hRc).part hnG hRc.nw hco (by decide) (by decide)
  have aLC : Apart (loP m + BitVec.ofNat 64 (16 * j)) 16 (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 :=
    (hpre.loc t htL hcP).shift hRl.nw hRc.nw hlo hco (by decide) (by decide)
  let E := Env.ofMachine st.data [(G m, 336), (loP m + BitVec.ofNat 64 (16 * j), 16),
    (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j)), 8)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmL, hnL⟩, ⟨hmC, hnC⟩, trivial⟩ (by simp [E, aGL, aGC, aLC])
  have hj64 : j < 2 ^ 64 := by omega
  have hm : Match E S160E st.data := by
    have h0 : Match E (init [336, 16, 8] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hBk.rg.r12.trans (eval_ptr rfl 264).symm,
        hBk.rg.r13.trans (eval_ptr rfl 80).symm, hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := loP m + BitVec.ofNat 64 (16 * j)) (n := 16) rfl]
      show BinOp.apply .add .W64 (E.load 0 256 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 4)) = _
      rw [load_eq (r := 0) rfl hmG (by decide), hT.r10, shl4, add_eq, ofNat_toNat_lt hj64]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact congrArg (· + _) hT.w256
    · rw [Env.base_eq (b := cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) (n := 8) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 8)) = _
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      rw [hT.rdi, hT.r10, add_eq]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [colA]
      rfl
  have hlo0 : (Sym.load 1 0 8).eval E = loW m j 0 := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hmL (by decide), add_off, ro_word hpre hb hB.frame hRl (by omega)]
    rfl
  have hlo1 : (Sym.load 1 8 8).eval E = loW m j 1 := by
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hmL (by decide), add_off, ro_word hpre hb hB.frame hRl (by omega)]
    rfl
  have hcw : (Sym.load 2 0 8).eval E = cwd m t (z0 m h + j) := by
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl hmC (by decide), BitVec.add_zero, ro_word hpre hb hB.frame hRc hco]
    rfl
  ok_split e160_reg with hrax hrdx hr8 hr9 hr10 hkp hsp h12 h13
  ok_split e160_mem with hww hrg
  have after : ∀ st1 : MachineState, Match E e160.S0 st1.data → After k m b i h t j p st1 := by
    intro st1 hm1
    have hf : SameOutside st.data.dmem st1.data.dmem (FrL m [(48, 64), (80, 96), (264, 280)]) :=
      frL_walk hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hrg1 : Rg m st1.data := ⟨(reg_of hm1 hsp).trans (eval_ptr rfl 16), (reg_of hm1 h12).trans (eval_ptr rfl 264),
      (reg_of hm1 h13).trans (eval_ptr rfl 80)⟩
    have kq : ∀ q ∈ [Reg64.rbx, .rcx, .rdi, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 hkp hq
    refine ⟨hc_keepF hpre hH hf (by decide) (by decide) (by decide) (by decide) hm1.df hk1 hrg1,
      sv_keepF hpre hT.sv hf (by decide), (fwd_keepF hpre hf (by decide) (by decide)).trans hT.w216,
      (fwd_keepF hpre hf (by decide) (by decide)).trans hT.w256, (kq .rdi (by simp)).trans hT.rdi,
      (kq .rcx (by simp)).trans hT.rcx, ?_, (kq .r15 (by simp)).trans hT.r15, (kq .rbx (by simp)).trans hT.rbx,
      ?_, ?_, ?_, ?_, vt_keepF hpre hBk.acc.blk hT.vals hf (by decide)⟩
    · rw [reg_of hm1 hr10]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 1) = _
      rw [hT.r10, add_eq, ← BitVec.ofNat_add]
    · rw [reg_of hm1 hrdx, uw_succ, ← hT.rdx, ← hlo0, ← hcw]
      show st.data.regs.get64 .rdx ^^^ _ = _
      rw [clS_lane0]
      rfl
    · rw [reg_of hm1 hr9, uw_succ, ← hT.r9, ← hlo0, ← hcw]
      show st.data.regs.get64 .r9 ^^^ _ = _
      rw [clS_lane1]
      rfl
    · rw [reg_of hm1 hrax, uw_succ, ← hT.rax, ← hlo1, ← hcw]
      show st.data.regs.get64 .rax ^^^ _ = _
      rw [clS_lane0]
      rfl
    · rw [reg_of hm1 hr8, uw_succ, ← hT.r8, ← hlo1, ← hcw]
      show st.data.regs.get64 .r8 ^^^ _ = _
      rw [clS_lane1]
      rfl
  have hex : exitC.eval E = !decide (j + 1 = cnt m h t) := exitC_eval hT.r10 hT.rcx (by omega) hcnt
  refine walk_thenWX hp e160 hwf (by walk_ret)
    (allWithin_box e160 e160_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hT.pc hm ⟨fun st1 ⟨hm1, hc,
        hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have h1 : exitC.eval E = true := hc.1
    rw [hex] at h1
    have hne : j + 1 ≠ cnt m h t := by simpa using h1
    have hA := after st1 hm1
    exact ⟨hpc1, hA.hc, hA.sv, hA.w216, hA.w256, ht2, hit, by omega, hA.rdi, hA.rcx, hA.r10, hA.r15, hA.rbx,
      hA.rdx, hA.r9, hA.rax, hA.r8, hA.vals⟩
  · have h1 : exitC.eval E = false := hc.1
    rw [hex] at h1
    have he : j + 1 = cnt m h t := by simpa using h1
    have hA := after st1 hm1
    refine ⟨hpc1, hA.hc, hA.sv, hA.w216, ht2, hit, hA.r15, hA.rbx, ?_, ?_, ?_, ?_, hA.vals⟩
    · rw [← he]; exact hA.rdx
    · rw [← he]; exact hA.r9
    · rw [← he]; exact hA.rax
    · rw [← he]; exact hA.r8
  · exfalso
    have h : flagB.eval E = false := hc.2.1
    rw [flagB_set] at h
    exact absurd h (by decide)
  · exfalso
    have h : flagB.eval E = false := hc.2.1
    rw [flagB_set] at h
    exact absurd h (by decide)

end

end X86.Pilot.NC39ETurn

namespace X86.Pilot.NC39E

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model
open X86.Pilot.NC39Model

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The term loop's step**: the next term, or `field::mul`'s return past the last. -/
theorem t160OkW {k : Nat} (hp : Placed code k) (hmul : SpecWX Alloc.Reg (Labels.label mulL) FieldMul.Pre FieldMul.Wt
      FieldMul.Post) :
    NC39Iface.T160OkW k := fun _ hpre _ _ _ _ _ _ st hT =>
  Eventually.bindWX (NC39ETurn.tstepW hp hpre st hT) fun _ h1 => h1.elim (fun hT' => .done _ (.inl hT')) fun hR =>
    Eventually.monoWX (NC39ECall.cstepW hp hmul hpre _ hR) fun _ hA => .inr hA

end

end X86.Pilot.NC39E
