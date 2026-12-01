module

public import X86.Pilot.NC39EKit2
public import X86.Pilot.NC39EVals

/-!
# `eq_sums`' fold block task: the reduction and `field::mul`

From the reduction's head (walk `e196`): `hi[h]`'s bounds check (`h < h1 ≤ hi.len`), both limbs reduced
(`F128Inv.redK`, `ReduceMap.red64`), then `field::mul(hi[h], row)` by its contract, to its return (`cstep`).
-/

namespace X86.Pilot.NC39ECall

open X86.Sym X86.Cfg X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39EKit
open X86.Pilot.NC39EWalks X86.Pilot.NC39EKit2 X86.Pilot.NC39EVals X86.Alloc X86.AllocModel
open X86.Pilot.F128Inv (redK redK_eval)

@[expose] public section

/-- `h1 ≤ hi.len`. -/
theorem h1_le (m : MachineData) (i : Nat) : h1 m i ≤ hiL m := by
  unfold h1 h1W hiL
  split
  · exact Nat.le_refl _
  · rename_i hn
    exact Nat.le_of_not_lt fun hl => hn (BitVec.lt_def.mpr hl)

variable [AllocModel] [XHostV]

/-- **The reduction and `field::mul`**: from the reduction's head to `field::mul`'s return. -/
theorem cstep {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} (st : MachineState)
    (hR : R196 k m b i h t p st) :
    Eventually (stepX) (fun st' => A244 k m b i h t p st' ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q) st := by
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
  refine walk_then hp e196 hwf ?_ hR.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_,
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
    refine CallFrame.step hcf1 hpc1 hmul hP (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
      hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
    have hf2 : SameOutside st.data.dmem st2.data.dmem (FrL m [(8, 16), (48, 96), (264, 272)]) :=
      fun q hq => by rw [hd2]; exact hf1 q hq
    have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2.1
    refine ⟨?_, live_frL hpre hf2 (by decide)⟩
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
