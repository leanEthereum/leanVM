module

public import X86.Pilot.ToBytesLBytes
public import X86.Pilot.ToBytesLExt
public import X86.Pilot.ToBytesWalksL1
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the nodes' last probe

`fin2`: from `A453`, `w453` compares node `bsLoop ...`'s key with `key ^^^ 1` (`bs_spec` over the strictly increasing
keys, `lstrict`): present, nothing is written; absent, `spec_extend` appends the sibling (`lb430_succ`) and `w462`
follows. Then the next node (`A430 (t + 1)`) or the level's end (`A466`, `lb430_end`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

theorem lstep40 (nb : BitVec 64) (t : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 40) (nb + BitVec.ofNat 64 (40 * t)) =
      nb + BitVec.ofNat 64 (40 * (t + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

section
variable [AllocModel] [XHost]

/-- **The nodes' last probe.** -/
theorem fin2 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (t : Nat) (st : MachineState)
    (hA : A453 k m p c q l nb t st) : Eventually (stepX)
    (fun st' => A430 k m p c q l nb (t + 1) st' ∨ A466 k m p c q l nb st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hnb := hA.nbuf
  have hbf := hnb.buf
  have hle := hnb.le
  have hnw := hbf.nw
  unfold NoWrap at hnw
  have ht := hA.ht
  have hlen0 : 0 < (nodesOf m p l).length := by omega
  obtain ⟨hbp, hfound, -⟩ := bs_spec (x := nAt m p l t ^^^ 1) (lstrict m p l) hlen0
  generalize hb : bsLoop (nAt m p l) (nAt m p l t ^^^ 1) 0 (nodesOf m p l).length = bp at hbp hfound
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 bp := hb ▸ hA.rdx
  obtain ⟨jM, jN, -⟩ := hbf.slot (o := 40 * bp) (l := 8) (by omega) (by decide)
  have a1 := hbf.apart (o := 40 * bp) (l := 8) (by omega) (by decide) fM0 (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (nb + BitVec.ofNat 64 (40 * bp), 8)] (fun _ => 0)
    (Host.addrOf (k + 462)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩] [a1]
  have hm : Match E S453 st.data := by
    match_with using [S453] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .rdx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hA.tr.r12, hrdx, mulN, addN, mulN, Env.base_eq (b := nb + BitVec.ofNat 64 (40 * bp)) (n := 8) rfl,
        BitVec.ofInt_ofNat, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
  have q0 : E.load 1 0 8 = BitVec.ofNat 64 (nAt m p l bp) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact (hnb.el _ hbp).key
  have hx : nAt m p l t ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow (lkey_lt hpre hA.lt l t) (by decide)
  have hy := lkey_lt hpre hA.lt l bp
  -- the probe: the neighbour's key present
  have heq : ∀ v, CmpOp.apply .eq .W64 (E.load 1 0 8) (st.data.regs.get64 .rax) = v →
      ((∃ i < (nodesOf m p l).length, nAt m p l i = nAt m p l t ^^^ 1) ↔ v = true) := by
    intro v hv
    rw [← hv, ceq, q0, hA.rax, lofNat_eq (by omega) (by omega), hfound]
  -- the loop's end
  have hend : ∀ v, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (nb + BitVec.ofNat 64 (40 * t)))
      (nb + BitVec.ofNat 64 (40 * (nodesOf m p l).length)) = v → (t + 1 = (nodesOf m p l).length ↔ v = true) := by
    intro v hv
    rw [← hv, ceq, lstep40, ptr_step_eq (by omega) (by omega) (by omega)]
    omega
  have hr15 := hA.tr.r15
  have hrbp := hA.tr.rbp
  ok_split w453_ok with a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  walk_open hp w453 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · -- present, the next node
    have hex := (heq true hc1.2.1).mpr rfl
    have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rbp))
      (st.data.regs.get64 .r15)) = true := hc1.1
    rw [Bool.not_eq_true', hrbp, hr15] at hl
    have hne : t + 1 ≠ (nodesOf m p l).length := fun e => absurd ((hend _ hl).mp e) (by decide)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hww : writesWithin w453.S0 [] = true := by simp only [writesWithin, a7, List.all_nil]
    have hb1 : b430 m p l (t + 1) = b430 m p l t := by
      rw [lb430_succ ht]
      simp only [hex, ↓reduceIte, List.append_nil]
    refine .done _ (.inl ⟨hpc1, hA.lt, hA.hl, by omega, (reg_of hm1 a4).trans (eval_ptr rfl 16),
      ⟨(reg_of hm1 a3).trans (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rbp) = _
        rw [hrbp, lstep40]), (keepR hm1 a1 (by simp)).trans hr15,
        (keepR hm1 a1 (by simp)).trans hA.tr.rbx, (keepR hm1 a1 (by simp)).trans hA.tr.r12⟩,
      ⟨(reg_of hm1 a5).trans (eval_ptr rfl 64), (reg_of hm1 a6).trans (eval_ptr rfl 120)⟩,
      by rw [hb1]; exact Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv, hd ▸ hnb, hA.apQ⟩)
  · -- present, the level's end
    have hex := (heq true hc1.2.1).mpr rfl
    have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rbp))
      (st.data.regs.get64 .r15)) = false := hc1.1
    rw [Bool.not_eq_false', hrbp, hr15] at hl
    have he1 := (hend _ hl).mpr rfl
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hww : writesWithin w453.S0 [] = true := by simp only [writesWithin, a7, List.all_nil]
    have hb1 : b351 m p (l + 1) = b430 m p l t := by
      rw [← lb430_end, ← he1, lb430_succ ht]
      simp only [hex, ↓reduceIte, List.append_nil]
    refine .done _ (.inr ⟨hpc1, hA.lt, hA.hl, (reg_of hm1 a4).trans (eval_ptr rfl 16),
      (keepR hm1 a1 (by simp)).trans hA.tr.r12,
      ⟨(reg_of hm1 a5).trans (eval_ptr rfl 64), (reg_of hm1 a6).trans (eval_ptr rfl 120)⟩,
      by rw [hb1]; exact Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv, hd ▸ hbf, hA.apQ⟩)
  · -- absent: `spec_extend` of the sibling
    have hnex : ¬∃ i < (nodesOf m p l).length, nAt m p l i = nAt m p l t ^^^ 1 := fun h =>
      absurd ((heq false hc1.1).mp h) (by decide)
    have hM1 := Mid.walk0 hwin hM hm1 hwf b10 rfl rfl rfl
    have hc1' := lfr hwin hm1 hwf b10 rfl rfl
    have hdv1 := hA.dv.lkeep hwin hc1'
    have hnb1 := hnb.lkeep hwin hc1'
    have hbf1 := hbf.lkeep hwin hc1'
    obtain ⟨tM, tN, tW, tV, tG⟩ := fsrc hwin (o := 32) (l := 32) (by decide) (by decide) (by decide)
    have hsib : bytesOf st1.data.dmem (fa m 32) 32 = ((nodesOf m p l).getD t (0, [])).2 := by
      rw [← hA.sib]
      refine bytesOf_congr (frR hm1 hwf b10 (r := 0) rfl rfl) fun i hi ⟨w, hw, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hE, hi])] at h2
      dsimp only at h2
      omega_only [h2, hi]
    have hb1 : b430 m p l t ++ ((nodesOf m p l).getD t (0, [])).2 = b430 m p l (t + 1) := by
      rw [lb430_succ ht]
      simp only [hnex, ↓reduceIte]
    have hsp1 : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 b6).trans (eval_ptr rfl 8)
    have hdi1 : reg st1.data .rdi = V G m := (reg_of hm1 b5).trans (eval_ptr rfl 120)
    have hlen := lb430_le hpre hA.lt hA.hl t
    have hdN : 0 < dN m p := by omega
    refine Sd.extCallLv (src := fa m 32) (n := 32) hwin (WsOk.of_check rfl) hse hpc1 hM1 hsp1 hdi1
      ((reg_of hm1 b4).trans (eval_ptr rfl 32))
      ((reg_of hm1 b3).trans ((eval_ptr rfl 64).trans (add_ofNat_add _ 32 32)))
      (by decide) tM tN tW tV tG (by omega) fun st2 hpc2 hsp2 hM2 hcs2 hPL => ?_
    rw [hsib, hb1] at hM2
    have hl2 : 0 < (b430 m p l (t + 1)).length := lb430_pos m p l (t + 1)
    have hk2 := hM2.cf.kept
    obtain ⟨gM, -, -⟩ := frameT hwin hk2
    have hdv2 := ldv_ext hwin hM1 hsp1 hdi1 hPL hM2.vec hl2 hdv1
    have hnb2 := lnb_ext hwin hM1 hsp1 hdi1 hPL hM2.vec hl2 hnb1 hdN
    have h13 : st2.data.regs.get64 .r13 = fa m 64 :=
      (hcs2 .r13 rfl).trans ((reg_of hm1 b7).trans (eval_ptr rfl 64))
    have h14 : st2.data.regs.get64 .r14 = fa m 120 :=
      (hcs2 .r14 rfl).trans ((reg_of hm1 b8).trans (eval_ptr rfl 120))
    have hbp2 : st2.data.regs.get64 .rbp = nb + BitVec.ofNat 64 (40 * t) :=
      (hcs2 .rbp rfl).trans ((keepR hm1 b1 (by simp)).trans hrbp)
    have h152 : st2.data.regs.get64 .r15 = nb + BitVec.ofNat 64 (40 * (nodesOf m p l).length) :=
      (hcs2 .r15 rfl).trans ((keepR hm1 b1 (by simp)).trans hr15)
    have hbx2 : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (nodesOf m p l).length :=
      (hcs2 .rbx rfl).trans ((keepR hm1 b1 (by simp)).trans hA.tr.rbx)
    have h122 : st2.data.regs.get64 .r12 = nb := (hcs2 .r12 rfl).trans ((keepR hm1 b1 (by simp)).trans hA.tr.r12)
    let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨gM, fN⟩] []
    have hm2 : Match E2 S462 st2.data := by match_with using [S462] [hsp2, h13, h14] [hal]
    ok_split w462_ok with c1 c2 c3 c4 c5 c6 c7
    have hww3 : writesWithin w462.S0 [] = true := by simp only [writesWithin, c6, List.all_nil]
    walk_open hp w462 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    · -- the next node
      have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st2.data.regs.get64 .rbp))
        (st2.data.regs.get64 .r15)) = true := hc3.1
      rw [Bool.not_eq_true', hbp2, h152] at hl
      have hne : t + 1 ≠ (nodesOf m p l).length := fun e => absurd ((hend _ hl).mp e) (by decide)
      have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 c6
      refine .done _ (.inl ⟨hpc3, hA.lt, hA.hl, by omega, (reg_of hm3 c3).trans (eval_ptr rfl 16),
        ⟨(reg_of hm3 c2).trans (by
          show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st2.data.regs.get64 .rbp) = _
          rw [hbp2, lstep40]), (keepR hm3 c1 (by simp)).trans h152,
          (keepR hm3 c1 (by simp)).trans hbx2, (keepR hm3 c1 (by simp)).trans h122⟩,
        ⟨(reg_of hm3 c4).trans (eval_ptr rfl 64), (reg_of hm3 c5).trans (eval_ptr rfl 120)⟩,
        Mid.walk0 hwin hM2 hm3 hwf2 hww3 rfl rfl rfl, hd3 ▸ hdv2, hd3 ▸ hnb2, hA.apQ⟩)
    · -- the level's end
      have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st2.data.regs.get64 .rbp))
        (st2.data.regs.get64 .r15)) = false := hc3.1
      rw [Bool.not_eq_false', hbp2, h152] at hl
      have he1 := (hend _ hl).mpr rfl
      have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 c6
      have hb2 : b351 m p (l + 1) = b430 m p l (t + 1) := by rw [← lb430_end, ← he1]
      refine .done _ (.inr ⟨hpc3, hA.lt, hA.hl, (reg_of hm3 c3).trans (eval_ptr rfl 16),
        (keepR hm3 c1 (by simp)).trans h122,
        ⟨(reg_of hm3 c4).trans (eval_ptr rfl 64), (reg_of hm3 c5).trans (eval_ptr rfl 120)⟩,
        by rw [hb2]; exact Mid.walk0 hwin hM2 hm3 hwf2 hww3 rfl rfl rfl, hd3 ▸ hdv2, hd3 ▸ hnb2.buf, hA.apQ⟩)

end

end

end X86.Pilot.ToBytes
