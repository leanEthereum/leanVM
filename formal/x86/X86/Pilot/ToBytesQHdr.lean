module

public import X86.Pilot.ToBytesQKit2
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the height, the leaf width and the row width

`hdr`: from `A284`, three walks each appending a `u32` (`spec_extend`, `distinct` kept by `qdv_ext`): the height
(`w284`), the leaf width (`w290`), the row width (`w296`, the leaf width less the zeros, its conversion's trap
excluded since the zeros are at most the first path's leading zeros, `qzeros_width`); `w310` saves the zeros' bytes
and enters the leaves' loop (`A314 0`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The header.** -/
theorem hdr {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (p : Nat) (c q : BitVec 64) (st : MachineState) (hA : A284 k m p c q st) :
    Eventually (stepX) (A314 k m p c q 0) st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hph := hpre.phase p hA.lt
  have hht : heightOf m p ≤ 32 := hph.height
  have hwd : widthOf m p ≤ 64 := hph.width
  have hzw := qzeros_width hph.pos
  have htot := qtot hpre hA.lt
  have hL0 := qb266_len m p (phN m p)
  have hhW : (hW m p).toNat = heightOf m p := by
    simp only [hW, heightOf, path, pathAt, List.length_map, List.length_range]
  have hlW : (lW m p).toNat = widthOf m p := by
    simp only [lW, widthOf, path, pathAt, List.length_map, List.length_range]
  obtain ⟨tM, tN, tW, tV, tG⟩ := fsrc hwin (o := 32) (l := 4) (by decide) (by decide) (by decide)
  -- the height
  have hM := hA.mid
  obtain ⟨fM, fN, -⟩ := frameT hwin hM.cf.kept
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 290)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S284 st.data := by match_with using [S284] [hA.rsp, hA.r13, hA.r14] [hal]
  have l96 : E.load 0 96 8 = hW m p := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hM.cf.word_at (o := 96) (v := hW m p) (by simp [ws266, ws223, wsZ, wsQ])
  ok_split w284_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ww rg
  walk_open hp w284 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  have hdv1 := qdv_walk0 hwin hM hm1 hwf ww rfl rfl hA.dv
  have hb1 := qbytes32 hm1 hwf rfl (v := hW m p) (by rw [hhW]; omega) (by
    rw [a10]
    show UnOp.apply .trunc .W32 (E.load 0 96 8) = _
    rw [l96])
  rw [hhW] at hb1
  have hsp1 : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 a6).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = V G m := (reg_of hm1 a5).trans (eval_ptr rfl 120)
  refine Sd.extCallLv (src := fa m 32) (n := 4) hwin (WsOk.of_check rfl) hse hpc1 hM1 hsp1 hdi1
    ((reg_of hm1 a4).trans (eval_ptr rfl 32)) ((reg_of hm1 a3).trans ((eval_ptr rfl 36).trans (add_ofNat_add _ 32 4)))
    (by decide) tM tN tW tV tG (by omega_only [htot, hL0]) fun st2 hpc2 hsp2 hM2 hcs2 hP2 => ?_
  rw [hb1] at hM2
  have hdv2 := qdv_ext hwin hM1 hsp1 hdi1 hP2 hM2.vec (by rw [List.length_append, qu32_len]; omega) hdv1
  have r13 : st2.data.regs.get64 .r13 = fa m 32 := (hcs2 .r13 rfl).trans ((reg_of hm1 a7).trans (eval_ptr rfl 32))
  have r14 : st2.data.regs.get64 .r14 = fa m 120 := (hcs2 .r14 rfl).trans ((reg_of hm1 a8).trans (eval_ptr rfl 120))
  -- the leaf width
  obtain ⟨gM, gN, -⟩ := frameT hwin hM2.cf.kept
  let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 296)).toBitVec
  have hwf2 : E2.WF := by env_with [⟨gM, gN⟩] []
  have hm2 : Match E2 S290 st2.data := by match_with using [S290] [hsp2, r13, r14] [hal]
  have l200 : E2.load 0 200 8 = lW m p := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hM2.cf.word_at (o := 200) (v := lW m p) (by simp [ws266, ws223, wsZ, wsQ])
  ok_split w290_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ww2 rg2
  walk_open hp w290 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 ww2 rfl rfl rfl
  have hdv3 := qdv_walk0 hwin hM2 hm3 hwf2 ww2 rfl rfl hdv2
  have hb3 := qbytes32 hm3 hwf2 rfl (v := lW m p) (by rw [hlW]; omega) (by
    rw [b10]
    show UnOp.apply .trunc .W32 (E2.load 0 200 8) = _
    rw [l200])
  rw [hlW] at hb3
  have hsp3 : rspOf st3.data = B G m + BitVec.ofNat 64 8 := (reg_of hm3 b5).trans (eval_ptr rfl 8)
  have hdi3 : reg st3.data .rdi = V G m := (reg_of hm3 b4).trans (eval_ptr rfl 120)
  refine Sd.extCallLv (src := fa m 32) (n := 4) hwin (WsOk.of_check rfl) hse hpc3 hM3 hsp3 hdi3
    ((reg_of hm3 b3).trans (eval_ptr rfl 32)) ((reg_of hm3 b2).trans ((eval_ptr rfl 36).trans (add_ofNat_add _ 32 4)))
    (by decide) tM tN tW tV tG (by simp only [List.length_append, qu32_len]; omega_only [htot, hL0])
    fun st4 hpc4 hsp4 hM4 hcs4 hP4 => ?_
  rw [hb3] at hM4
  have hdv4 := qdv_ext hwin hM3 hsp3 hdi3 hP4 hM4.vec (by simp only [List.length_append, qu32_len]; omega) hdv3
  have r13' : st4.data.regs.get64 .r13 = fa m 32 := (hcs4 .r13 rfl).trans ((reg_of hm3 b6).trans (eval_ptr rfl 32))
  have r14' : st4.data.regs.get64 .r14 = fa m 120 :=
    (hcs4 .r14 rfl).trans ((reg_of hm3 b7).trans (eval_ptr rfl 120))
  have r15 : st4.data.regs.get64 .r15 = lW m p := (hcs4 .r15 rfl).trans ((reg_of hm3 b8).trans l200)
  -- the row width
  obtain ⟨hM4M, hM4N, -⟩ := frameT hwin hM4.cf.kept
  let E4 := Env.ofMachine st4.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 310)).toBitVec
  have hwf4 : E4.WF := by env_with [⟨hM4M, hM4N⟩] []
  have hm4 : Match E4 S296 st4.data := by match_with using [S296] [hsp4, r13', r14'] [hal]
  have l72 : E4.load 0 72 8 = BitVec.ofNat 64 (zerosOf m p) := by
    rw [load_eq (r := 0) rfl hM4M (by decide)]
    exact hM4.cf.word_at (o := 72) (v := BitVec.ofNat 64 (zerosOf m p)) (by simp [ws266])
  have hsub : BinOp.apply .sub .W64 (E4.regs .r15) (E4.load 0 72 8) =
      BitVec.ofNat 64 (widthOf m p - zerosOf m p) := by
    show BinOp.apply .sub .W64 (st4.data.regs.get64 .r15) (E4.load 0 72 8) = _
    rw [r15, l72, wN (lW m p), hlW, subN hzw]
  have hrow : (BitVec.ofNat 64 (widthOf m p - zerosOf m p)).toNat = widthOf m p - zerosOf m p := by
    rw [BitVec.toNat_ofNat]
    omega_only [hwd]
  have hcv := qcvtR_ok (E := E4) (s := .bin .sub .W64 (.reg .r15) (.load 0 72 8)) (r := .rbp) (by
    show (BinOp.apply .sub .W64 (E4.regs .r15) (E4.load 0 72 8)).toNat < _
    rw [hsub, hrow]
    omega_only [hwd])
  ok_split w296_ok with c1 c2 c3 c4 c5 c6 c7 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 ww3 rg3
  walk_open hp w296 hwf4 hpc4 hm4 [hsub] [hwd, hzw] as st5 hm5 hc5 hpc5
  · exfalso
    have h : (SBool.cmp .eq .W8 (cvtR (.bin .sub .W64 (.reg .r15) (.load 0 72 8)) .rbp) (.lit 1)).eval E4 = true :=
      hc5.1
    simp only [SBool.eval, Sym.eval] at h
    rw [hcv.1] at h
    exact absurd h (by decide)
  have hM5 := Mid.walk0 hwin hM4 hm5 hwf4 ww3 rfl rfl rfl
  have hdv5 := qdv_walk0 hwin hM4 hm5 hwf4 ww3 rfl rfl hdv4
  have hb5 := qbytes32 hm5 hwf4 rfl (v := BitVec.ofNat 64 (widthOf m p - zerosOf m p)) (by rw [hrow]; omega) (by
    rw [d10]
    show UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 ((cvtR (.bin .sub .W64 (.reg .r15) (.load 0 72 8)) .rbp).eval E4)
      (BitVec.ofNat 64 32)) = _
    rw [hcv.2]
    show UnOp.apply .trunc .W32 (BinOp.apply .sub .W64 (E4.regs .r15) (E4.load 0 72 8)) = _
    rw [hsub])
  rw [hrow] at hb5
  have hsp5 : rspOf st5.data = B G m + BitVec.ofNat 64 8 := (reg_of hm5 d6).trans (eval_ptr rfl 8)
  have hdi5 : reg st5.data .rdi = V G m := (reg_of hm5 d5).trans (eval_ptr rfl 120)
  refine Sd.extCallLv (src := fa m 32) (n := 4) hwin (WsOk.of_check rfl) hse hpc5 hM5 hsp5 hdi5
    ((reg_of hm5 d4).trans (eval_ptr rfl 32)) ((reg_of hm5 d3).trans ((eval_ptr rfl 36).trans (add_ofNat_add _ 32 4)))
    (by decide) tM tN tW tV tG (by simp only [List.length_append, qu32_len]; omega_only [htot, hL0])
    fun st6 hpc6 hsp6 hM6 hcs6 hP6 => ?_
  rw [hb5] at hM6
  have hdv6 := qdv_ext hwin hM5 hsp5 hdi5 hP6 hM6.vec (by simp only [List.length_append, qu32_len]; omega) hdv5
  have r13'' : st6.data.regs.get64 .r13 = fa m 32 := (hcs6 .r13 rfl).trans ((reg_of hm5 d7).trans (eval_ptr rfl 32))
  have r14'' : st6.data.regs.get64 .r14 = fa m 120 :=
    (hcs6 .r14 rfl).trans ((reg_of hm5 d8).trans (eval_ptr rfl 120))
  -- the leaves' loop
  have hM6' : Mid G (wsQ m p c q (dN m p) ++ [(192, BitVec.ofNat 64 (8 * dN m p)),
      (72, BitVec.ofNat 64 (zerosOf m p)), (88, BitVec.ofNat 64 (dN m p)), (80, q),
      (112, q + BitVec.ofNat 64 (8 * dN m p))]) m (b266 m p (phN m p) ++ u32le (heightOf m p) ++
      u32le (widthOf m p) ++ u32le (widthOf m p - zerosOf m p)) st6.data := by
    refine Mid.sub hM6 fun x hx => ?_
    simp only [ws266, ws223, wsZ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hx ⊢
    rcases hx with hx | hx | hx | hx | hx | hx <;> simp [hx]
  obtain ⟨hM6M, hM6N, -⟩ := frameT hwin hM6.cf.kept
  let E6 := Env.ofMachine st6.data [(B G m, 288)] (fun _ => 0) 0
  have hwf6 : E6.WF := by env_with [⟨hM6M, hM6N⟩] []
  have hm6 : Match E6 S310 st6.data := by match_with using [S310] [hsp6, r13'', r14''] [hal]
  have l72' : E6.load 0 72 8 = BitVec.ofNat 64 (zerosOf m p) := by
    rw [load_eq (r := 0) rfl hM6M (by decide)]
    exact hM6.cf.word_at (o := 72) (v := BitVec.ofNat 64 (zerosOf m p)) (by simp [ws266])
  have l80 : E6.load 0 80 8 = q := by
    rw [load_eq (r := 0) rfl hM6M (by decide)]
    exact hM6.cf.word_at (o := 80) (v := q) (by simp [ws266])
  ok_split w310_ok with e1 e2 e3 e4 e5 e6 e7 e8 ww4 rg4
  walk_open hp w310 hwf6 hpc6 hm6 [] [] as st7 hm7 hc7 hpc7
  have hM7 := Mid.walk0 hwin hM6' hm7 hwf6 ww4 rfl rfl rfl
  have hdv7 := qdv_walk0 hwin hM6 hm7 hwf6 ww4 rfl rfl hdv6
  have w104 : word st7.data.dmem (B G m + BitVec.ofNat 64 104) = BitVec.ofNat 64 (8 * zerosOf m p) := by
    rw [show B G m + BitVec.ofNat 64 104 = fa m 104 from rfl,
      hm7.word hwf6 (r := 0) (sz := 288) (by rw [rg4]; rfl) rfl (o := 104) (by decide), e8]
    show BinOp.apply .mul .W64 (E6.load 0 72 8) (BitVec.ofNat 64 8) = _
    rw [l72', mulN, Nat.mul_comm]
  have hb : b266 m p (phN m p) ++ u32le (heightOf m p) ++ u32le (widthOf m p) ++
      u32le (widthOf m p - zerosOf m p) = b314 m p 0 := by
    simp only [b314, hdrBytes, leafBytes, List.take_zero, List.flatMap_nil, List.append_nil, List.append_assoc]
  refine .done _ ⟨hpc7, hA.lt, qdN_pos hph.pos, (reg_of hm7 e5).trans (eval_ptr rfl 16),
    (reg_of hm7 e4).trans (l80.trans (by rw [Nat.mul_zero, BitVec.add_zero])), (reg_of hm7 e3).trans l72', ?_,
    hdv7⟩
  rw [← hb]
  refine Mid.sub (Mid.add hM7 w104) fun x hx => ?_
  simpa only [ws314, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hx

end

end

end X86.Pilot.ToBytes
