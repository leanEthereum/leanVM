module

public import X86.Pilot.NewCall0SSteps6
public import X86.Pilot.Finalize
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `Enc`'s counter and `finalize`

`s851`: the counter stored big endian at 136 (`bswap`) and 208 (`movbe`), its four bytes at 208 absorbed by the hasher
at 1216. `fin_call`: a call of `Hasher::finalize` on a hasher in the frame, its 32-byte output in the frame `k32` of
the hasher's input. `s858`: `Enc`'s digest at 2240.
-/

namespace X86.Pilot.NewCall0SSteps7

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W3 X86.Pilot.NewCall0SSteps5 X86.Pilot.NewCall0SSteps6
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- A frame walk's writes, missing the frame's words and the hints' header and above its return slot, are `StkY`. -/
theorem stk_wy (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hl : shLim lim = true)
    (hl8 : lim.all (fun q => decide (8 ≤ q.2.1)) = true) {q : BitVec 64} (h : WY m lim q) : StkY m q := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨r, hr, h1, h2⟩ := h
  have e8 := of_decide_eq_true (List.all_eq_true.mp hl8 r hr)
  simp only [shLim, Bool.and_eq_true] at hl
  have ha := List.all_eq_true.mp hl.1 r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at ha
  have hh := List.all_eq_true.mp hl.2 r hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  exact ⟨by omega, by omega, by omega, fun o ho => by have := ha.2 o ho; omega⟩

/-- **Absorbing the counter** (851 to 858): stored big endian at 136 and 208, its bytes at 208 absorbed. -/
theorem s851 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S851 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 858)).toBitVec
  ok_split w851_ok with kp bx dx si di sp r12 r13 r14 ra l152 l224 ww rg
  walk_open hp w851 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 152, 156), (0, 224, 228)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hX.sh.sb.cf.kept.trans hk1
  have hM := mapR hpre hkm
  have hsl : (sgOf m i l).length = 16 := by rw [← hX.ek.lf.sg]; exact bytesOf_length _ _ _
  have hct : st.data.regs.get64 .r13 = BitVec.ofNat 64 (ctS m i l) := hX.ct (by decide)
  have hctl : ctS m i l < 2 ^ 64 := by unfold ctS ctrN; exact BitVec.isLt _
  have b208 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 208) 4 = be32 (ctS m i l) := by
    rw [sp_r, bytes_wordN (by decide) (mapped_shift hM.1 (by decide)),
      match_wordN hm1 hwf (r := 0) (o := 224) (sz := 3392) (by rw [rg]; rfl) rfl (by decide) (by decide), l224]
    show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (st.data.regs.get64 .r13))) = _
    rw [hct, be32_swap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctl]
  have b136 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 136) 4 = be32 (ctS m i l) := by
    rw [sp_r, bytes_wordN (by decide) (mapped_shift hM.1 (by decide)),
      match_wordN hm1 hwf (r := 0) (o := 152) (sz := 3392) (by rw [rg]; rfl) rfl (by decide) (by decide), l152]
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (st.data.regs.get64 .r13)))) = _
    rw [hct, be32_bswap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctl]
  have hD : (SP m + BitVec.ofNat 64 208).toNat = (R m).toNat + 224 := by
    rw [sp_r, r_off hpre (by omega)]
  have ek1 : EK m i l st1.data :=
    ⟨⟨hX.ek.lf.lt, hX.ek.lf.ok, ws_walk hpre hX.ek.lf.ws hf1 (by simp [tblLim]),
      by rw [bytes_walk hpre hf1 (by decide)]; exact hX.ek.lf.sg⟩,
      ⟨by rw [bytes_walk hpre hf1 (by decide)]; exact hX.ek.kf.tr,
        by rw [bytes_walk hpre hf1 (by decide)]; exact hX.ek.kf.ly,
        by rw [bytes_walk hpre hf1 (by decide)]; exact hX.ek.kf.lf, ws_walk hpre hX.ek.kf.ws hf1 (by simp [tblLim])⟩,
      (reg_of hm1 r14).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_all hm1 kp (q := .r15) (by simp)).trans hX.ek.r15, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.ek.rbp,
      (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩
  refine upd_call (o := 1216) (a := SP m + BitVec.ofNat 64 208) (len := 4) hpre hP hX.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm)) (by rw [reg_of hm1 dx]; rfl)
    (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1 (by omega) ?_ ?_
    (hv_walk hpre hf1 hX.h1 (by decide)) hup hpc1 fun st2 hpc2 _ hsh hv2 hcs hf2 => .done _ ?_
  · unfold Apart
    rw [sp_r, r_off hpre (by omega), hD]
    omega
  · unfold Apart
    rw [hD, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hY : ∀ q, ((R m).toNat + 16 + 1216 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 + 1216 + 344 ∨
      (R m).toNat - 472 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) → Lo m q := fun q hq => by unfold Lo; omega
  refine ⟨hpc2, hsh, ek_lo hpre hf2 hY ek1 (hcs .r14 rfl) (hcs .r15 rfl) (hcs .rbp rfl) (hcs .r12 rfl)
    (hcs .rbx rfl), ?_, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, ?_⟩, ?_,
    fun _ => hv_off hpre hf2 (o := 2240) (by decide) (fun q hq => by omega)
      (hv_walk hpre hf1 (hX.h2 (by decide)) (by decide))⟩
  · rw [bytes_lo hpre hf2 hY (by decide), bytes_walk hpre hf1 (by decide)]
    exact hX.ad
  · rw [bytes_lo hpre hf2 hY (by decide)]
    exact b136
  · rw [bytes_lo hpre hf2 hY (by decide)]
    exact b208
  · rw [b208, (encI_take hsl).2.2.1] at hv2
    rw [(encI_take hsl).2.2.2]
    exact hv2

/-- **A call of `Hasher::finalize`** on the hasher at `SP m + o` with the output at `SP m + od`, both in the frame,
the output apart from the hints' header and the frame's words, from a machine at the call whose bytes are `st`'s but
the stack's. -/
theorem fin_call {k p' : Nat} {env : Env} (hpre : Pre m) (hP : PS m) {st st1 : MachineState} {hs : List Strm}
    (hsh : SH m i d0 hs st) {Y1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem Y1)
    (hY1 : ∀ q, Y1 q → StkY m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {o od : Nat} (ho : 120 ≤ o) (ho' : o + 360 ≤ 3392)
    (hod : 120 ≤ od) (hod' : od + 48 ≤ 3392) (hdis : o + 344 ≤ od ∨ od + 32 ≤ o)
    (hxo : ∀ o' ∈ xbO, 16 + od + 32 ≤ o' ∨ o' + 8 ≤ 16 + od)
    (hrsi : st1.data.regs.get64 .rsi = SP m + BitVec.ofNat 64 o)
    (hrdi : st1.data.regs.get64 .rdi = SP m + BitVec.ofNat 64 od) {inp : List UInt8}
    (hv : HVs st1.data.dmem (SP m + BitVec.ofNat 64 o) inp)
    (hspec : Spec (Labels.label HashTh.finL) Finalize.Pre Finalize.Post)
    (hpc1 : Stop.Ok env k st1 (.call HashTh.finL p')) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + p') → rspOf st2.data = SP m →
      SH m i d0 hs st2 → bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 od) 32 = k32 inp →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + od ≤ q.toNat ∧
        q.toNat < (R m).toNat + 16 + od + 32 ∨ (R m).toNat - 648 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      Eventually (stepX) Q st2) :
    Eventually (stepX) Q st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hS : (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + 16 + o := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hD : (SP m + BitVec.ofNat 64 od).toNat = (R m).toNat + 16 + od := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hF : (Finalize.F st1.data).toNat = (R m).toNat - 648 := by
    unfold Finalize.F
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hF' : Finalize.F st1.data = R m - BitVec.ofNat 64 648 := by
    apply BitVec.eq_of_toNat_eq
    rw [hF, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hkm : Kept m.dmem st1.data.dmem := hsh.sb.cf.kept.trans hk1
  have hself : Finalize.selfOf st1.data = SP m + BitVec.ofNat 64 o := hrsi
  have hout : Finalize.outOf st1.data = SP m + BitVec.ofNat 64 od := hrdi
  have hrc : BytesAt st1.data.dmem (tbl rcL) rcBytes := fun j hj => by
    have hj' : j < 192 := by rw [rcBytes_length] at hj; exact hj
    have hnw := hP.rcNw
    unfold NoWrap at hnw
    rw [hf1 _ fun hy => ?_]
    · exact rc_at hP hsh.sb j hj
    obtain ⟨y1, y2, -, -⟩ := hY1 _ hy
    obtain ⟨ds, b, hf, hs⟩ := find_size' rcImg
    refine hP.imgK (tbl rcL + BitVec.ofNat 64 j) ⟨rcL, ds, b, hf, by rw [hs]; exact inRange_self' hj' (by decide)⟩
      ⟨(Z m, stack + KS + 8), by simp only [List.mem_cons, true_or], ?_⟩
    rw [inRange_iff g4]
    omega
  have hn136 : Finalize.nOf st1.data < 136 := by
    unfold Finalize.nOf
    rw [hself, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.len; omega)]
    exact hv.len
  have hpre1 : Finalize.Pre st1.data := by
    refine ⟨hn136, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf1.trans (hsh.sb.cf.df.trans hpre.df), ?_, ?_, ?_, hrc,
      hP.rcNw, ?_⟩
    · rw [hself]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hself]
      unfold NoWrap
      omega
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hout]
      unfold NoWrap
      omega
    · rw [hsp1, hR8]
      omega
    · exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · unfold NoWrap
      omega
    · rw [hsp1, hR8]
      omega
    · rw [hself, hout]
      unfold Apart
      omega
    · rw [hself]
      unfold Apart
      omega
    · rw [hout]
      unfold Apart
      omega
    · exact rc_apart hpre hP (by omega) (by omega) (by decide)
  refine call_leaf hpc1 hspec hpre1 fun st2 hpc2 hsp2 hQ => ?_
  have hw := finalize_val (S := (updM zeroState [] inp).1) (bs := (updM zeroState [] inp).2)
    (by rw [hself]; exact hv) hQ
  obtain ⟨-, hf2, hsv⟩ := hQ
  rw [hout] at hw
  rw [hout, hF'] at hf2
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hfn : SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + od ≤ q.toNat ∧
      q.toNat < (R m).toNat + 16 + od + 32 ∨ (R m).toNat - 648 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :=
    hf2.mono fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff (by omega), hD] at hq
        exact .inl hq
      · rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
          BitVec.toNat_ofNat] at hq
        exact .inr (by omega)
  refine cont st2 hpc2 hsp (sh_stack hpre hsh (hf1.trans hfn) (fun q hq => ?_) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) hsp) (k32_bytes (part_ok hpre.kMap hpre.kNw (hkm.trans hsv.2.1) (by omega) (by omega)).1 hw)
    hsv.1 hfn
  rcases hq with hq | hq | hq
  · exact hY1 q hq
  · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
    have := hxo o' ho'
    omega
  · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
    have : 832 ≤ o' := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
    omega

/-- **`Enc`'s `finalize`** (858 to 861): the digest at 2240. -/
theorem s858 {k : Nat} (hp : Placed code k)
    (hfin : Spec (Labels.label HashTh.finL) Finalize.Pre Finalize.Post) : S858 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 861)).toBitVec
  ok_split w858_ok with kp bx si di sp r12 r14 ra ww rg
  walk_open hp w858 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hsl : (sgOf m i l).length = 16 := by rw [← hX.ek.lf.sg]; exact bytesOf_length _ _ _
  refine fin_call (o := 1216) (od := 2240) hpre hP hX.sh hf1 (fun q hq => stk_ret hpre hq) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ((reg_of hm1 si).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) (hv_walk hpre hf1 hX.h1 (by decide))
    hfin hpc1 fun st2 hpc2 _ hsh ho hcs hf2 => .done _ ⟨hpc2, hsh, ?_, ?_, ?_⟩
  · have hY : ∀ q, (WY m [(0, 8, 16)] q ∨ ((R m).toNat + 16 + 2240 ≤ q.toNat ∧
        q.toNat < (R m).toNat + 16 + 2240 + 32 ∨ (R m).toNat - 648 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8)) →
        Lo m q := fun q hq => lo_call (o := 2240) (by decide) hq
    exact ek_lo hpre (hf1.trans hf2) hY hX.ek
      (by rw [hcs .r14 rfl, reg_of hm1 r14]
          exact (eval_ptr rfl 224).trans ((sp_r m 208).symm.trans hX.ek.r14.symm))
      (by rw [hcs .r15 rfl]; exact reg_all hm1 kp (q := .r15) (by simp))
      (by rw [hcs .rbp rfl]; exact reg_all hm1 kp (q := .rbp) (by simp))
      (by rw [hcs .r12 rfl, reg_of hm1 r12]
          exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.ek.r12.symm))
      (by rw [hcs .rbx rfl, reg_of hm1 bx]
          exact (eval_ptr rfl 2256).trans ((sp_r m 2240).symm.trans hX.ek.rbx.symm))
  · rw [bytes_lo hpre (hf1.trans hf2) (fun q hq => lo_call (o := 2240) (by decide) hq) (by decide)]
    exact (hX.cb rfl).1
  · rw [(encI_take hsl).2.2.2] at ho
    exact ho

end

end X86.Pilot.NewCall0SSteps7
