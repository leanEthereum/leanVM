module

public import X86.Pilot.NewCall0SKit10
public import X86.Pilot.NewCall0SSteps13
public import X86.Pilot.NewCall0SSteps15
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a layer tree's siblings pushed

Given `Hints::push` on the streams with liveness (`STHLv.PH 328`, from a nonempty registry): `s1109`, the children at
320 copied to the fresh block, the vector `[block, 2, 2]` at 2240, pushed as stream `siblings`'s entry (`ph_callS`).
-/

namespace X86.Pilot.NewCall0SSteps16

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit8 X86.Pilot.NewCall0SKit9 X86.Pilot.NewCall0SKit10 X86.Pilot.NewCall0SBytes
  X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps12 X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0W4

@[expose] public section

/-- Two 16-byte children's words as the push's entry. -/
theorem kids_es2 {d d' : DataMem} {a p : BitVec 64} {ch : List UInt8 × List UInt8} (hl : ch.1.length = 16)
    (hM : Mapped d a 32) (hch : bytesOf d a 32 = ch.1 ++ ch.2)
    (h0 : word d' (p + BitVec.ofNat 64 0) = word d a)
    (h8 : word d' (p + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8))
    (h16 : word d' (p + BitVec.ofNat 64 16) = word d (a + BitVec.ofNat 64 16))
    (h24 : word d' (p + BitVec.ofNat 64 24) = word d (a + BitVec.ofNat 64 24)) :
    [word128 d' (p + BitVec.ofNat 64 0), word128 d' (p + BitVec.ofNat 64 16)] = [v16 ch.1, v16 ch.2] := by
  rw [bytes32 hM] at hch
  obtain ⟨e1, e2⟩ := List.append_inj hch.symm (by rw [hl]; simp [lo8])
  have a8 : p + BitVec.ofNat 64 0 + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a24 : p + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e1, e2, v16_lo8, v16_lo8, word128, word128, a8, a24, h0, h8, h16, h24]

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A layer tree's siblings' push** (1109 to 1123). -/
theorem s1109 {k : Nat} (hp : Placed code k) (hph : 0 < size → STHLv.PH 328) : S1109 k := by
  intro m hpre hP i d0 ⟨l, z⟩ st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hl3 : l < 3 := hX.tz.tk.lf.lt
  have hz1 : 1 ≤ z := hX.tz.lo
  have hzl : z ≤ hL l := hX.tz.hi
  have hz10 := hL_le l
  obtain ⟨hp0, fb⟩ := hX.blk
  have hmR0 : Mapped d0 (R m) 3392 :=
    (part_ok (z_d0 hpre hX.sh.sb) hpre.kNw (Kept.refl _) (b := R m) (n := 3392) (by omega) (by omega)).1
  have aRB : Apart (R m) 3392 (st.data.regs.get64 .rax) 32 := by
    have := apart_fresh fb.pos (by decide) fb.nw fb.fresh hmR0
    unfold Apart at this ⊢
    omega
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rax, 32)] (fun _ => 0)
    (Host.addrOf (k + 1123)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨fb.map, fb.nw⟩, trivial⟩ (List.pairwise_pair.mpr aRB)
  have hal : (Sym.reg .rax).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [Env.base_eq (b := st.data.regs.get64 .rax) (n := 32) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  have hm : Match E S1109 st.data := by
    have h0 : Match E (init [3392, 32] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      hal
  obtain ⟨N, hN, hN0, hNl⟩ : ∃ N, st.data.regs.get64 .rax = BitVec.ofNat 64 N ∧ N ≠ 0 ∧ N < 2 ^ 64 :=
    ⟨(st.data.regs.get64 .rax).toNat, by simp, fun h => hp0 (BitVec.eq_of_toNat_eq (by simp [h])), BitVec.isLt _⟩
  ok_split w1109_ok with cs0 kp0 sp0 mem0 rg0 cs1 kp cx dx si di sp ra l72 l64 l56 b24 b16 b8 b0 ww rg
  walk_open hp w1109 hwf hX.pc hm [hN] [hN0, hNl] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem fun q =>
      WY m ([(0, 8, 16), (0, 2256, 2280), (1, 0, 32)].filter fun p => p.1 == 0) q ∨
        InRange (st.data.regs.get64 .rax) 32 q :=
    fr2 hm1 hwf ww (by decide) fb.nw
  let stv : MachineState := { st with data := { st.data with dmem := st1.data.dmem } }
  obtain ⟨hshv, hbv, hsepv, -⟩ := sh_blk (st' := stv) hpre hX.sh ⟨hp0, fb⟩ hX.sep hf (fun q hq => by
    rcases hq with hq | hq
    · exact .inl (stk_wy hpre (by decide) (by decide) hq)
    · exact .inr hq) (hm1.kept hwf) rfl hX.sh.sb.rsp
  have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w1109.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
  have Wb : ∀ o, o + 8 ≤ 32 →
      word st1.data.dmem (st.data.regs.get64 .rax + BitVec.ofNat 64 o) = (loadSym w1109.S1.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (o := o) (sz := 32) (by rw [rg]; rfl) rfl ho
  have L0 : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have w56 := W 2256 (by decide)
  have w64 := W 2264 (by decide)
  have w72 := W 2272 (by decide)
  rw [l56] at w56
  rw [l64] at w64
  rw [l72] at w72
  have wb0 := Wb 0 (by decide)
  have wb8 := Wb 8 (by decide)
  have wb16 := Wb 16 (by decide)
  have wb24 := Wb 24 (by decide)
  rw [b0] at wb0
  rw [b8] at wb8
  rw [b16] at wb16
  rw [b24] at wb24
  have e2240 : ∀ o, SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (2256 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e320 : ∀ o, SP m + BitVec.ofNat 64 320 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (336 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hv0 : Mapped d0 (SP m + BitVec.ofNat 64 2240) 24 := by
    rw [sp_r]
    exact mapped_shift hmR0 (by decide)
  have hV := vat2 hbv hv0 (by rw [sp_r]; exact w56) (by rw [e2240]; exact w64) (by rw [e2240]; exact w72)
  have hcap : capAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = 2 := by unfold capAt; rw [sp_r, w56]; rfl
  have hptr : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = st.data.regs.get64 .rax := by
    unfold ptrAt; rw [e2240]; exact w64
  have hD : DSep st1.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 2240) (hsT m i l (z - 1)) :=
    fun x hx hne _ => by
      rw [hptr, hcap]
      exact hsepv x hx hne
  have hM320 : Mapped st.data.dmem (SP m + BitVec.ofNat 64 320) 32 := by
    rw [sp_r]
    exact mapped_shift hmR (by decide)
  have hlen := tkids_len (d := m.dmem) (T := sT m i) (l := l) (z := z - 1)
    (tcur_length m.dmem (sT m i) l (lf := lfB m i l) (thB_len _) (z - 1))
  have hes := kids_es2 (d' := st1.data.dmem) (ch := tch m i l z) hlen.1 hM320 hX.ch
    (p := st.data.regs.get64 .rax) (wb0.trans ((L0 336 (by decide)).trans (by rw [sp_r])))
    (wb8.trans ((L0 344 (by decide)).trans (by rw [e320])))
    (wb16.trans ((L0 352 (by decide)).trans (by rw [e320])))
    (wb24.trans ((L0 360 (by decide)).trans (by rw [e320])))
  rw [hes] at hV
  have hlab := hP.lab 3 (by simp)
  refine ph_callS (hph hP.sz) hpre hP hshv (fit_sib m i hl3 (by omega)) (by decide) (by decide) hV hD
    (st1 := st1) (fun _ _ => rfl) (Kept.refl _) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS3
    (nameS 3 "siblings" (by simp) hP.img) (by decide +kernel) (by decide) (by decide) hlab
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx)
    ((reg_of hm1 cx).trans hX.tz.tk.rbx) hpc1 fun st2 hpc2 hsh2 hcs hfk _ _ => .done _ ?_
  have eN : hsT m i l z = hPush (hsT m i l (z - 1)) (nm "siblings") [v16 (tch m i l z).1, v16 (tch m i l z).2] := by
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    simp only [hsT, tch, Nat.add_sub_cancel]
    rw [hsSib_succ]
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 2256, 2280), (0, 112, 136)]) :=
    (hf.trans (fks_wz hpre hfk)).mono fun q hq => by
      rcases hq with (hq | hq) | hq
      · exact wz_of_wy (by decide) hq
      · rw [inRange_iff fb.nw] at hq
        unfold Apart at aRB
        exact .inr (by omega)
      · rcases hq with hq | hq
        · exact wz_of_wy (by decide) hq
        · exact .inr hq
  have R : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs q hq).trans (reg_cs hm1 cs1 hq)
  refine ⟨hpc2, by rw [eN]; exact hsh2, ⟨⟨lf_wz hpre hfA hX.tz.tk.lf (by decide) (by decide),
    kf_wz hpre hfA hX.tz.tk.kf (by decide) (by decide) (by decide), hX.tz.tk.cw,
    ws_wz hpre hfA hX.tz.tk.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    (R .r13 rfl).trans hX.tz.tk.r13, (R .rbp rfl).trans hX.tz.tk.rbp, (R .r14 rfl).trans hX.tz.tk.r14,
    (R .rbx rfl).trans hX.tz.tk.rbx⟩, hX.tz.lo, hX.tz.hi, (R .r12 rfl).trans hX.tz.r12,
    (R .r15 rfl).trans hX.tz.r15⟩, by rw [bytes_wz hpre hfA (by decide)]; exact hX.ch⟩

end

end X86.Pilot.NewCall0SSteps16
