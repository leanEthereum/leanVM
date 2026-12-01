module

public import X86.Pilot.NC33S2d
public import X86.Cfg.SpecWNC33S1

/-!
# `Lanes::fold`'s pool task, every step's writes confined: the `F64` arm's products and `G`

Each walk writes only the frame (`covF`), the stores also chunk `i` (`covFO`); `mul_base_unreduced`'s and `reduce`'s
windows are parts of the frame (`inF`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]


/-- **`mul_base_unreduced`** of the 128 bytes at `a` (read only) by the eight factors `F` into the frame at `o`, from a
call leaf with RSP 120 into the frame. -/
theorem mbucallW {k i0 : Nat} (hmul : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
  {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call mbuL i0)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120) {a : BitVec 64}
    (hsi : st1.data.regs.get64 .rsi = a) (hamap : Mapped m.dmem a 128) (hanw : NoWrap a 128)
    (haK : Apart a 128 (T m) 1376) (haO : Apart a 128 (oA m) (oN m)) (hal : a.toNat % 32 = 0) {o : Nat}
    (hdi : st1.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 o) (ho : o + 256 ≤ 1280) (ho1 : 128 ≤ o)
    (hoa : o % 32 = 0) {F : Nat → BitVec 64} (hfa : ∀ e < 8, MulBaseUnreduced.factor st1.data e = F e)
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ c < 2, ∀ h < 2, word st2.data.dmem (Fb m + BitVec.ofNat 64 (o + aoff e c h)) =
        (BitVec.clmul (pick (pr m.dmem a e) c) (F e)).extractLsb' (64 * h) 64) →
      SameOutside st1.data.dmem st2.data.dmem (FR m o (o + 256)) → Saved st1.data st2.data →
      Eventually (wstep (Wt m)) R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hB.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have aK := haK
  have a0 := hanw
  unfold Apart at aK
  unfold NoWrap at a0
  have fo := frame_part hmF hnF (Kept.refl _) (o := o) (n := 256) ho (by decide)
  have fk := frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
  have no := frame_nat hnF (o := o) (by omega)
  have nk := frame_nat hnF (o := 120) (by decide)
  have hP : MulBaseUnreduced.Pre st1.data := by
    show Mapped _ (reg st1.data .rsi) 128 ∧ _
    simp only [reg, hsi, hdi, hsp]
    refine ⟨hamap.of_kept hk, hanw, hal, fo.1, fo.2, by rw [no]; omega, fk.1, fk.2, ?_, ?_,
      frame_apart hnF ho (by decide) (by decide) (by decide) (by omega)⟩
    · unfold Apart; rw [no]; omega
    · unfold Apart; rw [nk]; omega
  refine call_leafW hpc hmul hP (fun p h => inF hpre ho p (by rw [← hdi]; exact h)) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hv, hf2, hsv2⟩ := hq
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun e he c hc h hh => ?_) ?_ hsv2
  · have hj : 8 * (e / 2) + 4 * c + 2 * (e % 2) + h < 32 := by omega
    have h1 := word_of_li (hv _ hj)
    simp only [reg, hdi, fbo] at h1
    rw [show o + aoff e c h = o + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) by unfold aoff; omega, h1]
    unfold MulBaseUnreduced.outWord
    simp only [reg, hsi]
    have e1 : 2 * ((8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 8) + (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 2 % 2 =
        e := by omega
    have e2 : (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 4 % 2 = c := by omega
    have e3 : (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) % 2 = h := by omega
    rw [e1, e2, e3, hfa e he, roW hpre hie hB.frame hanw haO haK (o := 8 * (2 * e + c)) (by omega)]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp only [pick, pr, ↓reduceIte, show 8 * (2 * e + 0) = 16 * e by omega]
    · simp only [pick, pr, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, show 8 * (2 * e + 1) = 16 * e + 8 by omega]
  · refine hf2.mono fun p hp => ?_
    simp only [reg, hdi] at hp
    exact fr_of_in hpre ho hp

/-- **`alpha F` over `F64`.** -/
theorem s201W {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P201 k m i st) :
    Eventually (wstep (Wt m)) (P209 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 209)).toBitVec
  ok_split wN1_ok with hsp hkp hbx h15 h14 hdi hsi hv0 hv1 hww hrg
  refine walk_thenW hp wN1 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wN1 wN1_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.as.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  refine mbucallW hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans ((hl 168 (by decide)).trans hP.as.bs.cst.c168)) hpre.aMap hpre.aNw hpre.aK
    hpre.oAl.symm hpre.aAl ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 480)) (by decide) (by decide) (by decide)
    (F := f8 m i) (facOf (hm1.vregs _ _ hv0) (hm1.vregs _ _ hv1) fun e he => (hl _ (by omega)).trans (hP.fs e he))
    fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  have hX : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) ∨
      FR m 480 (480 + 256) p → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · have := fr120 hp; unfold FR at *; omega
    · unfold FR at *; omega
  exact ⟨hpc2, as_keep hpre hP.as (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hP.rax),
    (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans hP.rdx),
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 480)),
    ws_keep hpre (by omega) hP.xs (hf1.trans hf2) (fun p hp => by
      rcases hp with hp | hp
      · have := fr120 hp; unfold FR at *; omega
      · unfold FR at *; omega), fun e he c hc h hh => hv e he c hc h hh⟩

/-- **`beta X F` over `F64`.** -/
theorem s209W {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P209 k m i st) :
    Eventually (wstep (Wt m)) (P214 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 214)).toBitVec
  ok_split wN2_ok with hsp hkp hdi hsi hv0 hv1 hww hrg
  refine walk_thenW hp wN2 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wN2 wN2_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.as.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  refine mbucallW hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans ((hl 160 (by decide)).trans hP.as.bs.cst.c160)) hpre.bMap hpre.bNw hpre.bK
    hpre.oB.symm hpre.bAl ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 224)) (by decide) (by decide) (by decide)
    (F := x8 m i) (facOf (hm1.vregs _ _ hv0) (hm1.vregs _ _ hv1) fun e he => (hl _ (by omega)).trans (hP.xs e he))
    fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  have hX : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) ∨
      FR m 224 (224 + 256) p → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · have := fr120 hp; unfold FR at *; omega
    · unfold FR at *; omega
  have hk2 : ∀ o, 480 ≤ o → o + 8 ≤ 1280 → word st2.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre (hf1.trans hf2) (by omega)
    fun p hp => by
      rcases hp with hp | hp
      · have := fr120 hp; unfold FR at this; omega
      · unfold FR at hp; omega
  exact ⟨hpc2, as_keep hpre hP.as (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15),
    (hsv2.1 .r14 rfl).trans ((hkr .r14 (by simp)).trans hP.r14),
    fun e he c hc h hh => (hk2 _ (by omega) (by have := aoff_lt he hc hh; omega)).trans (hP.b1 e he c hc h hh),
    fun e he c hc h hh => hv e he c hc h hh⟩

/-- **The sum's `reduce` over `F64`.** -/
theorem s214W {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P214 k m i st) :
    Eventually (wstep (Wt m)) (P242 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 242)).toBitVec
  have hrc := wRd2_ok
  unfold redCall at hrc
  ok_split hrc with hsp hkp hdi hsi hst hww hrg
  refine walk_thenW hp wRd2 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wRd2 wRd2_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hX1 : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128), (0, 736, 992)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m 120 128 p ∨ FR m 736 992 p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hB1 : Bs m i st1 := bs_keep hpre hP.as.bs hf1 (fun p hp => by
      rcases hX1 p hp with h | h <;> unfold FR at * <;> omega) (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wRd2.S0.mem 0 o 8).eval (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0)
        (Host.addrOf (k + 242)).toBitVec) := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  have hsum : ∀ e < 8, ∀ c < 2, ∀ q < 2, word st1.data.dmem (Fb m + BitVec.ofNat 64 (736 + aoff e c q)) =
      accX8 m i e c q ^^^ accF8 m i e c q := fun e he c hc q hq => by
    have h := beq_iff_eq.mp (List.all_eq_true.mp hst _ (List.mem_range.mpr (show
      8 * (e / 2) + 4 * c + 2 * (e % 2) + q < 32 by omega)))
    rw [show 736 + aoff e c q = 736 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) by unfold aoff; omega,
      hw1 _ (by omega), h]
    show BinOp.apply .xor .W64 ((Sym.load 0 _ 8).eval _) ((Sym.load 0 _ 8).eval _) = _
    rw [hl _ (by omega), hl _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 224 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 224 + aoff e c q by unfold aoff; omega,
      show 480 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 480 + aoff e c q by unfold aoff; omega,
      hP.b2 e he c hc q hq, hP.b1 e he c hc q hq]
  refine redcallW hred hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 736)) ((hm1.regs .rdi _ hdi).trans hP.r14)
    fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  refine ⟨hpc2, as_keep hpre hP.as (hf1.trans hf2) (fun p hp => by
      rcases hp with hp | hp
      · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
      · unfold FR at *; omega) ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15), fun e he c hc => ?_⟩
  rw [hv e he c hc, hsum e he c hc 0 (by decide), hsum e he c hc 1 (by decide)]
  rfl

/-- **To `G`'s loop over `F64`.** -/
theorem s242W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P242 k m i st) : Eventually (wstep (Wt m)) (P245 k m i 0) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp 0
  ok_split wG1_ok with hsp hkp hax hdx h8 hmem hrg
  refine walk_thenW hp wG1 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wG1 wG1_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128)),
    (hkr .rbx (by simp)).trans hP.rbx, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ hax,
    (hm1.regs .rdx _ hdx).trans ((hl 184 (by decide)).trans hP.as.bs.w184),
    (hm1.regs .r8 _ h8).trans ((hl 176 (by decide)).trans hP.as.bs.cst.c176), hd ▸ hP.rd,
    fun e he => absurd he (Nat.not_lt_zero _)⟩

/-- **A turn of `G`'s loop over `F64`.** -/
theorem sA4W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P245 k m i j st) :
    Eventually (wstep (Wt m)) (fun st' => P245 k m i (j + 1) st' ∨ P249 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA4_some hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  unfold a4Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 kp0 wa0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 cx1 sp1 kp1 m1
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA4 hpre hP.as.bs 0
  have hm : Match E (SA4 j) st.data := matchA4 hpre hP.as hP.rax hP.rdx 0
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl8 m i).2) hP.r15
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wA4_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · rw [c0] at hcs
    rw [s0] at hpc1
    have hz := g8_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rdx, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 736 + 8 * j, 744 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (736 + 8 * j) (744 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax0, (hkr .rdx (by simp)).trans hP.rdx,
      (hkr .r8 (by simp)).trans hP.r8,
      fun e he c hc => (keepF hpre hf1 (o := 480 + (16 * e + 8 * c)) (by omega) fun p hp => by
        have := hX1 p hp; unfold FR at this; omega).trans (hP.rd e he c hc),
      ws_succ (ws_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
    rw [hw1 _ (by omega), wa0, hz]; rfl
  · rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (gl8 m i).2.toNat := by
      have h : (ncS j .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hk3 : ∀ q ∈ [Reg64.rdx, .r8], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h3 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ h2, (hk3 .rdx (by simp)).trans hP.rdx,
      (hk3 .r8 (by simp)).trans hP.r8, (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **A read of `G` over `F64`.** -/
theorem sB4W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P249 k m i j st) : Eventually (wstep (Wt m)) (P245 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB4_some hj
  unfold b4Leaf at hok
  ok_split hok with s0 rg sp ax kp w0 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8),
    (outE m i, 128)] (fun _ => 0) 0
  obtain ⟨hwf, hm, e0⟩ := envB4 hpre hP 0
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wB4_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rdx, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 736 + 8 * j, 744 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (736 + 8 * j) (744 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax, (hkr .rdx (by simp)).trans hP.rdx,
    (hkr .r8 (by simp)).trans hP.r8,
    fun e he c hc => (keepF hpre hf1 (o := 480 + (16 * e + 8 * c)) (by omega) fun p hp => by
      have := hX1 p hp; unfold FR at this; omega).trans (hP.rd e he c hc),
    ws_succ (ws_keep hpre (by omega) hP.gs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
  rw [hw1 _ (by omega), w0, e0]

/-- **The last turn of `G`'s loop over `F64`**: past the lane's end, the store; else to the read. -/
theorem sA4LW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P245 k m i 7 st) :
    Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st' ∨ P249 k m i 7 st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) 0
  have hwf : E.WF := wfA4 hpre hP.as.bs 0
  have hm : Match E (SA4 7) st.data := matchA4 hpre hP.as hP.rax hP.rdx 0
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r15) (x := (gl8 m i).2) hP.r15
  have h0 := wA4L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  ok_split wA4L_2 with cx1 sp1 ax1 kp1 m1 rg1
  refine walk_thenW hp wA4L hwf (by walk_ret)
    (allWithin_cov wA4L wA4L_w (covFO hpre hP.as.bs.ge hP.as.bs.lt rfl (r := 1) rfl (by decide))) hP.pc hm
      ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inl ?_)), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have hz := g8_oor (hnc.mp hcs.2.1)
    exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl)).1 hpc1 hcs.1
  · have hz := g8_oor (hnc.mp hcs.2.1)
    exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl)
      (by rw [hz]; rfl)).2 hpc1 hcs.1
  · have hin : cI m i + 7 < (gl8 m i).2.toNat := by
      have h : (ncS 7 .r15).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rdx, .r8, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax1, (hkr .rdx (by simp)).trans hP.rdx,
      (hkr .r8 (by simp)).trans hP.r8, (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.rd, hd ▸ hP.gs⟩

/-- **The last read of `G` over `F64`**, the store. -/
theorem sB4LW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P249 k m i 7 st) : Eventually (wstep (Wt m)) (fun st' => H23 k m (i + 1) st' ∨ EX k m st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + 7)), 8),
    (outE m i, 128)] (fun _ => 0) 0
  obtain ⟨hwf, hm, e0⟩ := envB4 hpre hP 0
  have h0 := wB4L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hst, hww⟩, hrg⟩ := h0
  refine walk_thenW hp wB4L hwf (by walk_ret)
    (allWithin_cov wB4L wB4L_w (covFO hpre hP.as.bs.ge hP.as.bs.lt rfl (r := 2) rfl (by decide))) hP.pc hm
      ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0).1 hpc1 hcs.1
  · exact (tail4 hpre hP.as hP.rd hP.gs hP.r8 hP.rdx rfl rfl hwf hm1 hst hww (by rw [hrg]; rfl) e0).2 hpc1 hcs.1

end

end

end X86.Pilot.NC33Model
