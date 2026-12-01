module

public import X86.Pilot.NC33F1d
public import X86.Cfg.SpecWNC33Head
public import X86.Cfg.SpecWXmulXAtF128

/-!
# `Lanes::fold`'s pool task, every step's writes confined: the `F128` arm's `X F` and `F`

Each walk writes only the frame (`covF`); `x_at`'s window is the frame's bottom 120 bytes (`inF0`), `row` writes
nothing.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

section
variable [XHostV]

/-- **`x_at` at `c + j` over lane `2 m`**: from a call leaf, RSP 120 into the frame, back at 56 with its value; only
the frame below 120 written. -/
theorem xcallW {k : Nat} (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
  {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1) (hnstk : stk m = false)
    (hpc : Stop.Ok env k st1 (.call xatL 56)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = (fl m i).1) (hsi : st1.data.regs.get64 .rsi = (fl m i).2) {j : Nat}
    (hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (cI m i + j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 56) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = (xE m i j).1 → st2.data.regs.get64 .rdx = (xE m i j).2 →
      SameOutside st1.data.dmem st2.data.dmem (FR m 0 120) → Saved st1.data st2.data →
      Eventually (wstep (Wt m)) R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hB.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hfb := fb_add hpre (o := 120) (by decide)
  have hBf : XmulXAtF128.B st1.data = Fb m := by
    unfold XmulXAtF128.B
    rw [hsp]
    exact BitVec.add_sub_cancel _ _
  have hsub : ((fl m i).1 = 8 ∧ (fl m i).2 = 0) ∨ ((vP m).toNat ≤ (fl m i).1.toNat ∧
      (fl m i).1.toNat + 16 * (fl m i).2.toNat ≤ (vP m).toNat + vN m) := fl_sub hpre hnstk _
  have vX : Apart (vP m) (vN m) XmulXAt.T 1536 := hpre.vX
  have vK := hpre.vK
  have xK : Apart XmulXAt.T 1536 (T m) 1376 := hpre.xK
  have v0 := hpre.vNw
  have x8 : 8 ≤ XmulXAt.T.toNat := hpre.x8
  unfold Apart at vX vK xK
  unfold NoWrap at v0
  have hsl : XmulXAtF128.slOf st1.data = (fl m i).1 := hdi
  have hln : XmulXAtF128.lenOf st1.data = (fl m i).2.toNat := by unfold XmulXAtF128.lenOf; rw [hsi]
  have hP : XmulXAtF128.Pre st1.data := by
    refine ⟨?_, ?_, hpre.xMap.of_kept hk, hpre.xNw, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, ?_⟩
    · rw [hsl, hln]
      rcases hsub with ⟨-, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        intro j hj
        exact absurd hj (by simp)
      · exact (mapped_sub hpre.vMap hpre.vNw h1 h2).of_kept hk
    · rw [hsl, hln]
      unfold NoWrap
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; decide
      · omega
    · rw [hsp, hfb]; omega
    · rw [hsp, hfb]; omega
    · rw [hBf]; exact hmF.mono (by decide)
    · rw [hBf]; exact hnF.mono (by decide)
    · rw [hsl, hln]
      unfold Apart
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, show (8 : BitVec 64).toNat = 8 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]; omega
      · omega
    · rw [hsl, hln, hBf]
      unfold Apart
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, show (8 : BitVec 64).toNat = 8 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]; omega
      · omega
    · rw [hBf]; unfold Apart; omega
  refine call_leafW hpc hxat hP (fun p h => inF0 hpre (n := 120) (by decide) p (hBf ▸ h)) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hdx2, hf2, hsv2⟩ := hq
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  have hval : xAt2 st1.data.dmem (fl m i).1 (fl m i).2.toNat XT (BitVec.ofNat 64 (cI m i + j)) =
      xAt2 m.dmem (fl m i).1 (fl m i).2.toNat XT (BitVec.ofNat 64 (cI m i + j)) :=
    xAt2_congr (hAt2_ro hpre hie hB.frame hsub) (fun t ht => xt_ro hpre hie hB.frame ht) _
  have hc : XmulXAtF128.cOf st1.data = BitVec.ofNat 64 (cI m i + j) := hdx
  have e1 : xAt2 st1.data.dmem (XmulXAtF128.slOf st1.data) (XmulXAtF128.lenOf st1.data) XmulXAt.T
      (XmulXAtF128.cOf st1.data) = xE m i j := by
    rw [hsl, hln, hc, hval]
    rfl
  refine cont st2 hpc2 (rsp_back hsp hsp2) (hax.trans (congrArg Prod.fst e1)) (hdx2.trans (congrArg Prod.snd e1)) ?_
    hsv2
  · refine hf2.mono fun p h => ?_
    rw [hBf, inRange_iff (by unfold NoWrap at hnF; omega)] at h
    unfold FR
    omega

/-- **The first `x_at`.** -/
theorem s47W {k : Nat} (hp : Placed code k)
  (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P47 k m i st) :
    Eventually (wstep (Wt m)) (P56 k m i 0) st := by
  have hA : AF m i st := ⟨hP.bs, hP.rsp, hP.nstk, hP.r13, hP.w136, hP.w144, hP.w152, hP.w216⟩
  obtain ⟨hwf, hm, hl⟩ := envF hpre hA.bs.fix.kept hA.rsp (Host.addrOf (k + 56)).toBitVec
  ok_split wR1_ok with hsp hkp hbx h12 hdi hsi hdx h14 h15 hww hrg
  refine walk_thenW hp wR1 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wR1 wR1_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
  have hX1 : ∀ p, (∃ q ∈ [(0, 120, 128)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) →
      FR m 120 128 p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hB1 : Bs m i st1 := bs_keep hpre hA.bs hf1 (fun p hp => .inl (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hsp1 : rspOf st1.data = Fb m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  refine xcallW hxat hpre hB1 hA.nstk hpc1 hsp1 ((hm1.regs .rdi _ hdi).trans hP.rax)
    ((hm1.regs .rsi _ hsi).trans hP.rdx) (j := 0) ((hm1.regs .rdx _ hdx).trans hP.r13)
    fun st2 hpc2 hsp2 hax hdx2 hf2 hsv2 => .done _ ?_
  have hA2 : AF m i st2 := af_keep hpre hA (hf1.trans hf2) (fun p hp => .inl (by
      rcases hp with hp | hp
      · have := hX1 p hp; unfold FR at *; omega
      · unfold FR at *; omega)) ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp))) (hsv2.2.2.trans hm1.df)
    ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2
  exact ⟨hpc2, hA2, (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hP.rax),
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans hP.rdx), (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ h14),
    (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ h15), hax, hdx2, fun e he => absurd he (Nat.not_lt_zero _)⟩

/-- **`x_at` number `j + 1`**: coefficient `j` stored. -/
theorem sXW {k : Nat} (hp : Placed code k)
  (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7) (st : MachineState) (hP : P56 k m i j st) :
    Eventually (wstep (Wt m)) (P56 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wX_some hj
  unfold xLeaf at hok
  ok_split hok with hstop hrg hdi hsi hdx hsp h14 h15 hkp h992 h1000 hww
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp (Host.addrOf (k + 56)).toBitVec
  have hm : Match E (SX j) st.data := envJ hpre hP.af.rsp _ ⟨hP.r14, hP.r15, trivial⟩
  refine walk_thenW hp hw hwf (by simp only [AllOf, hstop, Stop.RetOk, and_true]; rfl)
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wX_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 120, 128), (0, 992 + 16 * j, 1008 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m 120 128 p ∨ FR m (992 + 16 * j) (1008 + 16 * j) p :=
    fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => by
      rcases hX1 p hp with h | h <;> unfold FR at * <;> omega)
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hsp1 : rspOf st1.data = Fb m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine xcallW hxat hpre hB1 hP.af.nstk hpc1 hsp1 ((hm1.regs .rdi _ hdi).trans hP.rbx)
    ((hm1.regs .rsi _ hsi).trans hP.r12) (j := j + 1) ((hm1.regs .rdx _ hdx).trans (addJ_eval h13 _))
    fun st2 hpc2 hsp2 hax hdx2 hf2 hsv2 => .done _ ?_
  have hX : ∀ p, (∃ q ∈ [(0, 120, 128), (0, 992 + 16 * j, 1008 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) ∨ FR m 0 120 p → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
    · unfold FR at *; omega
  have hA2 : AF m i st2 := af_keep hpre hP.af (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2
  have hfk : ∀ o, 120 ≤ o → o + 8 ≤ 1280 → word st2.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st1.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf2 (by omega) fun p hp => by
    unfold FR at hp; omega
  refine ⟨hpc2, hA2, (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r12 rfl).trans ((hkr .r12 (by simp)).trans hP.r12), (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ h14),
    (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ h15), hax, hdx2, xs_succ ?_ ?_ ?_⟩
  · exact xs_keep hpre (by omega) hP.xs (hf1.trans hf2) fun p hp => by
      rcases hp with hp | hp
      · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
      · unfold FR at *; omega
  · rw [hfk _ (by omega) (by omega), hw1 _ (by omega), h992]; exact hP.rax
  · rw [hfk _ (by omega) (by omega), hw1 _ (by omega), h1000]; exact hP.rdx

/-- **The last `x_at`'s value**, then `F`'s loop. -/
theorem sXLW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P56 k m i 7 st) : Eventually (wstep (Wt m)) (P65 k m i 0) st := by
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp 0
  have hm : Match E (SX 7) st.data := envJ hpre hP.af.rsp _ ⟨hP.r14, hP.r15, trivial⟩
  ok_split wXL_ok with hsp hkp hax hdi hcx h1104 h1112 hww hrg
  refine walk_thenW hp wXL hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wXL wXL_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
  have hX1 : ∀ p, (∃ q ∈ [(0, 1104, 1120)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) →
      FR m 1104 1120 p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wXL.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ hax, hm1.regs .rdi _ hdi, ?_, xs_succ ?_ ?_ ?_,
    fun e he => absurd he (Nat.not_lt_zero _)⟩
  · rw [hm1.regs .rcx _ hcx]
    exact (hl 152 (by decide)).trans hP.af.w152
  · exact xs_keep hpre (by omega) hP.xs hf1 fun p hp => by have := hX1 p hp; unfold FR at *; omega
  · rw [hw1 _ (by omega), h1104]; exact hP.rax
  · rw [hw1 _ (by omega), h1112]; exact hP.rdx

/-- **`row` for lane `2 m + 1`** from a call leaf, RSP 120 into the frame. -/
theorem rcallW {k : Nat} (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post) {m : MachineData}
  (hpre : Pre m)
    {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1) (hpc : Stop.Ok env k st1 (.call rowL 88))
    (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120) (hdi : st1.data.regs.get64 .rdi = lw m 8)
    (hsi : st1.data.regs.get64 .rsi = lw m 16) (hdx : st1.data.regs.get64 .rdx = lw m 32)
    (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 88) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = (gl m i).1 → st2.data.regs.get64 .rdx = (gl m i).2 →
      st2.data.dmem = st1.data.dmem → Saved st1.data st2.data → Eventually (wstep (Wt m)) R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hmF, hnF⟩ := mapF hpre hB.fix.kept
  have hP : WhirRow.Pre st1.data := by
    rw [WhirRow.Pre, hsp]
    exact frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
  refine call_leafW hpc hrow hP (fun _ h => h.elim) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  refine cont st2 hpc2 (rsp_back hsp hsp2) ?_ ?_ hd2 hsv2
  · rw [hax, whirBad, hsi, hdx, hcx, hdi]
    unfold gl rowA
    split <;> rfl
  · rw [hdx2, whirBad, hsi, hdx, hcx]
    unfold gl rowA
    split <;> rfl

/-- **A turn of `F`'s loop**: past the lane's end, a zero coefficient; else to the read. -/
theorem sAW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P65 k m i j st) :
    Eventually (wstep (Wt m)) (fun st' => P65 k m i (j + 1) st' ∨ P69 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA1_some hj
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hok
  unfold a1Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 di0 kp0 wa0 wb0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 si1 sp1 kp1 m1
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp 0
  have hm : Match E (SA1 j) st.data := envJ hpre hP.af.rsp _ ⟨hP.rax, hP.rdi, trivial⟩
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl m i).2) hP.r12
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wA1_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · -- Past the lane's end.
    rw [c0] at hcs
    rw [s0] at hpc1
    have hz := fE_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rcx, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 16 * j, 1136 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 16 * j) (1136 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ ax0, hm1.regs .rdi _ di0,
      (hkr .rcx (by simp)).trans hP.rcx,
      xs_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
      fs_succ (fs_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
    · rw [hw1 _ (by omega), wa0, hz]; rfl
    · rw [hw1 _ (by omega), wb0, hz]; rfl
  · -- To the read.
    rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (fl m i).2.toNat := by
      have h : (ncS j .r12).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    refine ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, ?_, ?_, ?_, (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin,
      hd ▸ hP.xs, hd ▸ hP.fs⟩
    · simp only [beq_iff_eq] at h2
      exact hm1.regs .rax _ h2
    · simp only [beq_iff_eq] at h3
      exact hm1.regs .rdi _ h3
    · exact (hm1.regs .rcx _ (beq_iff_eq.mp (List.all_eq_true.mp h4 .rcx (by simp)))).trans hP.rcx

/-- **A read of `F`**: coefficient `c + j`, the loop's next head. -/
theorem sBW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P69 k m i j st) : Eventually (wstep (Wt m)) (P65 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB1_some hj
  unfold b1Leaf at hok
  ok_split hok with s0 rg sp ax di kp w0 w1 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := envB hpre hP.af hP.hin 0
  have hm : Match E (SB1 j) st.data := matchB hpre hP.af hP.rbx hP.rsi hP.rax hP.rdi 0
  obtain ⟨e0, e1⟩ := elemW hpre hP.af hP.hin 0
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wB1_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .rcx, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 16 * j, 1136 + 16 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 16 * j) (1136 + 16 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, af_keep hpre hP.af hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ ax, hm1.regs .rdi _ di, (hkr .rcx (by simp)).trans hP.rcx,
    xs_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
    fs_succ (fs_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_ ?_⟩
  · rw [hw1 _ (by omega), w0, e0]
  · rw [hw1 _ (by omega), w1, e1]

/-- The second `row`'s call, from the last turn's leaf: back at 88 with `X F` and `F` in the frame. -/
theorem rowTailW {k : Nat} (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st st1 : MachineState} {E : Env} (hA : AF m i st) (hxs : XS m i 8 st.data.dmem)
    (hfs : FS m i 7 st.data.dmem) (hf1 : SameOutside st.data.dmem st1.data.dmem (fun p => FR m 120 128 p ∨
      FR m 1232 1248 p)) (hw0 : word st1.data.dmem (Fb m + BitVec.ofNat 64 1232) = (fE m i 7).1)
    (hw1 : word st1.data.dmem (Fb m + BitVec.ofNat 64 1240) = (fE m i 7).2)
    (hpc : Stop.Ok E k st1 (.call rowL 88)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hr13 : st1.data.regs.get64 .r13 =
      st.data.regs.get64 .r13) (hdf : st1.data.df = st.data.df) (hk : Kept st.data.dmem st1.data.dmem)
    (hdi : st1.data.regs.get64 .rdi = lw m 8) (hsi : st1.data.regs.get64 .rsi = lw m 16)
    (hdx : st1.data.regs.get64 .rdx = lw m 32) (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1)) :
    Eventually (wstep (Wt m)) (P88 k m i) st1 := by
  have hB1 : Bs m i st1 := bs_keep hpre hA.bs hf1 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    hrbp hdf hk
  refine rcallW hrow hpre hB1 hpc hsp hdi hsi hdx hcx fun st2 hpc2 hsp2 hax hdx2 hd2 hsv2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => FR m 120 128 p ∨ FR m 1232 1248 p) :=
    (hf1.trans (SameOutside.of_eq hd2 (fun _ => False))).mono fun p h => h.elim id fun h => h.elim
  refine ⟨hpc2, af_keep hpre hA hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    ((hsv2.1 .rbp rfl).trans hrbp) (hsv2.2.2.trans hdf) (hk.trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans hr13) hsp2,
    hax, hdx2, xs_keep hpre (by omega) hxs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega),
    fs_succ (fs_keep hpre (by omega) hfs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega))
      (by rw [hd2]; exact hw0) (by rw [hd2]; exact hw1)⟩

/-- **The last turn of `F`'s loop**: past the lane's end to `row`, or to the read. -/
theorem sALW {k : Nat} (hp : Placed code k) (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P65 k m i 7 st) :
    Eventually (wstep (Wt m)) (fun st' => P88 k m i st' ∨ P69 k m i 7 st') st := by
  have hk := hP.af.bs.fix.kept
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 88)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hk hP.af.rsp (Host.addrOf (k + 88)).toBitVec
  have hm : Match E (SA1 7) st.data := envJ hpre hP.af.rsp _ ⟨hP.rax, hP.rdi, trivial⟩
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.af.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl m i).2) hP.r12
  have hrc := wA1L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold rowCall at hrc
  ok_split hrc with sp0 cx0 dx0 si0 di0 kp0 w0 w1 ww0
  ok_split wA1L_1 with si1 cx1 ax1 di1 sp1 kp1 m1 rg1
  refine walk_thenW hp wA1L hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wA1L wA1L_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · -- Past the lane's end: `row`.
    have hz := fE_oor (hnc.mp hc1.1)
    have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
    have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wA1L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
    refine Eventually.monoW (rowTailW hrow hpre hP.af hP.xs hP.fs (hf1.mono fun p h => lastFr rfl h) ?_ ?_ hpc1
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
      (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 144 (by decide)).trans hP.af.w144))
      ((hm1.regs .rsi _ si0).trans ((hl 136 (by decide)).trans hP.af.w136))
      ((hm1.regs .rdx _ dx0).trans ((hl 216 (by decide)).trans hP.af.w216)) ?_) fun _ h => .inl h
    · rw [hw _ (by decide), w0, hz]; rfl
    · rw [hw _ (by decide), w1, hz]; rfl
    · rw [hm1.regs .rcx _ cx0]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      rw [hP.rcx, lit_add1]
  · -- To the read.
    have hin : cI m i + 7 < (fl m i).2.toNat := by
      have h : (ncS 7 .r12).eval E = false := hc1.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, hm1.regs .rax _ ax1, hm1.regs .rdi _ di1,
      (hm1.regs .rcx _ cx1).trans hP.rcx, (hm1.regs .rsi _ si1).trans (addJ_eval h13 _), hin,
      hd ▸ hP.xs, hd ▸ hP.fs⟩

/-- **The last read of `F`**, then `row`. -/
theorem sBLW {k : Nat} (hp : Placed code k) (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P69 k m i 7 st) :
    Eventually (wstep (Wt m)) (P88 k m i) st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl m i).1 + BitVec.ofNat 64 (16 * (cI m i + 7)), 16)]
    (fun _ => 0) (Host.addrOf (k + 88)).toBitVec
  have hwf : E.WF := envB hpre hP.af hP.hin _
  have hm : Match E (SB1 7) st.data := matchB hpre hP.af hP.rbx hP.rsi hP.rax hP.rdi _
  obtain ⟨e0, e1⟩ := elemW hpre hP.af hP.hin (Host.addrOf (k + 88)).toBitVec
  obtain ⟨hmF, -⟩ := mapF hpre hP.af.bs.fix.kept
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word st.data.dmem (Fb m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hrc := wB1L_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold rowCall at hrc
  ok_split hrc with sp0 cx0 dx0 si0 di0 kp0 w0 w1 ww0
  refine walk_thenW hp wB1L hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wB1L wB1L_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
  have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wB1L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine rowTailW hrow hpre hP.af hP.xs hP.fs (hf1.mono fun p h => lastFr rfl h) ?_ ?_ hpc1
    ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
    (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 144 (by decide)).trans hP.af.w144))
    ((hm1.regs .rsi _ si0).trans ((hl 136 (by decide)).trans hP.af.w136))
    ((hm1.regs .rdx _ dx0).trans ((hl 216 (by decide)).trans hP.af.w216)) ?_
  · rw [hw _ (by decide), w0, e0]
  · rw [hw _ (by decide), w1, e1]
  · rw [hm1.regs .rcx _ cx0]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
    rw [hP.rcx, lit_add1]

end

end

end X86.Pilot.NC33Model
