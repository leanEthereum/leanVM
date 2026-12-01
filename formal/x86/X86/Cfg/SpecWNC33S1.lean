module

public import X86.Pilot.NC33S1c
public import X86.Cfg.SpecWNC33F2
public import X86.Cfg.SpecWXmulXAt

/-!
# `Lanes::fold`'s pool task, every step's writes confined: the `F64` arm's `X F` and `F`

Each walk writes only the frame (`covF`); `x_at` and `row` write nothing.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAt (hAt xAt)

@[expose] public section

section
variable [XHostV]

/-- **`x_at` over `F64` at `c + j` of lane `2 m`**, from a call leaf with RSP 120 into the frame. -/
theorem x8callW {k : Nat} (hxat : SpecW (Labels.label xat8L) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1) (hs : stk m = true)
    (hpc : Stop.Ok env k st1 (.call xat8L 177)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = (fl8 m i).1) (hsi : st1.data.regs.get64 .rsi = (fl8 m i).2) {j : Nat}
    (hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (cI m i + j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 177) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = x8 m i j → st2.data.dmem = st1.data.dmem → Saved st1.data st2.data →
      Eventually (wstep (Wt m)) R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hB.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hfb := fb_add hpre (o := 120) (by decide)
  have hsub : ((fl8 m i).1 = 8 ∧ (fl8 m i).2 = 0) ∨ ((vP m).toNat ≤ (fl8 m i).1.toNat ∧
      (fl8 m i).1.toNat + 8 * (fl8 m i).2.toNat ≤ (vP m).toNat + vN m) := fl8_sub hpre hs _
  have vX : Apart (vP m) (vN m) XmulXAt.T 1536 := hpre.vX
  have vK := hpre.vK
  have xK : Apart XmulXAt.T 1536 (T m) 1376 := hpre.xK
  have v0 := hpre.vNw
  have x8 : 8 ≤ XmulXAt.T.toNat := hpre.x8
  unfold Apart at vX vK xK
  unfold NoWrap at v0
  have hsl : XmulXAt.slOf st1.data = (fl8 m i).1 := hdi
  have hln : XmulXAt.lenOf st1.data = (fl8 m i).2.toNat := by unfold XmulXAt.lenOf; rw [hsi]
  have fk := frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
  have hP : XmulXAt.Pre st1.data := by
    refine ⟨?_, ?_, hpre.xMap.of_kept hk, hpre.xNw, ?_, ?_, fun _ => ?_, fun _ => ?_, ?_⟩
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
    · rw [hsp]; exact fk.1
    · rw [hsp]; exact fk.2
    · rw [hsl, hln]
      unfold Apart
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, show (8 : BitVec 64).toNat = 8 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]; omega
      · omega
    · rw [hsl, hln, hsp]
      unfold Apart
      rw [hfb]
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, show (8 : BitVec 64).toNat = 8 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]; omega
      · omega
    · rw [hsp]; unfold Apart; rw [hfb]; omega
  refine call_leafW hpc hxat hP (fun _ h => h.elim) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hd2, hsv2⟩ := hq
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  have hval : xAt st1.data.dmem (fl8 m i).1 (fl8 m i).2.toNat XT (BitVec.ofNat 64 (cI m i + j)) =
      xAt m.dmem (fl8 m i).1 (fl8 m i).2.toNat XT (BitVec.ofNat 64 (cI m i + j)) :=
    xAt_congr (hAt_ro hpre hie hB.frame hsub) (fun t ht => xt_ro hpre hie hB.frame ht) _
  have hc : XmulXAt.cOf st1.data = BitVec.ofNat 64 (cI m i + j) := hdx
  refine cont st2 hpc2 (rsp_back hsp hsp2) ?_ hd2 hsv2
  rw [hax, hsl, hln, hc, hval]
  rfl

/-- **The first `x_at` over `F64`.** -/
theorem s169W {k : Nat} (hp : Placed code k) (hxat : SpecW (Labels.label xat8L) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P169 k m i st) :
    Eventually (wstep (Wt m)) (P177 k m i 0) st := by
  have hA : AS m i st := ⟨hP.bs, hP.rsp, hP.isStk, hP.r13, hP.w136, hP.w144, hP.w152⟩
  obtain ⟨hwf, hm, hl⟩ := envF hpre hA.bs.fix.kept hA.rsp (Host.addrOf (k + 177)).toBitVec
  ok_split wS1_ok with hsp hkp hbx h12 hdi hsi hdx h14 hww hrg
  refine walk_thenW hp wS1 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wS1 wS1_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hA.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  refine x8callW hxat hpre hB1 hA.isStk hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rdi _ hdi).trans hP.rax) ((hm1.regs .rsi _ hsi).trans hP.rdx) (j := 0)
    ((hm1.regs .rdx _ hdx).trans hP.r13) fun st2 hpc2 hsp2 hax hd2 hsv2 => .done _ ?_
  have hf2 := hf1.trans (SameOutside.of_eq hd2 (fun _ => False))
  refine ⟨hpc2, as_keep hpre hA hf2 (fun p hp => .inl (by
      rcases hp with hp | hp
      · have := fr120 hp; unfold FR at *; omega
      · exact hp.elim)) ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp))) (hsv2.2.2.trans hm1.df)
    ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hP.rax),
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans hP.rdx), (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ h14),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15), hax, fun e he => absurd he (Nat.not_lt_zero _)⟩

/-- **`x_at` number `j + 1` over `F64`.** -/
theorem sYW {k : Nat} (hp : Placed code k) (hxat : SpecW (Labels.label xat8L) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post)
    {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7) (st : MachineState) (hP : P177 k m i j st) :
    Eventually (wstep (Wt m)) (P177 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wY_some hj
  unfold yLeaf at hok
  ok_split hok with hstop hrg hdi hsi hdx hsp h14 hkp h992 hww
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 177)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 177)).toBitVec
  have hm : Match E (SY j) st.data := envJ hpre hP.as.rsp _ ⟨hP.r14, trivial⟩
  refine walk_thenW hp hw hwf (by simp only [AllOf, hstop, Stop.RetOk, and_true]; rfl)
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wY_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 120, 128), (0, 992 + 8 * j, 1000 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m 120 128 p ∨ FR m (992 + 8 * j) (1000 + 8 * j) p :=
    fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
  have hB1 : Bs m i st1 := bs_keep hpre hP.as.bs hf1 (fun p hp => by
      rcases hX1 p hp with h | h <;> unfold FR at * <;> omega)
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine x8callW hxat hpre hB1 hP.as.isStk hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rdi _ hdi).trans hP.rbx) ((hm1.regs .rsi _ hsi).trans hP.r12) (j := j + 1)
    ((hm1.regs .rdx _ hdx).trans (addJ_eval h13 _)) fun st2 hpc2 hsp2 hax hd2 hsv2 => .done _ ?_
  have hf2 := hf1.trans (SameOutside.of_eq hd2 (fun _ => False))
  have hX : ∀ p, (∃ q ∈ [(0, 120, 128), (0, 992 + 8 * j, 1000 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) ∨ False → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
    · exact hp.elim
  refine ⟨hpc2, as_keep hpre hP.as hf2 hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r12 rfl).trans ((hkr .r12 (by simp)).trans hP.r12), (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ h14),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15), hax, ws_succ ?_ ?_⟩
  · exact ws_keep hpre (by omega) hP.xs hf2 fun p hp => by
      rcases hp with hp | hp
      · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
      · exact hp.elim
  · rw [hd2, hw1 _ (by omega), h992]; exact hP.rax

/-- **The last `x_at`'s value over `F64`**, then `F`'s loop. -/
theorem sYLW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P177 k m i 7 st) : Eventually (wstep (Wt m)) (P182 k m i 0) st := by
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp 0
  have hm : Match E (SY 7) st.data := envJ hpre hP.as.rsp _ ⟨hP.r14, trivial⟩
  ok_split wYL_ok with hsp hkp hax h1048 hww hrg
  refine walk_thenW hp wYL hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wYL wYL_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 1048, 1056)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m 1048 1056 p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wYL.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ hax,
    ws_succ (ws_keep hpre (by omega) hP.xs hf1 fun p hp => by have := hX1 p hp; unfold FR at *; omega) ?_,
    fun e he => absurd he (Nat.not_lt_zero _)⟩
  rw [hw1 _ (by omega), h1048]; exact hP.rax

/-- **`row` for lane `2 m + 1` over `F64`** from a call leaf, RSP 120 into the frame. -/
theorem r8callW {k : Nat} (hrow8 : SpecW (Labels.label row8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1)
    (hpc : Stop.Ok env k st1 (.call row8L 201)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = lw m 16) (hsi : st1.data.regs.get64 .rsi = lw m 24)
    (hdx : st1.data.regs.get64 .rdx = lw m 32) (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1))
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 201) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = (gl8 m i).1 → st2.data.regs.get64 .rdx = (gl8 m i).2 →
      st2.data.dmem = st1.data.dmem → Saved st1.data st2.data → Eventually (wstep (Wt m)) R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hmF, hnF⟩ := mapF hpre hB.fix.kept
  have hP : WhirRow8.Pre st1.data := by
    rw [WhirRow8.Pre, hsp]
    exact frame_part hmF hnF (Kept.refl _) (o := 120) (n := 8) (by decide) (by decide)
  refine call_leafW hpc hrow8 hP (fun _ h => h.elim) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  refine cont st2 hpc2 (rsp_back hsp hsp2) ?_ ?_ hd2 hsv2
  · rw [hax, whir8Bad, hsi, hdx, hcx, hdi]
    unfold gl8 row8A
    split <;> rfl
  · rw [hdx2, whir8Bad, hsi, hdx, hcx]
    unfold gl8 row8A
    split <;> rfl

/-- **A turn of `F`'s loop over `F64`.** -/
theorem sA3W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P182 k m i j st) :
    Eventually (wstep (Wt m)) (fun st' => P182 k m i (j + 1) st' ∨ P186 k m i j st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA3_some hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨h0, h1⟩, h2⟩ := hok
  unfold a3Leaf0 at h0
  ok_split h0 with s0 c0 r0 sp0 ax0 kp0 wa0 ww0
  unfold aLeaf1 at h1
  ok_split h1 with s1 c1 r1 cx1 sp1 kp1 m1
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp 0
  have hm : Match E (SA3 j) st.data := envJ hpre hP.as.rsp _ ⟨hP.rax, trivial⟩
  have hc := cI_w hpre i (j := j) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl8 m i).2) hP.r12
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wA3_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · rw [c0] at hcs
    rw [s0] at hpc1
    have hz := f8_oor (hnc.mp hcs.1)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
    have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 8 * j, 1128 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 8 * j) (1128 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨h1, h2⟩
    have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym l0.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [r0]; rfl) rfl ho
    refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax0,
      ws_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
      ws_succ (ws_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
    rw [hw1 _ (by omega), wa0, hz]; rfl
  · rw [c1] at hcs
    rw [s1] at hpc1
    have hin : cI m i + j < (fl8 m i).2.toNat := by
      have h : (ncS j .r12).eval E = false := hcs.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ h2,
      (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.xs, hd ▸ hP.fs⟩

/-- **A read of `F` over `F64`.** -/
theorem sB3W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7)
    (st : MachineState) (hP : P186 k m i j st) : Eventually (wstep (Wt m)) (P182 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wB3_some hj
  unfold b3Leaf at hok
  ok_split hok with s0 rg sp ax kp w0 ww
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8)]
    (fun _ => 0) 0
  obtain ⟨hwf, hm, e0⟩ := envB3 hpre hP 0
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, Stop.RetOk, and_self])
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) hw (wB3_w _ hj) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s0] at hpc1
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 := frR hm1 hwf ww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hX1 : ∀ p, (∃ q ∈ [(0, 1120 + 8 * j, 1128 + 8 * j)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m (1120 + 8 * j) (1128 + 8 * j) p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [rg]; rfl) rfl ho
  refine ⟨hpc1, as_keep hpre hP.as hf1 (fun p hp => .inr (by have := hX1 p hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
    ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
    (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax,
    ws_keep hpre (by omega) hP.xs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega),
    ws_succ (ws_keep hpre (by omega) hP.fs hf1 (fun p hp => by have := hX1 p hp; unfold FR at *; omega)) ?_⟩
  rw [hw1 _ (by omega), w0, e0]

/-- The second `row`'s call over `F64` from the last turn's leaf. -/
theorem row8TailW {k : Nat} (hrow8 : SpecW (Labels.label row8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post)
  {m : MachineData}
    (hpre : Pre m) {i : Nat} {st st1 : MachineState} {E : Env} (hA : AS m i st) (hxs : XS8 m i 8 st.data.dmem)
    (hfs : FS8 m i 7 st.data.dmem) (hf1 : SameOutside st.data.dmem st1.data.dmem (fun p => FR m 120 128 p ∨
      FR m 1176 1184 p)) (hw0 : word st1.data.dmem (Fb m + BitVec.ofNat 64 1176) = f8 m i 7)
    (hpc : Stop.Ok E k st1 (.call row8L 201)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hr13 : st1.data.regs.get64 .r13 =
      st.data.regs.get64 .r13) (hdf : st1.data.df = st.data.df) (hk : Kept st.data.dmem st1.data.dmem)
    (hdi : st1.data.regs.get64 .rdi = lw m 16) (hsi : st1.data.regs.get64 .rsi = lw m 24)
    (hdx : st1.data.regs.get64 .rdx = lw m 32) (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i + 1)) :
    Eventually (wstep (Wt m)) (P201 k m i) st1 := by
  have hB1 : Bs m i st1 := bs_keep hpre hA.bs hf1 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    hrbp hdf hk
  refine r8callW hrow8 hpre hB1 hpc hsp hdi hsi hdx hcx fun st2 hpc2 hsp2 hax hdx2 hd2 hsv2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => FR m 120 128 p ∨ FR m 1176 1184 p) :=
    (hf1.trans (SameOutside.of_eq hd2 (fun _ => False))).mono fun p h => h.elim id fun h => h.elim
  refine ⟨hpc2, as_keep hpre hA hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega)
    ((hsv2.1 .rbp rfl).trans hrbp) (hsv2.2.2.trans hdf) (hk.trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans hr13) hsp2,
    hax, hdx2, ws_keep hpre (by omega) hxs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega),
    ws_succ (ws_keep hpre (by omega) hfs hf2 (fun p hp => by rcases hp with h | h <;> unfold FR at * <;> omega))
      (by rw [hd2]; exact hw0)⟩

/-- **The last turn of `F`'s loop over `F64`**: past the lane's end to `row`, or to the read. -/
theorem sA3LW {k : Nat} (hp : Placed code k) (hrow8 : SpecW (Labels.label row8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P182 k m i 7 st) :
    Eventually (wstep (Wt m)) (fun st' => P201 k m i st' ∨ P186 k m i 7 st') st := by
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 201)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 201)).toBitVec
  have hm : Match E (SA3 7) st.data := envJ hpre hP.as.rsp _ ⟨hP.rax, trivial⟩
  have hc := cI_w hpre i (j := 7) (by omega)
  have h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (cI m i) := hP.as.r13
  have hnc := nc_iff hc h13 (lim := .r12) (x := (fl8 m i).2) hP.r12
  have hrc := wA3L_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold row8Call at hrc
  ok_split hrc with sp0 cx0 r150 dx0 si0 di0 kp0 w0 ww0
  ok_split wA3L_1 with cx1 sp1 ax1 kp1 m1 rg1
  refine walk_thenW hp wA3L hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wA3L wA3L_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hz := f8_oor (hnc.mp hc1.1)
    have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
    have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wA3L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
    refine Eventually.monoW (row8TailW hrow8 hpre hP.as hP.xs hP.fs (hf1.mono fun p h => lastFr8 h) ?_ hpc1
      ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
      (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 152 (by decide)).trans hP.as.w152))
      ((hm1.regs .rsi _ si0).trans ((hl 144 (by decide)).trans hP.as.w144))
      ((hm1.regs .rdx _ dx0).trans ((hl 136 (by decide)).trans hP.as.w136))
      ((hm1.regs .rcx _ cx0).trans (r15_add1 hP.r15))) fun _ h => .inl h
    rw [hw _ (by decide), w0, hz]; rfl
  · have hin : cI m i + 7 < (fl8 m i).2.toNat := by
      have h : (ncS 7 .r12).eval E = false := hc1.1
      exact Nat.lt_of_not_le fun hle => by rw [hnc.mpr hle] at h; exact absurd h (by decide)
    have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
      (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp))
      ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 128)), (hkr .rbx (by simp)).trans hP.rbx,
      (hkr .r12 (by simp)).trans hP.r12, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ ax1,
      (hm1.regs .rcx _ cx1).trans (addJ_eval h13 _), hin, hd ▸ hP.xs, hd ▸ hP.fs⟩

/-- **The last read of `F` over `F64`**, then `row`. -/
theorem sB3LW {k : Nat} (hp : Placed code k) (hrow8 : SpecW (Labels.label row8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P186 k m i 7 st) :
    Eventually (wstep (Wt m)) (P201 k m i) st := by
  let E := Env.ofMachine st.data [(Fb m, 1280), ((fl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + 7)), 8)]
    (fun _ => 0) (Host.addrOf (k + 201)).toBitVec
  obtain ⟨hwf, hm, e0⟩ := envB3 hpre hP (Host.addrOf (k + 201)).toBitVec
  obtain ⟨hmF, -⟩ := mapF hpre hP.as.bs.fix.kept
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word st.data.dmem (Fb m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hrc := wB3L_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨hrc, hrg⟩ := hrc
  unfold row8Call at hrc
  ok_split hrc with sp0 cx0 r150 dx0 si0 di0 kp0 w0 ww0
  refine walk_thenW hp wB3L hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wB3L wB3L_w rfl (by decide) (covF hpre)) hP.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
  have hf1 := frR hm1 hwf ww0 (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hw : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wB3L.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  refine row8TailW hrow8 hpre hP.as hP.xs hP.fs (hf1.mono fun p h => lastFr8 h) ?_ hpc1
    ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 120)) (hkr .rbp (by simp)) (hkr .r13 (by simp)) hm1.df
    (hm1.kept hwf) ((hm1.regs .rdi _ di0).trans ((hl 152 (by decide)).trans hP.as.w152))
    ((hm1.regs .rsi _ si0).trans ((hl 144 (by decide)).trans hP.as.w144))
    ((hm1.regs .rdx _ dx0).trans ((hl 136 (by decide)).trans hP.as.w136))
    ((hm1.regs .rcx _ cx0).trans (r15_add1 hP.r15))
  rw [hw _ (by decide), w0, e0]

end

end

end X86.Pilot.NC33Model
