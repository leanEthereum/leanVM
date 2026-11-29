module

public import X86.Pilot.NC33F2e

/-!
# `Lanes::fold`'s pool task, the `F64` arm: `X F`

From lane `2 m` of `Stack`'s words (`P169`): `x_at(f, c + j)` over `F64` for `j < 8` into the frame from 992 (`P177 j`
after call `j`), then `F`'s loop's head (`P182 0`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAt (hAt xAt)

@[expose] public section

section
variable [Host]

/-- What the `F64` arm keeps between its walks. -/
structure AS (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  bs : Bs m i st
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 128
  isStk : stk m = true
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i)
  w136 : word st.data.dmem (Fb m + BitVec.ofNat 64 136) = lw m 32
  w144 : word st.data.dmem (Fb m + BitVec.ofNat 64 144) = lw m 24
  w152 : word st.data.dmem (Fb m + BitVec.ofNat 64 152) = lw m 16

def XS8 (m : MachineData) (i n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (Fb m + BitVec.ofNat 64 (992 + 8 * e)) = x8 m i e
def FS8 (m : MachineData) (i n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (Fb m + BitVec.ofNat 64 (1120 + 8 * e)) = f8 m i e
def GS8 (m : MachineData) (i n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (Fb m + BitVec.ofNat 64 (736 + 8 * e)) = g8 m i e

theorem as_keep {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hA : AS m i st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → FR m 0 136 p ∨ FR m 224 1280 p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hsp : rspOf st'.data = Fb m + BitVec.ofNat 64 128) : AS m i st' := by
  have hw : ∀ o, 136 ≤ o → o + 8 ≤ 224 → word st'.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf (by omega) fun p hp => by
    rcases hX p hp with h | h <;> unfold FR at h <;> omega
  refine ⟨bs_keep hpre hA.bs hf (fun p hp => ?_) hrbp hdf hk, hsp, hA.isStk, hr13.trans hA.r13,
    (hw 136 (by decide) (by decide)).trans hA.w136, (hw 144 (by decide) (by decide)).trans hA.w144,
    (hw 152 (by decide) (by decide)).trans hA.w152⟩
  rcases hX p hp with h | h <;> unfold FR at h ⊢ <;> omega

/-- A family of frame words `o0 + 8 e`, `e < n`, kept by a step whose writes miss them. -/
theorem ws_keep {m : MachineData} (hpre : Pre m) {o0 n : Nat} (hn : o0 + 8 * n ≤ 1280) {v : Nat → BitVec 64}
    {d d' : DataMem} (h : ∀ e < n, word d (Fb m + BitVec.ofNat 64 (o0 + 8 * e)) = v e) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ p, X p → p.toNat < (Fb m).toNat + o0 ∨ (Fb m).toNat + o0 + 8 * n ≤ p.toNat) :
    ∀ e < n, word d' (Fb m + BitVec.ofNat 64 (o0 + 8 * e)) = v e :=
  fun e he => (keepF hpre hf (o := o0 + 8 * e) (by omega) fun p hp => by
    rcases hX p hp with h | h <;> omega).trans (h e he)

omit [Host] in
theorem ws_succ {m : MachineData} {o0 j : Nat} {v : Nat → BitVec 64} {d : DataMem}
    (h : ∀ e < j, word d (Fb m + BitVec.ofNat 64 (o0 + 8 * e)) = v e)
    (h0 : word d (Fb m + BitVec.ofNat 64 (o0 + 8 * j)) = v j) :
    ∀ e < j + 1, word d (Fb m + BitVec.ofNat 64 (o0 + 8 * e)) = v e := fun e he => by
  rcases Nat.lt_or_ge e j with h' | h'
  · exact h e h'
  · obtain rfl : e = j := by omega
    exact h0

/-- **`x_at` over `F64` at `c + j` of lane `2 m`**, from a call leaf with RSP 120 into the frame. -/
theorem x8call {k : Nat} (hxat : Spec (Labels.label xat8L) XmulXAt.Pre XmulXAt.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1) (hs : stk m = true)
    (hpc : Stop.Ok env k st1 (.call xat8L 177)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = (fl8 m i).1) (hsi : st1.data.regs.get64 .rsi = (fl8 m i).2) {j : Nat}
    (hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (cI m i + j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 177) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = x8 m i j → st2.data.dmem = st1.data.dmem → Saved st1.data st2.data →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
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
    refine ⟨?_, ?_, hpre.xMap.of_kept hk, hpre.xNw, ?_, ?_, ?_, ?_, ?_⟩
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
  refine call_leaf hpc hxat hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hd2, hsv2⟩ := hq
  have hie : i ≤ eOf m := Nat.le_of_lt hB.lt
  have hval : xAt st1.data.dmem (fl8 m i).1 (fl8 m i).2.toNat XT (BitVec.ofNat 64 (cI m i + j)) =
      xAt m.dmem (fl8 m i).1 (fl8 m i).2.toNat XT (BitVec.ofNat 64 (cI m i + j)) :=
    xAt_congr (hAt_ro hpre hie hB.frame hsub) (fun t ht => xt_ro hpre hie hB.frame ht) _
  have hc : XmulXAt.cOf st1.data = BitVec.ofNat 64 (cI m i + j) := hdx
  refine cont st2 hpc2 (rsp_back hsp hsp2) ?_ hd2 hsv2
  rw [hax, hsl, hln, hc, hval]
  rfl

/-- Back from `x_at` number `j` over `F64`. -/
structure P177 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 177)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (fl8 m i).1
  r12 : st.data.regs.get64 .r12 = (fl8 m i).2
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 j
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (2 * mI m i)
  rax : st.data.regs.get64 .rax = x8 m i j
  xs : XS8 m i j st.data.dmem

/-- At `F`'s loop's head over `F64`, index `j`. -/
structure P182 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 182)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (fl8 m i).1
  r12 : st.data.regs.get64 .r12 = (fl8 m i).2
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (2 * mI m i)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 j
  xs : XS8 m i 8 st.data.dmem
  fs : FS8 m i j st.data.dmem

/-- **The first `x_at` over `F64`.** -/
theorem s169 {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xat8L) XmulXAt.Pre XmulXAt.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P169 k m i st) :
    Eventually (step1 Host.exe) (P177 k m i 0) st := by
  have hA : AS m i st := ⟨hP.bs, hP.rsp, hP.isStk, hP.r13, hP.w136, hP.w144, hP.w152⟩
  obtain ⟨hwf, hm, hl⟩ := envF hpre hA.bs.fix.kept hA.rsp (Host.addrOf (k + 177)).toBitVec
  ok_split wS1_ok with hsp hkp hbx h12 hdi hsi hdx h14 hww hrg
  refine walk_then hp wS1 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hA.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  refine x8call hxat hpre hB1 hA.isStk hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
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
theorem sY {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xat8L) XmulXAt.Pre XmulXAt.Post)
    {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 7) (st : MachineState) (hP : P177 k m i j st) :
    Eventually (step1 Host.exe) (P177 k m i (j + 1)) st := by
  obtain ⟨lf, hw, hok⟩ := wY_some hj
  unfold yLeaf at hok
  ok_split hok with hstop hrg hdi hsi hdx hsp h14 hkp h992 hww
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) (Host.addrOf (k + 177)).toBitVec
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 177)).toBitVec
  have hm : Match E (SY j) st.data := envJ hpre hP.as.rsp _ ⟨hP.r14, trivial⟩
  refine walk_then hp hw hwf (by simp only [AllOf, hstop, Stop.RetOk, and_true]; rfl) hP.pc hm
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
  refine x8call hxat hpre hB1 hP.as.isStk hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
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
theorem sYL {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P177 k m i 7 st) : Eventually (step1 Host.exe) (P182 k m i 0) st := by
  let E := Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0) 0
  obtain ⟨hwf, -, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp 0
  have hm : Match E (SY 7) st.data := envJ hpre hP.as.rsp _ ⟨hP.r14, trivial⟩
  ok_split wYL_ok with hsp hkp hax h1048 hww hrg
  refine walk_then hp wYL hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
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

end

end

end X86.Pilot.NC33Model
