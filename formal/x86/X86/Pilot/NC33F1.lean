module

public import X86.Pilot.NC33Lanes

/-!
# `Lanes::fold`'s pool task, the `F128` arm: `X F` and `F`

From lane `2 m` (`P47`): `x_at(f, c + j)` for `j < 8` into the frame from 992 (`P56 j` after call `j`), then `f`'s
eight coefficients from `c` into the frame from 1120, zero past the lane's end (`P65 j` at the loop's head, `P69 j` at
an element's read), then `row` for lane `2 m + 1` (`P88`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAtF128 (hAt2 xAt2)

@[expose] public section

/-- `j + R13`'s value. -/
theorem addJ_eval [Labels] {E : Env} {c : Nat} (h : (Sym.reg .r13).eval E = BitVec.ofNat 64 c) (j : Nat) :
    (addJ j).eval E = BitVec.ofNat 64 (c + j) := by
  unfold addJ
  split
  · rename_i hj
    subst hj
    exact h
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 j) ((Sym.reg .r13).eval E) = _
    rw [h]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add, Nat.add_comm]

/-- The loop's test: `c + j` past the lane's end. -/
theorem nc_iff [Labels] {E : Env} {c j : Nat} (hc : c + j < 2 ^ 64) (h13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 c)
    {lim : Reg64} {x : BitVec 64} (hl : (Sym.reg lim).eval E = x) : (ncS j lim).eval E = true ↔ x.toNat ≤ c + j := by
  unfold ncS
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, Nat.not_lt]
  rw [addJ_eval h13, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

section
variable [Host]

/-- The coefficient and seven more fit: the stride is a multiple of eight. -/
theorem cI_lt {m : MachineData} (hpre : Pre m) (i : Nat) : cI m i + 8 ≤ Sn m := by
  have h1 := hpre.s8
  have h2 := hpre.sNz
  have h3 : cI m i < Sn m := Nat.mod_lt _ (by omega)
  have h4 : cI m i % 8 = 0 := by
    unfold cI
    rw [Nat.mod_mod_of_dvd (8 * i) (Nat.dvd_of_mod_eq_zero h1)]
    omega
  omega

theorem cI_w {m : MachineData} (hpre : Pre m) (i : Nat) {j : Nat} (hj : j < 8) : cI m i + j < 2 ^ 64 := by
  have := cI_lt hpre i
  have := (Sw m).isLt
  unfold Sn at *
  omega

/-- What the `F128` arm keeps between its walks: `self` not `Stack`, RSP, the coefficient, `row`'s arguments. -/
structure AF (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  bs : Bs m i st
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 128
  nstk : stk m = false
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i)
  w136 : word st.data.dmem (Fb m + BitVec.ofNat 64 136) = lw m 16
  w144 : word st.data.dmem (Fb m + BitVec.ofNat 64 144) = lw m 8
  w152 : word st.data.dmem (Fb m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (2 * mI m i)
  w216 : word st.data.dmem (Fb m + BitVec.ofNat 64 216) = lw m 32

/-- `X F`'s first `n` coefficients in the frame from 992. -/
def XS (m : MachineData) (i n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (Fb m + BitVec.ofNat 64 (992 + 16 * e)) = (xE m i e).1 ∧
    word d (Fb m + BitVec.ofNat 64 (1000 + 16 * e)) = (xE m i e).2
/-- `F`'s first `n` coefficients in the frame from 1120. -/
def FS (m : MachineData) (i n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (Fb m + BitVec.ofNat 64 (1120 + 16 * e)) = (fE m i e).1 ∧
    word d (Fb m + BitVec.ofNat 64 (1128 + 16 * e)) = (fE m i e).2

theorem af_keep {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hA : AF m i st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → FR m 0 136 p ∨ FR m 224 1280 p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hsp : rspOf st'.data = Fb m + BitVec.ofNat 64 128) : AF m i st' := by
  have hw : ∀ o, 136 ≤ o → o + 8 ≤ 224 → word st'.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf (by omega) fun p hp => by
    rcases hX p hp with h | h <;> unfold FR at h <;> omega
  refine ⟨bs_keep hpre hA.bs hf (fun p hp => ?_) hrbp hdf hk, hsp, hA.nstk, hr13.trans hA.r13,
    (hw 136 (by decide) (by decide)).trans hA.w136, (hw 144 (by decide) (by decide)).trans hA.w144,
    (hw 152 (by decide) (by decide)).trans hA.w152, (hw 216 (by decide) (by decide)).trans hA.w216⟩
  rcases hX p hp with h | h <;> unfold FR at h ⊢ <;> omega

theorem xs_keep {m : MachineData} (hpre : Pre m) {i n : Nat} (hn : n ≤ 8) {d d' : DataMem} (h : XS m i n d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (Fb m).toNat + 992 ∨ (Fb m).toNat + 992 + 16 * n ≤ p.toNat) : XS m i n d' :=
  fun e he => ⟨(keepF hpre hf (o := 992 + 16 * e) (by omega) fun p hp => by rcases hX p hp with h | h <;> omega).trans
    (h e he).1, (keepF hpre hf (o := 1000 + 16 * e) (by omega) fun p hp => by
      rcases hX p hp with h | h <;> omega).trans (h e he).2⟩

theorem fs_keep {m : MachineData} (hpre : Pre m) {i n : Nat} (hn : n ≤ 8) {d d' : DataMem} (h : FS m i n d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (Fb m).toNat + 1120 ∨ (Fb m).toNat + 1120 + 16 * n ≤ p.toNat) : FS m i n d' :=
  fun e he => ⟨(keepF hpre hf (o := 1120 + 16 * e) (by omega) fun p hp => by rcases hX p hp with h | h <;> omega).trans
    (h e he).1, (keepF hpre hf (o := 1128 + 16 * e) (by omega) fun p hp => by
      rcases hX p hp with h | h <;> omega).trans (h e he).2⟩

/-- **`x_at` at `c + j` over lane `2 m`**: from a call leaf, RSP 120 into the frame, back at 56 with its value; only
the frame below 120 written. -/
theorem xcall {k : Nat} (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {st1 : MachineState} {env : Env} (hB : Bs m i st1) (hnstk : stk m = false)
    (hpc : Stop.Ok env k st1 (.call xatL 56)) (hsp : rspOf st1.data = Fb m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = (fl m i).1) (hsi : st1.data.regs.get64 .rsi = (fl m i).2) {j : Nat}
    (hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (cI m i + j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 56) → rspOf st2.data = Fb m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = (xE m i j).1 → st2.data.regs.get64 .rdx = (xE m i j).2 →
      SameOutside st1.data.dmem st2.data.dmem (FR m 0 120) → Saved st1.data st2.data →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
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
    refine ⟨?_, ?_, hpre.xMap.of_kept hk, hpre.xNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  refine call_leaf hpc hxat hP fun st2 hpc2 hsp2 hq => ?_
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

/-- Back from `x_at` number `j`: `X F`'s first `j` coefficients stored, coefficient `j` in RAX:RDX. -/
structure P56 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (fl m i).1
  r12 : st.data.regs.get64 .r12 = (fl m i).2
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * j)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 j
  rax : st.data.regs.get64 .rax = (xE m i j).1
  rdx : st.data.regs.get64 .rdx = (xE m i j).2
  xs : XS m i j st.data.dmem

/-- **The first `x_at`.** -/
theorem s47 {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P47 k m i st) :
    Eventually (step1 Host.exe) (P56 k m i 0) st := by
  have hA : AF m i st := ⟨hP.bs, hP.rsp, hP.nstk, hP.r13, hP.w136, hP.w144, hP.w152, hP.w216⟩
  obtain ⟨hwf, hm, hl⟩ := envF hpre hA.bs.fix.kept hA.rsp (Host.addrOf (k + 56)).toBitVec
  ok_split wR1_ok with hsp hkp hbx h12 hdi hsi hdx h14 h15 hww hrg
  refine walk_then hp wR1 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
  refine xcall hxat hpre hB1 hA.nstk hpc1 hsp1 ((hm1.regs .rdi _ hdi).trans hP.rax)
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

end

end

end X86.Pilot.NC33Model
