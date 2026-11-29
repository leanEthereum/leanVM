module

public import X86.Pilot.NC33F2

/-!
# `Lanes::fold`'s pool task, the `F128` arm: from the second `row` to `G`'s loop

`s88`: `alpha F` at 480; `s95`: `beta X F` at 224; `s99`: their sum's `reduce` at 480; `s127`: `G`'s loop's head.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [Host]

def A1 (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, ∀ q < 2, word d (Fb m + BitVec.ofNat 64 (480 + aoff e c q)) = accF m i e c q
def A2 (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, ∀ q < 2, word d (Fb m + BitVec.ofNat 64 (224 + aoff e c q)) = accX m i e c q
def RD (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, word d (Fb m + BitVec.ofNat 64 (480 + (16 * e + 8 * c))) = rdF m i e c
def GS (m : MachineData) (i n : Nat) (d : DataMem) : Prop :=
  ∀ e < n, word d (Fb m + BitVec.ofNat 64 (224 + 16 * e)) = (gE m i e).1 ∧
    word d (Fb m + BitVec.ofNat 64 (232 + 16 * e)) = (gE m i e).2

structure P95 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 95)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (gl m i).1
  r15 : st.data.regs.get64 .r15 = (gl m i).2
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 480
  xs : XS m i 8 st.data.dmem
  a1 : A1 m i st.data.dmem

structure P99 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 99)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (gl m i).1
  r15 : st.data.regs.get64 .r15 = (gl m i).2
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 480
  a1 : A1 m i st.data.dmem
  a2 : A2 m i st.data.dmem

structure P127 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 127)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (gl m i).1
  r15 : st.data.regs.get64 .r15 = (gl m i).2
  rd : RD m i st.data.dmem

/-- At `G`'s loop's head, index `j`. -/
structure P130 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 130)
  af : AF m i st
  rbx : st.data.regs.get64 .rbx = (gl m i).1
  r15 : st.data.regs.get64 .r15 = (gl m i).2
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j
  r8 : st.data.regs.get64 .r8 = lnP m
  rd : RD m i st.data.dmem
  gs : GS m i j st.data.dmem

omit [Host] in
/-- A walk whose only write is the return address. -/
theorem fr120 {m : MachineData} {p : BitVec 64}
    (h : ∃ q ∈ [((0 : Nat), 120, 128)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) :
    FR m 120 128 p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact ⟨h1, h2⟩

/-- **`alpha F`.** -/
theorem s88 {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P88 k m i st) :
    Eventually (step1 Host.exe) (P95 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp (Host.addrOf (k + 95)).toBitVec
  ok_split wM1_ok with hsp hkp hbx h15 h14 hdi hsi hdx hww hrg
  refine walk_then hp wM1 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hw1 : ∀ o, 128 ≤ o → o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf1 (by omega) fun p hp => by
    have := fr120 hp; unfold FR at this; omega
  refine mucall hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans ((hl 168 (by decide)).trans hP.af.bs.cst.c168)) hpre.aMap hpre.aNw hpre.aK
    hpre.oAl.symm hpre.aAl ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 1120))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 480)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  have hX : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + q.2.2) ∨
      FR m 480 (480 + 256) p → FR m 0 136 p ∨ FR m 224 1280 p := fun p hp => by
    rcases hp with hp | hp
    · have := fr120 hp; unfold FR at *; omega
    · unfold FR at *; omega
  refine ⟨hpc2, af_keep hpre hP.af (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hP.rax),
    (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans hP.rdx),
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 480)),
    xs_keep hpre (by omega) hP.xs (hf1.trans hf2) (fun p hp => by
      rcases hp with hp | hp
      · have := fr120 hp; unfold FR at *; omega
      · unfold FR at *; omega), fun e he c hc q hq => ?_⟩
  rw [hv e he c hc q hq, hw1 _ (by omega) (by omega), hw1 _ (by omega) (by omega), (hP.fs e he).1,
    show 1120 + 16 * e + 8 = 1128 + 16 * e by omega, (hP.fs e he).2]
  rfl

/-- **`beta X F`.** -/
theorem s95 {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P95 k m i st) :
    Eventually (step1 Host.exe) (P99 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp (Host.addrOf (k + 99)).toBitVec
  ok_split wM2_ok with hsp hkp hdi hsi hdx hww hrg
  refine walk_then hp wM2 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hw1 : ∀ o, 128 ≤ o → o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 => keepF hpre hf1 (by omega) fun p hp => by
    have := fr120 hp; unfold FR at this; omega
  refine mucall hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans ((hl 160 (by decide)).trans hP.af.bs.cst.c160)) hpre.bMap hpre.bNw hpre.bK
    hpre.oB.symm hpre.bAl ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 224)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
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
  refine ⟨hpc2, af_keep hpre hP.af (hf1.trans hf2) hX ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15),
    (hsv2.1 .r14 rfl).trans ((hkr .r14 (by simp)).trans hP.r14), fun e he c hc q hq => ?_,
    fun e he c hc q hq => ?_⟩
  · rw [hk2 _ (by omega) (by have := aoff_lt he hc hq; omega)]
    exact hP.a1 e he c hc q hq
  · rw [hv e he c hc q hq, hw1 _ (by omega) (by omega), hw1 _ (by omega) (by omega), (hP.xs e he).1,
      show 992 + 16 * e + 8 = 1000 + 16 * e by omega, (hP.xs e he).2]
    rfl

/-- **The sum's `reduce`.** -/
theorem s99 {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P99 k m i st) :
    Eventually (step1 Host.exe) (P127 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp (Host.addrOf (k + 127)).toBitVec
  have hrc := wRd_ok
  unfold redCall at hrc
  ok_split hrc with hsp hkp hdi hsi hst hww hrg
  refine walk_then hp wRd hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim2 _ _ _ _)
  have hX1 : ∀ p, (∃ q ∈ [((0 : Nat), 120, 128), (0, 736, 992)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (Fb m).toNat + q.2.2) → FR m 120 128 p ∨ FR m 736 992 p := fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hB1 : Bs m i st1 := bs_keep hpre hP.af.bs hf1 (fun p hp => by
      rcases hX1 p hp with h | h <;> unfold FR at * <;> omega) (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  have hw1 : ∀ o, o + 8 ≤ 1280 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wRd.S0.mem 0 o 8).eval (Env.ofMachine st.data [(Fb m, 1280)] (fun _ => 0)
        (Host.addrOf (k + 127)).toBitVec) := fun o ho => hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  have hsum : ∀ e < 8, ∀ c < 2, ∀ q < 2, word st1.data.dmem (Fb m + BitVec.ofNat 64 (736 + aoff e c q)) =
      accX m i e c q ^^^ accF m i e c q := fun e he c hc q hq => by
    have hw : 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) < 256 := by omega
    have h := beq_iff_eq.mp (List.all_eq_true.mp hst _ (List.mem_range.mpr (show
      8 * (e / 2) + 4 * c + 2 * (e % 2) + q < 32 by omega)))
    rw [show 736 + aoff e c q = 736 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) by unfold aoff; omega,
      hw1 _ (by omega), h]
    show BinOp.apply .xor .W64 ((Sym.load 0 _ 8).eval _) ((Sym.load 0 _ 8).eval _) = _
    rw [hl _ (by omega), hl _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 224 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 224 + aoff e c q by unfold aoff; omega,
      show 480 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 480 + aoff e c q by unfold aoff; omega,
      hP.a2 e he c hc q hq, hP.a1 e he c hc q hq]
  refine redcall hred hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 736)) ((hm1.regs .rdi _ hdi).trans hP.r14)
    fun st2 hpc2 hsp2 hv hf2 hsv2 => .done _ ?_
  refine ⟨hpc2, af_keep hpre hP.af (hf1.trans hf2) (fun p hp => by
      rcases hp with hp | hp
      · rcases hX1 p hp with h | h <;> unfold FR at * <;> omega
      · unfold FR at *; omega) ((hsv2.1 .rbp rfl).trans (hkr .rbp (by simp)))
    (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1) ((hsv2.1 .r13 rfl).trans (hkr .r13 (by simp))) hsp2,
    (hsv2.1 .rbx rfl).trans ((hkr .rbx (by simp)).trans hP.rbx),
    (hsv2.1 .r15 rfl).trans ((hkr .r15 (by simp)).trans hP.r15), fun e he c hc => ?_⟩
  rw [hv e he c hc, hsum e he c hc 0 (by decide), hsum e he c hc 1 (by decide)]
  rfl

/-- **To `G`'s loop.** -/
theorem s127 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P127 k m i st) : Eventually (step1 Host.exe) (P130 k m i 0) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.af.bs.fix.kept hP.af.rsp 0
  ok_split wG0_ok with hsp hkp hax hcx h8 hmem hrg
  refine walk_then hp wG0 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  exact ⟨hpc1, af_keep hpre hP.af (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128)),
    (hkr .rbx (by simp)).trans hP.rbx, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ hax,
    hm1.regs .rcx _ hcx, (hm1.regs .r8 _ h8).trans ((hl 176 (by decide)).trans hP.af.bs.cst.c176), hd ▸ hP.rd,
    fun e he => absurd he (Nat.not_lt_zero _)⟩

end

end

end X86.Pilot.NC33Model
