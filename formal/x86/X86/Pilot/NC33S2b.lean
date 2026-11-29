module

public import X86.Pilot.NC33S2

/-!
# `Lanes::fold`'s pool task, the `F64` arm: from the second `row` to `G`'s loop

`s201`: `alpha F` at 480; `s209`: `beta X F` at 224; `s214`: their sum's `reduce` at 480; `s242`: `G`'s loop's head.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_33 X86.Pilot.NC33Walks
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- The factors `mul_base_unreduced` reads, from YMM0 and YMM1 loaded from the frame at `o`. -/
theorem facOf [Labels] {E : Env} {d : MachineData} {o : Nat} (h0 : d.zmms.get512 .mm0 = (ld4 o).eval E)
    (h1 : d.zmms.get512 .mm1 = (ld4 (o + 32)).eval E) {v : Nat → BitVec 64}
    (hl : ∀ e < 8, E.load 0 (o + 8 * e) 8 = v e) : ∀ e < 8, MulBaseUnreduced.factor d e = v e := by
  intro e he
  unfold MulBaseUnreduced.factor
  by_cases h4 : e < 4
  · simp only [h4, ↓reduceIte]
    rw [h0, Nat.mod_eq_of_lt h4, ld4_lane E o h4]
    exact hl e he
  · simp only [h4, ↓reduceIte]
    rw [h1, ld4_lane E _ (Nat.mod_lt _ (by decide)), show o + 32 + 8 * (e % 4) = o + 8 * e by omega]
    exact hl e he

section
variable [Host]

def B1 (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, ∀ h < 2, word d (Fb m + BitVec.ofNat 64 (480 + aoff e c h)) = accF8 m i e c h
def B2 (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, ∀ h < 2, word d (Fb m + BitVec.ofNat 64 (224 + aoff e c h)) = accX8 m i e c h
def RD8 (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, word d (Fb m + BitVec.ofNat 64 (480 + (16 * e + 8 * c))) = rdF8 m i e c

structure P209 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 209)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (gl8 m i).1
  r15 : st.data.regs.get64 .r15 = (gl8 m i).2
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 480
  xs : XS8 m i 8 st.data.dmem
  b1 : B1 m i st.data.dmem

structure P214 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 214)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (gl8 m i).1
  r15 : st.data.regs.get64 .r15 = (gl8 m i).2
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 480
  b1 : B1 m i st.data.dmem
  b2 : B2 m i st.data.dmem

structure P242 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 242)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (gl8 m i).1
  r15 : st.data.regs.get64 .r15 = (gl8 m i).2
  rd : RD8 m i st.data.dmem

/-- At `G`'s loop's head over `F64`, index `j`. -/
structure P245 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 245)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (gl8 m i).1
  r15 : st.data.regs.get64 .r15 = (gl8 m i).2
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 j
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 i
  r8 : st.data.regs.get64 .r8 = lnP m
  rd : RD8 m i st.data.dmem
  gs : GS8 m i j st.data.dmem

/-- **`alpha F` over `F64`.** -/
theorem s201 {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P201 k m i st) :
    Eventually (step1 Host.exe) (P209 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 209)).toBitVec
  ok_split wN1_ok with hsp hkp hbx h15 h14 hdi hsi hv0 hv1 hww hrg
  refine walk_then hp wN1 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.as.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  refine mbucall hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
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
theorem s209 {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P209 k m i st) :
    Eventually (step1 Host.exe) (P214 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 214)).toBitVec
  ok_split wN2_ok with hsp hkp hdi hsi hv0 hv1 hww hrg
  refine walk_then hp wN2 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frR hm1 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (lim1 _ _)
  have hB1 : Bs m i st1 := bs_keep hpre hP.as.bs hf1 (fun p hp => .inl (by have := fr120 hp; unfold FR at *; omega))
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf)
  refine mbucall hmul hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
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
theorem s214 {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hP : P214 k m i st) :
    Eventually (step1 Host.exe) (P242 k m i) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp (Host.addrOf (k + 242)).toBitVec
  have hrc := wRd2_ok
  unfold redCall at hrc
  ok_split hrc with hsp hkp hdi hsi hst hww hrg
  refine walk_then hp wRd2 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
  refine redcall hred hpre hB1 hpc1 ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120))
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
theorem s242 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hP : P242 k m i st) : Eventually (step1 Host.exe) (P245 k m i 0) st := by
  obtain ⟨hwf, hm, hl⟩ := envF hpre hP.as.bs.fix.kept hP.as.rsp 0
  ok_split wG1_ok with hsp hkp hax hdx h8 hmem hrg
  refine walk_then hp wG1 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  exact ⟨hpc1, as_keep hpre hP.as (SameOutside.of_eq hd (fun _ => False)) (fun p h => h.elim)
    (hkr .rbp (by simp)) hm1.df (hm1.kept hwf) (hkr .r13 (by simp)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128)),
    (hkr .rbx (by simp)).trans hP.rbx, (hkr .r15 (by simp)).trans hP.r15, hm1.regs .rax _ hax,
    (hm1.regs .rdx _ hdx).trans ((hl 184 (by decide)).trans hP.as.bs.w184),
    (hm1.regs .r8 _ h8).trans ((hl 176 (by decide)).trans hP.as.bs.cst.c176), hd ▸ hP.rd,
    fun e he => absurd he (Nat.not_lt_zero _)⟩

end

end

end X86.Pilot.NC33Model
