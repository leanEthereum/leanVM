module

public import X86.Pilot.ConstraintsProveAccum2
import all X86.Pilot.ConstraintsProveWalksB
import all X86.Pilot.ConstraintsProveWalksE
import all X86.Pilot.ConstraintsProveWalksU
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a table's message accumulated, 463 to 159 (`AccumOk`)

Walk `w463`: `u` stored, the endpoint chosen (`p0` when `zeta_m ≠ 0`, else `p1`), `field::mul` by the weight;
`w477`: added to `p`'s endpoint, `field::mul` of the quadratic coefficient; `w486`, `w156`: added, the next table.
-/

namespace X86.Pilot.ConstraintsProveAccum3

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveAccumDefs X86.Pilot.ConstraintsProveAccum1 X86.Pilot.ConstraintsProveAccum2
open X86.Pilot.ConstraintsProveWalksU X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksE (S477 w477 w477_ok S486 w486 w486_ok)
open X86.Pilot.ConstraintsProveWalksB (S156 w156 w156_ok)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

theorem ite_eval [Labels] (E : Env) (c : SBool) (a b : Sym) :
    (Sym.ite c a b).eval E = if c.eval E then a.eval E else b.eval E := rfl

theorem bin_eval [Labels] (E : Env) (o : BinOp) (w : Width) (a b : Sym) :
    (Sym.bin o w a b).eval E = BinOp.apply o w (a.eval E) (b.eval E) := rfl

theorem reg_eval [Labels] (d : MachineData) (R : List (BitVec 64 × Nat)) (v : Nat → BitVec 64) (ret : BitVec 64)
    (r : Reg64) : (Sym.reg r).eval (Env.ofMachine d R v ret) = reg d r := rfl

theorem xof_sub {m : MachineData} {l l' : List (Nat × Nat × Nat)} (h : ∀ p ∈ l, p ∈ l') {q : BitVec 64} :
    Xof m l q → Xof m l' q := fun ⟨p, hp, a, b⟩ => ⟨p, h p hp, a, b⟩

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim3 : List (Nat × Nat × Nat) :=
  [(0, 24, 32), (0, 48, 56), (0, 64, 80), (0, 328, 336), (0, 336, 344), (0, 768, 776)]

/-- An `R0`-based environment over a state with what every cut keeps, and its frame loads. -/
theorem env0 (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret).WF ∧
    Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) ((init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5)
      st.data ∧
    ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) =
      word st.data.dmem (fa m o) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hwf : (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret).WF :=
    Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  refine ⟨hwf, ?_, fun o ho => ?_⟩
  · have h0 : Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) (init [832] [(.rsp, .ptr 0 32)])
        st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hB.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  · rw [show (Sym.load 0 (o + 32) 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret) =
      (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) ret).load 0 (o + 32) 8 from rfl,
      load_eq (r := 0) rfl m0 (by omega), r0_add]

/-- **463 to 159.** -/
theorem fromA463 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {t : Nat} {st : MachineState} (h : A463 k K m tp j s t st) :
    Eventually stepX (C159 k K m tp j s (t + 1)) st := by
  have hB := h.bd
  have hrg := h.regs
  simp only [List.cons.injEq, and_true] at hrg
  obtain ⟨rax0, rcx0, rdx0, r100, rdi0, r80, r150, r130, r120, rsi0, r140, rbx0⟩ := hrg
  have hv := acc_vals m j s t h.joins
  have wA : ∀ o v, (o, v) ∈ wsA m tp j s t → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  have wM : ∀ o v, (o, v) ∈ wsM m tp j s t → word st.data.dmem (fa m o) = v := fun o v hv => h.wm _ hv
  have wQ : ∀ o v, (o, v) ∈ eW 640 152 (sumsOf m j s t).2.2 → word st.data.dmem (fa m o) = v :=
    fun o v hv => h.wq _ hv
  -- Walk `w463`: the endpoint's product by the weight.
  obtain ⟨hwf, hm, ld⟩ := env0 hpre hB (Host.addrOf (k + 477)).toBitVec
  ok_split w463_ok with kp1 _r131 cx1 dx1 di1 sp1 r151 _ra1 m72 m64 ww1 rg1
  refine walk_then hp w463 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rax, .rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14], reg d1 q = reg st.data q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32), (0, 64, 80)]) :=
    frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  obtain ⟨hP1, hQ1⟩ := mul_call hpre hB hf1 (fun q hq => xof_lo hpre (by decide) hq) hk1 hsp1
  have hcz : (SBool.not (.cmp .eq .W64 (.load 0 680 8) (.lit 0))).eval
      (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 477)).toBitVec) =
      !decide ((zetaOf m).getD (mOf m j) 0 = 0) := by
    show (!CmpOp.apply .eq .W64 ((Sym.load 0 (648 + 32) 8).eval _) (BitVec.ofNat 64 0)) = _
    rw [ld 648 (by decide), wM 648 (FieldPowers.lo ((zetaOf m).getD (mOf m j) 0) |||
      FieldPowers.hi ((zetaOf m).getD (mOf m j) 0)) (by simp [wsM]), eqB]
    exact congrArg (!·) (decide_eq_decide.mpr (orz _))
  have pa : pair (reg d1 .rsi) (reg d1 .rdi) = (s.tabs.getD t tab0).weight := by
    rw [kp .rsi (by simp), show reg d1 .rdi = _ from hm1.regs .rdi _ di1]
    show pair (reg st.data .rsi) (reg st.data .r12) = _
    rw [rsi0, r120, pair_lohi]
  have pb : pair (reg d1 .rcx) (reg d1 .rdx) = if (zetaOf m).getD (mOf m j) 0 = 0 then
      (sumsOf m j s t).2.1 ^^^ (s.tabs.getD t tab0).air.form.constant else
      (sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant := by
    rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx1, show reg d1 .rdx = _ from hm1.regs .rdx _ dx1, ite_eval,
      ite_eval, hcz, bin_eval, bin_eval, reg_eval, reg_eval, reg_eval, reg_eval, reg_eval, reg_eval]
    by_cases hz : (zetaOf m).getD (mOf m j) 0 = 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [xorB, xorB, r130, r100, r150, rdx0, pair_x]
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte]
      rw [r80, rdi0, pair_lohi]
  refine call_leaf hpc1 hc.mul hP1 fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hd2, hax2, hdx2, hsv2⟩ := hQ1 st2.data hq2
  rw [pa, pb] at hax2 hdx2
  obtain ⟨hB2, hf2, hk2⟩ := after_mul (pc := st2.pc) hpre hB (by decide) hf1 hk1 hm1.df hsp1 (kp .rbp (by simp))
    hd2 hsv2 hsp2
  have cs2 : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv2.1
  -- Walk `w477`: `p`'s endpoint, the quadratic coefficient's product.
  obtain ⟨hwf3, hm3, ld3⟩ := env0 hpre hB2 (Host.addrOf (k + 486)).toBitVec
  ok_split w477_ok with kp3 cx3 dx3 si3 di3 sp3 r143 _ra3 m48 ww3 _rg3
  refine walk_then hp w477 hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨hm3', _, hpc3⟩ => ?_, trivial⟩
  have kp3' : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], reg d3 q =
      reg st2.data q := fun q hq => hm3'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
  have hf3 : SameOutside st2.data.dmem d3.dmem (Xof m [(0, 24, 32), (0, 48, 56)]) :=
    frR hm3' hwf3 ww3 (r := 0) rfl (by decide)
  have hk3 : Kept st2.data.dmem d3.dmem := hm3'.kept hwf3
  have hsp3 : rspOf d3 = R0 m + BitVec.ofNat 64 24 := (hm3'.regs .rsp _ sp3).trans (eval_ptr rfl 24)
  obtain ⟨hP3, hQ3⟩ := mul_call hpre hB2 hf3 (fun q hq => xof_lo hpre (by decide) hq) hk3 hsp3
  have k2 : ∀ o, o + 8 ≤ 800 → missW [(0, 24, 32), (0, 64, 80)] o = true →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hm => kw hpre hf2 ho hm
  have pa3 : pair (reg d3 .rsi) (reg d3 .rdi) = (s.tabs.getD t tab0).weight := by
    rw [show reg d3 .rsi = _ from hm3'.regs .rsi _ si3, show reg d3 .rdi = _ from hm3'.regs .rdi _ di3]
    show pair (reg st2.data .r15) (reg st2.data .r12) = _
    rw [cs2 .r15 rfl, cs2 .r12 rfl, show reg d1 .r15 = _ from hm1.regs .r15 _ r151, kp .r12 (by simp)]
    show pair (reg st.data .rsi) (reg st.data .r12) = _
    rw [rsi0, r120, pair_lohi]
  have pb3 : pair (reg d3 .rcx) (reg d3 .rdx) = (sumsOf m j s t).2.2 := by
    rw [show reg d3 .rcx = _ from hm3'.regs .rcx _ cx3, show reg d3 .rdx = _ from hm3'.regs .rdx _ dx3]
    show pair ((Sym.load 0 (152 + 32) 8).eval _) ((Sym.load 0 (640 + 32) 8).eval _) = _
    rw [ld3 152 (by decide), ld3 640 (by decide), k2 152 (by decide) (by decide), k2 640 (by decide) (by decide),
      wQ 152 (FieldPowers.hi (sumsOf m j s t).2.2) (by simp [eW]),
      wQ 640 (FieldPowers.lo (sumsOf m j s t).2.2) (by simp [eW]), pair_lohi]
  refine call_leaf hpc3 hc.mul hP3 fun st4 hpc4 hsp4 hq4 => ?_
  obtain ⟨hd4, hax4, hdx4, hsv4⟩ := hQ3 st4.data hq4
  rw [pa3, pb3] at hax4 hdx4
  obtain ⟨hB4, hf4, hk4⟩ := after_mul (pc := st4.pc) hpre hB2 (by decide) hf3 hk3 hm3'.df hsp3
    (kp3' .rbp (by simp)) hd4 hsv4 hsp4
  have cs4 : ∀ q, calleeSaved q = true → reg st4.data q = reg d3 q := hsv4.1
  -- Walk `w486`: `p`'s quadratic coefficient, the next table's cursor; `w156`: stored.
  obtain ⟨hwf5, hm5, ld5⟩ := env0 hpre hB4 0
  ok_split w486_ok with kp5 ax5 sp5 r85 r115 r135 r155 m328 ww5 _rg5
  refine walk_then hp w486 hwf5 (by walk_ret) hpc4 hm5 ⟨fun ⟨d5, pc5⟩ ⟨hm5', _, hpc5⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc5
  have kp5' : ∀ q ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r10, .r12, .r14], reg d5 q =
      reg st4.data q := fun q hq => hm5'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp5 q hq))
  have hf5 : SameOutside st4.data.dmem d5.dmem (Xof m [(0, 328, 336)]) := frR hm5' hwf5 ww5 (r := 0) rfl (by decide)
  have hk5 : Kept st4.data.dmem d5.dmem := hm5'.kept hwf5
  have hsp5 : rspOf d5 = G m := (hm5'.regs .rsp _ sp5).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hB5 : Body K m ⟨d5, pc5⟩ := body_lo hpre hB4 hf5 (fun q hq => xof_lo hpre (by decide) hq) hk5 hm5'.df hsp5
    ((kp5' .rbp (by simp)).trans hB4.rbp)
  have hf05 : SameOutside st.data.dmem d5.dmem (Xof m lim3) := ((hf2.trans hf4).trans hf5).mono fun q hq =>
    hq.elim (fun hq => hq.elim (xof_sub (by decide)) (xof_sub (by decide))) (xof_sub (by decide))
  have k4 : ∀ o, o + 8 ≤ 800 → missW [(0, 24, 32), (0, 48, 56), (0, 64, 80)] o = true →
      word st4.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hm =>
    kw hpre ((hf2.trans hf4).mono fun q hq => hq.elim (xof_sub (by decide)) (xof_sub (by decide))) ho hm
  obtain ⟨hwf7, hm7, -⟩ := env0 hpre hB5 0
  ok_split w156_ok with cs7 kp7 sp7 m768 m336 ww7 _rg7
  refine walk_then hp w156 hwf7 (by walk_ret) hpc5 hm7 ⟨fun ⟨d7, pc7⟩ ⟨hm7', _, hpc7⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc7
  have hf7 : SameOutside d5.dmem d7.dmem (Xof m [(0, 336, 344), (0, 768, 776)]) :=
    frR hm7' hwf7 ww7 (r := 0) rfl (by decide)
  have hk7 : Kept d5.dmem d7.dmem := hm7'.kept hwf7
  have cs7' : ∀ q, calleeSaved q = true → reg d7 q = reg d5 q := fun q hq => hm7'.calleeSaved cs7 q hq
  have kp7' : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11], reg d7 q = reg d5 q :=
    fun q hq => hm7'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp7 q hq))
  have hf07 : SameOutside st.data.dmem d7.dmem (Xof m lim3) := (hf05.trans hf7).mono fun q hq =>
    hq.elim id (xof_sub (by decide))
  have hk07 : Kept st.data.dmem d7.dmem := fun q hq => hk7 q (hk5 q (hk4 q (hk2 q hq)))
  have hL : ∀ q, Xof m lim3 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hsp7 : rspOf d7 = G m := (hm7'.regs .rsp _ sp7).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hps : psAt m d7.dmem = psAt m st.data.dmem :=
    StackOpenPs.psOf_congr fun q hq => hf07 q fun hx => hB.psSt q hq (hL q hx)
  -- The words written.
  have w7 : ∀ o, o + 8 ≤ 800 → missW [(0, 336, 344), (0, 768, 776)] o = true →
      word d7.dmem (fa m o) = word d5.dmem (fa m o) := fun o ho hm =>
    word_congr fun _ hi => hf7 _ (miss_word hpre ho hm hi)
  have w57 : ∀ o, o + 8 ≤ 800 → missW [(0, 328, 336), (0, 336, 344), (0, 768, 776)] o = true →
      word d7.dmem (fa m o) = word st4.data.dmem (fa m o) := fun o ho hm =>
    word_congr fun _ hi => (hf5.trans hf7) _ fun hx => hx.elim (fun hx => miss_word hpre ho hm hi (xof_sub
      (by decide) hx)) (fun hx => miss_word hpre ho hm hi (xof_sub (by decide) hx))
  have w27 : ∀ o, o + 8 ≤ 800 → missW [(0, 24, 32), (0, 48, 56), (0, 328, 336), (0, 336, 344), (0, 768, 776)] o =
      true → word d7.dmem (fa m o) = word st2.data.dmem (fa m o) := fun o ho hm =>
    word_congr fun _ hi => ((hf4.trans hf5).trans hf7) _ fun hx => miss_word hpre ho hm hi (by
      rcases hx with (hx | hx) | hx <;> exact xof_sub (by decide) hx)
  have e7 : ∀ o, o + 8 ≤ 832 → word d7.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w156.S0.mem 0 o 8).eval
      (Env.ofMachine d5 [(R0 m, 832)] (fun _ => 0) 0) := fun o ho =>
    hm7'.word hwf7 (r := 0) (sz := 832) (by rw [_rg7]; rfl) rfl ho
  have u32 : word d7.dmem (fa m 32) = FieldPowers.hi (accOf m j s (t + 1)).2.2 := by
    rw [w27 32 (by decide) (by decide), hd2, ← r0_add,
      hm1.word hwf (r := 0) (sz := 832) (o := 32 + 32) (by rw [rg1]; rfl) rfl (by decide), m64]
    exact rax0
  have u40 : word d7.dmem (fa m 40) = FieldPowers.lo (accOf m j s (t + 1)).2.2 := by
    rw [w27 40 (by decide) (by decide), hd2, ← r0_add,
      hm1.word hwf (r := 0) (sz := 832) (o := 40 + 32) (by rw [rg1]; rfl) rfl (by decide), m72]
    exact rcx0
  have p16 : word d7.dmem (fa m 16) = FieldPowers.lo (accOf m j s (t + 1)).1.1 := by
    rw [w57 16 (by decide) (by decide), hd4, ← r0_add,
      hm3'.word hwf3 (r := 0) (sz := 832) (o := 16 + 32) (by rw [_rg3]; rfl) rfl (by decide), m48, hv.1, lo_xor]
    show BinOp.apply .xor .W64 (reg st2.data .r14) (reg st2.data .rax) = _
    rw [xorB, hax2, cs2 .r14 rfl, kp .r14 (by simp), r140]
  have p296 : word d7.dmem (fa m 296) = FieldPowers.lo (accOf m j s (t + 1)).1.2 := by
    rw [w7 296 (by decide) (by decide), ← r0_add,
      hm5'.word hwf5 (r := 0) (sz := 832) (o := 296 + 32) (by rw [_rg5]; rfl) rfl (by decide), m328, hv.2.1, lo_xor]
    show BinOp.apply .xor .W64 ((Sym.load 0 (296 + 32) 8).eval _) (reg st4.data .rax) = _
    rw [xorB, ld5 296 (by decide), hax4, k4 296 (by decide) (by decide),
      wA 296 (FieldPowers.lo (accOf m j s t).1.2) (by simp [wsA, eW])]
  have p304 : word d7.dmem (fa m 304) = FieldPowers.hi (accOf m j s (t + 1)).1.2 := by
    rw [← r0_add, e7 (304 + 32) (by decide), m336, hv.2.1, hi_xor]
    show reg d5 .rax = _
    rw [show reg d5 .rax = _ from hm5'.regs .rax _ ax5]
    show BinOp.apply .xor .W64 ((Sym.load 0 (304 + 32) 8).eval _) (reg st4.data .rdx) = _
    rw [xorB, ld5 304 (by decide), hdx4, k4 304 (by decide) (by decide),
      wA 304 (FieldPowers.hi (accOf m j s t).1.2) (by simp [wsA, eW])]
  have p736 : word d7.dmem (fa m 736) = FieldPowers.hi (accOf m j s (t + 1)).1.1 := by
    rw [← r0_add, e7 (736 + 32) (by decide), m768, hv.1, hi_xor]
    show reg d5 .r14 = _
    rw [kp5' .r14 (by simp)]
    show reg st4.data .r14 = _
    rw [cs4 .r14 rfl, show reg d3 .r14 = _ from hm3'.regs .r14 _ r143]
    show BinOp.apply .xor .W64 ((Sym.load 0 (736 + 32) 8).eval _) (reg st2.data .rdx) = _
    rw [xorB, ld3 736 (by decide), hdx2, k2 736 (by decide) (by decide),
      wA 736 (FieldPowers.hi (accOf m j s t).1.1) (by simp [wsA, eW])]
  -- Registers.
  have rbx7 : reg d7 .rbx = tp + BitVec.ofNat 64 (72 * nA m) := by
    rw [cs7' .rbx rfl, kp5' .rbx (by simp), cs4 .rbx rfl, kp3' .rbx (by simp), cs2 .rbx rfl, kp .rbx (by simp)]
    exact rbx0
  have r137 : reg d7 .r13 = tabA tp (t + 1) := by
    rw [cs7' .r13 rfl, show reg d5 .r13 = _ from hm5'.regs .r13 _ r135, ld5 656 (by decide),
      k4 656 (by decide) (by decide)]
    exact wM _ _ (by simp [wsM])
  have r157 : reg d7 .r15 = BitVec.ofNat 64 (mOf m j) := by
    rw [cs7' .r15 rfl, show reg d5 .r15 = _ from hm5'.regs .r15 _ r155, ld5 192 (by decide),
      k4 192 (by decide) (by decide)]
    exact wA _ _ (by simp [wsA, wsR])
  have r87 : reg d7 .r8 = BitVec.ofNat 64 (vecsOf (mOf m j)) := by
    rw [kp7' .r8 (by simp), show reg d5 .r8 = _ from hm5'.regs .r8 _ r85, ld5 288 (by decide),
      k4 288 (by decide) (by decide)]
    exact wM _ _ (by simp [wsM])
  have r117 : reg d7 .r11 = FieldPowers.hi s.claim := by
    rw [kp7' .r11 (by simp), show reg d5 .r11 = _ from hm5'.regs .r11 _ r115, ld5 128 (by decide),
      k4 128 (by decide) (by decide)]
    exact wA _ _ (by simp [wsA, eW])
  have hkj : (fun i => if i ≤ t then mOf m j else nOf m - j) = fun i => if i < t + 1 then mOf m j else nOf m - j :=
    funext fun i => by by_cases hi : i ≤ t <;> simp [hi] <;> omega
  have hws1 : WordsAt d7.dmem (G m) (wsN m tp ++ wsR m (mOf m j)) :=
    wordsAt_miss hpre (fun p hp => h.ws p (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hp))))) hf07
      (os := [160, 624, 24, 64, 88, 120, 192, 272, 632, 664, 672, 680]) rfl (by decide)
  have hws2 : WordsAt d7.dmem (G m) (eW 96 128 s.claim) :=
    wordsAt_miss hpre (fun p hp => h.ws p (List.mem_append_right _ hp)) hf07
      (os := [96, 128]) rfl (by decide)
  have hpair : ∀ (o o' : Nat) (x : V), word d7.dmem (fa m o) = FieldPowers.lo x →
      word d7.dmem (fa m o') = FieldPowers.hi x → WordsAt d7.dmem (G m) (eW o o' x) := fun o o' x h1 h2 p hp => by
    simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h1
    · exact h2
  have app : ∀ {l1 l2 : List (Nat × BitVec 64)}, WordsAt d7.dmem (G m) l1 → WordsAt d7.dmem (G m) l2 →
      WordsAt d7.dmem (G m) (l1 ++ l2) := fun h1 h2 p hp => (List.mem_append.mp hp).elim (h1 p) (h2 p)
  refine .done _ ⟨hpc7, body_lo hpre hB hf07 hL hk07 (hm7'.df.trans (hm5'.df.trans (hsv4.2.2.trans
    (hm3'.df.trans (hsv2.2.2.trans hm1.df))))) hsp7 ((cs7' .rbp rfl).trans hB5.rbp), h.lt, by have := h.tl; omega,
    r137, rbx7, r157, r87, r117, app (app (app (app hws1 (hpair 16 736 _ p16 p736)) (hpair 296 304 _ p296 p304))
      (hpair 40 32 _ u40 u32)) hws2, ?_, ?_⟩
  · rw [← hkj]
    exact inRounds_walk hpre h.rd (fun _ hr => pow_dvd8 hr) (by decide) hf07 hk07 hB.psSt
  · show Cont _ _ _ (psAt m d7.dmem)
    rw [hps]; exact h.cont

/-- **A message accumulated** (406 to 159). -/
theorem accumOk {k : Nat} : AccumOk k K Kc D := by
  intro hp hc m hpre tp j s t st h
  exact Eventually.bind (ConstraintsProveAccum1.toA413 hp hc hpre h) fun st1 h1 =>
    Eventually.bind (toA463 hp hc hpre h1) fun st2 h2 => fromA463 hp hc hpre h2

end

end

end X86.Pilot.ConstraintsProveAccum3
