module

public import X86.Pilot.ConstraintsProveAccum1
import all X86.Pilot.ConstraintsProveWalksD
import all X86.Pilot.ConstraintsProveWalksE
import all X86.Pilot.ConstraintsProveWalksU
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a table's message accumulated, 413 to 463

Walk `w413u`: on the table's first round (frame 80 is `-1`) `u` gains `weight·(p0 + zeta·(p0 + p1))` (`field::mul`
twice, `w444`, `w451u`); otherwise straight to 463.
-/

namespace X86.Pilot.ConstraintsProveAccum2

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveAccumDefs X86.Pilot.ConstraintsProveAccum1 X86.Pilot.ConstraintsProveWalksU
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksD (S413)
open X86.Pilot.ConstraintsProveWalksE (S444 w444 w444_ok)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

theorem xorB (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem eqB (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  cases h : (x == y) <;> simp_all

theorem pair_lohi (v : V) : pair (FieldPowers.hi v) (FieldPowers.lo v) = v := FieldPowers.pair_split v

theorem pair_x (a b : V) : pair (FieldPowers.hi a ^^^ FieldPowers.hi b) (FieldPowers.lo a ^^^ FieldPowers.lo b) =
    a ^^^ b := by
  rw [pair_xor', pair_lohi, pair_lohi]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim0 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 88, 96), (0, 112, 120)]

/-- **At 463** from the walks' writes (`lim0`) and the registers. -/
theorem fin463 {k : Nat} (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {t : Nat} {st : MachineState}
    (h : A413 k K m tp j s t st) {d5 : MachineData} {pc5 : Int64} (hpc : pc5 = Host.addrOf (k + 463))
    (hf : SameOutside st.data.dmem d5.dmem (Xof m lim0)) (hk : Kept st.data.dmem d5.dmem)
    (hdf : d5.df = st.data.df) (hsp : rspOf d5 = G m) (hbp : reg d5 .rbp = reg st.data .rbp)
    (hregs : [reg d5 .rax, reg d5 .rcx, reg d5 .rdx, reg d5 .r10, reg d5 .rdi, reg d5 .r8, reg d5 .r15,
      reg d5 .r13, reg d5 .r12, reg d5 .rsi, reg d5 .r14, reg d5 .rbx] =
    [FieldPowers.hi (accOf m j s (t + 1)).2.2, FieldPowers.lo (accOf m j s (t + 1)).2.2,
      FieldPowers.lo (s.tabs.getD t tab0).air.form.constant, FieldPowers.hi (s.tabs.getD t tab0).air.form.constant,
      FieldPowers.lo ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant),
      FieldPowers.hi ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant),
      FieldPowers.lo (sumsOf m j s t).2.1, FieldPowers.hi (sumsOf m j s t).2.1,
      FieldPowers.lo (s.tabs.getD t tab0).weight, FieldPowers.hi (s.tabs.getD t tab0).weight,
      FieldPowers.lo (accOf m j s t).1.1, tp + BitVec.ofNat 64 (72 * nA m)]) :
    A463 k K m tp j s t ⟨d5, pc5⟩ := by
  have hB := h.bd
  have hL : ∀ q, Xof m lim0 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hps : psAt m d5.dmem = psAt m st.data.dmem :=
    StackOpenPs.psOf_congr fun q hq => hf q fun hx => hB.psSt q hq (hL q hx)
  refine ⟨hpc, body_lo hpre hB hf hL hk hdf hsp (hbp.trans hB.rbp), h.lt, h.tl, h.joins, hregs,
    wordsAt_miss hpre h.ws hf (os := osA) rfl (by decide), wordsAt_miss hpre h.wm hf (os := osM) rfl (by decide),
    wordsAt_miss hpre h.wq hf (os := [640, 152]) rfl (by decide),
    inRounds_walk hpre h.rd (fun _ hr => pow_dvd8 hr) (by decide) hf hk hB.psSt, ?_⟩
  show Cont _ _ _ (psAt m d5.dmem)
  rw [hps]; exact h.cont

/-- **413 to 463.** -/
theorem toA463 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {t : Nat} {st : MachineState} (h : A413 k K m tp j s t st) :
    Eventually stepX (A463 k K m tp j s t) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hn32 := hpre.n32
  have htl := h.tl
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (h.rd.hp.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (h.rd.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr h.rd.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) (Host.addrOf (k + 444)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hm : Match E S413 st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r12.trans (BitVec.add_zero _).symm
  -- The values the walks read.
  have hacc := h.acc
  simp only [List.cons.injEq, and_true] at hacc
  obtain ⟨a14, abx, a15, a13⟩ := hacc
  have ld : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E = word st.data.dmem (fa m o) := fun o ho => by
    rw [show (Sym.load 0 (o + 32) 8).eval E = E.load 0 (o + 32) 8 from rfl, load_eq (r := 0) rfl m0 (by omega),
      r0_add]
  have wA : ∀ o v, (o, v) ∈ wsA m tp j s t → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  have wM : ∀ o v, (o, v) ∈ wsM m tp j s t → word st.data.dmem (fa m o) = v := fun o v hv => h.wm _ hv
  have hw := msgTab_weight m j s t h.joins
  have hTab := (h.rd.tabs.tab t htl).weight
  rw [hw] at hTab
  have lw : (Sym.load 1 56 8).eval E = FieldPowers.lo (s.tabs.getD t tab0).weight := by
    rw [show (Sym.load 1 56 8).eval E = E.load 1 56 8 from rfl, load_eq (r := 1) rfl m1 (by decide), ← hTab]
    exact (BitVec.extractLsb'_append64_lo _ _).symm
  have hw' : (Sym.load 1 64 8).eval E = FieldPowers.hi (s.tabs.getD t tab0).weight := by
    rw [show (Sym.load 1 64 8).eval E = E.load 1 64 8 from rfl, load_eq (r := 1) rfl m1 (by decide), ← hTab]
    refine Eq.trans ?_ (BitVec.extractLsb'_append64_hi _ _).symm
    simp only [at', BitVec.add_assoc]
    exact congrArg (fun x => word st.data.dmem (tabA tp t + x)) (by decide)
  have hzl : (Sym.load 0 176 8).eval E = FieldPowers.lo ((zetaOf m).getD (mOf m j) 0) :=
    (ld 144 (by decide)).trans (wM _ _ (by simp [wsM]))
  have hzh : (Sym.load 0 168 8).eval E = FieldPowers.hi ((zetaOf m).getD (mOf m j) 0) :=
    (ld 136 (by decide)).trans (wM _ _ (by simp [wsM]))
  have hcl : (Sym.load 0 144 8).eval E = FieldPowers.lo (s.tabs.getD t tab0).air.form.constant :=
    (ld 112 (by decide)).trans (wM _ _ (by simp [wsM]))
  have hch : (Sym.load 0 136 8).eval E = FieldPowers.hi (s.tabs.getD t tab0).air.form.constant :=
    (ld 104 (by decide)).trans (wM _ _ (by simp [wsM]))
  have hu0 := acc_vals m j s t h.joins
  ok_split w413u_ok with kp0 bx0 cx0 dx0 si0 di0 sp0 r120 r140 ra0 m880 m1120 ww0 rg0 kp1 ax1 bx1 cx1 dx1 si1 di1
    sp1 r81 r101 r121 r141 mem1 rg1
  refine walk_then hp w413u hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- The table's first round: `u` gains `weight·(p0 + zeta·(p0 + p1))`.
    have hcd : CmpOp.apply .eq .W64 ((Sym.load 0 112 8).eval E) (BitVec.ofNat 64 18446744073709551615) = true :=
      hc1.1
    rw [ld 80 (by decide), eqB, show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide] at hcd
    have hfirst : (s.tabs.getD t tab0).state = none := h.first.mp (of_decide_eq_true hcd)
    have kp : ∀ q ∈ [Reg64.rax, .rbp, .r11, .r13, .r15], d1.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp0 q hq))
    have hf1 : SameOutside st.data.dmem d1.dmem (Xof m lim0) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 24)
    have hL : ∀ q, Xof m lim0 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
    obtain ⟨hP1, hQ1⟩ := mul_call hpre hB hf1 hL hk1 hsp1
    have p1a : pair (reg d1 .rsi) (reg d1 .rdi) = (zetaOf m).getD (mOf m j) 0 := by
      rw [show reg d1 .rsi = _ from hm1.regs .rsi _ si0, show reg d1 .rdi = _ from hm1.regs .rdi _ di0, hzh, hzl,
        pair_lohi]
    have p1b : pair (reg d1 .rcx) (reg d1 .rdx) = (sumsOf m j s t).1 ^^^ (sumsOf m j s t).2.1 := by
      rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx0, show reg d1 .rdx = _ from hm1.regs .rdx _ dx0]
      show pair (BinOp.apply .xor .W64 (reg st.data .rbx) (reg st.data .r13))
        (BinOp.apply .xor .W64 (reg st.data .r14) (reg st.data .r15)) = _
      rw [xorB, xorB, abx, a13, a14, a15, pair_x]
    refine call_leaf (env := E) hpc1 hc.mul hP1 fun st2 hpc2 hsp2 hq2 => ?_
    obtain ⟨hd2, hax2, hdx2, hsv2⟩ := hQ1 st2.data hq2
    rw [p1a, p1b] at hax2 hdx2
    obtain ⟨hB2, hf2, hk2⟩ := after_mul (pc := st2.pc) hpre hB (by decide) hf1 hk1 hm1.df hsp1
      ((kp .rbp (by simp)).trans rfl) hd2 hsv2 hsp2
    have cs2 : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv2.1
    -- Walk `w444` to the second product.
    obtain ⟨m3, n3⟩ := r0_map hpre hB2.ko
    let E3 := Env.ofMachine st2.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 451)).toBitVec
    have hwf3 : E3.WF := Env.wf_of ⟨⟨m3, n3⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm3 : Match E3 S444 st2.data := by
      have h0 : Match E3 (init [832] [(.rsp, .ptr 0 32)]) st2.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨(hB2.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩
          trivial trivial trivial
      refine h0.withAlign (r := 0) (k := 5) ?_
      rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    have ld3 : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E3 = word st2.data.dmem (fa m o) := fun o ho => by
      rw [show (Sym.load 0 (o + 32) 8).eval E3 = E3.load 0 (o + 32) 8 from rfl, load_eq (r := 0) rfl m3 (by omega),
        r0_add]
    have w80 : word st2.data.dmem (fa m 80) =
        FieldPowers.lo ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant) := by
      rw [hd2, ← r0_add, hm1.word hwf (r := 0) (sz := 832) (o := 80 + 32) (by rw [rg0]; rfl) rfl (by decide), m1120]
      show BinOp.apply .xor .W64 (reg st.data .r14) ((Sym.load 0 144 8).eval E) = _
      rw [xorB, a14, hcl, lo_xor]
    have w56 : word st2.data.dmem (fa m 56) = FieldPowers.lo (s.tabs.getD t tab0).weight := by
      rw [hd2, ← r0_add, hm1.word hwf (r := 0) (sz := 832) (o := 56 + 32) (by rw [rg0]; rfl) rfl (by decide), m880]
      exact lw
    ok_split w444_ok with cs3 _kp3 ax3 cx3 dx3 si3 di3 sp3 _ra3 ww3 _rg3
    refine walk_then hp w444 hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨hm3', _, hpc3⟩ => ?_, trivial⟩
    have hf3 : SameOutside st2.data.dmem d3.dmem (Xof m [(0, 24, 32)]) := frR hm3' hwf3 ww3 (r := 0) rfl (by decide)
    have hk3 : Kept st2.data.dmem d3.dmem := hm3'.kept hwf3
    have hsp3 : rspOf d3 = R0 m + BitVec.ofNat 64 24 := (hm3'.regs .rsp _ sp3).trans (eval_ptr rfl 24)
    have cs3' : ∀ q, calleeSaved q = true → reg d3 q = reg st2.data q := fun q hq => hm3'.calleeSaved cs3 q hq
    obtain ⟨hP3, hQ3⟩ := mul_call hpre hB2 hf3 (fun q hq => xof_lo hpre (by decide) hq) hk3 hsp3
    have p3a : pair (reg d3 .rsi) (reg d3 .rdi) = (s.tabs.getD t tab0).weight := by
      rw [show reg d3 .rsi = _ from hm3'.regs .rsi _ si3, show reg d3 .rdi = _ from hm3'.regs .rdi _ di3]
      show pair (reg st2.data .r12) (reg st2.data .r14) = _
      rw [cs2 .r12 rfl, cs2 .r14 rfl, show reg d1 .r12 = _ from hm1.regs .r12 _ r120,
        show reg d1 .r14 = _ from hm1.regs .r14 _ r140, hw', lw, pair_lohi]
    have p3b : pair (reg d3 .rcx) (reg d3 .rdx) = mulE ((zetaOf m).getD (mOf m j) 0)
        ((sumsOf m j s t).1 ^^^ (sumsOf m j s t).2.1) ^^^
          ((sumsOf m j s t).1 ^^^ (s.tabs.getD t tab0).air.form.constant) := by
      rw [show reg d3 .rcx = _ from hm3'.regs .rcx _ cx3, show reg d3 .rdx = _ from hm3'.regs .rdx _ dx3]
      show pair (BinOp.apply .xor .W64 (reg st2.data .rdx) (reg st2.data .rbx))
        (BinOp.apply .xor .W64 (reg st2.data .rax) ((Sym.load 0 112 8).eval E3)) = _
      rw [xorB, xorB, ld3 80 (by decide), w80, hax2, hdx2, cs2 .rbx rfl, show reg d1 .rbx = _ from hm1.regs .rbx _ bx0]
      show pair (_ ^^^ BinOp.apply .xor .W64 (reg st.data .rbx) ((Sym.load 0 136 8).eval E)) _ = _
      rw [xorB, abx, hch, ← hi_xor, pair_x]
    refine call_leaf (env := E3) hpc3 hc.mul hP3 fun st4 hpc4 hsp4 hq4 => ?_
    obtain ⟨hd4, hax4, hdx4, hsv4⟩ := hQ3 st4.data hq4
    rw [p3a, p3b] at hax4 hdx4
    obtain ⟨hB4, hf4, hk4⟩ := after_mul (pc := st4.pc) hpre hB2 (by decide) hf3 hk3 hm3'.df hsp3
      (cs3' .rbp rfl) hd4 hsv4 hsp4
    have cs4 : ∀ q, calleeSaved q = true → reg st4.data q = reg st2.data q := fun q hq =>
      (hsv4.1 q hq).trans (cs3' q hq)
    -- Walk `w451u` to 463.
    have hf24 : SameOutside st.data.dmem st4.data.dmem (Xof m lim0) := (hf2.trans hf4).mono fun q hq =>
      hq.elim id fun ⟨p, hp, a, b⟩ => ⟨p, by simp only [List.mem_singleton] at hp; subst hp; simp [lim0], a, b⟩
    obtain ⟨m5, n5⟩ := r0_map hpre hB4.ko
    let E5 := Env.ofMachine st4.data [(R0 m, 832)] (fun _ => 0) 0
    have hwf5 : E5.WF := Env.wf_of ⟨⟨m5, n5⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm5 : Match E5 X86.Pilot.ConstraintsProveWalksE.S451 st4.data := by
      have h0 : Match E5 (init [832] [(.rsp, .ptr 0 32)]) st4.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨(hB4.rsp.trans (r0_32 m).symm).trans (eval_ptr rfl 32).symm, trivial⟩
          trivial trivial trivial
      refine h0.withAlign (r := 0) (k := 5) ?_
      rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    have ld5 : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E5 = word st4.data.dmem (fa m o) := fun o ho => by
      rw [show (Sym.load 0 (o + 32) 8).eval E5 = E5.load 0 (o + 32) 8 from rfl, load_eq (r := 0) rfl m5 (by omega),
        r0_add]
    have ws4 : ∀ o v, o + 8 ≤ 800 → missW lim0 o = true → word st.data.dmem (fa m o) = v →
        (Sym.load 0 (o + 32) 8).eval E5 = v := fun o v ho hm hv =>
      (ld5 o ho).trans ((kw hpre hf24 ho hm).trans hv)
    ok_split w451u_ok with kp5 ax5 bx5 cx5 dx5 si5 di5 sp5 r85 r105 r125 r145 mem5 _rg5
    refine walk_then hp w451u hwf5 (by walk_ret) hpc4 hm5 ⟨fun ⟨d5, pc5⟩ ⟨hm5', _, hpc5⟩ => ?_, trivial⟩
    simp only [Stop.Ok] at hpc5
    have hd5 : d5.dmem = st4.data.dmem := Match.dmem_eq hm5' hwf5 mem5
    have kp5' : ∀ q ∈ [Reg64.rbp, .r11, .r13, .r15], d5.regs.get64 q = st4.data.regs.get64 q :=
      fun q hq => hm5'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp5 q hq))
    have cs41 : ∀ q, calleeSaved q = true → reg st4.data q = reg d1 q := fun q hq => (cs4 q hq).trans (cs2 q hq)
    refine .done _ (fin463 hpre h hpc5 (by rw [hd5]; exact hf24) (by rw [hd5]; exact fun q hq => hk4 q (hk2 q hq))
      (hm5'.df.trans (hsv4.2.2.trans (hm3'.df.trans (hsv2.2.2.trans hm1.df))))
      ((hm5'.regs .rsp _ sp5).trans ((eval_ptr rfl 32).trans (r0_32 m)))
      (((kp5' .rbp (by simp)).trans (cs41 .rbp rfl)).trans (kp .rbp (by simp))) ?_)
    rw [hu0.2.2]
    simp only [hfirst, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show reg d5 .rax = _ from hm5'.regs .rax _ ax5]
      show BinOp.apply .xor .W64 ((Sym.load 0 (32 + 32) 8).eval E5) (reg st4.data .rdx) = _
      rw [xorB, ws4 32 (FieldPowers.hi (accOf m j s t).2.2) (by decide) (by decide) (wA _ _ (by simp [wsA, eW])),
        hdx4, hi_xor, xor_cancel,
        BitVec.xor_comm (mulE _ _)]
    · rw [show reg d5 .rcx = _ from hm5'.regs .rcx _ cx5]
      show BinOp.apply .xor .W64 ((Sym.load 0 (40 + 32) 8).eval E5) (reg st4.data .rax) = _
      rw [xorB, ws4 40 (FieldPowers.lo (accOf m j s t).2.2) (by decide) (by decide) (wA _ _ (by simp [wsA, eW])),
        hax4, lo_xor, xor_cancel,
        BitVec.xor_comm (mulE _ _)]
    · rw [show reg d5 .rdx = _ from hm5'.regs .rdx _ dx5]
      exact ws4 112 _ (by decide) (by decide) (wM _ _ (by simp [wsM]))
    · rw [show reg d5 .r10 = _ from hm5'.regs .r10 _ r105]
      exact ws4 104 _ (by decide) (by decide) (wM _ _ (by simp [wsM]))
    · rw [show reg d5 .rdi = _ from hm5'.regs .rdi _ di5]
      exact (ld5 80 (by decide)).trans ((kw hpre hf4 (o := 80) (by decide) (by decide)).trans w80)
    · rw [show reg d5 .r8 = _ from hm5'.regs .r8 _ r85]
      show reg st4.data .rbx = _
      rw [cs41 .rbx rfl, show reg d1 .rbx = _ from hm1.regs .rbx _ bx0]
      show BinOp.apply .xor .W64 (reg st.data .rbx) ((Sym.load 0 136 8).eval E) = _
      rw [xorB, abx, hch, hi_xor]
    · exact (kp5' .r15 (by simp)).trans ((cs41 .r15 rfl).trans ((kp .r15 (by simp)).trans a15))
    · exact (kp5' .r13 (by simp)).trans ((cs41 .r13 rfl).trans ((kp .r13 (by simp)).trans a13))
    · rw [show reg d5 .r12 = _ from hm5'.regs .r12 _ r125]
      exact (ld5 56 (by decide)).trans ((kw hpre hf4 (o := 56) (by decide) (by decide)).trans w56)
    · rw [show reg d5 .rsi = _ from hm5'.regs .rsi _ si5]
      show reg st4.data .r12 = _
      rw [cs41 .r12 rfl, show reg d1 .r12 = _ from hm1.regs .r12 _ r120]
      exact hw'
    · rw [show reg d5 .r14 = _ from hm5'.regs .r14 _ r145]
      exact ws4 16 _ (by decide) (by decide) (wA _ _ (by simp [wsA, eW]))
    · rw [show reg d5 .rbx = _ from hm5'.regs .rbx _ bx5]
      exact ws4 160 _ (by decide) (by decide) (wA _ _ (by simp [wsA, wsN]))
  · -- Not the first round: straight to 463.
    simp only [Stop.Ok] at hpc1
    have hcd : CmpOp.apply .eq .W64 ((Sym.load 0 112 8).eval E) (BitVec.ofNat 64 18446744073709551615) = false :=
      hc1.1
    rw [ld 80 (by decide), eqB, show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide] at hcd
    have hfirst : (s.tabs.getD t tab0).state ≠ none := fun h0 => by
      rw [h.first.mpr h0] at hcd; simp at hcd
    have hd : d1.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem1
    have kp : ∀ q ∈ [Reg64.rbp, .r11, .r13, .r15], d1.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
    have hf : SameOutside st.data.dmem d1.dmem (Xof m lim0) := by rw [hd]; exact fun _ _ => rfl
    refine .done _ (fin463 hpre h hpc1 hf (by rw [hd]; exact Kept.refl _) hm1.df
      ((hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 32).trans (r0_32 m))) (kp .rbp (by simp)) ?_)
    rw [hu0.2.2]
    simp only [hfirst, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show reg d1 .rax = _ from hm1.regs .rax _ ax1]
      exact (ld 32 (by decide)).trans (wA _ _ (by simp [wsA, eW]))
    · rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx1]
      exact (ld 40 (by decide)).trans (wA _ _ (by simp [wsA, eW]))
    · rw [show reg d1 .rdx = _ from hm1.regs .rdx _ dx1]; exact hcl
    · rw [show reg d1 .r10 = _ from hm1.regs .r10 _ r101]; exact hch
    · rw [show reg d1 .rdi = _ from hm1.regs .rdi _ di1]
      show BinOp.apply .xor .W64 (reg st.data .r14) ((Sym.load 0 144 8).eval E) = _
      rw [xorB, a14, hcl, lo_xor]
    · rw [show reg d1 .r8 = _ from hm1.regs .r8 _ r81]
      show BinOp.apply .xor .W64 (reg st.data .rbx) ((Sym.load 0 136 8).eval E) = _
      rw [xorB, abx, hch, hi_xor]
    · exact (kp .r15 (by simp)).trans a15
    · exact (kp .r13 (by simp)).trans a13
    · rw [show reg d1 .r12 = _ from hm1.regs .r12 _ r121]; exact lw
    · rw [show reg d1 .rsi = _ from hm1.regs .rsi _ si1]; exact hw'
    · rw [show reg d1 .r14 = _ from hm1.regs .r14 _ r141]
      exact (ld 16 (by decide)).trans (wA _ _ (by simp [wsA, eW]))
    · rw [show reg d1 .rbx = _ from hm1.regs .rbx _ bx1]
      exact (ld 160 (by decide)).trans (wA _ _ (by simp [wsA, wsN]))

end

end

end X86.Pilot.ConstraintsProveAccum2
