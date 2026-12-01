module

public import X86.Pilot.NC28Steps12
public import X86.Cfg.SpecWNC28B
public import X86.Cfg.SpecWLeaf

/-!
# `Dense::table`'s pool task, every step's writes confined: the `x_at` turns and `mul_unreduced`
-/

namespace X86.Pilot.NC28Steps9

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8

@[expose] public section

section
variable [XHostV]

/-- **A chunk's head**, through the first `x_at`. -/
theorem hstep0W {k : Nat} (hp : Placed code k)
  (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {b t q : Nat} (st : MachineState) (hC : C119 k m b t q st) :
    Eventually (X86.wstep (Wt m)) (X194 k m b t q 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hC.ww
  have hR := hW.rw
  have hB := hR.iv.it.bk
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hR.iv.it.lt
  obtain ⟨c1, c2⟩ := chunkB hpre hC.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  let E := Env.ofMachine st.data (RC m t q) (fun _ => 0) (Host.addrOf (k + 194)).toBitVec
  have hwf : E.WF := envC hpre htN hC.lt hk _ _
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have h14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (cAt m t q) := hC.r14
  have hofs : ∀ (o : Nat) (A : BitVec 64), o + 8 ≤ 3712 → fw m st.data.dmem o = A →
      (ofs o).eval E = A + BitVec.ofNat 64 (16 * cAt m t q) + BitVec.ofInt 64 0 := fun o A ho hA => by
    show BinOp.apply .add .W64 ((Sym.load 0 o 8).eval E) (BinOp.apply .shl .W64 ((Sym.reg .r14).eval E)
      (BitVec.ofNat 64 4)) = _
    rw [hld o ho, hA, h14, shlN _ 4 rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    simp
  have hm : Match E SC st.data := by
    have h0 : Match E (init [3712, 56, 128, 128, 128, 128] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hC.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := lgA m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 264 _ (by decide) hR.w264
    · rw [Env.base_eq (b := lfA m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 272 _ (by decide) hR.w272
    · rw [Env.base_eq (b := w0A m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 248 _ (by decide) hW.w248
    · rw [Env.base_eq (b := w1A m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 240 _ (by decide) hW.w240
  have hsl : strd m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
  have hls : ls m < 2 ^ 64 := (word m.dmem (lsP m)).isLt
  have hL : ∀ (x : Sym) (L : Nat), x.eval E = BitVec.ofNat 64 L → L < 2 ^ 64 → cAt m t q + 8 ≤ L →
      (cL1 x).eval E = false ∧ (cL2 x).eval E = false := by
    intro x L hx hL h
    show CmpOp.apply .ult .W64 (x.eval E) ((Sym.reg .r14).eval E) = false ∧
      (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (x.eval E) ((Sym.reg .r14).eval E)) (BitVec.ofNat 64 7) ||
        CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (x.eval E) ((Sym.reg .r14).eval E)) (BitVec.ofNat 64 7)) = false
    rw [hx, h14]
    exact lchk hL h
  have kb := hL (.reg .rbx) _ hC.rbx hsl c1
  have k280 := hL (.load 0 280 8) _ ((hld 280 (by decide)).trans hR.w280) hsl c1
  have k256 := hL (.load 0 256 8) _ ((hld 256 (by decide)).trans hR.w256) hls c2
  have hw := wC_ok
  split at hw
  rotate_left
  · exact absurd hw Bool.false_ne_true
  rename_i l0 l1 l2 l3 l4 l5 l6 heq
  ok_split hw with s0 s1 s2 s3 s4 s5 q0 q1 q2 q3 q4 q5 s6 hc hdi hsi hdx h15 h12 h13 hkp hblk s144 s152 hww hrg
  refine walk_thenW hp heq hwf ⟨by show Stop.RetOk E k l0.stop; rw [s0]; trivial,
    by show Stop.RetOk E k l1.stop; rw [s1]; trivial, by show Stop.RetOk E k l2.stop; rw [s2]; trivial,
    by show Stop.RetOk E k l3.stop; rw [s3]; trivial, by show Stop.RetOk E k l4.stop; rw [s4]; trivial,
    by show Stop.RetOk E k l5.stop; rw [s5]; trivial, by show Stop.RetOk E k l6.stop; rw [s6]; rfl, trivial⟩

    (allWithin_box (r := 0) (lo := 0) (hi := 3712) heq wC_w rfl (by decide) (covG hpre)) hC.pc hm
    ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_,
      fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_,
      fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · rw [q0] at hc0; exact absurd hc0.1 (by show ¬(cL1 (.reg .rbx)).eval E = true; rw [kb.1]; decide)
  · rw [q1] at hc0; exact absurd hc0.1 (by show ¬(cL2 (.reg .rbx)).eval E = true; rw [kb.2]; decide)
  · rw [q2] at hc0
    exact absurd hc0.1 (by show ¬(cL1 (.load 0 280 8)).eval E = true; rw [k280.1]; decide)
  · rw [q3] at hc0
    exact absurd hc0.1 (by show ¬(cL2 (.load 0 280 8)).eval E = true; rw [k280.2]; decide)
  · rw [q4] at hc0
    exact absurd hc0.1 (by show ¬(cL1 (.load 0 256 8)).eval E = true; rw [k256.1]; decide)
  · rw [q5] at hc0
    exact absurd hc0.1 (by show ¬(cL2 (.load 0 256 8)).eval E = true; rw [k256.2]; decide)
  rw [s6] at hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hW1 := ww_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hW (by decide) (by decide)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym l6.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  obtain ⟨cf, cg, cw0, cw1, cp⟩ := chOf hpre hW hC.lt hm1 hrg hblk
  have hcq : cnt m t - q < 2 ^ 64 := by have := cntLt (m := m) t; omega
  have hCh : Ch m t q st1.data.dmem := by
    refine ⟨?_, ?_, cf, cg, cw0, cw1⟩
    · rw [hw1 144 (by decide), s144]
      show BinOp.apply .add .W64 ((Sym.reg .r14).eval E) (BitVec.ofNat 64 8) = _
      rw [h14, addB]
    · rw [hw1 152 (by decide), s152]
      show BinOp.apply .sub .W64 ((Sym.reg .rsi).eval E) (BitVec.ofNat 64 1) = _
      rw [show (Sym.reg .rsi).eval E = _ from hC.rsi, subB hcq (by have := hC.lt; omega)]
  refine xcallW (j := 0) hxat hpre hpc1 hW1 hC.lt hsp1
    ((hm1.regs .rdi _ hdi).trans ((hld 272 (by decide)).trans hR.w272)) ((hm1.regs .rsi _ hsi).trans hC.rbx)
    ((hm1.regs .rdx _ hdx).trans h14) fun st2 hpc2 hsp2 hax hdx2 hW2 hcs2 hf2 => .done _ ?_
  refine ⟨hpc2, hC.lt, by decide, hsp2, hax, hdx2, (hcs2 .rbx rfl).trans ((kp_reg hm1 hkp (by simp)).trans hC.rbx),
    (hcs2 .r12 rfl).trans (hm1.regs .r12 _ h12), (hcs2 .r13 rfl).trans (hm1.regs .r13 _ h13),
    (hcs2 .r14 rfl).trans ((kp_reg hm1 hkp (by simp)).trans h14),
    (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans ((hld 272 (by decide)).trans hR.w272)), hW2,
    ac_keep hpre (ac_keep hpre hC.ac hf1 (by decide)) hf2 (by decide), ch_keep hpre hCh hf2 (by decide) (by decide),
    pc_keep hpre cp hf2 (by decide), fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩

end

end

end X86.Pilot.NC28Steps9

namespace X86.Pilot.NC28Steps10

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9

@[expose] public section

section
variable [XHostV]

/-- **An `x_at` turn** `j < 7`. -/
theorem xstepW {k : Nat} (hp : Placed code k)
  (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {b t q j : Nat} (hj : j < 7) (st : MachineState) (hX : X194 k m b t q j st) :
    Eventually (X86.wstep (Wt m)) (X194 k m b t q (j + 1)) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hX.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨c1, -⟩ := chunkB hpre hX.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 194)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SX j) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (16 * j)), (.r13, .lit j)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hX.r12, hX.r13, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  obtain ⟨l, heq, hl⟩ := xLeaf hj
  ok_split hl with s0 hc hdi hsi hdx h12 h13 hkp hxs hww hrg
  refine walk_thenW hp heq hwf ⟨by show Stop.RetOk E k l.stop; rw [s0]; rfl, trivial⟩
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) heq (wX_w j hj) rfl (by decide) (covG hpre)) hX.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [s0] at hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by lim_dec)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hW1 := ww_keep hpre hf1 (by lim_dec) hrbp1 hm1.df (hm1.kept hwf) hW (by lim_dec) (by lim_dec)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym l.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  unfold xsOk at hxs
  ok_split hxs with x0 x1
  have hcl : cAt m t q + (j + 1) < 2 ^ 64 := by
    have := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt; unfold strd at c1; omega
  refine xcallW (j := j + 1) hxat hpre hpc1 hW1 hX.lt hsp1 ((hm1.regs .rdi _ hdi).trans hX.r15)
    ((hm1.regs .rsi _ hsi).trans hX.rbx)
    ((hm1.regs .rdx _ hdx).trans (by
      show BinOp.apply .add .W64 ((Sym.reg .r14).eval E) (BitVec.ofNat 64 (j + 1)) = _
      rw [show (Sym.reg .r14).eval E = _ from hX.r14, addB]))
    fun st2 hpc2 hsp2 hax hdx2 hW2 hcs2 hf2 => .done _ ?_
  refine ⟨hpc2, hX.lt, by omega, hsp2, hax, hdx2, (hcs2 .rbx rfl).trans ((kp_reg hm1 hkp (by simp)).trans hX.rbx),
    (hcs2 .r12 rfl).trans (hm1.regs .r12 _ h12), (hcs2 .r13 rfl).trans (hm1.regs .r13 _ h13),
    (hcs2 .r14 rfl).trans ((kp_reg hm1 hkp (by simp)).trans hX.r14),
    (hcs2 .r15 rfl).trans ((kp_reg hm1 hkp (by simp)).trans hX.r15), hW2,
    ac_keep hpre (ac_keep hpre hX.ac hf1 (by lim_dec)) hf2 (by decide),
    ch_keep hpre (ch_keep hpre hX.ch hf1 (by lim_dec) (by lim_dec)) hf2 (by decide) (by decide),
    pc_keep hpre (pc_keep hpre hX.pz hf1 (by lim_dec)) hf2 (by decide), fun j' hj' h hh => ?_⟩
  rw [fwL hpre hf2 (lim := [(0, 0, 120)]) (lo := 120) (hi := 3712) (by decide) (by omega) (by omega) (by omega)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
  · rw [fwL hpre hf1 (lo := 1632 + 16 * j') (hi := 1648 + 16 * j') (by lim_dec) (by omega) (by omega) (by omega)]
    exact hX.xr j' hlt h hh
  · rw [hw1 _ (by omega)]
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rw [show 1632 + 16 * j' + 8 * 0 = 1632 + 16 * j' by omega, x0]; exact hX.rax
    · rw [show 1632 + 16 * j' + 8 * 1 = 1640 + 16 * j' by omega, x1]; exact hX.rdx

end

end

end X86.Pilot.NC28Steps10

namespace X86.Pilot.NC28Steps11

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

section
variable [XHostV]

/-- **One `mul_unreduced` call**: operands at frame offsets `a` and `c`, the product at 1632. -/
theorem mcallW {k : Nat} (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
  {m : MachineData}
    (hpre : Pre m) {a c : Nat} (ha1 : 128 ≤ a) (ha2 : a + 128 ≤ 1632) (ha3 : a % 32 = 0) (hc1 : 128 ≤ c)
    (hc2 : c + 128 ≤ 1632) (hc3 : c % 32 = 0) (hac : a + 128 ≤ c ∨ c + 128 ≤ a) {E : Env} {st1 : MachineState}
    (hpc : Stop.Ok E k st1 (.call mulL 247)) (hcf : CallFrame m (SA m) (ws m) st1.data)
    (hsp : rspOf st1.data = G m + BitVec.ofNat 64 120) (hdi : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1632)
    (hsi : st1.data.regs.get64 .rsi = G m + BitVec.ofNat 64 a)
    (hdx : st1.data.regs.get64 .rdx = G m + BitVec.ofNat 64 c) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 247) → rspOf st2.data = G m + BitVec.ofNat 64 128 →
      (∀ e < 8, ∀ cc < 2, ∀ h < 2, fw m st2.data.dmem (1632 + accOff e cc h) =
        (kar cc (fw m st1.data.dmem (a + 16 * e)) (fw m st1.data.dmem (a + 16 * e + 8))
          (fw m st1.data.dmem (c + 16 * e)) (fw m st1.data.dmem (c + 16 * e + 8))).extractLsb' (64 * h) 64) →
      SameOutside st1.data.dmem st2.data.dmem (limF m [(0, 1632, 1888)]) → CallFrame m (SA m) (ws m) st2.data →
      Saved st1.data st2.data → Eventually (X86.wstep (Wt m)) R st2) :
    Eventually (X86.wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hcf.kept
  have fp : ∀ o n, o + n ≤ 3712 → 0 < n → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n ∧
      NoWrap (G m + BitVec.ofNat 64 o) n := fun o n h hn => frame_part hmG hnG (Kept.refl _) h hn
  have fa : ∀ o1 n1 o2 n2, o1 + n1 ≤ 3712 → o2 + n2 ≤ 3712 → 0 < n1 → 0 < n2 →
      (o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) →
      Apart (G m + BitVec.ofNat 64 o1) n1 (G m + BitVec.ofNat 64 o2) n2 :=
    fun o1 n1 o2 n2 h1 h2 h3 h4 h5 => frame_apart hnG h1 h2 h3 h4 h5
  have al : ∀ o, o % 32 = 0 → o ≤ 3712 → (G m + BitVec.ofNat 64 o).toNat % 32 = 0 := fun o h ho => by
    rw [g_add hpre ho]; omega
  have hP : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MulUnreduced.selfOf, MulUnreduced.rhsOf, MulUnreduced.outOf, hsi, hdx, hdi, hsp]
    · exact (fp a 128 (by omega) (by decide)).1
    · exact (fp a 128 (by omega) (by decide)).2
    · exact (fp c 128 (by omega) (by decide)).1
    · exact (fp c 128 (by omega) (by decide)).2
    · exact (fp 1632 256 (by decide) (by decide)).1
    · exact (fp 1632 256 (by decide) (by decide)).2
    · exact (fp 120 8 (by decide) (by decide)).1
    · exact (fp 120 8 (by decide) (by decide)).2
    · exact al a ha3 (by omega)
    · exact al c hc3 (by omega)
    · exact al 1632 rfl (by decide)
    · exact fa a 128 c 128 (by omega) (by omega) (by decide) (by decide) hac
    · exact fa a 128 1632 256 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa a 128 120 8 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa c 128 1632 256 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa c 128 120 8 (by omega) (by decide) (by decide) (by decide) (by omega)
    · exact fa 1632 256 120 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  have hX : ∀ p, InRange (MulUnreduced.outOf st1.data) 256 p → limF m [(0, 1632, 1888)] p := fun p h => by
    unfold MulUnreduced.outOf at h
    rw [hdi] at h
    exact inR_limF hpre (by decide) h
  refine CallFrame.stepW hcf hpc hmul hP (fun p h => limW hpre (by decide) (hX p h)) (X := limF m [(0, 1632, 1888)])
    (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩)
    (ws_notF hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hpr, hf2, hsv⟩ := hq
  refine cont st2 hpc2 (by rw [rsp_back hsp hsp2]) (fun e he cc hc h hh => ?_) (hf2.mono hX) hcf2 hsv
  have := hpr e he cc hc h hh
  unfold MulUnreduced.outOf MulUnreduced.aW MulUnreduced.bW MulUnreduced.selfOf MulUnreduced.rhsOf at this
  rw [hdi, hsi, hdx, offA, offA, offA, offA, offA] at this
  unfold fw accOff
  rw [this, show a + (16 * e + 8 * 0) = a + 16 * e by omega, show a + (16 * e + 8 * 1) = a + 16 * e + 8 by omega,
    show c + (16 * e + 8 * 0) = c + 16 * e by omega, show c + (16 * e + 8 * 1) = c + 16 * e + 8 by omega]

end

end

end X86.Pilot.NC28Steps11

namespace X86.Pilot.NC28Steps12

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10 X86.Pilot.NC28Steps11

@[expose] public section

section
variable [XHostV]

/-- **The last `x_at` turn**, through product 0. -/
theorem ustep0W {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {b t q : Nat} (st : MachineState) (hX : X194 k m b t q 7 st) :
    Eventually (X86.wstep (Wt m)) (U247 k m b t q 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hX.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 247)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SX 7) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (16 * 7)), (.r13, .lit 7)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hX.r12, hX.r13, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wX7_ok with hc hdi hsi hdx h12 h13 h14 h15 hx7 hww hrg
  refine walk_thenW hp wX7 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wX7 wX7_w rfl (by decide) (covG hpre)) hX.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hW1 := ww_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hW (by decide) (by decide)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wX7.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hCh1 := ch_keep hpre hX.ch hf1 (by decide) (by decide)
  unfold x7Ok at hx7
  ok_split hx7 with hxa hxb
  have hOp : Op m t q st1.data.dmem := by
    refine ⟨fun e he h hh => ?_, fun e he h hh => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · ok_split (List.all_eq_true.mp hxa (2 * e + h) (List.mem_range.mpr (by omega))) with xa xb
      rw [show 1504 + 16 * e + 8 * h = 1504 + 8 * (2 * e + h) by omega, hw1 _ (by omega), xa]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with he' | rfl
      · simp only [show 2 * e + h < 14 by omega, ↓reduceIte]
        rw [hld _ (by omega), show 1632 + 8 * (2 * e + h) = 1632 + 16 * e + 8 * h by omega]
        exact hX.xr e he' h hh
      · rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
        · simp only [show ¬(2 * 7 + 0 < 14) by decide, show 2 * 7 + 0 = 14 by decide, ↓reduceIte]
          exact hX.rax
        · simp only [show ¬(2 * 7 + 1 < 14) by decide, show ¬(2 * 7 + 1 = 14) by decide, ↓reduceIte]
          exact hX.rdx
    · ok_split (List.all_eq_true.mp hxa (2 * e + h) (List.mem_range.mpr (by omega))) with xa xb
      have q2 : (2 * e + h) / 4 = e / 2 := by omega
      have q3 : 8 * ((2 * e + h) % 4) = 16 * (e % 2) + 8 * h := by omega
      have := c01_le (e / 2)
      rw [show 512 + 16 * e + 8 * h = 512 + 8 * (2 * e + h) by omega, hw1 _ (by omega), xb]
      show BinOp.apply .xor .W64 ((Sym.load 0 (c1.getD ((2 * e + h) / 4) 0 + 8 * ((2 * e + h) % 4)) 8).eval E)
        ((Sym.load 0 (c0.getD ((2 * e + h) / 4) 0 + 8 * ((2 * e + h) % 4)) 8).eval E) = _
      rw [q2, q3, hld _ (by omega), hld _ (by omega), ← Nat.add_assoc, ← Nat.add_assoc, hX.pz.p1 e he h hh,
        hX.pz.p0 e he h hh]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.xor_comm _ _
    · ok_split (List.all_eq_true.mp hxb i (List.mem_range.mpr hi)) with xa xb
      rw [hw1 _ (by omega), xa]; exact eval_ptr rfl _
    · ok_split (List.all_eq_true.mp hxb i (List.mem_range.mpr hi)) with xa xb
      rw [hw1 _ (by omega), xb]; exact eval_ptr rfl _
  refine mcallW (a := 1248) (c := 1120) hmul hpre (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hpc1 hW1.rw.iv.it.bk.fx.cf hsp1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl _))
    ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl _)) ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl _))
    fun st2 hpc2 hsp2 hprod hf2 hcf2 hsv => .done _ ?_
  refine ⟨hpc2, hX.lt, by decide, hsp2,
    (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ wX7_rbx).trans hX.rbx), (hsv.1 .r12 rfl).trans (hm1.regs .r12 _ h12),
    (hsv.1 .r13 rfl).trans (hm1.regs .r13 _ h13), (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl _)),
    (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (eval_ptr rfl _)),
    ww_keep hpre hf2 (by decide) (hsv.1 .rbp rfl) hsv.2.2 hsv.2.1 hW1 (by decide) (by decide),
    ac_keep hpre (ac_keep hpre hX.ac hf1 (by decide)) hf2 (by decide), ch_keep hpre hCh1 hf2 (by decide) (by decide),
    op_keep hpre hOp hf2 (by decide) (by decide), fun e he cc hc h hh => ?_⟩
  have a0 : fw m st1.data.dmem (1248 + 16 * e) = w0W m t q e 0 := hCh1.w0 e he 0 (by decide)
  have a1 : fw m st1.data.dmem (1248 + 16 * e + 8) = w0W m t q e 1 := hCh1.w0 e he 1 (by decide)
  have b0 : fw m st1.data.dmem (1120 + 16 * e) = gW m t q e 0 := hCh1.g e he 0 (by decide)
  have b1 : fw m st1.data.dmem (1120 + 16 * e + 8) = gW m t q e 1 := hCh1.g e he 1 (by decide)
  rw [hprod e he cc hc h hh, a0, a1, b0, b1]
  rfl

end

end

end X86.Pilot.NC28Steps12
