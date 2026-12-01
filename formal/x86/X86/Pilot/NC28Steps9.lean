module

public import X86.Pilot.NC28Steps8

/-!
# `Dense::table`'s pool task (`New_call_28`): a chunk's head, through the first `x_at`

From a chunk's head (`C119`) past the slices' checks and the copies (`wC`) and `x_at(lf, c)` to `X194 0` (`hstep0`).
-/

namespace X86.Pilot.NC28Steps9

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8

@[expose] public section

theorem addB (a c : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a + c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add _ _).symm

section
variable [XHostV]

omit [XHostV] in
theorem cntLt {m : MachineData} (t : Nat) : cnt m t < 2 ^ 64 := by
  have h1 : hiC m t ≤ low m := Nat.min_le_right _ _
  have h2 : low m < 2 ^ 64 := (word m.dmem (lowP m)).isLt
  unfold cnt
  omega

/-- **A chunk's head**, through the first `x_at`. -/
theorem hstep0 {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {b t q : Nat} (st : MachineState) (hC : C119 k m b t q st) :
    Eventually (stepX) (X194 k m b t q 0) st := by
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
  refine walk_then hp heq hwf ⟨by show Stop.RetOk E k l0.stop; rw [s0]; trivial,
    by show Stop.RetOk E k l1.stop; rw [s1]; trivial, by show Stop.RetOk E k l2.stop; rw [s2]; trivial,
    by show Stop.RetOk E k l3.stop; rw [s3]; trivial, by show Stop.RetOk E k l4.stop; rw [s4]; trivial,
    by show Stop.RetOk E k l5.stop; rw [s5]; trivial, by show Stop.RetOk E k l6.stop; rw [s6]; rfl, trivial⟩ hC.pc hm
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
  refine xcall (j := 0) hxat hpre hpc1 hW1 hC.lt hsp1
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
