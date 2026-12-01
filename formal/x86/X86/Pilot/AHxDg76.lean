module

public import X86.Pilot.AHxDgDl
public import X86.Pilot.AHxWeLoop

/-!
# `apply_hint`, arm 11: after the first `dlog_at`

`step76`: from `A76`, `w76`: the first `dlog_at`'s box returned; for `start_cell = None` the point 101 (`H101` with the
hint's `start`); else the second `dlog_at` (`DCall2`, `dlCall`) and `w97`: its box returned, or 101 with `start` its
result's low word. The reference memory is `dlog_at`'s last return (`RefOk.dlog`).
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBe (DCall dlL)
open X86.Pilot.AHxWe (eqW32 and32)

@[expose] public section

theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 2 ^ 8 := by
  have h := loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem tag8 {x : BitVec 64} (hx : x.toNat < 2 ^ 8) : CmpOp.apply .eq .W8 x (BitVec.ofNat 64 0) = decide (x = 0) := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  unfold CmpOp.apply
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [low, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat]
  omega

theorem fp_eval [Labels] {E : Env} {m : MachineData} (h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi)) :
    (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
  simp only [Sym.eval, h14, Store.trunc32]
  congr 1
  rw [BitVec.toNat_ofNat]
  unfold fpOf
  omega

theorem ofNat_w {x : BitVec 64} : x = BitVec.ofNat 64 x.toNat := by simp

variable [AllocModel] [XHostV]

theorem step76 {k : Nat} (hp : Placed code k) (hdl : Spec (Labels.label dlL) ExecDlogAt.Pre ExecDlogAt.Post)
    {m : MachineData} (hb : BP m) {st : MachineState} (hA : A76 k m st) :
    Eventually (stepX) (fun s => Ret m s ∨ ∃ e lo hi sv, H101 k m e lo hi sv s) st := by
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra hA.cf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  obtain ⟨d0, hD, hq⟩ := hA.call
  have hR1 : RefOk m st.data.dmem := (RefOk.init hb.mem).dlog hb hD.rsp hD.rdi hD.rcx hD.so hD.kp (hb.dl _ hD) hq
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 97)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S76 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.r15.trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
  ok_split w76_ok with a0 sp0 pop0 ww0 rg0 sp1 r151 r131 bx1 bp1 r121 r141 m48 ww1 rg1 di2 si2 dx2 cx2 r82 r92 sp2
    r122 r132 r152 bx2 bp2 r142 ra2 m8 m48' ww2 rg2
  have ht8 : (wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 1).toNat < 2 ^ 8 :=
    wordN1_lt (frame_part hF.1 hF.2 (Kept.refl _) (o := 104) (n := 1) (by decide) (by decide)).1
  have hct : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E = !decide (tagE m st.data.dmem = 0) := by
    show (!CmpOp.apply .eq .W8 (E.load 0 104 1) (BitVec.ofNat 64 0)) = _
    rw [load_eqN (r := 0) rfl hF.1 (by decide), tag8 ht8]
    rfl
  have hsc32 : (scT m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 32) (n' := 4) (by decide))
  have hcs : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbp) (.reg .rbp)) (.lit 0)).eval E = decide (scT m = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st.data .rbp) (reg st.data .rbp)) (BitVec.ofNat 64 0) = _
    rw [hA.rbp, eqW32 ((and32 _).trans (Nat.mod_eq_of_lt hsc32)) (by rw [BitVec.toNat_ofNat])]
    simp only [decide_eq_decide]
    exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  have hcf := hA.cf
  obtain ⟨hpops, hkeep⟩ := exit32 hcf.words
  have hl : ∀ o, o + 8 ≤ 248 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 240 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hF.1 ho
  walk_open hp w76 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the first `dlog_at`'s box
    have hne : tagE m st.data.dmem ≠ 0 := by
      have h : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E = true := hc1.1
      rw [hct] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    exact .done _ (.inl ⟨exit_ret (r := 0) rfl hF.1 (o := 240) (by decide) (hcf.word_at (by simp [ws32])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨exit_saved hm1 rfl hF.1 pop0 hpops hkeep, hm1.df.trans hcf.df⟩, d0, st.data, hD, hq,
      fun _ => ⟨(hm1.regs .rax _ a0).trans (hl 112 (by decide)), hf.mono fun _ h => h.elim, hm1.kept hwf⟩,
      fun h => absurd h hne⟩)
  · -- no `start_cell`: 101
    have h0 : tagE m st.data.dmem = 0 := by
      have h : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E = false := hc1.2.1
      rw [hct] at h
      simpa using h
    have hs0 : scT m = 0 := by
      have h : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbp) (.reg .rbp)) (.lit 0)).eval E = true := hc1.1
      rw [hcs] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m + BitVec.ofNat 64 48) 8) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        cases hb'
        dsimp only at h1 h2
        rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        omega
    have hk : ∀ t, (t + 8 ≤ 48 ∨ 56 ≤ t) → t + 8 ≤ 248 →
        word st1.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
      fun t h1 h2 => word_congr fun i hi => hf _ fun hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
        omega
    have hst32 : stOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 20) (n' := 4) (by decide))
    refine .done _ (.inr ⟨_, _, _, _, ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 40),
      (hm1.regs .rbx _ bx1).trans hA.rbx, (hm1.regs .r12 _ r121).trans (hA.r12.trans ofNat_w),
      (hm1.regs .r13 _ r131).trans (hl 128 (by decide)), (hm1.regs .r14 _ r141).trans hA.r14,
      (hm1.regs .r15 _ r151).trans hA.r13,
      hcf.walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        exact absurd rfl hne,
      (hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide)).trans
        (by rw [m48]; exact hl 120 (by decide)),
      (hk 56 (.inr (by decide)) (by decide)).trans hA.w56, (hk 64 (.inr (by decide)) (by decide)).trans hA.w64,
      (hk 72 (.inr (by decide)) (by decide)).trans hA.w72,
      (wordN_congr fun i hi => hf _ fun hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
        omega).trans hA.w84,
      (hk 88 (.inr (by decide)) (by decide)).trans hA.w88, (hk 160 (.inr (by decide)) (by decide)).trans hA.w160,
      hR1, hf.mono fun q h => by
        rw [← inR_eq (p := R 240 m) (q := q)]
        refine win240 hb.mem hra ?_
        rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega, hm1.kept hwf, hst32, ⟨d0, st.data, hD, hq, h0, rfl, rfl, .inl ⟨hs0, rfl, rfl⟩⟩,
      fun m' hr hqb => ⟨hr, d0, st.data, hD, hq, fun h => absurd h0 h, fun _ =>
        ⟨fun _ => hqb, fun h => absurd hs0 h⟩⟩⟩⟩)
  · -- the second `dlog_at`
    have h0 : tagE m st.data.dmem = 0 := by
      have h : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E = false := hc1.2.1
      rw [hct] at h
      simpa using h
    have hs1 : scT m ≠ 0 := by
      have h : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbp) (.reg .rbp)) (.lit 0)).eval E = false := hc1.1
      rw [hcs] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m) 248) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        rw [X86.Sym.inRange_iff hFn]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega
    have hk1 := hm1.kept hwf
    have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
        (loadSym w76.S2.mem 0 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 0) (sz := 248) (by rw [rg2]; rfl) rfl ho
    have hD2 : DCall2 m st.data.dmem st1.data :=
      ⟨(hm1.regs .rsp _ sp2).trans (ptr0 rfl), (hm1.regs .rdi _ di2).trans (eval_ptr rfl 104),
        (hm1.regs .rsi _ si2).trans hA.r13, (hm1.regs .rdx _ dx2).trans ((hl 64 (by decide)).trans hA.w64),
        (hm1.regs .rcx _ cx2).trans ((hl 72 (by decide)).trans hA.w72), (hm1.regs .r8 _ r82).trans (fp_eval hA.r14),
        (hm1.regs .r9 _ r92).trans ((load_eqN (r := 0) rfl hF.1 (by decide)).trans hA.w172),
        (hw1 8 (by decide)).trans (by rw [m8]; rfl), hf, hk1, hm1.df.trans hcf.df⟩
    have hP2 := hb.dl2 d0 st.data hD hq _ hD2
    have hcf1 : CallFrame m (R 240 m) (ws32 m) st1.data :=
      hcf.walk hm1 hwf ww2 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact absurd rfl hne
    have hf2 : SameOutside st.data.dmem st1.data.dmem
        (fun q => InRange (R 240 m) 32 q ∨ InRange (R 240 m + BitVec.ofNat 64 48) 8 q) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2
        · exact .inl (by rw [X86.Sym.inRange_iff (by omega)]; omega)
        · exact .inr (by
            rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
            omega)
    have hkb1 : ∀ t, 56 ≤ t → t < 248 → st1.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) =
        st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) := fun t h1 h2 => hf2 _ fun hx => by
      rcases hx with hx | hx
      · rw [X86.Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
        omega
      · rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega
    refine dlCall hdl hb hpc1 hD2.rsp hD2.rdi hD2.rcx hcf1 hP2 fun st2 hpc2 hsp2 hq2 hcf2 hcs2 hkb2 => ?_
    have hR2 : RefOk m st2.data.dmem := hR1.dlog hb hD2.rsp hD2.rdi hD2.rcx hD2.so hD2.kp hP2 hq2
    have hk12 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.2.2.1
    have hF2 : Mapped st2.data.dmem (R 240 m) 248 := hF.1.of_kept (hk1.trans hk12)
    let E2 := Env.ofMachine st2.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 101)).toBitVec
    have hwf2 : E2.WF := Env.wf_of ⟨⟨hF2, hF.2⟩, trivial⟩ (List.pairwise_singleton _ _)
    have h12 : reg st2.data .r12 = R 240 m + BitVec.ofNat 64 104 :=
      (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ r122).trans (eval_ptr rfl 104))
    have hm2 : Match E2 S97 st2.data := match_ofMachine ⟨rfl, trivial⟩
      ⟨hsp2.trans (eval_ptr rfl 8).symm, h12.trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
    ok_split w97_ok with a3 sp3 pop3 ww3 rg3 sp4 r124 bx4 bp4 r134 r144 r154 ww4 rg4
    have ht28 : (wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 1).toNat < 2 ^ 8 :=
      wordN1_lt (frame_part hF2 hF.2 (Kept.refl _) (o := 104) (n := 1) (by decide) (by decide)).1
    have hct2 : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E2 =
        !decide (tagE m st2.data.dmem = 0) := by
      show (!CmpOp.apply .eq .W8 (E2.load 0 104 1) (BitVec.ofNat 64 0)) = _
      rw [load_eqN (r := 0) rfl hF2 (by decide), tag8 ht28]
      rfl
    obtain ⟨hpops2, hkeep2⟩ := exit32 hcf2.words
    walk_open hp w97 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    · -- the second `dlog_at`'s box
      have hne : tagE m st2.data.dmem ≠ 0 := by
        have h : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E2 = true := hc3.1
        rw [hct2] at h
        simpa using h
      have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
        (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
      exact .done _ (.inl ⟨exit_ret (r := 0) rfl hF2 (o := 240) (by decide) (hcf2.word_at (by simp [ws32])) hpc3,
        exit_rsp hm3 rfl sp3 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
        ⟨exit_saved hm3 rfl hF2 pop3 hpops2 hkeep2, hm3.df.trans hcf2.df⟩, d0, st.data, hD, hq,
        fun h => absurd h0 h, fun _ => ⟨fun h => absurd h hs1, fun _ => ⟨st1.data, st2.data, hD2, hq2,
          fun _ => ⟨(hm3.regs .rax _ a3).trans (load_eq (r := 0) rfl hF2 (by decide)), hf3.mono fun _ h => h.elim,
            hm3.kept hwf2⟩, fun h => absurd h hne⟩⟩⟩)
    · -- 101 with the second log's low word
      have h20 : tagE m st2.data.dmem = 0 := by
        have h : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E2 = false := hc3.1
        rw [hct2] at h
        simpa using h
      have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
        (hm3.sameOutside_within hwf2 ww4).mono fun q ⟨p, hp, _⟩ => by simp at hp
      have hkall : ∀ t, 56 ≤ t → t < 248 → ¬(104 ≤ t ∧ t < 136) →
          st3.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) = st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) :=
        fun t h1 h2 h3 => ((hf3 _ id).trans (hkb2 t (by omega) h2 (by omega))).trans (hkb1 t h1 h2)
      have hwk : ∀ t, 56 ≤ t → t + 8 ≤ 248 → ¬(t < 136 ∧ 96 < t) →
          word st3.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
        fun t h1 h2 h3 => word_congr fun i hi => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkall _ (by omega) (by omega) (by omega)
      have hsv : (wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 120) 4).toNat < 2 ^ 32 :=
        Print.wordN4_lt (frame_part hF2 hF.2 (Kept.refl _) (o := 120) (n := 4) (by decide) (by decide)).1
      refine .done _ (.inr ⟨_, _, _, _, ⟨hpc3, (hm3.regs .rsp _ sp4).trans (eval_ptr rfl 40),
        (hm3.regs .rbx _ bx4).trans ((hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx2).trans hA.rbx)),
        (hm3.regs .r12 _ r124).trans ((load_eqN (r := 0) rfl hF2 (by decide)).trans ofNat_w),
        (hm3.regs .r13 _ r134).trans ((hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r132).trans (hl 128 (by decide)))),
        (hm3.regs .r14 _ r144).trans ((hcs2 .r14 rfl).trans ((hm1.regs .r14 _ r142).trans hA.r14)),
        (hm3.regs .r15 _ r154).trans ((hcs2 .r15 rfl).trans ((hm1.regs .r15 _ r152).trans hA.r13)),
        hcf2.walk hm3 hwf2 ww4 (r := 0) (sz := 248) rfl rfl fun q hq _ => by simp at hq,
        (word_congr fun i hi => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact (hf3 _ id).trans (hkb2 _ (by omega) (by omega) (by omega))).trans
          ((hw1 48 (by decide)).trans (by rw [m48']; exact hl 120 (by decide))),
        (hwk 56 (by decide) (by decide) (by decide)).trans hA.w56,
        (hwk 64 (by decide) (by decide) (by decide)).trans hA.w64,
        (hwk 72 (by decide) (by decide) (by decide)).trans hA.w72,
        (wordN_congr fun i hi => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hkall _ (by omega) (by omega) (by omega)).trans hA.w84,
        (hwk 88 (by decide) (by decide) (by decide)).trans hA.w88,
        (hwk 160 (by decide) (by decide) (by decide)).trans hA.w160,
        hR2, hf3.mono fun _ h => h.elim, hm3.kept hwf2, hsv,
        ⟨d0, st.data, hD, hq, h0, rfl, rfl, .inr ⟨hs1, st1.data, st2.data, hD2, hq2, h20, rfl, rfl⟩⟩,
        fun m' hr hqb => ⟨hr, d0, st.data, hD, hq, fun h => absurd h0 h, fun _ =>
          ⟨fun h => absurd h hs1, fun _ => ⟨st1.data, st2.data, hD2, hq2, fun h => absurd h20 h, fun _ => hqb⟩⟩⟩⟩⟩)

end

end X86.Pilot.AHxDg
