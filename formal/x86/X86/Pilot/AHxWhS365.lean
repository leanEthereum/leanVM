module

public import X86.Pilot.AHxWhCall

/-!
# `apply_hint`, arm 7: after `log_at`

`step365`: from `H365`, `w365`: `log_at`'s box returned; the `Fault::OutOfMemory` tail (`ApplyHint.oom`, against the
machine with `log_at`'s memory) when `K + lo + len` passes `MAX_CELLS`; else the tail jump to `put_witness`, whose
precondition at `tmK` (`BP.fits`, the `Mem`'s facts from `H365`) carries to its entry (`PWit.pre_congr`).
-/

namespace X86.Pilot.AHxWh

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWit (fpOf pwL)

@[expose] public section

theorem beval88 [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : (Sym.load 0 88 1).eval E = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 88 1) (.lit 0))).eval E = decide (v ≠ 0) := by
  show (!(CmpOp.apply .eq .W8 ((Sym.load 0 88 1).eval E) (BitVec.ofNat 64 0))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem gt1 {X : Nat} (hX : X < 2 ^ 64)
    (h : (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435457))) = true) : 2 ^ 28 < X := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat,
    Width.bits, Nat.reducePow] at h
  omega

theorem le1 {X : Nat} (hX : X < 2 ^ 64)
    (h : (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435457))) = false) : X ≤ 2 ^ 28 := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq, BitVec.toNat_ofNat,
    Width.bits, Nat.reducePow] at h
  omega

/-- The exit's pops from `R 224`. -/
theorem exit16 {m d : MachineData} (hw : WordsAt d.dmem (R 224 m) (ws16 m)) :
    (∀ p ∈ pushes16, p.2 + 8 ≤ 232 ∧ word d.dmem (R 224 m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ pushes16.map Prod.fst → d.regs.get64 q = m.regs.get64 q := by
  have hw' : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ws16 m → word d.dmem (R 224 m + BitVec.ofNat 64 o) = v :=
    fun h => hw (_, _) h
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [pushes16, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hw' (by simp [ws16])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushes16]) hn

variable [AllocModel] [XHostV]

theorem step365 {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (hpw : Spec (Labels.label pwL) PWit.Pre PWit.Post) {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m)
    {st : MachineState} (hH : H365 k m st) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) st := by
  obtain ⟨d, hL, hpost, hA, hO⟩ := hH.log
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4, hc⟩ := g224 hM
  have hF := hH.mp
  have hFn : NoWrap (R 224 m) 232 := (fr224 hM (Kept.refl _)).2
  have hHm : Mapped st.data.dmem (reg m .rdi) 40 := fun i hi => by rw [hH.hint i hi]; exact hb.hMap i hi
  let E := Env.ofMachine st.data [(R 224 m, 232), (reg m .rdi, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF, hFn⟩, ⟨hHm, hb.hNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb.fh)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E S365 st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.r13.trans (ptr0 rfl).symm, hH.r15.trans (eval_ptr rfl 88).symm,
      trivial⟩ trivial trivial trivial
  ok_split w365_ok with a0 sp0 pop0 ww0 rg0 sp1 ww1 rg1 cx2 dx2 si2 di2 sp2 r82 r92 pop2 ww2 rg2
  have e88 : R 224 m + BitVec.ofNat 64 88 = R 208 m + BitVec.ofNat 64 72 := r16 m 72
  have e92 : R 224 m + BitVec.ofNat 64 92 = R 208 m + BitVec.ofNat 64 76 := r16 m 76
  have e96 : R 224 m + BitVec.ofNat 64 96 = R 208 m + BitVec.ofNat 64 80 := r16 m 80
  have hbyte : ∀ v, v < 2 → tagL m st.data.dmem = BitVec.ofNat 64 v →
      (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 88 1) (.lit 0))).eval E = decide (v ≠ 0) := fun v hv h => by
    refine beval88 hv ((load_eqN (r := 0) rfl hF (by decide)).trans ?_)
    rw [e88]
    refine wordN1_of_wordN4 ?_ (by omega) h
    rw [← e88]
    exact (frame_part hF hFn (Kept.refl _) (o := 88) (n := 4) (by decide) (by decide)).1
  have hlo : (Sym.load 0 72 8).eval E = loW m := (load_eq (r := 0) rfl hF (by decide)).trans hH.w72
  have hK : (Sym.load 0 92 4).eval E = BitVec.ofNat 64 (Kof m st.data.dmem) := by
    show E.load 0 92 4 = _
    rw [load_eqN (r := 0) rfl hF (by decide), e92]
    unfold Kof
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlo32 : (loW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hln32 : (lnW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
  have hK32 : Kof m st.data.dmem < 2 ^ 32 := Print.wordN4_lt (by
    rw [← e92]; exact (frame_part hF hFn (Kept.refl _) (o := 92) (n := 4) (by decide) (by decide)).1)
  have hr8 : (Sym.bin .add .W64 (.load 0 72 8) (.load 0 92 4)).eval E =
      BitVec.ofNat 64 (Kof m st.data.dmem + (loW m).toNat) := by
    simp only [Sym.eval] at hlo hK ⊢
    rw [hlo, hK]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hrbx : E.regs .rbx = BitVec.ofNat 64 (lnW m).toNat := by
    show reg st.data .rbx = _; rw [hH.rbx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hX : (Sym.bin .add .W64 (.bin .add .W64 (.load 0 72 8) (.load 0 92 4)) (.reg .rbx)).eval E =
      BitVec.ofNat 64 (Kof m st.data.dmem + (loW m).toNat + (lnW m).toNat) := by
    simp only [Sym.eval] at hr8 ⊢
    rw [hr8, hrbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  obtain ⟨hpops, hkeep⟩ := exit16 hH.ws
  have hdf0 : m.df = false := hpre.stk.df
  walk_open hp w365 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `log_at`'s box
    have t1 : tagL m st.data.dmem = 1 := hH.tg.elim (fun t0 => by
      have := (hbyte 0 (by decide) t0).symm.trans hc1.1
      exact absurd this (by decide)) id
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hax : reg st1.data .rax = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) :=
      (hm1.regs .rax _ a0).trans ((load_eq (r := 0) rfl hF (by decide)).trans (by rw [e96]))
    refine .done _ ⟨exit_ret (r := 0) rfl hF (o := 224) (by decide)
      (hH.ws (224, word m.dmem (rspOf m)) (by simp [ws16])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 232) (by rw [← r_add 224 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨⟨d, st.data, hL, hpost, hO, fun _ => ⟨hax, (hf1.mono fun _ h => h.elim), hm1.kept hwf⟩,
        fun t0 => absurd (t0.symm.trans t1) (by decide)⟩,
        exit_saved hm1 rfl hF pop0 hpops hkeep, hm1.df.trans (hH.df.trans hdf0.symm)⟩⟩
  · -- past `MAX_CELLS`
    have t0 : tagL m st.data.dmem = 0 := hH.tg.elim id fun t1 => by
      have := (hbyte 1 (by decide) t1).symm.trans hc1.2.1
      exact absurd this (by decide)
    have hgt : 2 ^ 28 < Kof m st.data.dmem + (loW m).toNat + (lnW m).toNat := by
      have hx := hc1.1
      simp only [SBool.eval] at hx
      rw [hX] at hx
      exact gt1 (by omega) hx
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hM0 : MemAt (cStk - 8) (withMem m st.data.dmem) (reg m .rdx) :=
      hA.sub (hA.refl (X := fun _ => False)) rfl (BitVec.sub_zero _).symm (by unfold N cStk; omega) (by decide)
    have hS0 : Stk 224 (withMem m st.data.dmem) :=
      (hA.sub (n' := 224) (hA.refl (X := fun _ => False)) rfl (BitVec.sub_zero _).symm (by unfold N cStk; omega)
        (by decide)).stk
    have hcf1 : CallFrame (withMem m st.data.dmem) (R 208 m) (ApplyHint.ws (withMem m st.data.dmem)) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df.trans (hH.df.trans hdf0.symm), hk1⟩
      rw [hf1.word fun _ _ h => h]
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← r16]; exact hH.ws (176, reg m .rbx) (by simp [ws16])
      · rw [← r16]; exact hH.ws (184, reg m .r12) (by simp [ws16])
      · rw [← r16]; exact hH.ws (192, reg m .r13) (by simp [ws16])
      · rw [← r16]; exact hH.ws (200, reg m .r14) (by simp [ws16])
      · rw [← r16]; exact hH.ws (208, reg m .r15) (by simp [ws16])
      · rw [← r16]; exact hH.ws (216, reg m .rbp) (by simp [ws16])
      · show word st.data.dmem (R 208 m + BitVec.ofNat 64 208) = word st.data.dmem (rspOf m)
        rw [r_add 208 m]
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 :=
      (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 24).trans (r16 m 8))
    have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      have e := hH.ws (224, word m.dmem (rspOf m)) (by simp [ws16])
      rwa [r_add 224 m] at e
    exact (ApplyHint.oom hp hfault hS0 hpc1 hsp1 hcf1).mono fun st' ⟨hpc', hsp', ho⟩ => ⟨by
      rw [hpc']
      show Int64.ofBitVec (word st.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hret], hsp',
      ⟨d, st.data, hL, hpost, hO, fun t1 => absurd (t0.symm.trans t1) (by decide),
        fun _ => ⟨fun _ => AHxInv.oomW hM0 hk1 (hf1.mono fun _ h => h.elim) ho,
          fun h => absurd hgt (Nat.not_lt.mpr h)⟩⟩, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
  · -- the tail jump to `put_witness`
    have t0 : tagL m st.data.dmem = 0 := hH.tg.elim id fun t1 => by
      have := (hbyte 1 (by decide) t1).symm.trans hc1.2.1
      exact absurd this (by decide)
    have hle : Kof m st.data.dmem + (loW m).toNat + (lnW m).toNat ≤ 2 ^ 28 := by
      have hx := hc1.1
      simp only [SBool.eval] at hx
      rw [hX] at hx
      exact le1 (by omega) hx
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsp1 : rspOf st1.data = rspOf m := (hm1.regs .rsp _ sp2).trans ((eval_ptr rfl 224).trans (r_add 224 m))
    have hw8 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = word m.dmem (reg m .rdi + BitVec.ofNat 64 o) :=
      fun o ho => (load_eq (r := 1) rfl hHm ho).trans (word_congr fun i hi => by
        rw [← add_ofNat_add]; exact hH.hint _ (by omega))
    have ha : PWit.SameArgs (tmK m st.data.dmem (Kof m st.data.dmem)) st1.data :=
      ⟨(reg_of hm1 di2).trans hH.rbp, (reg_of hm1 si2).trans hH.r12, (reg_of hm1 dx2).trans (hw8 24 (by decide)),
        (reg_of hm1 cx2).trans (hw8 32 (by decide)), (reg_of hm1 r82).trans hr8,
        (reg_of hm1 r92).trans (by
          show UnOp.apply .trunc .W32 (E.regs .rbx) = _
          rw [hrbx, GPowN.trunc_ofNat hln32, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl), hsp1,
        hm1.df.trans (hH.df.trans hdf0.symm)⟩
    have hf : SameOutside (tmK m st.data.dmem (Kof m st.data.dmem)).dmem st1.data.dmem
        (WinN PWit.N (tmK m st.data.dmem (Kof m st.data.dmem))) := hf1.mono fun _ h => h.elim
    have hpre' : PWit.Pre (tmK m st.data.dmem (Kof m st.data.dmem)) :=
      ⟨hA.sub (hA.refl (X := fun _ => False)) rfl (BitVec.sub_zero _).symm (by unfold PWit.N N; omega) (by decide),
        hb.fits d st.data hL hpost t0 hle⟩
    have hP := PWit.pre_congr ha hf hk1 hpre'
    have hra : word st1.data.dmem (rspOf st1.data) = word m.dmem (rspOf m) := by
      have e := hH.ws (224, word m.dmem (rspOf m)) (by simp [ws16])
      rw [r_add 224 m] at e
      rw [hsp1]
      exact (hf1.word fun _ _ h => h).trans e
    have hcs := exit_saved hm1 rfl hF pop2 hpops hkeep
    refine (AHx.tail_spec hpw hpc1 hP).mono fun s ⟨h1, h2, h3⟩ => ⟨?_, by rw [h2, hsp1],
      ⟨⟨d, st.data, hL, hpost, hO, fun t1 => absurd (t0.symm.trans t1) (by decide),
        fun _ => ⟨fun h => absurd hle (Nat.not_le.mpr h), fun _ => PWit.post_congr ha hf hk1 hpre' h3⟩⟩,
      fun r hr => (h3.2.1 r hr).trans (hcs r hr), h3.2.2.trans (hm1.df.trans (hH.df.trans hdf0.symm))⟩⟩
    rw [h1]
    show Int64.ofBitVec (word st1.data.dmem (rspOf st1.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hra]

end

end X86.Pilot.AHxWh
