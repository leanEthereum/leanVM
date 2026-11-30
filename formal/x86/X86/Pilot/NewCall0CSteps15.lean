module

public import X86.Pilot.NewCall0CSteps14
import all X86.Pilot.NewCall0CW1612
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's prefix (1612, 1649)

`s1612`: `grind_check` failed, to the heights' free with the replay failed; else `skip_samples(17)`. `s1649`:
`skip_scalars(2)`, its result the bus's prefix `rp7`.
-/

namespace X86.Pilot.NewCall0CSteps15

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1612 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12

@[expose] public section

variable [AllocModel] [XHost]

/-- **Back from `grind_check`** (1612 to 1615 or 1649). -/
theorem s1612 {k : Nat} (hp : Placed code k)
    (hss : Spec (Labels.label X86.Code.F.Skip_samples.sym) SkipSamples.PreImg RVSkipS.Post2) : S1612 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1649)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1612c st.data := m0 hpre hX.cb hX.r13 hX.r14 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨y, hy⟩ := hX.y4
  ok_split w1612c_ok with kp0 si0 sp0 r130 r140 rg0 ra0 ww0 di0 kp1 di1 mem1 sp1 r131 r141 rg1
  walk_open hp w1612c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `Ok`: `skip_samples(17)`
    have h := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615) = true at h
    have hax := eqM h
    obtain ⟨y5, hy5⟩ : ∃ y, rp5 m i = some y := by
      cases e : rp5 m i with
      | none => exact absurd hax (hX.er e)
      | some y => exact ⟨y, rfl⟩
    have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    refine ss_call hss hpre hc h0 hX.cb (hX.ok y5 hy5).2 (lim := [(0, 8, 16)]) (by decide) hf1 (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
      ((reg_of hm1 si0).trans rfl) (by decide) (by decide) hpc1
      fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hT2 => .done _ (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
        (hcs .r14 rfl).trans ((reg_of hm1 r140).trans (eval_ptr rfl 1232)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp),
        ⟨_, by rw [rp6, hy5]; rfl, hT2⟩, ⟨y, hy⟩, hX.dp,
        (hcs .r15 rfl).trans ((reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15), ?_,
        hX.hs.keep hpre hX.cb hf2 (fun q hq => hq.elim (fun h => .inl (by have := inLim1 h; omega)) skW_hb) hk2
          hlv2 ((hcs .rbx rfl).trans (reg_all hm1 kp0 (q := .rbx) (by simp)))
          ((hcs .rbp rfl).trans (reg_all hm1 kp0 (q := .rbp) (by simp)))
          ((hcs .r12 rfl).trans (reg_all hm1 kp0 (q := .r12) (by simp)))⟩)
    rw [← hX.w80]
    exact keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      rw [r_off hpre (by omega)]
      rcases hq with hq | hq
      · have := inLim1 hq
        omega
      · unfold SkW at hq
        omega
  · -- an error: the heights' free
    have h := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615) = false at h
    have hax := neM h
    have hn : rp5 m i = none := by
      cases e : rp5 m i with
      | none => rfl
      | some y => exact absurd (hX.ok y e).1 hax
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    exact .done _ (.inr (x1615_nr hX.hs hX.cb hpc1 he hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16))
      ((reg_of hm1 r131).trans (eval_ptr rfl 1247)) (reg_all hm1 kp1 (q := .rbp) (by simp))
      (reg_all hm1 kp1 (q := .rbx) (by simp)) ((reg_of hm1 di1).trans (load_eq (r := 0) rfl hmR (by decide)))
      (chRes_none (hX.hs.rpl7_none hy hX.dp (rp7_of5 hn)))))

/-- **Back from `skip_samples`** (1649 to 1652): `skip_scalars(2)`. -/
theorem s1649 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post) : S1649 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1652)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1649c st.data := m0 hpre hX.cb hX.r13 hX.r14 _
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨y6, hy6, hT⟩ := hX.y6
  ok_split w1649c_ok with kp0 si0 sp0 r130 r140 rg0 ra0 ww0 di0
  walk_open hp w1649c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  refine sk_call hsk hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) hf1 (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 si0).trans rfl) (by decide) hpc1
    fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hok her => .done _ ⟨hpc2, hB2,
      (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
      (hcs .r14 rfl).trans ((reg_of hm1 r140).trans (eval_ptr rfl 1232)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp),
      fun y hy => hok y (by rw [rp7, hy6, Option.bind_some] at hy; exact hy),
      fun hn => her (by rw [rp7, hy6, Option.bind_some] at hn; exact hn), hX.y4, hX.dp,
      (hcs .r15 rfl).trans ((reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15), ?_,
      hX.hs.keep hpre hX.cb hf2 (fun q hq => hq.elim (fun h => .inl (by have := inLim1 h; omega)) skW_hb) hk2
        hlv2 ((hcs .rbx rfl).trans (reg_all hm1 kp0 (q := .rbx) (by simp)))
        ((hcs .rbp rfl).trans (reg_all hm1 kp0 (q := .rbp) (by simp)))
        ((hcs .r12 rfl).trans (reg_all hm1 kp0 (q := .r12) (by simp)))⟩
  rw [← hX.w80]
  exact keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
    rw [r_off hpre (by omega)]
    rcases hq with hq | hq
    · have := inLim1 hq
      omega
    · unfold SkW at hq
      omega

end

end X86.Pilot.NewCall0CSteps15
