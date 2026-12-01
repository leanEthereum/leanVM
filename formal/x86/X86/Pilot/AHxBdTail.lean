module

public import X86.Pilot.AHxBdKit
public import X86.Pilot.AHxTail

/-!
# `apply_hint`, arms 9 and 10: the shared tail for a stack destination

`tail`: from `.L_50` (`H564`), `w564` and `bits_base(out = R 240 + 104, .., fp, Stack(off), nbits, what)`, then
`w569`: past `MAX_CELLS` `bits_base`'s box returned, else the tail jump to `put_bits(m, fp + off, nbits, lo + 2^64 hi)`
(`AHx.tail_spec`), whose run on the `Mem` of `a` is asked to be defined and to succeed.
-/

namespace X86.Pilot.AHxBd

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF memEff_trans)
open X86.Pilot.AHxLimb (N)

@[expose] public section

def bbL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute9bits_base"
def pbL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute8put_bits"

theorem inR_eq {p q : BitVec 64} : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem tag0 [Labels] {E : Env} (h : (Sym.load 0 104 4).eval E = 0) :
    (SBool.cmp .eq .W32 (.load 0 104 4) (.lit 1)).eval E = false := by
  show CmpOp.apply .eq .W32 ((Sym.load 0 104 4).eval E) (BitVec.ofNat 64 1) = false
  rw [h]; decide

theorem tag1 [Labels] {E : Env} (h : (Sym.load 0 104 4).eval E = 1) :
    (SBool.cmp .eq .W32 (.load 0 104 4) (.lit 1)).eval E = true := by
  show CmpOp.apply .eq .W32 ((Sym.load 0 104 4).eval E) (BitVec.ofNat 64 1) = true
  rw [h]; decide

/-- The exit's pops from `R 240`. -/
theorem exit32 {m d : MachineData} (hw : WordsAt d.dmem (R 240 m) (ws32 m)) :
    (∀ p ∈ pushes32, p.2 + 8 ≤ 248 ∧ word d.dmem (R 240 m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ pushes32.map Prod.fst → d.regs.get64 q = m.regs.get64 q := by
  have hw' : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ws32 m → word d.dmem (R 240 m + BitVec.ofNat 64 o) = v :=
    fun h => hw (_, _) h
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [pushes32, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hw' (by simp [ws32])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushes32]) hn

variable [AllocModel] [XHostV]

/-- **The shared tail** for a stack destination: see the module doc. -/
theorem tail {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post)
    (hpb : Spec (Labels.label pbL) PBits.Pre PBits.Post) {m a : MachineData} {lo hi nb off tg : BitVec 64}
    {st : MachineState} (hH : H564 k m a lo hi nb off tg st) (hst : tg.toNat % 2 ^ 32 ≠ 1)
    (hnb : nb.toNat < 2 ^ 32) (hoff : off.toNat < 2 ^ 32)
    (hfit : fpOf m + off.toNat + nb.toNat ≤ 2 ^ 28 →
      (putsF (fBv lo hi (fpOf m + off.toNat)) (memOf a.dmem (MOf m)) nb.toNat).isSome) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      (2 ^ 28 < fpOf m + off.toNat + nb.toNat → BoxM m a s.data (reg s.data .rax) 6) ∧
      (fpOf m + off.toNat + nb.toNat ≤ 2 ^ 28 → ∀ mw,
        putsF (fBv lo hi (fpOf m + off.toNat)) (memOf a.dmem (MOf m)) nb.toNat = some mw →
        reg s.data .rax = 0 ∧ MemEff a.dmem s.data.dmem (MOf m) (WinN N m) mw) ∧ Regs m s.data) st := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hH.ma hH.ra
  have hF := fr240 hH.ma hH.ra hH.ka
  have hFn := hF.2
  unfold NoWrap at hFn
  have eWa : W N a = W N m := by unfold W; rw [hH.ra]
  have wGa := hH.ma.stk.wG
  rw [eWa] at wGa
  have hfp32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 569)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S564 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 24).symm, hH.r15.trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
  ok_split w564_ok with bx1 sp1 r151 di1 si1 dx1 cx1 r81 r91 bp1 ra1 m8 m16 ww1 rg1
  walk_open hp w564 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hka1 : Kept a.dmem st1.data.dmem := hH.ka.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m) 24) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by omega)]
      omega
  have hfa1 : SameOutside a.dmem st1.data.dmem (WinN N m) := (hH.fa.trans hf1).mono fun q h => h.elim id fun h => by
    rw [← inR_eq (p := R 240 m) (q := q)]
    exact win240 hH.ma hH.ra (Nat.lt_trans h (by decide))
  have hF1 : Mapped st1.data.dmem (R 240 m) 248 := hF.1.of_kept hk1
  have hsp1 : rspOf st1.data = R 240 m := (hm1.regs .rsp _ sp1).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = R 240 m + BitVec.ofNat 64 104 := (hm1.regs .rdi _ di1).trans hH.rdi
  have h81 : reg st1.data .r8 = BitVec.ofNat 64 (fpOf m) := (hm1.regs .r8 _ r81).trans hH.r8
  have h91 : reg st1.data .r9 = tg := (hm1.regs .r9 _ r91).trans hH.r9
  have hbp1 : reg st1.data .rbp = MOf m := (hm1.regs .rbp _ bp1).trans hH.rbp
  have hr151 : reg st1.data .r15 = R 240 m + BitVec.ofNat 64 104 :=
    (hm1.regs .r15 _ r151).trans (eval_ptr rfl 104)
  have hbx1 : reg st1.data .rbx = nb :=
    (hm1.regs .rbx _ bx1).trans ((load_eq (r := 0) rfl hF.1 (by decide)).trans hH.w88)
  have hw8 : word st1.data.dmem (R 240 m + BitVec.ofNat 64 8) = off :=
    (hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide)).trans
      (by rw [m8]; exact (load_eq (r := 0) rfl hF.1 (by decide)).trans hH.w56)
  have hw16 : word st1.data.dmem (R 240 m + BitVec.ofNat 64 16) = nb :=
    (hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide)).trans
      (by rw [m16]; exact (load_eq (r := 0) rfl hF.1 (by decide)).trans hH.w88)
  have eoff : off = BitVec.ofNat 64 off.toNat := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  have enb : nb = BitVec.ofNat 64 nb.toNat := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  have hoffB : BitsBase.offOf st1.data = off.toNat := by
    unfold BitsBase.offOf BitsBase.offW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 8) (n := 8) (by decide) (by decide)).1 hoff
      (hw8.trans eoff), BitVec.toNat_ofNat]
    omega
  have hlenB : BitsBase.lenOf st1.data = nb.toNat := by
    unfold BitsBase.lenOf BitsBase.lenW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 16) (n := 8) (by decide) (by decide)).1 hnb
      (hw16.trans enb), BitVec.toNat_ofNat]
    omega
  have hfpB : BitsBase.fpOf st1.data = fpOf m := by
    unfold BitsBase.fpOf; rw [h81, BitVec.toNat_ofNat]; omega
  have efit : BitsBase.fpOf st1.data + BitsBase.offOf st1.data + BitsBase.lenOf st1.data =
      fpOf m + off.toNat + nb.toNat := by rw [hfpB, hoffB, hlenB]
  have hnh : ¬BitsBase.heap st1.data := fun hh => hst (by unfold BitsBase.heap at hh; rwa [h91] at hh)
  have l648 : (W 648 st1.data).toNat = (rspOf m).toNat - 240 - (stack + 648) := by
    unfold W; rw [hsp1, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]
  have hW1 : ∀ q, BitsBase.Wb st1.data q → WinN N m q := fun q h => by
    unfold BitsBase.Wb at h
    unfold WinN
    rw [X86.Sym.inRange_iff (by rw [l648]; omega_only [g3, g4, g2, hc]), l648] at h
    rw [X86.Sym.inRange_iff g4, g2]
    omega_only [h, g3, hc]
  have hO1 : ∀ q, InRange (R 240 m + BitVec.ofNat 64 104) 16 q → WinN N m q := fun q h => by
    rw [← inR_eq (p := R 240 m + BitVec.ofNat 64 104) (q := q), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact win240 hH.ma hH.ra (by have := h; unfold InRange at this; omega)
  have hP : BitsBase.Pre st1.data := by
    refine ⟨by rw [hsp1, g1]; omega_only [g3, hc], ?_, ?_, ?_, ?_, hm1.df.trans (hH.cf.df.trans hH.df0), ?_, ?_, ?_,
      ?_, fun hh => absurd hh hnh⟩
    · have h16 := hH.ma.al
      rw [hH.ra] at h16
      rw [hsp1, g1]
      omega_only [h16, g3, hc]
    · have hm := hH.ma.stk.wMap.of_kept hka1
      rw [eWa] at hm
      exact mapped_sub hm (by unfold NoWrap; omega_only [g4]) (by rw [l648, g2]; omega_only [g3, hc])
        (by rw [l648, g2]; omega_only [g3, hc])
    · unfold NoWrap; rw [l648]; omega_only [g3, g4, g2, hc]
    · exact apart_symm (LogBelow.apart_in (apart_symm wGa) (by rw [l648, g2]; omega_only [g3, hc])
        (by rw [l648, g2]; omega_only [g3, hc]))
    · unfold BitsBase.outOf; rw [hdi1]
      exact (frame_part hF1 hF.2 (Kept.refl _) (o := 104) (n := 16) (by decide) (by decide)).1
    · unfold BitsBase.outOf; rw [hdi1]
      exact (frame_part hF1 hF.2 (Kept.refl _) (o := 104) (n := 16) (by decide) (by decide)).2
    · unfold BitsBase.outOf; rw [hdi1]
      exact apart_symm (LogBelow.apart_in (apart_symm wGa)
        (by rw [frame_nat hF.2 (by decide), g1, g2]; omega_only [g3, hc])
        (by rw [frame_nat hF.2 (by decide), g1, g2]; omega_only [g3, hc]))
    · unfold BitsBase.outOf Apart; rw [hdi1, frame_nat hF.2 (by decide), l648, g1]; omega_only [g3, hc]
  have hQ' : ∀ d' : MachineData, BitsBase.Post st1.data d' →
      SameOutside st1.data.dmem d'.dmem (BitsBase.Y st1.data st1.data.dmem) ∧ Kept st1.data.dmem d'.dmem :=
    fun d' hq => by
      by_cases hf : BitsBase.fpOf st1.data + BitsBase.offOf st1.data + BitsBase.lenOf st1.data ≤ 2 ^ 28
      · obtain ⟨-, -, so, kp⟩ := hq.1 hnh hf
        exact ⟨so.mono fun q h => h.elim .inl fun h => .inr (.inl (h.mono (by decide))), kp⟩
      · obtain ⟨-, -, so, kp, -⟩ := hq.2.1 hnh (Nat.lt_of_not_le hf)
        exact ⟨so, kp⟩
  have hcf1 : CallFrame m (R 240 m) (ws32 m) st1.data :=
    hH.cf.walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact absurd rfl hne
  refine CallFrame.step hcf1 hpc1 hbb hP (X := BitsBase.Y st1.data st1.data.dmem)
    (fun d' hq => ⟨(hQ' d' hq).1, hq.2.2.2.1, (hQ' d' hq).2, hq.2.2.2.2⟩) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  · have hp1 : 192 ≤ p.1 ∧ p.1 ≤ 240 := by
      simp only [ws32, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have e : (R 240 m + BitVec.ofNat 64 (p.1 + j)).toNat = (rspOf m).toNat - 240 + (p.1 + j) := by
      rw [toNat_add_ofNat _ _ (by omega_only [g1, g3, g4, g2, hp1, hj, hc]), g1]
    rcases hx with hx | hx | hx | hx
    · unfold BitsBase.Wb at hx
      rw [X86.Sym.inRange_iff (by rw [l648]; omega_only [g3, g4, g2, hc]), l648, e] at hx
      omega_only [hx, hp1, g3, hc]
    · unfold BitsBase.outOf at hx
      rw [hdi1, X86.Sym.inRange_iff (by rw [frame_nat hF.2 (by decide)]; omega), frame_nat hF.2 (by decide), e,
        g1] at hx
      omega_only [hx, hp1, hj, g3, hc]
    · have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      unfold Apart at wGa
      rw [X86.Sym.inRange_iff b0, e] at hx
      omega_only [hx, wGa, g2, g3, g4, hp1, hj, hc]
    · have := hF1 (p.1 + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
  obtain ⟨hso2, hk12⟩ := hQ' _ hq2
  have hF2 : Mapped st2.data.dmem (R 240 m) 248 := hF1.of_kept hk12
  let E2 := Env.ofMachine st2.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 569)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hF2, hF.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hr152 : st2.data.regs.get64 .r15 = R 240 m + BitVec.ofNat 64 104 := (hcs2 .r15 rfl).trans hr151
  have hm2 : Match E2 S569 st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨(hsp2.trans (by rw [hsp1])).trans (eval_ptr rfl 8).symm, hr152.trans (eval_ptr rfl 104).symm, trivial⟩
    trivial trivial trivial
  ok_split w569_ok with a0 sp0 pop0 ww0 rg0 cx3 dx3 si3 di3 sp3 r83 pop3 ww3 rg3
  have hl104 : (Sym.load 0 104 4).eval E2 = wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 :=
    load_eqN (r := 0) rfl hF2 (by decide)
  have hfa2 : SameOutside a.dmem st2.data.dmem (fun q => WinN N m q ∨ InRange base size q ∨ a.dmem.get? q = none) :=
    (hfa1.trans hso2).mono fun q h => by
      rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inl (hW1 q h)
      · unfold BitsBase.outOf at h; rw [hdi1] at h; exact .inl (hO1 q h)
      · exact .inr (.inl h)
      · refine .inr (.inr ?_)
        rcases ha : a.dmem.get? q with _ | x
        · rfl
        · have := hka1 q (by rw [ha]; rfl)
          rw [h] at this
          exact absurd this (by decide)
  obtain ⟨hpops, hkeep⟩ := exit32 hcf2.words
  walk_open hp w569 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · -- `bits_base`'s box
    have hgt : 2 ^ 28 < fpOf m + off.toNat + nb.toNat := by
      refine Nat.lt_of_not_le fun hle => ?_
      obtain ⟨t0, -, -, -⟩ := hq2.1 hnh (by rw [efit]; exact hle)
      unfold BitsBase.outOf at t0
      rw [hdi1] at t0
      exact absurd ((tag0 (hl104.trans t0)).symm.trans hc3.1) (by decide)
    obtain ⟨-, bx, -, -, lv⟩ := hq2.2.1 hnh (by rw [efit]; exact hgt)
    unfold BitsBase.outOf at bx
    rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add] at bx
    have hf23 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk23 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
    have hl23 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf23 fun _ _ h => h
    have hl1 : ∀ q, live st1.data.dmem q = live a.dmem q := live_eq hfa1 (base_notWinN hH.ma hH.ra)
    have hax : reg st3.data .rax = word st2.data.dmem (R 240 m + BitVec.ofNat 64 112) :=
      (hm3.regs .rax _ a0).trans (load_eq (r := 0) rfl hF2 (by decide))
    obtain ⟨b0, b16, bF, bL, b4⟩ := bx
    have bF' := KWordAt.fresh_of hka1 bF
    refine .done _ ⟨exit_ret (r := 0) rfl hF2 (o := 240) (by decide) (hcf2.word_at (by simp [ws32])) hpc3,
      exit_rsp hm3 rfl sp0 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun _ => ?_, fun h => absurd hgt (Nat.not_lt.mpr h), exit_saved hm3 rfl hF2 pop0 hpops hkeep,
      hm3.df.trans hcf2.df⟩
    rw [hax]
    refine ⟨⟨b0, b16, ⟨bF'.1, bF'.2.1, bF'.2.2.1.of_kept hk23, bF'.2.2.2⟩, by rw [hl23]; exact bL,
      by rw [hf23.wordN fun _ _ h => h]; exact b4⟩, (hfa2.trans hf23).mono fun q h => h.elim id False.elim,
      fun q hq => by rw [hl23, lv q (hka1 q hq), hl1]⟩
  · -- the tail jump to `put_bits`
    have hle : fpOf m + off.toNat + nb.toNat ≤ 2 ^ 28 := by
      refine Nat.le_of_not_lt fun hgt => ?_
      obtain ⟨t1, -, -, -, -⟩ := hq2.2.1 hnh (by rw [efit]; exact hgt)
      unfold BitsBase.outOf at t1
      rw [hdi1] at t1
      exact absurd ((tag1 (hl104.trans t1)).symm.trans hc3.1) (by decide)
    obtain ⟨-, v4, so, -⟩ := hq2.1 hnh (by rw [efit]; exact hle)
    unfold BitsBase.outOf at v4 so
    rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add, hfpB, hoffB] at v4
    rw [hdi1] at so
    have hf23 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk23 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
    have hka3 : Kept a.dmem st3.data.dmem := (hka1.trans hk12).trans hk23
    have hfa3 : SameOutside a.dmem st3.data.dmem (WinN N m) :=
      ((hfa1.trans so).trans hf23).mono fun q h => by
        rcases h with (h | h | h) | h
        · exact h
        · exact hW1 q h
        · exact hO1 q (h.mono (by decide))
        · exact h.elim
    have hkw : ∀ t, 24 ≤ t → t + 8 ≤ 104 → word st2.data.dmem (R 240 m + BitVec.ofNat 64 t) =
        word st.data.dmem (R 240 m + BitVec.ofNat 64 t) := fun t h1 h2 => by
      have e : ∀ i < 8, (R 240 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 240 + (t + i) :=
        fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), g1]
      have k10 : word st1.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
        word_congr fun i hi => (hf1 _ fun hx => by
          rw [X86.Sym.inRange_iff (by omega), e i hi, g1] at hx
          omega_only [hx, h1, g3, hc])
      refine Eq.trans (word_congr fun i hi => ?_) k10
      · refine hso2 _ fun hx => ?_
        rcases hx with hx | hx | hx | hx
        · unfold BitsBase.Wb at hx
          rw [X86.Sym.inRange_iff (by rw [l648]; omega_only [g3, g4, g2, hc]), l648, e i hi] at hx
          omega_only [hx, h1, g3, hc]
        · unfold BitsBase.outOf at hx
          rw [hdi1, X86.Sym.inRange_iff (by rw [frame_nat hF.2 (by decide)]; omega), frame_nat hF.2 (by decide),
            e i hi, g1] at hx
          omega_only [hx, h2, hi, g3, hc]
        · have b0 := base_nw (self := ‹AllocModel›)
          unfold NoWrap at b0
          unfold Apart at wGa
          rw [X86.Sym.inRange_iff b0, e i hi] at hx
          omega_only [hx, wGa, g2, g3, g4, h2, hi, hc]
        · have := hF1 (t + i) (by omega)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
          rw [hx] at this
          exact absurd this (by decide)
    have hsp3 : rspOf st3.data = rspOf m := (hm3.regs .rsp _ sp3).trans (by
      show R 240 m + BitVec.ofNat 64 240 = rspOf m
      exact r_add 240 m)
    have hdi3 : reg st3.data .rdi = MOf m := (hm3.regs .rdi _ di3).trans ((hcs2 .rbp rfl).trans hbp1)
    have hsi3 : reg st3.data .rsi = BitVec.ofNat 64 (fpOf m + off.toNat) :=
      (hm3.regs .rsi _ si3).trans ((load_eqN (r := 0) rfl hF2 (by decide)).trans v4)
    have hcx3 : reg st3.data .rcx = lo :=
      (hm3.regs .rcx _ cx3).trans ((load_eq (r := 0) rfl hF2 (by decide)).trans ((hkw 72 (by decide) (by decide)).trans
        hH.w72))
    have h83 : reg st3.data .r8 = hi :=
      (hm3.regs .r8 _ r83).trans ((load_eq (r := 0) rfl hF2 (by decide)).trans ((hkw 64 (by decide) (by decide)).trans
        hH.w64))
    have hdx3 : (reg st3.data .rdx).toNat % 2 ^ 32 = nb.toNat := by
      rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ dx3]
      show (UnOp.apply .trunc .W32 (st2.data.regs.get64 .rbx)).toNat % 2 ^ 32 = _
      rw [hcs2 .rbx rfl, show st1.data.regs.get64 .rbx = nb from hbx1]
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    have hdf3 : st3.data.df = m.df := hm3.df.trans hcf2.df
    have he3 : MemEff a.dmem st3.data.dmem (MOf m) (WinN N a) (memOf a.dmem (MOf m)) :=
      hH.ma.walk hH.ma.refl hfa3 (fun q h => by rw [winEq hH.ra]; exact h) hka3
    have hmem3 : MemAt PBits.N st3.data (MOf m) :=
      hH.ma.sub he3 (hdf3.trans (hH.df0.trans hH.ma.stk.df.symm)) (by rw [hsp3, hH.ra, BitVec.sub_zero])
        (by unfold PBits.N N; omega) (by decide)
    have hf3 : PBits.fOf st3.data = fBv lo hi (fpOf m + off.toNat) := by
      funext j
      unfold PBits.fOf fBv PBits.bOf
      rw [hsi3, hcx3, h83, BitVec.toNat_ofNat]
      congr 2
      omega
    have hR0 : PBits.R0 st3.data = putsF (fBv lo hi (fpOf m + off.toNat)) (memOf a.dmem (MOf m)) nb.toNat := by
      unfold PBits.R0 PBits.MOf PBits.nOf
      rw [hf3, hdi3, he3.dec, hdx3]
    have hP3 : PBits.Pre st3.data := ⟨by unfold PBits.MOf; rw [hdi3]; exact hmem3, by rw [hR0]; exact hfit hle⟩
    have hcs := exit_saved hm3 rfl hF2 pop3 hpops hkeep
    have hra : word st3.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      have e := hcf2.word_at (o := 240) (v := word m.dmem (rspOf m)) (by simp [ws32])
      rw [r_add 240 m] at e
      exact (hf23.word fun _ _ h => h).trans e
    refine (AHx.tail_spec hpb hpc3 hP3).mono fun s ⟨h1, h2, h3⟩ => ⟨?_, by rw [h2, hsp3],
      fun h => absurd hle (Nat.not_le.mpr h), fun _ mw hmw => ?_,
      fun r hr => (h3.2.1 r hr).trans (hcs r hr), h3.2.2.trans hdf3⟩
    · rw [h1]
      show Int64.ofBitVec (word st3.data.dmem (rspOf st3.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hsp3, hra]
    · obtain ⟨hax, he⟩ := h3.1 mw (by rw [hR0]; exact hmw)
      unfold PBits.MOf at he
      rw [hdi3] at he
      have he' := memEff_trans he3 he fun q h => hH.ma.winSub (d1 := st3.data) (k := 0)
        (by rw [hsp3, hH.ra, BitVec.sub_zero]) (by unfold PBits.N N; omega) h
      rw [winEq hH.ra] at he'
      exact ⟨hax, he'⟩

end

end X86.Pilot.AHxBd
