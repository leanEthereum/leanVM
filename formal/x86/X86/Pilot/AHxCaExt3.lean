module

public import X86.Pilot.AHxCaExt

/-!
# `apply_hint`, arm 5: the `extend` branch

`extBranch`: at `extend`'s call leaf (`ECall`), the call (`extPre`), the `Mem` at its return (`extMem`), `w454` (its
`ud2` refuted: the powers now reach `c`), and the tail from 457 with `extend`'s return as the reference memory: the
power there the model's (`powM_congr`), outside the arm's window (the new powers' buffer made of freed bytes and bytes
that were not data memory).
-/

namespace X86.Pilot.AHxCa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N fr_win fr_map)
open X86.Pilot.AHxBd (withMem)

@[expose] public section

variable [AllocModel] [XHostV]

theorem extBranch {k : Nat} (hp : Placed code k) (hext : Spec (Labels.label GPowN.extL) GPowX.Pre GPowX.Post)
    (hput : PutSpec) (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData}
    (hb : BP m) (hcc : cc m < 2 ^ 28) (hle : lenW m.dmem (gOf m) ≤ cc m) {env : Env} {st1 : MachineState}
    (hpc1 : Stop.Ok env k st1 (.call GPowN.extL 454)) (hE : ECall m st1.data)
    (hbx : reg st1.data .rbx = BitVec.ofNat 64 (fpOf m)) (h12 : reg st1.data .r12 = ptW m)
    (h14 : reg st1.data .r14 = gOf m) (h15 : reg st1.data .r15 = BitVec.ofNat 64 (cc m))
    (hbp : reg st1.data .rbp = MOf m) (hws : WordsAt st1.data.dmem (R 208 m) (ApplyHint.ws m))
    (hdf : st1.data.df = m.df) : Eventually (stepX) (Ret m) st1 := by
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have hwn := hb.mem.stk.wNw
  obtain ⟨hPre, e8, ec, el, epw, hcP, hcN⟩ := extPre hb hcc hE
  have frE : ∀ q, GPowX.Fr st1.data.dmem (gOf m) q ↔ GPowX.Fr m.dmem (gOf m) q := fun q => by
    unfold GPowX.Fr; rw [e8, ec, hcP, hcN]
  have hs : GPowX.selfOf st1.data = gOf m := hE.rdi
  have hup : GPowX.upOf st1.data = cc m := by
    show (reg st1.data .rsi).toNat = _
    rw [hE.rsi, BitVec.toNat_ofNat]; omega
  have sNw := hb.gp.sNw
  unfold NoWrap at sNw
  have gF : Apart (R 208 m) 216 (gOf m) 24 :=
    apart_symm ((LogBelow.apart_in hb.aw.hs (b := R 208 m) (k := 216) (by rw [g1, g2]; omega_only [g3, hNc])
      (by rw [g1, g2]; omega_only [g3, hNc])).mono (by decide) (Nat.le_refl _))
  have wM1 : Mapped st1.data.dmem (W N m) (stack + N + 8) := hb.mem.stk.wMap.of_kept hE.kp
  have winM : ∀ q, WinN N m q → (st1.data.dmem.get? q).isSome := fun q hw => by
    obtain ⟨i1, i2⟩ := inRange_eq hw
    rw [← i2]
    exact wM1 _ i1
  refine call_leaf hpc1 hext hPre fun st2 hpc2 hsp2 hq => ?_
  have hq0 := hq
  obtain ⟨hA2, hO2⟩ := extMem hb hcc hE hq
  obtain ⟨gp2, hlen2, hpw2, -, hnew, -, hgl, hcs2, hdf2⟩ := hq
  rw [hs] at gp2 hlen2 hpw2 hnew hgl
  rw [hup] at hlen2 hpw2
  -- the frame's bytes above the return slot miss `extend`'s change
  have eWE : (GPowX.WE st1.data).toNat = (rspOf m).toNat - 208 - (stack + 280) := by
    unfold GPowX.WE; rw [hE.rsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
  have nChg : ∀ t, 8 ≤ t → t < 216 →
      ¬GPowX.Chg st1.data.dmem (gOf m) (GPowX.WE st1.data) (stack + 280) (R 208 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 hx => by
      have hw := fr_win hb.mem h2
      have et : (R 208 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 208 + t := by
        rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2, hNc]), g2]
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact hdr_notWin hb (by unfold InRange at hx ⊢; omega) hw
      · refine hdr_notWin hb ?_ hw
        rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
          X86.Sym.toNat_add_ofNat _ _ (by omega)] at hx
        rw [X86.Sym.inRange_iff sNw]
        omega
      · exact fr_notWin hb ((frE _).1 hx) hw
      · obtain ⟨i1, i2⟩ := inRange_eq hx
        rw [← i2] at hw
        exact AHxBd.base_notWinN (a := m) hb.mem rfl _ i1 hw
      · rw [X86.Sym.inRange_iff (by rw [eWE]; omega_only [g3, g4, g1, hNc]), eWE, et] at hx
        omega_only [hx, g3, hNc]
      · have := winM _ hw
        rw [hx] at this
        exact absurd this (by decide)
  have hws2 : WordsAt st2.data.dmem (R 208 m) (ApplyHint.ws m) := fun p hp => by
    have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
      simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun i hi => ?_).trans (hws p hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hgl.so _ (nChg _ (by omega) (by omega))
  -- `w454`
  have mF2 : Mapped st2.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    fr_map (m := withMem m st2.data.dmem) hA2 (fun _ _ h => h)
  have gM2 : Mapped st2.data.dmem (gOf m) 24 := gp2.sMap
  have gN2 : NoWrap (gOf m) 24 := gp2.sNw.mono (by decide)
  let E4 := Env.ofMachine st2.data [(R 208 m, 216), (gOf m, 24)] (fun _ => 0) (Host.addrOf (k + 457)).toBitVec
  have hwf4 : E4.WF := Env.wf_of ⟨mF2, ⟨gM2, gN2⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact gF)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hsp2' : rspOf st2.data = R 208 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hE.rsp])
  have hm4 : Match E4 S454 st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, ((hcs2 .r14 rfl).trans h14).trans (ptr0 rfl).symm, trivial⟩ trivial trivial
    trivial
  ok_split w454_ok with cx4 sp4 bx4 r124 r154 bp4 ww4 rg4
  have h154 : E4.regs .r15 = BitVec.ofNat 64 (cc m) := (hcs2 .r15 rfl).trans h15
  have hl16 : (Sym.load 1 16 8).eval E4 = BitVec.ofNat 64 (cc m + 1) := by
    show E4.load 1 16 8 = _
    rw [load_eq (r := 1) rfl gM2 (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    have h := hlen2
    unfold lenW at h
    rw [h]
    omega
  walk_open hp w454 hwf4 hpc2 hm4 [] [] as st3 hm5 hc5 hpc5
  · -- the `ud2`: refuted
    have h : (!CmpOp.apply .ult .W64 (E4.regs .r15) ((Sym.load 1 16 8).eval E4)) = true := hc5.1
    have hlt' : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (cc m)) (BitVec.ofNat 64 (cc m + 1)) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, Width.bits, Nat.reducePow]
      omega
    rw [h154, hl16, hlt'] at h
    exact absurd h (by decide)
  have hf5 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (hm5.sameOutside_within hwf4 ww4).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hk5 := hm5.kept hwf4
  have hcap2 : cc m + 1 ≤ capW st2.data.dmem (gOf m) := by have := gp2.lenle; omega
  have hL : LCa m st2.data.dmem := by
    refine ⟨hA2, hO2, gM2, gp2.pMap.shift (o := 8 * cc m) (n' := 8) (by omega), gp2.pNw.shift (by omega) (by decide),
      fun i hi hw => ?_, ?_, fun h => hb.fit hcc h⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
      rcases hnew (8 * cc m + i) (by omega) with hF | hn
      · exact fr_notWin hb ((frE _).1 hF) hw
      · have := winM _ hw
        rw [hn] at this
        exact absurd this (by decide)
    · show GPowX.pw st2.data.dmem (gOf m) (cc m) = _
      rw [hpw2 _ (Nat.le_refl _), el]
      exact powM_congr (fun j hj => epw j (Nat.lt_of_lt_of_le hj hb.gp.lenle)) (Nat.lt_of_lt_of_le
        (by decide) hb.gp.len1) _
  have hH : H457 k m st2.data.dmem st3 := by
    refine ⟨hpc5, (hm5.regs .rsp _ sp4).trans (eval_ptr rfl 8),
      (hm5.regs .rbx _ bx4).trans ((hcs2 .rbx rfl).trans hbx),
      (hm5.regs .r12 _ r124).trans ((hcs2 .r12 rfl).trans h12), (hm5.regs .r15 _ r154).trans h154, hcc,
      (hm5.regs .rcx _ cx4).trans (ptr0 rfl), (hm5.regs .rbp _ bp4).trans ((hcs2 .rbp rfl).trans hbp),
      fun p hp => (hf5.word fun _ _ h => h).trans (hws2 p hp), hm5.df.trans (hdf2.trans hdf),
      hf5.mono fun _ h => h.elim, hk5⟩
  exact (step457 hp hput hfault hb hL hH).mono fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd hcc (by omega),
    fun _ h => absurd h (Nat.not_lt.mpr hle), fun _ _ => ⟨st1.data, st2.data, hE, hq0, hO2, h3⟩, h4⟩

end

end X86.Pilot.AHxCa
