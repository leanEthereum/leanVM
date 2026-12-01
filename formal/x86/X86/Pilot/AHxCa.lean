module

public import X86.Pilot.AHxCaExt3

/-!
# `cpu::execute::apply_hint`, arm 5 (`CellAddress`)

`body`: `w441`: the `Fault::OutOfMemory` tail past `MAX_CELLS` (`ApplyHint.oom`, then `AHxLc.oomM` from the entry);
the tail from 457 (`step457`) with the entry as the reference memory when the power is there; else `extBranch`.
-/

namespace X86.Pilot.AHxCa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N fr_win fr_map)
open X86.Pilot.AHxBd (withMem)

@[expose] public section

theorem ja_eval {X : Nat} (hX : X < 2 ^ 64) :
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435455) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435455)) = decide (2 ^ 28 ≤ X) := by
  have e1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435455) = decide (X < 268435455) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, Nat.reducePow,
      Nat.mod_eq_of_lt hX]
  have e2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 268435455) = decide (X = 268435455) := by
    unfold CmpOp.apply
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [low_W64, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  rw [e1, e2]
  by_cases h1 : X < 268435455
  · rw [decide_eq_true h1, decide_eq_false (by omega : ¬2 ^ 28 ≤ X)]; rfl
  · by_cases h2 : X = 268435455
    · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false (by omega : ¬2 ^ 28 ≤ X)]; rfl
    · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_true (by omega : 2 ^ 28 ≤ X)]; rfl

variable [AllocModel] [XHostV]

/-- **Arm 5**: `CellAddress` puts `(g^c, 0)` into `fp + ptr`, the powers grown to `c` first. -/
theorem body {k : Nat} (hp : Placed code k) (hext : Spec (Labels.label GPowN.extL) GPowX.Pre GPowX.Post)
    (hput : PutSpec) (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) :
    BodyOk k 5 BP Q := fun m hpre hb st ha => by
  have hs := hpre.stk
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have hwn := hb.mem.stk.wNw
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := fr_map hb.mem (fun q _ h => ha.cf.kept q h)
  have hFn := mF.2
  unfold NoWrap at hFn
  have gF : Apart (R 208 m) 216 (gOf m) 24 :=
    apart_symm ((LogBelow.apart_in hb.aw.hs (b := R 208 m) (k := 216) (by rw [g1, g2]; omega_only [g3, hNc])
      (by rw [g1, g2]; omega_only [g3, hNc])).mono (by decide) (Nat.le_refl _))
  have gN : NoWrap (gOf m) 24 := hb.gp.sNw.mono (by decide)
  have hHm : Mapped st.data.dmem (reg m .rdi) 12 := hb.hMap.of_kept ha.cf.kept
  have gM : Mapped st.data.dmem (gOf m) 24 := hb.gp.sMap.of_kept ha.cf.kept
  have hg24 : Apart (reg m .rdi) 12 (gOf m) 24 := hb.hg.mono (Nat.le_refl _) (by decide)
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 12), (gOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 454)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, ⟨hHm, hb.hNw⟩, ⟨gM, gN⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.fh
      · exact gF)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hg24)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hrcx : reg st.data .rcx = gOf m := ha.kept .rcx (by simp [keptE])
  have hm : Match E S441 st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨ha.rsp.trans (eval_ptr rfl 8).symm, ha.r13.trans (ptr0 rfl).symm, hrcx.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial
  ok_split w441_ok with sp0 ww0 rg0 bx1 cx1 sp1 r121 r151 bp1 ww1 rg1 bx2 si2 di2 sp2 r122 r142 r152 bp2 ra2 ww2 rg2
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 208 m) 216 q := fun q hq => by
    have e : (R 208 m + BitVec.ofNat 64 160).toNat = (R 208 m).toNat + 160 :=
      X86.Sym.toNat_add_ofNat _ _ (by omega_only [hFn])
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hFn]
    omega
  have hl4 : ∀ o, o + 4 ≤ 12 → (Sym.load 1 o 4).eval E = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 :=
    fun o ho => (load_eqN (r := 1) rfl hHm ho).trans (ha.frame.wordN fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact not_inRange_of_apart (apart_symm hb.fh) hb.hNw mF.2 (by omega) (inF _ hx))
  have hlen : (Sym.load 2 16 8).eval E = word m.dmem (gOf m + BitVec.ofNat 64 16) :=
    (load_eq (r := 2) rfl gM (by decide)).trans (ha.frame.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact not_inRange_of_apart (apart_symm gF) gN mF.2 (by omega) (inF _ hx))
  have hfp32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hce32 : (ceW m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hfpE : UnOp.apply .trunc .W32 (reg st.data .r14) = BitVec.ofNat 64 (fpOf m) := by
    rw [ha.r14, Store.trunc32, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  have hC : c1S.eval E = BitVec.ofNat 64 (cc m) := by
    show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (reg st.data .r14)) (E.load 1 8 4) = _
    rw [hfpE, show E.load 1 8 4 = ceW m from hl4 8 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold cc
    omega
  have hc64 : cc m < 2 ^ 64 := by unfold cc; omega
  have hja : (SBool.and (.not (.cmp .ult .W64 c1S (.lit 268435455)))
      (.not (.cmp .eq .W64 c1S (.lit 268435455)))).eval E = decide (2 ^ 28 ≤ cc m) := by
    show (!CmpOp.apply .ult .W64 (c1S.eval E) _ && !CmpOp.apply .eq .W64 (c1S.eval E) _) = _
    rw [hC]
    exact ja_eval hc64
  have hjb : (SBool.cmp .ult .W64 c1S (.load 2 16 8)).eval E = decide (cc m < lenW m.dmem (gOf m)) := by
    show CmpOp.apply .ult .W64 (c1S.eval E) ((Sym.load 2 16 8).eval E) = _
    rw [hC, hlen]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
    rfl
  have hsoW : ∀ {d : DataMem}, SameOutside st.data.dmem d (InRange (R 208 m) 216) →
      SameOutside m.dmem d (WinN N m) := fun hf => (ha.frame.trans hf).mono fun q h => by
    have h' : InRange (R 208 m) 216 q := h.elim (inF q) id
    obtain ⟨i1, i2⟩ := inRange_eq h'
    rw [← i2]
    exact fr_win hb.mem i1
  walk_open hp w441 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- past `MAX_CELLS`
    have hge : 2 ^ 28 ≤ cc m := of_decide_eq_true (hja.symm.trans hc1.1)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 := hm1.kept hwf
    have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
      ha.cf.walk hm1 hwf ww0 (r := 0) (sz := 216) rfl rfl fun q hq _ => by simp at hq
    refine (ApplyHint.oom hp hfault hs hpc1 ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8)) hcf1).mono
      fun st' ⟨hpc', hsp', ho⟩ => ⟨hpc', hsp', fun _ => ?_, fun h => absurd h (by omega),
        fun h => absurd h (by omega), ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
    exact AHxLc.oomM (e := m.dmem) (y := m.dmem) hb.mem (hsoW (hf1.mono fun _ h => h.elim))
      (ha.cf.kept.trans hk1) ho
  · -- the power is there: the tail from the entry
    have hlt : cc m < lenW m.dmem (gOf m) := of_decide_eq_true (hjb.symm.trans hc1.1)
    have hcc : cc m < 2 ^ 28 := Nat.lt_of_not_le (of_decide_eq_false (hja.symm.trans hc1.2.1))
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk1 := hm1.kept hwf
    have hcap := hb.gp.lenle
    have hL : LCa m m.dmem := by
      refine ⟨hb.mem, rfl, hb.gp.sMap, hb.gp.pMap.shift (o := 8 * cc m) (n' := 8) (by omega),
        hb.gp.pNw.shift (by omega) (by decide), fun i hi hw => ?_, ?_, fun h => hb.fit hcc h⟩
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
        exact not_inRange_of_apart hb.aw.hp hb.gp.pNw hwn (by omega) hw
      · show GPowX.pw m.dmem (gOf m) (cc m) = _
        unfold pv
        rw [powM_lt hlt]
    have hH : H457 k m m.dmem st1 := ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8),
      (hm1.regs .rbx _ bx1).trans hfpE, (hm1.regs .r12 _ r121).trans (hl4 4 (by decide)),
      (hm1.regs .r15 _ r151).trans hC, hcc, (hm1.regs .rcx _ cx1).trans (ptr0 rfl),
      (hm1.regs .rbp _ bp1).trans ha.rbp, fun p hp => (hf1.word fun _ _ h => h).trans (ha.cf.words p hp),
      hm1.df.trans ha.cf.df, hsoW (hf1.mono fun _ h => h.elim), ha.cf.kept.trans hk1⟩
    exact (step457 hp hput hfault hb hL hH).mono fun s ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, fun h => absurd hcc (by omega), fun _ _ => h3, fun _ h => absurd hlt (Nat.not_lt.mpr h), h4⟩
  · -- `extend`
    have hle : lenW m.dmem (gOf m) ≤ cc m := Nat.le_of_not_lt (of_decide_eq_false (hjb.symm.trans hc1.1))
    have hcc : cc m < 2 ^ 28 := Nat.lt_of_not_le (of_decide_eq_false (hja.symm.trans hc1.2.1))
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        cases hb'
        dsimp only at h1 h2
        rw [X86.Sym.inRange_iff (by omega)]
        omega
    have hk1 := hm1.kept hwf
    have hE : ECall m st1.data := ⟨(hm1.regs .rsp _ sp2).trans (ptr0 rfl), (hm1.regs .rdi _ di2).trans (ptr0 rfl),
      (hm1.regs .rsi _ si2).trans hC, hsoW (hf1.mono fun q h => by
        rw [X86.Sym.inRange_iff hFn]
        rw [X86.Sym.inRange_iff (by omega)] at h
        omega), ha.cf.kept.trans hk1, hm1.df.trans (ha.cf.df.trans hs.df)⟩
    have hws1 : WordsAt st1.data.dmem (R 208 m) (ApplyHint.ws m) := fun p hp => by
      have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      refine (word_congr fun i hi => ?_).trans (ha.cf.words p hp)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine hf1 _ fun h => ?_
      rw [X86.Sym.inRange_iff (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
      omega
    exact extBranch hp hext hput hfault hb hcc hle hpc1 hE ((hm1.regs .rbx _ bx2).trans hfpE)
      ((hm1.regs .r12 _ r122).trans (hl4 4 (by decide))) ((hm1.regs .r14 _ r142).trans (ptr0 rfl))
      ((hm1.regs .r15 _ r152).trans hC) ((hm1.regs .rbp _ bp2).trans ha.rbp) hws1 (hm1.df.trans ha.cf.df)

end

end X86.Pilot.AHxCa
