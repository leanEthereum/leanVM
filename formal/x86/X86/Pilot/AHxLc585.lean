module

public import X86.Pilot.AHxLcDefs

/-!
# `apply_hint`, arm 8: through `bits_base`

`step585`: from the arm's label, `w585` and `bits_base(out = R 240 + 104, pages, len, g, fp, bits, nbits, what)`
(`AHxBb.bbCall`); `A603` is the point after it returns: `dst`, `nbits`, `floor`, `fp`, the `Mem` in R12, RBX, R13,
R14, RBP, the pages' length and pointer in the frame, and `bits_base`'s outcome.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem ws32 r32 cf32 g240 fr240 bbL wordN4_of_word inR_eq win240)
open X86.Pilot.AHxBh (HF)
open X86.Pilot.AHxBb (BOut BBo BbAt BbRet bbCall)

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `bits_base`: see the module doc. -/
structure A603 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 603)
  rsp : rspOf st.data = R 240 m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = R 240 m + BitVec.ofNat 64 104
  rbx : reg st.data .rbx = nbW m
  r12 : reg st.data .r12 = dsW m
  r13 : reg st.data .r13 = flW m
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  rbp : reg st.data .rbp = MOf m
  w72 : word st.data.dmem (R 240 m + BitVec.ofNat 64 72) = word m.dmem (MOf m + BitVec.ofNat 64 16)
  w88 : word st.data.dmem (R 240 m + BitVec.ofNat 64 88) = word m.dmem (MOf m + BitVec.ofNat 64 8)
  ws : WordsAt st.data.dmem (R 240 m) (ws32 m)
  df : st.data.df = m.df
  mp : Mapped st.data.dmem (R 240 m) 248
  stack : tgOf m ≠ 1 → BOut m (nbOf m) (bS m) m.dmem st.data.dmem
  heap : tgOf m = 1 → ∃ b dl e : MachineData, BBo m m b (ofOf m) ∧ BitsBase.AtLog b dl ∧ ExecLogAt.Post dl e ∧
    MemAt N (withMem m e.dmem) (MOf m) ∧ memOf e.dmem (MOf m) = memOf m.dmem (MOf m) ∧
    HF m (nbOf m) e.dmem st.data.dmem ∧ SameOutside m.dmem e.dmem (AHxBh.AY m m (reg m .rcx)) ∧
    memBlocks e.dmem (MOf m) = memBlocks m.dmem (MOf m)

theorem step585 {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (ha : ArmAt k 8 m st) :
    Eventually (stepX) (A603 k m) st := by
  have hs := hpre.stk
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra ha.cf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  have hM := hb.mem
  have hHm : Mapped st.data.dmem (reg m .rdi) 24 := hb.hMap.of_kept ha.cf.kept
  have hMm : Mapped st.data.dmem (MOf m) 24 := (hM.hMap.mono (by decide)).of_kept ha.cf.kept
  have hMn : NoWrap (MOf m) 24 := hM.hNw.mono (by decide)
  have fM : Apart (R 240 m) 248 (MOf m) 24 :=
    apart_symm ((LogBelow.apart_in hM.hW (b := R 240 m) (k := 248) (by rw [g1, g2]; omega_only [g3, hc])
      (by rw [g1, g2]; omega_only [g3, hc])).mono (by decide) (Nat.le_refl _))
  have hhM : Apart (reg m .rdi) 24 (MOf m) 24 := hb.hM.mono (Nat.le_refl _) (by decide)
  let E := Env.ofMachine st.data [(R 240 m, 248), (reg m .rdi, 24), (MOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 603)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, ⟨hHm, hb.hNw⟩, ⟨hMm, hMn⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.fh
      · exact fM)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hhM)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S585 st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨(ha.rsp.trans (r32 m 8).symm).trans (eval_ptr rfl 40).symm, ha.r13.trans (ptr0 rfl).symm,
      ha.rbp.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split w585_ok with ax1 bx1 cx1 dx1 si1 di1 bp1 sp1 r81 r91 r121 r131 r141 r151 ra1 m8 m16 m72 m88 ww1 rg1
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 240 m) 248 q := fun q hq => by
    have e : (R 208 m + BitVec.ofNat 64 160).toNat = (rspOf m).toNat - 48 := by
      rw [← r32 m 160, X86.Sym.toNat_add_ofNat _ _ (by omega), g1]; omega
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hFn, g1]
    omega
  have hHst : ∀ o, o + 4 ≤ 24 → wordN st.data.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 =
      wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 := fun o ho => ha.frame.wordN fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart (apart_symm hb.fh) hb.hNw hF.2 (by omega) (inF _ hx)
  have hl4 : ∀ o, o + 4 ≤ 24 → (Sym.load 1 o 4).eval E = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 :=
    fun o ho => by
      show E.load 1 o 4 = _
      rw [load_eqN (r := 1) rfl hHm ho]
      exact hHst o ho
  have hMst : ∀ o, o + 8 ≤ 24 → (Sym.load 2 o 8).eval E = word m.dmem (MOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 2) rfl hMm ho).trans (ha.frame.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact not_inRange_of_apart (apart_symm fM) hMn hF.2 (by omega) (inF _ hx))
  have hfp : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    have h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := ha.r14
    simp only [Sym.eval, h14, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  walk_open hp w585 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m) 248) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      rw [X86.Sym.inRange_iff hFn]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
      (loadSym w585.S0.mem 0 o 8).eval E := fun o ho =>
    hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl ho
  have hF1 : Mapped st1.data.dmem (R 240 m) 248 := hF.1.of_kept hk1
  have hsp1 : rspOf st1.data = R 240 m := (hm1.regs .rsp _ sp1).trans (ptr0 rfl)
  have hof32 : ofOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 20) (n' := 4) (by decide))
  have hnb32 : nbOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have htg32 : tgOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
  have eof : ofW m = BitVec.ofNat 64 (ofOf m) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; unfold ofOf at hof32 ⊢; omega
  have enb : nbW m = BitVec.ofNat 64 (nbOf m) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; unfold nbOf at hnb32 ⊢; omega
  have hoffB : BitsBase.offOf st1.data = ofOf m := by
    unfold BitsBase.offOf BitsBase.offW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 8) (n := 8) (by decide) (by decide)).1 hof32
      ((hw1 8 (by decide)).trans (by rw [m8]; exact (hl4 20 (by decide)).trans eof)), BitVec.toNat_ofNat]
    omega
  have hlenB : BitsBase.lenOf st1.data = nbOf m := by
    unfold BitsBase.lenOf BitsBase.lenW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 16) (n := 8) (by decide) (by decide)).1 hnb32
      ((hw1 16 (by decide)).trans (by rw [m16]; exact (hl4 8 (by decide)).trans enb)), BitVec.toNat_ofNat]
    omega
  have hfw : SameOutside m.dmem st1.data.dmem (WinN N m) := (ha.frame.trans hf1).mono fun q h => by
    have h' : InRange (R 240 m) 248 q := h.elim (inF q) id
    rw [← inR_eq (p := R 240 m) (q := q)]
    exact win240 hb.mem hra h'
  have hB : BbAt m m (tgOf m) (nbOf m) (ofOf m) st1.data :=
    ⟨hsp1, (hm1.regs .rdi _ di1).trans (eval_ptr rfl 104), (hm1.regs .rsi _ si1).trans (hMst 8 (by decide)),
      (hm1.regs .rdx _ dx1).trans (hMst 16 (by decide)),
      (hm1.regs .rcx _ cx1).trans (ha.kept .rcx (by simp [keptE])), (hm1.regs .r8 _ r81).trans hfp, by
        rw [show reg st1.data .r9 = _ from (hm1.regs .r9 _ r91).trans (hl4 16 (by decide))]
        exact Nat.mod_eq_of_lt htg32, hoffB, hlenB,
      (cf32 ha.cf).walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact absurd rfl hne,
      hb.mem, rfl, hfw, ha.cf.kept.trans hk1, hs.df⟩
  refine bbCall hbb hpc1 hB (fun ht => (hb.heap ht).lp) (fun ht => (hb.heap ht).sep)
    fun st2 hpc2 hR => .done _ ?_
  have hkw : ∀ t, 72 ≤ t → t + 8 ≤ 104 →
      word st2.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st1.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hR.kb _ (by omega) (by omega)]
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hR.cs
  refine ⟨hpc2, hR.rsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR.ws, hR.df, hR.mp, hR.stack, hR.heap⟩
  · rw [hcs .r15 rfl]; exact (hm1.regs .r15 _ r151).trans (eval_ptr rfl 104)
  · rw [hcs .rbx rfl]; exact (hm1.regs .rbx _ bx1).trans (hl4 8 (by decide))
  · rw [hcs .r12 rfl]; exact (hm1.regs .r12 _ r121).trans (hl4 4 (by decide))
  · rw [hcs .r13 rfl]; exact (hm1.regs .r13 _ r131).trans (hl4 12 (by decide))
  · rw [hcs .r14 rfl]; exact (hm1.regs .r14 _ r141).trans ha.r14
  · rw [hcs .rbp rfl]; exact (hm1.regs .rbp _ bp1).trans (ptr0 rfl)
  · rw [hkw 72 (by decide) (by decide)]
    exact (hw1 72 (by decide)).trans (by rw [m72]; exact hMst 16 (by decide))
  · rw [hkw 88 (by decide) (by decide)]
    exact (hw1 88 (by decide)).trans (by rw [m88]; exact hMst 8 (by decide))

end

end X86.Pilot.AHxLc
