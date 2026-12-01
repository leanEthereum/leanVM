module

public import X86.Pilot.AHxAdDefs
public import X86.Pilot.AHxWhCall

/-!
# `apply_hint`, arm 3: through `log_at`

`step321`: from the arm's label, `w321` and `log_at` (its precondition from `BP.lp` at the call, an `LCall`); `H333`
is the point after it returns: the frame's words, `ptr` in R15, the `Mem`'s facts at `log_at`'s return
(`AHxBh.memLog`), its result's tag 0 or 1.
-/

namespace X86.Pilot.AHxAd

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Cfg X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWit (fpOf)
open X86.Pilot.AHxWh (logL ws16 r16 g224 fr224 win224 cf16)
open X86.Pilot.AHxAr (ptW szW)

@[expose] public section

variable [AllocModel] [XHostV]

theorem step321 {k : Nat} (hp : Placed code k)
    (hlog : Spec (Labels.label logL) ExecLogAt.Pre ExecLogAt.PostM)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (ha : ArmAt k 3 m st) :
    Eventually (stepX) (H333 k m) st := by
  have hM := hb.mem
  obtain ⟨g1, g2, g3, g4, hc⟩ := g224 hM
  have hF := fr224 hM ha.cf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  have hHm : Mapped st.data.dmem (reg m .rdi) 12 := hb.hMap.of_kept ha.cf.kept
  have hMm : Mapped st.data.dmem (reg m .rdx) 24 := (hM.hMap.mono (by decide)).of_kept ha.cf.kept
  have hMn : NoWrap (reg m .rdx) 24 := hM.hNw.mono (by decide)
  have fM : Apart (R 224 m) 232 (reg m .rdx) 24 :=
    apart_symm ((LogBelow.apart_in hM.hW (b := R 224 m) (k := 232) (by rw [g1, g2]; omega_only [g3, hc])
      (by rw [g1, g2]; omega_only [g3, hc])).mono (by decide) (Nat.le_refl _))
  let E := Env.ofMachine st.data [(R 224 m, 232), (reg m .rdi, 12), (reg m .rdx, 24)] (fun _ => 0)
    (Host.addrOf (k + 333)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, ⟨hHm, hb.hNw⟩, ⟨hMm, hMn⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.fh
      · exact fM)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb.hM)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S321 st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨(ha.rsp.trans (r16 m 8).symm).trans (eval_ptr rfl 24).symm, ha.r13.trans (ptr0 rfl).symm,
      ha.rbp.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split w321_ok with bx1 cx1 dx1 si1 di1 sp1 r81 r91 r121 r141 r151 bp1 r131 ra1 ww1 rg1
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 224 m) 232 q := fun q hq => by
    have e : (R 208 m + BitVec.ofNat 64 160).toNat = (rspOf m).toNat - 48 := by
      rw [← r16 m 160, X86.Sym.toNat_add_ofNat _ _ (by omega), g1]; omega
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hFn, g1]
    omega
  have hHst : ∀ i < 12, st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := fun i hi => ha.frame _ fun hx =>
    not_inRange_of_apart (apart_symm hb.fh) hb.hNw hF.2 hi (inF _ hx)
  have hl4 : ∀ o, o + 4 ≤ 12 → (Sym.load 1 o 4).eval E = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 :=
    fun o ho => by
      show E.load 1 o 4 = _
      rw [load_eqN (r := 1) rfl hHm ho]
      exact wordN_congr fun i hi => by rw [← add_ofNat_add]; exact hHst _ (by omega)
  have hMst : ∀ o, o + 8 ≤ 24 → (Sym.load 2 o 8).eval E = word m.dmem (reg m .rdx + BitVec.ofNat 64 o) :=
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
  walk_open hp w321 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 224 m) 232) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      rw [X86.Sym.inRange_iff hFn]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; cases hb'; dsimp only at h1 h2; omega
  have hwinF : ∀ q, InRange (R 224 m) 232 q → WinN N m q := fun q h => by
    rw [← AHxBd.inR_eq (p := R 224 m) (q := q)]
    exact win224 hM h
  have hL : LCall m st1.data := ⟨(hm1.regs .rsp _ sp1).trans (ptr0 rfl),
    (hm1.regs .rdi _ di1).trans (eval_ptr rfl 88),
    (hm1.regs .rsi _ si1).trans (hMst 8 (by decide)), (hm1.regs .rdx _ dx1).trans (hMst 16 (by decide)),
    (hm1.regs .rcx _ cx1).trans (ha.kept .rcx (by simp [keptE])), (hm1.regs .r8 _ r81).trans hfp,
    (hm1.regs .r9 _ r91).trans (hl4 8 (by decide)),
    (ha.frame.trans hf1).mono fun q h => hwinF q (h.elim (inF q) id), ha.cf.kept.trans hk1,
    hm1.df.trans (ha.cf.df.trans hpre.stk.df)⟩
  have hLP := hb.lp _ hL
  have hcf1 : CallFrame m (R 224 m) (ws16 m) st1.data :=
    (cf16 ha.cf).walk hm1 hwf ww1 (r := 0) (sz := 232) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; exact absurd rfl hne
  have hF1 : Mapped st1.data.dmem (R 224 m) 232 := hF.1.of_kept hk1
  refine call_leaf hpc1 hlog hLP fun st2 hpc2 hsp2 hq2 => ?_
  have hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hq2.1.2.2.2.2.1
  -- `log_at`'s places
  have l536 : (W 536 st1.data).toNat = (rspOf m).toNat - 224 - (stack + 536) := by
    unfold W; rw [hL.rsp, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]
  have l88 : (ExecLogAt.outOf st1.data).toNat = (rspOf m).toNat - 224 + 88 := by
    unfold ExecLogAt.outOf; rw [hL.rdi, X86.Sym.toNat_add_ofNat _ _ (by omega), g1]
  have hWd : ∀ q, InRange (W 536 st1.data) (stack + 536) q ∨ InRange (ExecLogAt.outOf st1.data) 16 q →
      WinN N m q := fun q h => by
    unfold WinN
    rw [X86.Sym.inRange_iff g4, g2]
    rcases h with h | h
    · rw [X86.Sym.inRange_iff (by rw [l536]; omega_only [g3, g4, g2, hc]), l536] at h
      omega_only [h, g3, hc]
    · rw [X86.Sym.inRange_iff (by rw [l88]; omega_only [g3, g4, g2, hc]), l88] at h
      omega_only [h, g3, hc]
  have hgs : ExecLogAt.gOf st1.data = reg m .rcx := hL.rcx
  obtain ⟨hA, hO, hso, hmp⟩ := AHxBh.memLog hM rfl hL.so hL.kp hLP hq2.1 hq2.2 hWd hgs
    fun q h => hb.sep q h
  have e72 : ExecLogAt.outOf st1.data = R 208 m + BitVec.ofNat 64 72 := by
    unfold ExecLogAt.outOf; rw [hL.rdi, ← r16 m 72]
  have htg := AHxBh.log_tag hq2.1
  rw [e72] at htg
  have frs : ∀ q, GPowN.FrN st1.data.dmem (ExecLogAt.gOf st1.data) q ↔ GPowN.FrN m.dmem (reg m .rcx) q :=
    fun q => by rw [hgs]; exact AHxBh.frN_same hL.so fun i hi => (hb.sep _ (.inl (AHxBh.inR96 _ hi))).2.2
  have hX := (AHxBh.log_eff hLP hq2.1 hq2.2).1
  have hwm : Mapped st2.data.dmem (W N m) (stack + N + 8) := hA.stk.wMap
  -- the frame's bytes past the result slot are kept
  have notF : ∀ t, t < 232 → ¬(88 ≤ t ∧ t < 104) → ¬AHxBh.LY st1.data (R 224 m + BitVec.ofNat 64 t) := by
    intro t ht hno hx
    have et : (R 224 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 224 + t := by
      rw [toNat_add_ofNat _ _ (by omega_only [g1, g3, g4, g2, ht, hc]), g1]
    have hwq := win224 hM ht
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [X86.Sym.inRange_iff (by rw [l536]; omega_only [g3, g4, g2, hc]), l536, et] at hx
      omega_only [hx, g3, hc]
    · rw [X86.Sym.inRange_iff (by rw [l88]; omega_only [g3, g4, g2, hc]), l88, et] at hx
      omega_only [hx, hno, g3, hc]
    · rw [hgs] at hx
      exact (hb.sep _ (.inl hx)).2.2 hwq
    · exact (hb.sep _ (.inr ((frs _).1 hx))).2.2 hwq
    · obtain ⟨e1, e2⟩ := Dlog.inRange_at hx
      rw [e1] at hwq
      exact AHxBd.base_notWinN hM rfl _ e2 hwq
    · have := hF1 t ht
      rw [hx] at this
      exact absurd this (by decide)
  refine .done _ ⟨hpc2, hsp2.trans (by rw [hL.rsp]), ?_, ?_, ?_, ?_, ?_, ?_,
    hcf1.words.keep hX fun p hp i hi => by
      have hp1 : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
        simp only [ws16, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact notF (p.1 + i) (by omega) (by omega),
    fun t ht => by
      have hq := win224 hM ht
      unfold WinN at hq
      obtain ⟨i1, i2⟩ := inRange_eq hq
      have h' := hwm _ i1
      rwa [i2] at h',
    hq2.1.2.2.2.2.2.trans hL.df, ⟨st1.data, hL, hq2, hA, hO⟩, htg⟩
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r13 rfl]; exact (hm1.regs .r13 _ r131).trans (eval_ptr rfl 88)
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl]; exact (hm1.regs .rbx _ bx1).trans
      (ha.kept .rcx (by simp [keptE]))
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]; exact (hm1.regs .rbp _ bp1).trans (ptr0 rfl)
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl]; exact (hm1.regs .r12 _ r121).trans ha.r12
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]; exact (hm1.regs .r14 _ r141).trans ha.r14
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl]; exact (hm1.regs .r15 _ r151).trans (hl4 4 (by decide))

end

end X86.Pilot.AHxAd
