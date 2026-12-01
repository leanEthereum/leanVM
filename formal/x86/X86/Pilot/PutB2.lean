module

public import X86.Pilot.PutAlloc

/-!
# `Mem::put`: `w19`, the first `store`'s result

`stepB`: from `A19`, the `Err` return, the return when the cell was not linked, or `malloc(4)` to `A28` (the work
list's block, empty, and the propagation from `[cell]`).
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `malloc(4)`. -/
structure A28 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 28)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = F m + BitVec.ofNat 64 16
  rbp : reg st.data .rbp = BitVec.ofNat 64 (cOf m)
  r14 : reg st.data .r14 = (vOf m).1
  r15 : reg st.data .r15 = MOf m
  vhi : word st.data.dmem (F m + BitVec.ofNat 64 40) = (vOf m).2
  cf : CallFrameOut m (F m) (ws m) (InMem m.dmem (MOf m)) st.data
  nz : reg st.data .rax ≠ 0
  mm : Mm m st.data.dmem (reg st.data .rax) 1 0 (memOf st.data.dmem (MOf m))
  R : R0 m = spreadE (vOf m) ((memOf st.data.dmem (MOf m)).ned + 1) [cOf m] (memOf st.data.dmem (MOf m))

theorem stepB {k : Nat} (hp : Placed code k) (hma : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A19 k m st) :
    Eventually (stepX) (fun s => Ret m s ∨ A28 k m s) st := by
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hA.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  let E := Env.ofMachine st.data [(F m, 120)] (fun _ => 0) (Host.addrOf (k + 28)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩] []
  have hm : Match E S19 st.data := by match_with using [S19] [hA.rsp, hA.r12] []
  ok_split w19_ok with k0 ax0 bx0 bp0 sp0 r120 r130 r140 r150 mem0 rg0 k1 di1 sp1 r121 ra1 ww1 rg1 k2 ax2 bx2 bp2
    sp2 r122 r132 r142 r152 mem2 rg2
  have hrets := rets_ok
  simp only [Bool.and_eq_true] at hrets
  obtain ⟨⟨⟨⟨⟨p19a, p19b⟩, -⟩, -⟩, -⟩, -⟩ := hrets
  have tg : E.load 0 16 1 = wordN st.data.dmem (F m + BitVec.ofNat 64 16) 1 := load_eqN (r := 0) rfl hFm (by decide)
  have lk : E.load 0 17 1 = wordN st.data.dmem (F m + BitVec.ofNat 64 17) 1 := load_eqN (r := 0) rfl hFm (by decide)
  have e17 : F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 1 = F m + BitVec.ofNat 64 17 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have c16 := cmpB _ (Store.load1_lt E 0 16) 1 (by decide)
  have c17 := cmpB _ (Store.load1_lt E 0 17) 1 (by decide)
  walk_open hp w19 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [SBool.eval, Sym.eval, c16, c17, Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
    rw [lk] at h1
    rw [tg] at h2
    obtain ⟨b, hst, hlb, hi, hhd, he⟩ := hA.ok h2
    rw [e17] at hlb
    have hb : b = false := by
      cases b
      · rfl
      · simp only [↓reduceIte] at hlb; exact absurd hlb h1
    subst hb
    have hR : R0 m = some (.ok (memOf st.data.dmem (MOf m))) := by
      unfold R0 putE; rw [hst]; rfl
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    obtain ⟨e1, e2, e3⟩ := exitR hA.cf hFm hm1 sp0 p19a hpc1
    have hax : reg st1.data .rax = 0 := by show st1.data.regs.get64 _ = _; rw [reg_of hm1 ax0]; rfl
    exact .done _ (.inl ⟨e1, e2, fun mw h => ⟨hax, by rw [hd1]; exact post_ok hi he hR mw h⟩, e3⟩)
  · have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [SBool.eval, Sym.eval, c16, c17, Bool.not_eq_false', decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h1 h2
    rw [lk] at h1
    rw [tg] at h2
    obtain ⟨b, hst, hlb, hi, hhd, he⟩ := hA.ok h2
    rw [e17] at hlb
    have hb : b = true := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlb; rw [hlb] at h1; exact absurd h1 (by decide)
      · rfl
    subst hb
    have hR : R0 m = spreadE (vOf m) ((memOf st.data.dmem (MOf m)).ned + 1) [cOf m]
        (memOf st.data.dmem (MOf m)) := by
      unfold R0 putE; rw [hst]; rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hF8 : NoWrap (F m) 8 := mFn.mono (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
      (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        unfold NoWrap at hF8
        rw [X86.Sym.inRange_iff hF8]
        dsimp only at h1 h2
        omega
    have hY1 : ∀ q, InRange (F m) 8 q → Win m q := fun q h => by
      obtain ⟨hk', he'⟩ := inRange_eq h
      rw [← he']
      exact fr_win hpre (by omega)
    have hYN1 : ∀ q, InRange (F m) 8 q → ¬Near st.data.dmem (MOf m) q := fun q h => win_near hpre he (hY1 q h)
    obtain ⟨hi1, eB1, eD1⟩ := inv_keep hi hf1 hYN1 hpre.call.hNw hk1
    have he1 : Eff m.dmem st1.data.dmem (MOf m) (X0 m) :=
      he.trans (eff_keep hi hf1 hYN1 (fun q h => .inl (hY1 q h)) hpre.call.hNw hk1)
    have hhd1 : HdrApart st1.data.dmem (MOf m) := fun b hb => by rw [eB1] at hb; exact hhd b hb
    have hko1 : KeptOut m.dmem st1.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hk1 q (hko q hq hs)
    have hFm1 : Mapped st1.data.dmem (F m) 120 := hFm.of_kept hk1
    have hMd1 : Mapped st1.data.dmem (MOf m) 144 := fun i hi' => hko1 _ (fun ⟨b, hb, hin⟩ => by
      have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
      exact not_inRange_of_apart (apart_symm (hpre.hdr b hb h0)) hpre.call.hNw (hpre.call.inv.own b hb h0).2 hi'
        hin) (hpre.call.hMap i hi')
    have hcf1 : CallFrame st.data (F m) (ws m) st1.data :=
      CallFrame.walk (CallFrame.rebase hA.cf hA.cf.df (Kept.refl _)) hm1 hwf ww1 (r := 0) rfl (by simp [wordsAvoid, ws])
        fun q hq hne => absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
    have hsp1 : rspOf st1.data = F m := by reg_fast [] []
    have hdi1 : (reg st1.data .rdi).toNat = 4 := by
      rw [show reg st1.data .rdi = _ from reg_of hm1 di1]; rfl
    have hP : MallocPre st1.data := baseAt hpre hsp1 hko1 (hm1.df.trans hA.cf.df)
    have hfrX : ∀ t, 8 ≤ t → t < 120 → ¬(st1.data.dmem.get? (F m + BitVec.ofNat 64 t) = none ∨
        InRange base size (F m + BitVec.ofNat 64 t) ∨ InRange (win st1.data) stack (F m + BitVec.ofNat 64 t)) :=
      fun t h8 h120 h => by
        rcases h with h | h | h
        · have := hFm1 t h120; rw [h] at this; exact absurd this (by decide)
        · exact win_near hpre he1 (fr_win hpre h120) (.inr (.inr h))
        · exact allocWin_fr hpre hsp1 h8 h120 h
    refine CallFrame.step hcf1 hpc1 hma hP (X := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (win st1.data) stack q) (fun d' hq => ⟨?_, hq.1.2.2⟩) (fun p hp j hj => ?_)
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr ?_)
    · obtain ⟨⟨-, hok, -⟩, h0⟩ := hq
      obtain ⟨hfr, -, -, haf⟩ := hok h0
      refine haf.mono fun q h => ?_
      rcases h with h | h | h
      · obtain ⟨hk', he'⟩ := inRange_eq h; rw [← he']; exact .inl (hfr.2.1 _ hk')
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfrX _ (by omega) (by omega)
    · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
      obtain ⟨hfr, -, hadd, haf⟩ := hok h0
      rw [hdi1] at hfr hadd
      have hW0 : ∀ q, InRange (win st1.data) stack q → Win m q := fun q h =>
        allocWin hpre hsp1 (by unfold InRange at h ⊢; omega)
      obtain ⟨hi2, hhd2, he2, eD2, haw⟩ := memMalloc hpre hi1 hhd1 hMd1 he1 (by decide) hfr hadd hW0
        (haf.mono fun q h => by
          rcases h with h | h | h
          · exact .inl (by rwa [hdi1] at h)
          · exact .inr (.inl h)
          · exact .inr (.inr h)) hsv.2.1 fun q h => .inl h
      have hv2 : word st2.data.dmem (F m + BitVec.ofNat 64 40) = (vOf m).2 := by
        rw [haf.word fun i hi' h => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          refine hfrX (40 + i) (by omega) (by omega) ?_
          rcases h with h | h | h
          · obtain ⟨hk', he'⟩ := inRange_eq h
            rw [← he']
            exact .inl (hfr.2.1 _ (by rwa [hdi1] at hk'))
          · exact .inr (.inl h)
          · exact .inr (.inr h)]
        rw [hf1.word fun i hi' h => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          obtain ⟨g1, g2, g3, g4⟩ := geo hpre
          unfold NoWrap at hF8
          rw [X86.Sym.inRange_iff hF8, toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hi'])] at h
          omega]
        exact hA.vhi
      have hned : (memOf st2.data.dmem (MOf m)).ned = (memOf m.dmem (MOf m)).ned := by
        rw [eD2, eD1]; exact (store_fields hst).2.2.2.2
      refine ⟨hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_, ?_, hv2, ⟨hcf2.words, hcf2.df.trans hA.cf.df,
        fun q hq hs => hcf2.kept q (hko q hq hs)⟩, h0,
        ⟨hi2, hhd2, he2, rfl, hned, h0, by rw [hadd.1], hfr.2.2.1, hfr.1, hfr.2.2.2, fun i hi' => ?_, haw,
          Nat.zero_le _, Nat.le_refl _, by decide, by have := lc_le (memOf st2.data.dmem (MOf m)); omega⟩,
        by rw [eD2, eD1]; exact hR⟩
      · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl]; reg_fast [] []
      · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]
        exact (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hA.rbp
      · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]
        exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hA.r14
      · show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl]
        exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hA.r15
      · by_cases h : InMem m.dmem (MOf m) (reg st2.data .rax + BitVec.ofNat 64 i)
        · exact .inl h
        · right
          rcases hm' : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | x
          · rfl
          · have := hko1 _ h (by rw [hm']; rfl)
            rw [hfr.2.1 i (by omega)] at this
            exact absurd this (by decide)
  · have h2 := hc1.1
    simp only [SBool.eval, Sym.eval, c16, Bool.not_eq_false', decide_eq_true_eq] at h2
    rw [tg] at h2
    obtain ⟨f, hst⟩ := hA.err h2
    have hR : R0 m = some (.error f) := by unfold R0 putE; rw [hst]
    obtain ⟨e1, e2, e3⟩ := exitR hA.cf hFm hm1 sp2 p19b hpc1
    exact .done _ (.inl ⟨e1, e2, fun mw h => absurd h (post_err hR mw), e3⟩)

end

end X86.Pilot.Put
