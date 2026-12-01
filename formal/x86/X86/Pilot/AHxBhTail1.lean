module

public import X86.Pilot.AHxBhLog

/-!
# `apply_hint`, arms 9 and 10, heap destination: `bits_base`'s call

`tailH1`: from `.L_50` (`H564`) with a heap destination, `w564` and `bits_base`, which calls `log_at`; back at 569
(`H569`): the frame's words and the word kept, the `Mem`'s facts at `log_at`'s return (`AHxBh.memLog`) and what
`bits_base` did after it (`HF`, from `BitsBase.HFin`).
-/

namespace X86.Pilot.AHxBh

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF memEff_trans)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

/-- What `bits_base` did after `log_at` returned with memory `e` (result at `R 320`), giving `d2`: `log_at`'s tag 0
or 1; `Ok(K)` below `MAX_CELLS`, `Ok(K)` (tag 0, `K` at `R 240 + 108`); past it, a box holding
`Fault::OutOfMemory`; `Err`, the box passed on. -/
def HF [AllocModel] (m : MachineData) (nb : Nat) (e d2 : DataMem) : Prop :=
  (wordN e (R 320 m) 4 = 0 ∨ wordN e (R 320 m) 4 = 1) ∧
  (wordN e (R 320 m) 4 = 0 → (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb ≤ 2 ^ 28 →
    wordN d2 (R 240 m + BitVec.ofNat 64 104) 4 = 0 ∧
    wordN d2 (R 240 m + BitVec.ofNat 64 108) 4 =
      BitVec.ofNat 64 (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat ∧
    SameOutside e d2 (WinN N m) ∧ Kept e d2) ∧
  (wordN e (R 320 m) 4 = 0 → 2 ^ 28 < (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb →
    wordN d2 (R 240 m + BitVec.ofNat 64 104) 4 = 1 ∧ BoxD e d2 (word d2 (R 240 m + BitVec.ofNat 64 112)) 6 ∧
    SameOutside e d2 (fun q => WinN N m q ∨ InRange base size q ∨ e.get? q = none) ∧ Kept e d2 ∧
    ∀ q, (e.get? q).isSome → live d2 q = live e q) ∧
  (wordN e (R 320 m) 4 = 1 → wordN d2 (R 240 m + BitVec.ofNat 64 104) 4 = 1 ∧
    word d2 (R 240 m + BitVec.ofNat 64 112) = word e (R 320 m + BitVec.ofNat 64 8) ∧
    SameOutside e d2 (WinN N m) ∧ Kept e d2)

section
variable [AllocModel] [XHostV]

/-- **Back from `bits_base`** on a heap destination: see the module doc. -/
structure H569 (k : Nat) (m a : MachineData) (lo hi nb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 569)
  rsp : rspOf st.data = R 240 m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = R 240 m + BitVec.ofNat 64 104
  rbp : reg st.data .rbp = MOf m
  rbx : reg st.data .rbx = nb
  w64 : word st.data.dmem (R 240 m + BitVec.ofNat 64 64) = hi
  w72 : word st.data.dmem (R 240 m + BitVec.ofNat 64 72) = lo
  ws : WordsAt st.data.dmem (R 240 m) (ws32 m)
  df : st.data.df = m.df
  mp : Mapped st.data.dmem (R 240 m) 248
  log : ∃ b d e : MachineData, BB m a b ∧ BitsBase.AtLog b d ∧ ExecLogAt.Post d e ∧
    MemAt N (withMem a e.dmem) (MOf m) ∧ memOf e.dmem (MOf m) = memOf a.dmem (MOf m) ∧
    HF m nb.toNat e.dmem st.data.dmem

end

theorem rsub (x : BitVec 64) (a b : Nat) (h : a + b < 2 ^ 64) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a + b < 2 ^ 64)]
  omega

variable [AllocModel] [XHostV]

/-- **`bits_base` on a heap destination**: see the module doc. -/
theorem tailH1 {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post)
    {m a : MachineData} {lo hi nb off tg : BitVec 64} {st : MachineState} (hH : H564 k m a lo hi nb off tg st)
    (htg : tg.toNat % 2 ^ 32 = 1) (hnb : nb.toNat < 2 ^ 32) (hoff : off.toNat < 2 ^ 32) (hom : off.toNat = offOf m)
    (hsi : reg st.data .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8))
    (hdx : reg st.data .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16)) (hcx : reg st.data .rcx = reg m .rcx)
    (hlp : ∀ b, BB m a b → ∀ d, BitsBase.AtLog b d → BitsBase.LogPre b d)
    (hsep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN a.dmem (reg m .rcx) q →
      ¬InRange (MOf m) 144 q ∧ ¬InMem a.dmem (MOf m) q ∧ ¬WinN N m q) :
    Eventually (stepX) (H569 k m a lo hi nb) st := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hH.ma hH.ra
  have hF := fr240 hH.ma hH.ra hH.ka
  have hFn := hF.2
  unfold NoWrap at hFn
  have eWa : W N a = W N m := by unfold W; rw [hH.ra]
  have wGa := hH.ma.stk.wG
  rw [eWa] at wGa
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
  have hh : BitsBase.heap st1.data := by unfold BitsBase.heap; rw [h91]; exact htg
  have hdf1 : st1.data.df = false := hm1.df.trans (hH.cf.df.trans hH.df0)
  have hBB : BB m a st1.data := ⟨hsp1, hdi1, (hm1.regs .rsi _ si1).trans hsi, (hm1.regs .rdx _ dx1).trans hdx,
    (hm1.regs .rcx _ cx1).trans hcx, h81, hh, hoffB.trans hom, hfa1, hka1, hdf1⟩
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
    refine ⟨by rw [hsp1, g1]; omega_only [g3, hc], ?_, ?_, ?_, ?_, hdf1, ?_, ?_, ?_, ?_, fun _ d hat =>
      hlp _ hBB d hat⟩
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
  refine call_leaf hpc1 hbb hP fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨d, e, hat, ⟨hpost, hOd⟩, hfin⟩ := hq2.2.2.1 hh
  have hLP := (hlp _ hBB d hat).1
  have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hq2.2.2.2.1
  -- `log_at`'s places
  have hsd : rspOf d = R 240 m - BitVec.ofNat 64 112 := by rw [hat.rsp]; show rspOf st1.data - _ = _; rw [hsp1]
  have l112 : (rspOf d).toNat = (rspOf m).toNat - 352 := by
    rw [hsd, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]; omega_only [g3, hc]
  have l536 : (W 536 d).toNat = (rspOf m).toNat - 352 - (stack + 536) := by
    unfold W; rw [toNat_below (by rw [l112]; omega_only [g3, hc]), l112]
  have e320 : ExecLogAt.outOf d = R 320 m := by
    unfold ExecLogAt.outOf; rw [hat.rdi]
    show rspOf st1.data - BitVec.ofNat 64 80 = _
    rw [hsp1]; unfold R; rw [rsub _ _ _ (by decide)]
  have l320 : (R 320 m).toNat = (rspOf m).toNat - 320 := toNat_below (by omega_only [g3, hc])
  have hWd : ∀ q, InRange (W 536 d) (stack + 536) q ∨ InRange (ExecLogAt.outOf d) 16 q → WinN N m q := fun q h => by
    unfold WinN
    rw [X86.Sym.inRange_iff g4, g2]
    rcases h with h | h
    · rw [X86.Sym.inRange_iff (by rw [l536]; omega_only [g3, g4, g2, hc]), l536] at h
      omega_only [h, g3, hc]
    · rw [e320, X86.Sym.inRange_iff (by rw [l320]; omega_only [g3, g4, g2, hc]), l320] at h
      omega_only [h, g3, hc]
  have l112' : (R 112 st1.data).toNat = (rspOf m).toNat - 352 := by
    rw [← hat.rsp]; exact l112
  have hR112 : ∀ q, InRange (R 112 st1.data) 112 q → WinN N m q := fun q h => by
    unfold WinN
    rw [X86.Sym.inRange_iff g4, g2]
    rw [X86.Sym.inRange_iff (by rw [l112']; omega_only [g3, g4, g2, hc]), l112'] at h
    omega_only [h, g3, hc]
  have hfad : SameOutside a.dmem d.dmem (WinN N m) :=
    (hfa1.trans hat.so).mono fun q h => h.elim id (hR112 q)
  have hgs : ExecLogAt.gOf d = reg m .rcx := hat.rcx.trans ((hm1.regs .rcx _ cx1).trans hcx)
  obtain ⟨hA, hO, hso, hmp⟩ := memLog hH.ma hH.ra hfad (hka1.trans hat.kp) hLP hpost hOd hWd hgs hsep
  have htg2 := log_tag hpost
  rw [e320] at htg2
  have r80 : R 80 st1.data = R 320 m := hat.rdi.symm.trans e320
  unfold BitsBase.HFin at hfin
  rw [r80, hlenB] at hfin
  have hYo : ∀ q, BitsBase.Wb st1.data q ∨ InRange (BitsBase.outOf st1.data) 16 q → WinN N m q := fun q h => by
    rcases h with h | h
    · exact hW1 q h
    · unfold BitsBase.outOf at h; rw [hdi1] at h; exact hO1 q h
  have hHF : HF m nb.toNat e.dmem st2.data.dmem := by
    refine ⟨htg2, fun t0 hle => ?_, fun t0 hgt => ?_, fun t1 => ?_⟩
    · obtain ⟨o1, o2, o3, o4⟩ := (hfin.1 t0).1 hle
      unfold BitsBase.outOf at o1 o2
      rw [hdi1] at o1 o2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at o2
      exact ⟨o1, o2, o3.mono fun q h => hYo q (h.elim .inl fun h => .inr (h.mono (by decide))), o4⟩
    · obtain ⟨o1, o2, o3, o4, o5⟩ := (hfin.1 t0).2 hgt
      unfold BitsBase.outOf at o1 o2
      rw [hdi1] at o1 o2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at o2
      refine ⟨o1, o2, o3.mono fun q h => ?_, o4, o5⟩
      rcases h with h | h | h | h
      · exact .inl (hW1 q h)
      · exact .inl (hYo q (.inr h))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · obtain ⟨o1, o2, o3, o4⟩ := hfin.2 t1
      unfold BitsBase.outOf at o1 o2
      rw [hdi1] at o1 o2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at o2
      rw [r80] at o2
      exact ⟨o1, o2, o3.mono hYo, o4⟩
  -- `e` to the return: within `Y`
  have hY2 : SameOutside e.dmem st2.data.dmem (BitsBase.Y st1.data e.dmem) ∧ Kept e.dmem st2.data.dmem := by
    rcases htg2 with t0 | t1
    · by_cases hle : (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb.toNat ≤ 2 ^ 28
      · obtain ⟨-, -, o3, o4⟩ := (hfin.1 t0).1 hle
        exact ⟨o3.mono fun q h => h.elim .inl fun h => .inr (.inl (h.mono (by decide))), o4⟩
      · obtain ⟨-, -, o3, o4, -⟩ := (hfin.1 t0).2 (Nat.lt_of_not_le hle)
        exact ⟨o3, o4⟩
    · obtain ⟨-, -, o3, o4⟩ := hfin.2 t1
      exact ⟨o3.mono fun q h => h.elim .inl fun h => .inr (.inl h), o4⟩
  have hwm : Mapped e.dmem (W N m) (stack + N + 8) := by
    have h := hA.stk.wMap
    rwa [show W N (withMem a e.dmem) = W N m from eWa] at h
  have hX1 := (hat.so.trans (log_eff hLP hpost hOd).1).trans hY2.1
  have frs : ∀ q, GPowN.FrN d.dmem (ExecLogAt.gOf d) q ↔ GPowN.FrN a.dmem (reg m .rcx) q := fun q => by
    rw [hgs]; exact frN_same hfad fun i hi => (hsep _ (.inl (inR96 _ hi))).2.2
  have notX : ∀ t, t < 248 → ¬(104 ≤ t ∧ t < 120) → ¬((InRange (R 112 st1.data) 112 (R 240 m + BitVec.ofNat 64 t) ∨
      LY d (R 240 m + BitVec.ofNat 64 t)) ∨ BitsBase.Y st1.data e.dmem (R 240 m + BitVec.ofNat 64 t)) := by
    intro t ht hno hx
    have et : (R 240 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 240 + t := by
      rw [toNat_add_ofNat _ _ (by omega_only [g1, g3, g4, g2, ht, hc]), g1]
    have hwq := win240 hH.ma hH.ra ht
    have hreg : ¬InRange base size (R 240 m + BitVec.ofNat 64 t) := fun h => by
      obtain ⟨e1, e2⟩ := Dlog.inRange_at h
      rw [e1] at hwq
      exact base_notWinN hH.ma hH.ra _ e2 hwq
    have hmq : (e.dmem.get? (R 240 m + BitVec.ofNat 64 t)).isSome := by
      have hq := hwq
      unfold WinN at hq
      obtain ⟨i1, i2⟩ := inRange_eq hq
      rw [← i2]
      exact hwm _ i1
    rcases hx with (hx | hx) | hx
    · rw [X86.Sym.inRange_iff (by rw [l112']; omega_only [g3, g4, g2, hc]), l112', et] at hx
      omega_only [hx, g3, hc]
    · rcases hx with hx | hx | hx | hx | hx | hx
      · rw [X86.Sym.inRange_iff (by rw [l536]; omega_only [g3, g4, g2, hc]), l536, et] at hx
        omega_only [hx, g3, hc]
      · rw [e320, X86.Sym.inRange_iff (by rw [l320]; omega_only [g3, g4, g2, hc]), l320, et] at hx
        omega_only [hx, g3, hc]
      · rw [hgs] at hx
        exact (hsep _ (.inl hx)).2.2 hwq
      · exact (hsep _ (.inr ((frs _).1 hx))).2.2 hwq
      · exact hreg hx
      · have := hat.kp _ (hF1 t ht)
        rw [hx] at this
        exact absurd this (by decide)
    · rcases hx with hx | hx | hx | hx
      · unfold BitsBase.Wb at hx
        rw [X86.Sym.inRange_iff (by rw [l648]; omega_only [g3, g4, g2, hc]), l648, et] at hx
        omega_only [hx, g3, hc]
      · unfold BitsBase.outOf at hx
        rw [hdi1, X86.Sym.inRange_iff (by rw [frame_nat hF.2 (by decide)]; omega), frame_nat hF.2 (by decide),
          et, g1] at hx
        omega_only [hx, hno, ht, g3, hc]
      · exact hreg hx
      · rw [hx] at hmq
        exact absurd hmq (by decide)
  have hkw : ∀ t, t + 8 ≤ 248 → (t + 8 ≤ 104 ∨ 120 ≤ t) →
      word st2.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st1.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 => hX1.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact notX (t + i) (by omega) (by omega)
  have hcf1 : CallFrame m (R 240 m) (ws32 m) st1.data :=
    hH.cf.walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact absurd rfl hne
  have hk01 : ∀ t, 24 ≤ t → t + 8 ≤ 248 →
      word st1.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 => hf1.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [X86.Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]), (hcs2 .r15 rfl).trans hr151, (hcs2 .rbp rfl).trans hbp1,
    (hcs2 .rbx rfl).trans hbx1, (hkw 64 (by decide) (.inl (by decide))).trans
      ((hk01 64 (by decide) (by decide)).trans hH.w64),
    (hkw 72 (by decide) (.inl (by decide))).trans ((hk01 72 (by decide) (by decide)).trans hH.w72),
    hcf1.words.keep hX1 fun p hp i hi => by
      have hp1 : 192 ≤ p.1 ∧ p.1 ≤ 240 := by
        simp only [ws32, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact notX (p.1 + i) (by omega) (by omega),
    hq2.2.2.2.2.trans (hm1.df.trans hH.cf.df), fun t ht => hY2.2 _ (by
      have hq := win240 hH.ma hH.ra ht
      unfold WinN at hq
      obtain ⟨i1, i2⟩ := inRange_eq hq
      have h' := hwm _ i1
      rwa [i2] at h'
      ), ⟨st1.data, d, e, hBB, hat, hpost, hA, hO, hHF⟩⟩

end

end X86.Pilot.AHxBh
