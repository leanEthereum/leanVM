module

public import X86.Pilot.AHxWeCall
public import X86.Pilot.AHxInvKit

/-!
# `apply_hint`, arm 12: through `bits_base`

`step205`: from `A205` (back from `word_at`), `w205`: `word_at`'s box returned, or `bits_base(out = R 240 + 104, pages,
len, g, fp, dest, at.saturating_add(count), what)` (`AHxBb.bbCall`), back at 225 (`A225`): the window's word in R13 and
R14, `start`, `width`, `at` in RBX, R12, RBP, the `Mem` and `count` in the frame, and `bits_base`'s outcome.
-/

namespace X86.Pilot.AHxWe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N BoxN BoxW.toN win_n mem8)
open X86.Pilot.AHxBd (withMem ws32 r32 cf32 exit32 g240 fr240 tag0 tag1 bbL wordN4_of_word inR_eq win240)
open X86.Pilot.AHxBh (HF)
open X86.Pilot.AHxBb (BOut BBo BbAt BbRet bbCall)

@[expose] public section

/-- `at.saturating_add(count)` evaluated. -/
theorem sat_eval [Labels] {E : Env} {m : MachineData} (h88 : (Sym.load 0 88 4).eval E = cnW m)
    (hbp : E.regs .rbp = atW m) (ha : atOf m < 2 ^ 32) (hc : cnOf m < 2 ^ 32) :
    satS.eval E = BitVec.ofNat 64 (nbE m) := by
  unfold atOf at ha
  unfold cnOf at hc
  have h88' : E.load 0 88 4 = cnW m := h88
  have hb : CmpOp.apply .addC .W32 (cnW m) (UnOp.apply .trunc .W32 (atW m)) =
      decide (2 ^ 32 ≤ (atW m).toNat + (cnW m).toNat) := by
    simp only [CmpOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.unsigned, BitVec.toNat_add,
      BitVec.toNat_setWidth]
    by_cases h : 2 ^ 32 ≤ (atW m).toNat + (cnW m).toNat
    · rw [decide_eq_true h, bne_iff_ne, ne_eq]; omega
    · rw [decide_eq_false h, bne_eq_false_iff_eq]; omega
  unfold satS nbE atOf cnOf
  simp only [Sym.eval, SBool.eval, h88', hbp, hb]
  by_cases hs : (atW m).toNat + (cnW m).toNat < 2 ^ 32
  · rw [decide_eq_false (by omega)]
    simp only [Bool.not_false, ↓reduceIte, hs]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  · rw [decide_eq_true (by omega)]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]

section
variable [AllocModel] [XHostV]

/-- Back from `bits_base`: see the module doc. -/
structure A225 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 225)
  lt : c1 m < 2 ^ 28
  rsp : rspOf st.data = R 240 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = stW m
  r12 : reg st.data .r12 = wdW m
  rbp : reg st.data .rbp = atW m
  r13 : reg st.data .r13 = (vE m).1
  r14 : reg st.data .r14 = (vE m).2
  w56 : word st.data.dmem (R 240 m + BitVec.ofNat 64 56) = MOf m
  w88 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 88) 4 = cnW m
  ws : WordsAt st.data.dmem (R 240 m) (ws32 m)
  df : st.data.df = m.df
  mp : Mapped st.data.dmem (R 240 m) 248
  stack : tgOf m ≠ 1 → BOut m (nbE m) (bS m) m.dmem st.data.dmem
  heap : tgOf m = 1 → ∃ b dl e : MachineData, BBo m m b (ofOf m) ∧ BitsBase.AtLog b dl ∧ ExecLogAt.Post dl e ∧
    MemAt N (withMem m e.dmem) (MOf m) ∧ memOf e.dmem (MOf m) = memOf m.dmem (MOf m) ∧
    HF m (nbE m) e.dmem st.data.dmem ∧ SameOutside m.dmem e.dmem (AHxBh.AY m m (reg m .rcx)) ∧
    memBlocks e.dmem (MOf m) = memBlocks m.dmem (MOf m)

/-- The arm's return with its postcondition. -/
def Ret (m : MachineData) (s : MachineState) : Prop := s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data

theorem step205 {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (hA : A205 k m st) :
    Eventually (stepX) (fun s => Ret m s ∨ A225 k m s) st := by
  have hs := hpre.stk
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra hA.cf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 225)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S205 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨(hA.rsp.trans (r32 m 8).symm).trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split w205_ok with a0 sp0 pop0 ww0 rg0 cx1 dx1 si1 di1 sp1 r81 r91 r131 r141 bx1 bp1 r121 r151 ra1 m8 m16
    ww1 rg1
  have hl : ∀ o, o + 8 ≤ 216 → (Sym.load 0 (o + 32) 8).eval E = word st.data.dmem (R 208 m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 0) rfl hF.1 (by omega)).trans (by rw [r32])
  have hlN : ∀ o, o + 4 ≤ 216 → (Sym.load 0 (o + 32) 4).eval E =
      wordN st.data.dmem (R 208 m + BitVec.ofNat 64 o) 4 :=
    fun o ho => (load_eqN (r := 0) rfl hF.1 (by omega)).trans (by rw [r32])
  have hm72 : Mapped st.data.dmem (R 208 m + BitVec.ofNat 64 72) 8 := by
    have h := (frame_part hF.1 hF.2 (Kept.refl _) (o := 104) (n := 8) (by decide) (by decide)).1
    rwa [show (104 : Nat) = 72 + 32 from rfl, r32] at h
  have hcf32 := cf32 hA.cf
  obtain ⟨hpops, hkeep⟩ := exit32 hcf32.words
  walk_open hp w205 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hge : 2 ^ 28 ≤ c1 m := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have t0 := GrowAmortized.wordN4 hm72 (v := 0) (by decide) (hA.ok hlt).1
      exact absurd ((tag0 ((hlN 72 (by decide)).trans t0)).symm.trans hc1.1) (by decide)
    obtain ⟨-, hbox⟩ := hA.err hge
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hax : reg st1.data .rax = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) :=
      (hm1.regs .rax _ a0).trans (hl 80 (by decide))
    exact .done _ (.inl ⟨exit_ret (r := 0) rfl hF.1 (o := 240) (by decide) (hcf32.word_at (by simp [ws32])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨fun _ => by rw [hax]; exact BoxW.toN hb.mem (AHxInv.BoxW.keep hbox hfw (hm1.kept hwf)),
        fun _ h => absurd h (Nat.not_lt.mpr hge), fun _ h => absurd h (Nat.not_lt.mpr hge),
        fun _ h => absurd h (Nat.not_lt.mpr hge), exit_saved hm1 rfl hF.1 pop0 hpops hkeep,
        hm1.df.trans hA.cf.df⟩⟩)
  have hlt : c1 m < 2 ^ 28 := by
    refine Nat.lt_of_not_le fun hge => ?_
    have t1 := GrowAmortized.wordN4 hm72 (v := 1) (by decide) (hA.err hge).1
    exact absurd ((tag1 ((hlN 72 (by decide)).trans t1)).symm.trans hc1.1) (by decide)
  obtain ⟨-, h80, h88, hfo⟩ := hA.ok hlt
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m) 40) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by omega)]
      omega
  have hfw : SameOutside st.data.dmem st1.data.dmem (WinN N m) := hf1.mono fun q h => by
    rw [← inR_eq (p := R 240 m) (q := q)]
    exact win240 hb.mem hra (Nat.lt_trans h (by decide))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hF1 : Mapped st1.data.dmem (R 240 m) 248 := hF.1.of_kept hk1
  have hsp1 : rspOf st1.data = R 240 m := (hm1.regs .rsp _ sp1).trans (ptr0 rfl)
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
      (loadSym w205.S1.mem 0 o 8).eval E := fun o ho =>
    hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl ho
  have hk40 : ∀ t, 40 ≤ t → t < 248 → st1.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) =
      st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) := fun t h1 h2 => hf1 _ fun hx => by
    rw [X86.Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hfp : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    have h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := hA.r14
    simp only [Sym.eval, h14, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  have hat32 : atOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hcn32 : cnOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 20) (n' := 4) (by decide))
  have htg32 : tgOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 24) (n' := 4) (by decide))
  have hof32 : ofOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 28) (n' := 4) (by decide))
  have hnb32 : nbE m < 2 ^ 32 := by unfold nbE; split <;> omega
  have eof : ofW m = BitVec.ofNat 64 (ofOf m) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; unfold ofOf at hof32 ⊢; omega
  have hoffB : BitsBase.offOf st1.data = ofOf m := by
    unfold BitsBase.offOf BitsBase.offW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 8) (n := 8) (by decide) (by decide)).1 hof32
      ((hw1 8 (by decide)).trans (by rw [m8]; exact ((hl 16 (by decide)).trans hA.w16).trans eof)),
      BitVec.toNat_ofNat]
    omega
  have hlenB : BitsBase.lenOf st1.data = nbE m := by
    unfold BitsBase.lenOf BitsBase.lenW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 16) (n := 8) (by decide) (by decide)).1 hnb32
      ((hw1 16 (by decide)).trans (by
        rw [m16]
        exact sat_eval ((hlN 56 (by decide)).trans hA.w56) hA.rbp hat32 hcn32)),
      BitVec.toNat_ofNat]
    omega
  have hB : BbAt m m (tgOf m) (nbE m) (ofOf m) st1.data :=
    ⟨hsp1, (hm1.regs .rdi _ di1).trans (eval_ptr rfl 104), (hm1.regs .rsi _ si1).trans hA.r15,
      (hm1.regs .rdx _ dx1).trans hA.r13, (hm1.regs .rcx _ cx1).trans ((hl 40 (by decide)).trans hA.w40),
      (hm1.regs .r8 _ r81).trans hfp, by
        rw [show reg st1.data .r9 = _ from (hm1.regs .r9 _ r91).trans ((hlN 32 (by decide)).trans hA.w32)]
        exact Nat.mod_eq_of_lt htg32, hoffB, hlenB,
      hcf32.walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        exact absurd rfl hne,
      hb.mem, rfl, (hfo.trans hfw).mono fun q h => h.elim (win_n hb.mem) id, hA.cf.kept.trans hk1, hs.df⟩
  refine bbCall hbb hpc1 hB (fun ht => (hb.heap ht hlt).lp) (fun ht => (hb.heap ht hlt).sep)
    fun st2 hpc2 hR => .done _ (.inr ?_)
  have hkw : ∀ t, 40 ≤ t → t + 8 ≤ 104 →
      word st2.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hR.kb _ (by omega) (by omega), hk40 _ (by omega) (by omega)]
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hR.cs
  refine ⟨hpc2, hlt, hR.rsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR.ws, hR.df, hR.mp, hR.stack, hR.heap⟩
  · rw [hcs .rbx rfl]; exact (hm1.regs .rbx _ bx1).trans hA.rbx
  · rw [hcs .r12 rfl]; exact (hm1.regs .r12 _ r121).trans hA.r12
  · rw [hcs .rbp rfl]; exact (hm1.regs .rbp _ bp1).trans hA.rbp
  · rw [hcs .r13 rfl]; exact (hm1.regs .r13 _ r131).trans ((hl 80 (by decide)).trans h80)
  · rw [hcs .r14 rfl]; exact (hm1.regs .r14 _ r141).trans ((hl 88 (by decide)).trans h88)
  · rw [hkw 56 (by decide) (by decide), show (56 : Nat) = 24 + 32 from rfl, r32]; exact hA.w24
  · rw [show wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 88) 4 = wordN st.data.dmem (R 240 m + BitVec.ofNat 64 88) 4
      from wordN_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hR.kb _ (by omega) (by omega), hk40 _ (by omega) (by omega)],
      show (88 : Nat) = 56 + 32 from rfl, r32]
    exact hA.w56

end

end

end X86.Pilot.AHxWe
