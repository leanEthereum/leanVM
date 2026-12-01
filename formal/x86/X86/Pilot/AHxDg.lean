module

public import X86.Pilot.AHxDgLoop
public import X86.Pilot.AHxWe
public import X86.Pilot.AHxWhKit

/-!
# `cpu::execute::apply_hint`, arm 11 (`DigitDecomposeExp`)

`stepD` (the first `dlog_at`), `step76` (the second, if any), then `step101`: `w101`, `bits_base` (`AHxBb.bbCall`) and
`w114`: its box (or `log_at`'s) returned, else the loop from digit 0 (`loop`) with its reference memory the last
`dlog_at`'s return (stack destination) or `log_at`'s (heap). `body`: the arm's `BodyOk`, given its callees' contracts.
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem ws32 r32 exit32 g240 fr240 bbL inR_eq win240 BoxM wordN4_of_word)
open X86.Pilot.AHxBb (BOut BBo BbAt BbRet bbCall)
open X86.Pilot.AHxBe (dlL)
open X86.Pilot.AHxWe (TabQ TabAt box_ret)
open X86.Pilot.ExecScalarsDerefA (gpL)

@[expose] public section

theorem mk_eval [Labels] {E : Env} {db : BitVec 64} (h : E.load 0 88 8 = db) : mkS.eval E = mkB db := by
  unfold mkS mkB
  simp only [Sym.eval, SBool.eval, h]

variable [AllocModel] [XHostV]

theorem step101 {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post)
    (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) (hput : PutSpec) {m : MachineData} (hb : BP m)
    {e : DataMem} {lo hi : BitVec 64} {sv : Nat} {st : MachineState} (hH : H101 k m e lo hi sv st) :
    Eventually (stepX) (Ret m) st := by
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra hH.cf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 114)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S101 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split w101_ok with di1 si1 dx1 cx1 r81 r91 sp1 bp1 bx1 r121 r131 r141 ra1 m8 m16 ww1 rg1
  have hl : ∀ o, o + 8 ≤ 248 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 240 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hF.1 ho
  walk_open hp w101 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m) 40) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by omega)]
      omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hF1 : Mapped st1.data.dmem (R 240 m) 248 := hF.1.of_kept hk1
  have hsp1 : rspOf st1.data = R 240 m := (hm1.regs .rsp _ sp1).trans (ptr0 rfl)
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
      (loadSym w101.S0.mem 0 o 8).eval E := fun o ho =>
    hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl ho
  have hk40 : ∀ t, 40 ≤ t → t < 248 → st1.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) =
      st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) := fun t h1 h2 => hf1 _ fun hx => by
    rw [X86.Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hof32 : ofOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 28) (n' := 4) (by decide))
  have hnd32 : ndOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
  have htg32 : tgOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 24) (n' := 4) (by decide))
  have hdb32 : dbOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))
  have hoffB : BitsBase.offOf st1.data = ofOf m := by
    unfold BitsBase.offOf BitsBase.offW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 8) (n := 8) (by decide) (by decide)).1 hof32
      ((hw1 8 (by decide)).trans (by rw [m8]; exact (hl 160 (by decide)).trans (hH.w160.trans AHxDg.ofNat_w))),
      BitVec.toNat_ofNat]
    omega
  have hlenB : BitsBase.lenOf st1.data = ndOf m := by
    unfold BitsBase.lenOf BitsBase.lenW
    rw [hsp1, wordN4_of_word (frame_part hF1 hF.2 (Kept.refl _) (o := 16) (n := 8) (by decide) (by decide)).1 hnd32
      ((hw1 16 (by decide)).trans (by rw [m16]; exact hH.rbx.trans AHxDg.ofNat_w)), BitVec.toNat_ofNat]
    omega
  have hB : BbAt m (withMem m e) (tgOf m) (ndOf m) (ofOf m) st1.data :=
    ⟨hsp1, (hm1.regs .rdi _ di1).trans (eval_ptr rfl 104), (hm1.regs .rsi _ si1).trans hH.r15,
      (hm1.regs .rdx _ dx1).trans ((hl 64 (by decide)).trans hH.w64),
      (hm1.regs .rcx _ cx1).trans ((hl 72 (by decide)).trans hH.w72), (hm1.regs .r8 _ r81).trans (fp_eval hH.r14),
      by
        rw [show reg st1.data .r9 = _ from (hm1.regs .r9 _ r91).trans ((load_eqN (r := 0) rfl hF.1 (by decide)).trans
          hH.w84)]
        exact Nat.mod_eq_of_lt htg32, hoffB, hlenB,
      hH.cf.walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        exact absurd rfl hne,
      hH.ref.mem, rfl, (hH.fa.trans hf1).mono fun q h => h.elim id fun h => by
        rw [← inR_eq (p := R 240 m) (q := q)]
        exact win240 hb.mem hra (Nat.lt_trans h (by decide)), hH.ka.trans hk1, hH.ref.mem.stk.df⟩
  refine bbCall hbb hpc1 hB (fun ht => (hb.heap ht e lo hi sv hH.reach).lp)
    (fun ht => (hb.heap ht e lo hi sv hH.reach).sep) fun st2 hpc2 hR => ?_
  -- `w114`
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hR.cs
  let E2 := Env.ofMachine st2.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 125)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hR.mp, hF.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbp2 : reg st2.data .rbp = R 240 m + BitVec.ofNat 64 104 :=
    (hcs .rbp rfl).trans ((hm1.regs .rbp _ bp1).trans (eval_ptr rfl 104))
  have hm2 : Match E2 S114 st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hR.rsp.trans (eval_ptr rfl 8).symm, hbp2.trans (eval_ptr rfl 104).symm, trivial⟩ trivial trivial trivial
  ok_split w114_ok with a3 sp3 pop3 ww3 rg3 sp4 bp4 r144 r154 bx4 r124 r134 ww4 rg4
  have h4m : Mapped st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 :=
    (frame_part hR.mp hF.2 (Kept.refl _) (o := 104) (n := 4) (by decide) (by decide)).1
  have hct : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E2 =
      !decide (wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0) := by
    show (!CmpOp.apply .eq .W8 (E2.load 0 104 1) (BitVec.ofNat 64 0)) = _
    rw [load_eqN (r := 0) rfl hR.mp (by decide), tag8 (wordN1_lt (h4m.mono (by decide)))]
  have t0b : wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 = 0 →
      wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0 := fun h =>
    AHxWh.wordN1_of_wordN4 h4m (v := 0) (by decide) h
  have t1b : wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 = 1 →
      wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 ≠ 0 := fun h h0 => by
    rw [AHxWh.wordN1_of_wordN4 h4m (v := 1) (by decide) h] at h0
    exact absurd h0 (by decide)
  obtain ⟨hpops, hkeep⟩ := exit32 hR.ws
  walk_open hp w114 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · -- a box returned
    have hne : wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 ≠ 0 := by
      have h : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E2 = true := hc3.1
      rw [hct] at h
      simpa using h
    have hf : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk := hm3.kept hwf2
    have hax : reg st3.data .rax = word st2.data.dmem (R 240 m + BitVec.ofNat 64 112) :=
      (hm3.regs .rax _ a3).trans (load_eq (r := 0) rfl hR.mp (by decide))
    refine .done _ ⟨exit_ret (r := 0) rfl hR.mp (o := 240) (by decide) (hR.ws (240, word m.dmem (rspOf m))
        (by simp [ws32])) hpc3,
      exit_rsp hm3 rfl sp3 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      hH.q _ ⟨exit_saved hm3 rfl hR.mp pop3 hpops hkeep, hm3.df.trans hR.df⟩ ⟨hH.ref.mo, fun ht => ⟨fun hgt => ?_,
        fun hle => absurd (t0b ((hR.stack ht).1 hle).1) hne⟩, fun ht => ?_⟩⟩
    · obtain ⟨-, bx, so, -, lv⟩ := (hR.stack ht).2 hgt
      rw [hax]
      exact box_ret bx so lv hf hk
    · obtain ⟨b, dl, e', hBB, hat, hpost, -, hO, hHF, -, -⟩ := hR.heap ht
      refine ⟨b, dl, e', hBB, hat, hpost, hO, fun t1 => ?_, fun t0 => ⟨fun hgt => ?_, fun hle => ?_⟩⟩
      · obtain ⟨-, o2, o3, o4⟩ := hHF.2.2.2 t1
        exact ⟨hax.trans o2, (o3.trans hf).mono fun q h => h.elim id False.elim, o4.trans hk⟩
      · obtain ⟨-, bx, so, -, lv⟩ := hHF.2.2.1 t0 hgt
        rw [hax]
        exact box_ret bx so lv hf hk
      · exact absurd (t0b (hHF.2.1 t0 hle).1) hne
  -- the loop
  have h0 : wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 104) 1 = 0 := by
    have h : (SBool.not (SBool.cmp .eq .W8 (.load 0 104 1) (.lit 0))).eval E2 = false := hc3.1
    rw [hct] at h
    simpa using h
  have hf : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (hm3.sameOutside_within hwf2 ww4).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hk3 := hm3.kept hwf2
  -- the frame from `st` to `st3`, outside the result
  have hkall : ∀ t, 40 ≤ t → t < 248 → ¬(104 ≤ t ∧ t < 120) →
      st3.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) = st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 h3 => ((hf _ id).trans (hR.kb t h2 h3)).trans (hk40 t h1 h2)
  have hwk : ∀ t, 40 ≤ t → t + 8 ≤ 248 → ¬(t < 120 ∧ 96 < t) →
      word st3.data.dmem (R 240 m + BitVec.ofNat 64 t) = word st.data.dmem (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 h3 => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hkall _ (by omega) (by omega) (by omega)
  have hdbw : word st3.data.dmem (R 240 m + BitVec.ofNat 64 88) = dbW m :=
    (hwk 88 (by decide) (by decide) (by decide)).trans hH.w88
  have hF3 : Mapped st3.data.dmem (R 240 m) 248 := hR.mp.of_kept hk3
  have hmk : reg st3.data .r14 = mkB (dbW m) :=
    (hm3.regs .r14 _ r144).trans (mk_eval ((load_eq (r := 0) rfl hR.mp (by decide)).trans
      ((word_congr fun i hi => (hf _ id).symm).trans hdbw)))
  -- the outer head at digit 0 from a reference memory `x` and base `K`
  have mk : ∀ (x : DataMem) (K : Nat), K < 2 ^ 32 →
      wordN st2.data.dmem (R 240 m + BitVec.ofNat 64 108) 4 = BitVec.ofNat 64 K →
      MemAt N (withMem m x) (MOf m) → memOf x (MOf m) = memOf m.dmem (MOf m) →
      MemEff x st2.data.dmem (MOf m) (WinN N m) (memOf m.dmem (MOf m)) →
      I125 k m x lo hi sv K st3 0 := fun x K hK hv hMA hO he0 => by
    refine ⟨hpc3, (hm3.regs .rsp _ sp4).trans ((eval_ptr rfl 40).trans (r32 m 8)),
      (hm3.regs .rbx _ bx4).trans ((hcs .rbx rfl).trans ((hm1.regs .rbx _ bx1).trans (hH.rbx.trans ?_))),
      (hm3.regs .rbp _ bp4).trans ((load_eqN (r := 0) rfl hR.mp (by decide)).trans (hv.trans (by
        congr 1; omega))),
      (hm3.regs .r12 _ r124).trans ((hcs .r12 rfl).trans ((hm1.regs .r12 _ r121).trans (hH.r12.trans (by
        congr 1; have := hH.sv32; omega)))),
      (hm3.regs .r13 _ r134).trans ((hcs .r13 rfl).trans ((hm1.regs .r13 _ r131).trans hH.r13)), hmk,
      (hm3.regs .r15 _ r154).trans rfl, ⟨?_, ?_, ?_, ?_, hm3.df.trans hR.df, Nat.zero_le _,
        ⟨memOf m.dmem (MOf m), rfl, hMA.walk he0 hf (fun _ h => h.elim) hk3⟩⟩⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      unfold ndOf at hnd32 ⊢
      omega
    · rw [← r32 m 16, hwk 48 (by decide) (by decide) (by decide)]; exact hH.w48
    · rw [← r32 m 24, hwk 56 (by decide) (by decide) (by decide)]; exact hH.w56
    · rw [← r32 m 56]
      exact wordN4_of_word (frame_part hF3 hF.2 (Kept.refl _) (o := 88) (n := 8) (by decide) (by decide)).1 hdb32
        (hdbw.trans AHxDg.ofNat_w) |>.trans AHxDg.ofNat_w.symm
    · intro p hp
      have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← r32 m p.1, show word st3.data.dmem (R 240 m + BitVec.ofNat 64 (p.1 + 32)) =
        word st2.data.dmem (R 240 m + BitVec.ofNat 64 (p.1 + 32)) from word_congr fun i hi => hf _ id]
      exact hR.ws (p.1 + 32, p.2) (by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | h | h | h | h | h | h <;> rw [h] <;> simp [ws32])
  by_cases ht : tgOf m = 1
  · -- heap: from `log_at`'s return `e'`
    obtain ⟨b, dl, e', hBB, hat, hpost, hMA, hO, hHF, hso, eB⟩ := hR.heap ht
    have hD := hb.heap ht e lo hi sv hH.reach
    have t0 : wordN e'.dmem (R 320 m) 4 = 0 := by
      rcases hHF.1 with h | h
      · exact h
      · exact absurd h0 (t1b (hHF.2.2.2 h).1)
    have hle : (wordN e'.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat + ndOf m ≤ 2 ^ 28 :=
      Nat.le_of_not_lt fun hgt => t1b (hHF.2.2.1 t0 hgt).1 h0
    obtain ⟨-, hv, so, kp⟩ := hHF.2.1 t0 hle
    have tabE : TabAt m e'.dmem := by
      have hTe := hH.ref.tabAt hb
      have kb : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt e a bs →
          (∀ i < bs.length, TabQ (a + BitVec.ofNat 64 i)) → BytesAt e'.dmem a bs := fun hB hq i hi => by
        refine (hso _ fun h => ?_).trans (hB i hi)
        have hs := hb.tab.sep _ (hq i hi)
        rcases h with h | h | h | h | h
        · obtain ⟨i1, i2⟩ := inRange_eq h
          rcases hq i hi with h' | h' | h'
          · obtain ⟨j1, j2⟩ := inRange_eq h'
            rw [← j2] at h
            exact not_inRange_of_apart hb.tab.lW hb.tab.lNw hb.mem.stk.wNw j1 h
          · obtain ⟨j1, j2⟩ := inRange_eq h'
            rw [← j2] at h
            exact not_inRange_of_apart hb.tab.hW hb.tab.hNw hb.mem.stk.wNw j1 h
          · obtain ⟨j1, j2⟩ := inRange_eq h'
            rw [← j2] at h
            exact not_inRange_of_apart hb.tab.mW hb.tab.mNw hb.mem.stk.wNw j1 h
        · exact hs.2.2.2.1 h
        · exact hD.tab _ (hq i hi) h
        · exact hs.2.2.1 h
        · change e.get? _ = none at h
          rw [hB i hi] at h
          simp at h
      exact ⟨kb hTe.pLo fun i hi => .inl (AHxBh.inRn _ (by rw [AHxWe.tlo_len] at hi; exact hi)),
        kb hTe.pHi fun i hi => .inr (.inl (AHxBh.inRn _ (by rw [AHxWe.thi_len] at hi; exact hi))),
        kb hTe.pM fun i hi => .inr (.inr (AHxBh.inRn _ hi)), fun q hq => by
          unfold InMem; rw [eB]; change ¬∃ b, b ∈ memBlocks e (MOf m) ∧ _; rw [hH.ref.mb]
          exact (hb.tab.sep q hq).2.1⟩
    have hL : LCd m e'.dmem lo hi sv (wordN e'.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat :=
      ⟨hMA, hO.trans hH.ref.mo, by omega, hH.sv32, hD.fit _ hle, tabE⟩
    have he0 : MemEff e'.dmem st2.data.dmem (MOf m) (WinN N m) (memOf m.dmem (MOf m)) := by
      have h := hMA.walk (hMA.refl (X := WinN N m)) so (fun _ h => h) kp
      rwa [show memOf (withMem (withMem m e) e'.dmem).dmem (MOf m) = memOf m.dmem (MOf m) from
        hO.trans hH.ref.mo] at h
    refine (loop hp hgp hput hb hL ⟨0, (Nat.sub_zero _).symm, mk _ _ (by omega) hv hMA
      (hO.trans hH.ref.mo) he0⟩).mono fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, hH.q _ h4 ⟨hH.ref.mo,
        fun h => absurd ht h, fun _ => ⟨b, dl, e', hBB, hat, hpost, hO, fun t1 => absurd (t0.symm.trans t1)
          (by decide), fun _ => ⟨fun hgt => absurd hle (Nat.not_le.mpr hgt), fun _ => h3⟩⟩⟩⟩
  · -- stack: from the reference memory `e`
    have hle : bS m + ndOf m ≤ 2 ^ 28 := Nat.le_of_not_lt fun hgt => t1b ((hR.stack ht).2 hgt).1 h0
    obtain ⟨-, hv, so, kp⟩ := (hR.stack ht).1 hle
    have hL : LCd m e lo hi sv (bS m) :=
      ⟨hH.ref.mem, hH.ref.mo, by unfold bS at hle ⊢; omega, hH.sv32, hb.fit ht e lo hi sv hH.reach hle,
        hH.ref.tabAt hb⟩
    have he0 : MemEff e st2.data.dmem (MOf m) (WinN N m) (memOf m.dmem (MOf m)) := by
      have h := hH.ref.mem.walk (hH.ref.mem.refl (X := WinN N m)) so (fun _ h => h) kp
      rwa [show memOf (withMem m e).dmem (MOf m) = memOf m.dmem (MOf m) from hH.ref.mo] at h
    refine (loop hp hgp hput hb hL ⟨0, (Nat.sub_zero _).symm, mk _ _ (by unfold bS at hle ⊢; omega) hv hH.ref.mem
      hH.ref.mo he0⟩).mono fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, hH.q _ h4 ⟨hH.ref.mo,
        fun _ => ⟨fun hgt => absurd hle (Nat.not_le.mpr hgt), fun _ mw h => h3 mw h⟩, fun h => absurd h ht⟩⟩

/-- **Arm 11**: `DigitDecomposeExp` puts `g_word` of `ndigits` digits of a discrete log into cells from its base. -/
theorem body {k : Nat} (hp : Placed code k) (hdl : Spec (Labels.label dlL) ExecDlogAt.Pre ExecDlogAt.Post)
    (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) : BodyOk k 11 BP Q := fun _ hpre hb _ ha =>
  (stepD hp hdl hpre hb ha).bind fun _ hA => (step76 hp hdl hb hA).bind fun _ h =>
    h.elim (fun h => .done _ h) fun ⟨_, _, _, _, hH⟩ => step101 hp hbb hgp hput hb hH

end

end X86.Pilot.AHxDg
