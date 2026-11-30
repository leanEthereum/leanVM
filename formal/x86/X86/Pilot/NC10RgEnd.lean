module

public import X86.Pilot.NC10Program
public import X86.Pilot.NC10RgSnap

/-!
# `New_call_10`: the registry through the entry and the task's tail

`NC10Entry.entry`, `NC10TaskTail.fin469` and `NC10TaskFree.tail` again, each also stating the registry's effect:
the walks write only the frame, so every entry is kept (`entryRg`, `fin469Rg`); `free(staged)` removes `staged`'s
entry and keeps the others (`tailRg`).
-/

namespace X86.Pilot.NC10Rg

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10Walks X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit X86.Pilot.NC10TaskCall X86.Pilot.NC10TaskTail
  X86.Pilot.RegSnap

@[expose] public section

section
variable [AllocModel] [XHost]

/-- A next task's leaf keeps the registry. -/
theorem live_next {m d : MachineData} (hpre : Pre m) {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {st1 : MachineState} (hwf : (Env.ofMachine d [(G m, 392)] vars ret).WF)
    (hm1 : Match (Env.ofMachine d [(G m, 392)] vars ret) S st1.data) (hok : NextOk S = true) :
    ∀ q, live st1.data.dmem q = live d.dmem q := by
  unfold NextOk at hok
  ok_split hok with hkp hsp hr12 hsy hww hrg
  exact live_walk hpre (by decide) (frR hm1 hwf hww (r := 0) rfl rfl)

/-- The return leaf keeps the registry. -/
theorem live_ret {m d : MachineData} (hpre : Pre m) {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {st1 : MachineState} (hwf : (Env.ofMachine d [(G m, 392)] vars ret).WF)
    (hm1 : Match (Env.ofMachine d [(G m, 392)] vars ret) S st1.data) (hok : RetOk S = true) :
    ∀ q, live st1.data.dmem q = live d.dmem q := by
  unfold RetOk at hok
  ok_split hok with hpo hsp hww hrg
  exact live_walk hpre (by decide) (frR hm1 hwf hww (r := 0) rfl rfl)

/-- **The entry**, the registry kept. -/
theorem entryRg {k : Nat} (hp : Placed code k) (cv : Cv) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (AtRet cv m st ∨ At39 k cv m (sOf m) st) ∧
      ∀ q, live st.data.dmem q = live m.dmem q) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have cA := hpre.fC
  have cN := hpre.cNw
  have bg := hpre.big
  unfold Apart at cA
  unfold NoWrap at cN
  have hrsp : m.regs.get64 .rsp = G m + BitVec.ofNat 64 384 := (g384 m).symm
  let E := Env.ofMachine m [(G m, 392), (clo m, 96)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm, fn⟩, ⟨hpre.cMap, hpre.cNw⟩] [g0, g1, g2, cA, cN]
  have hm : Match E S0 m := by match_with using [S0] [hrsp, clo] [g0]
  ok_split w0_ok with a0cs a0kp a0sp a0144 a0336 a0344 a0352 a0360 a0368 a0376 a0ww a0rg a1kp a1ax a1sp a1r12
    a1r13 a1w160 a1w72 a1w192 a1w184 a1w208 a1w8 a1w200 a1w48 a1w216 a1w240 a1w128 a1w120 a1w136 a1w144 a1w336
    a1w344 a1w352 a1w360 a1w368 a1w376 a1ww a1rg
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · -- No tasks: the return.
    have hse0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by
      have hc := hc1
      simp +zetaDelta only [CondsOk, AllOf, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BitVec.ult,
        low_W64, and_true, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      omega
    have hse : eOf m ≤ sOf m := hse0
    refine .done _ ⟨.inl ⟨exit_ret (r := 0) rfl fm (by decide) (by rw [g384]) hpc1,
      exit_rsp hm1 rfl a0sp (by rw [← g384, BitVec.add_assoc]; rfl), ?_, ?_, ?_⟩,
      live_walk hpre (by decide) (frR hm1 hwf a0ww (r := 0) rfl rfl)⟩
    · exact fun t ht => absurd ht.2 (by have := ht.1; omega)
    · refine (hm1.sameOutside_within hwf a0ww).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => g_xt hpre ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h1 h2
      all_goals exact (inRange_iff (by omega_only [g2])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩
    · exact ⟨fun r hr => hm1.calleeSaved a0cs r hr, hm1.kept hwf, hm1.df⟩
  · -- The first task's head.
    have hse0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by
      have hc := hc1
      simp +zetaDelta only [CondsOk, AllOf, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BitVec.ult,
        low_W64, and_true, Bool.not_eq_eq_eq_not, decide_eq_true_eq, Bool.not_false] at hc
      omega
    have hse : sOf m < eOf m := hse0
    have e384 : (G m + BitVec.ofNat 64 384).toNat = (G m).toNat + 384 := toNat_add_ofNat _ _ (by omega_only [g2])
    have h384 : WordsAt st1.data.dmem (G m) [(384, word m.dmem (rspOf m))] := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine (keepW (a := G m + BitVec.ofNat 64 384) (hm1.sameOutside_within hwf a1ww)
        (by omega_only [e384, g2])
        fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_).trans (by rw [g384]; rfl)
      rw [e384]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp only at h1 h2 <;>
        omega_only [h1, h2]
    have hL : ∀ o, o + 8 ≤ 96 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hpre.cMap ho
    have hsh : (Sym.bin .shl .W64 (.reg .rsi) (.lit 14)).eval E = BitVec.ofNat 64 (16384 * sOf m) := by
      show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 14) = _
      rw [X86.Pilot.HashMany.shlN _ (by decide)]
      congr 1
      unfold sOf reg
      omega
    have hsv := words_walk hm1 hwf (r := 0) (sz' := 392) (by rw [a1rg]; rfl) rfl w0_syms
    simp (disch := decide) only [List.map_cons, List.map_nil, hL, hsh] at hsv
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at hsv
    refine .done _ ⟨.inr ⟨hpc1, Nat.le_refl _, hse, by reg_fast [] [], ?_, ?_,
      ⟨WordsAt.sub (WordsAt.append hsv h384) fun p hp => ?_, hm1.df, hm1.kept hwf⟩, ?_,
      fun t' h1 h2 => absurd h2 (by omega)⟩, live_walk hpre (by decide) (frR hm1 hwf a1ww (r := 0) rfl rfl)⟩
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 a1r12]
      exact ((BitVec.ofNat_toNat 64 (m.regs.get64 .rsi)).trans (BitVec.setWidth_eq _)).symm
    · show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 a1r13]
      exact hL 0 (by decide)
    · simp only [wsT, wsE, wsX, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reg, widthP] at hp ⊢
      rcases hp with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl)) | rfl)
      all_goals simp
    · refine (hm1.sameOutside_within hwf a1ww).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => g_xt hpre ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp only at h1 h2
      all_goals exact (inRange_iff (by omega_only [g2])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩


/-- **After `free`** (directive 469), the registry kept. -/
theorem fin469Rg {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64}
    (st : MachineState) (hF : AtFin cv m t c p st.data) (hpc : st.pc = Host.addrOf (k + 469)) :
    Eventually (stepX) (fun st' => (At39 k cv m (t + 1) st' ∨ AtRet cv m st') ∧
      ∀ q, live st'.data.dmem q = live st.data.dmem q) st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have hk : Kept m.dmem st.data.dmem := hF.cf.kept
  have hb := t1_lt hpre hF.hi
  let E := Env.ofMachine st.data [(G m, 392)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩] [g0, g1, g2]
  have hm : Match E S464b st.data := by match_with using [S464b] [hF.rsp] [g0, g1, g2]
  have h144 : E.load 0 144 8 = m.regs.get64 .rdx :=
    (load_eq (r := 0) rfl (fm.of_kept hk) (by decide)).trans
      (hF.cf.words (144, m.regs.get64 .rdx) (by simp [wsL, wsT, wsE]))
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 t := hF.r12
  ok_split w469b_ok with c0 c1
  walk_open hp w469b hwf hpc hm [h144, h12] [hb] as st1 hm1 hc1 hpc1
  · have hne : t + 1 ≠ (m.regs.get64 .rdx).toNat := by leaf_only hc1 [h144, h12] [hb]
    exact .done _ ⟨.inl (fin39 hpre hF hwf hm1 c0 hpc1 hne), live_next hpre hwf hm1 c0⟩
  · have heq : t + 1 = (m.regs.get64 .rdx).toNat := by leaf_only hc1 [h144, h12] [hb]
    exact .done _ ⟨.inr (finRet hpre hF hwf hm1 c1 hpc1 heq), live_ret hpre hwf hm1 c1⟩


/-- **The task's tail**, the registry's entries of the entry kept, `staged`'s gone. -/
theorem tailRg {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost)
    {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64} (st : MachineState)
    (hT : AtTail k cv m t c p st) (hc : c ≠ 0) (hrk : RK m.dmem st.data.dmem) (hsub : Sub m.dmem p st.data.dmem) :
    Eventually (stepX) (fun st' => (At39 k cv m (t + 1) st' ∨ AtRet cv m st') ∧ RK m.dmem st'.data.dmem ∧
      Sub0 m.dmem st'.data.dmem) st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have hb := t1_lt hpre hT.hi
  have hF : AtFin cv m t c p st.data := ⟨hT.lo, hT.hi, hT.rsp, hT.r12, hT.r13, hT.cf, hT.frame, hT.done⟩
  let E := Env.ofMachine st.data [(G m, 392)] (fun _ => 0) (Host.addrOf (k + 469)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩] [g0, g1, g2]
  have hm : Match E S464b st.data := by match_with using [S464b] [hT.rsp] [g0, g1, g2]
  have hW : ∀ o v, (o, v) ∈ wsL m t c p → E.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl (fm.of_kept hk) (by have := wsL_off h; omega_only [this])).trans (hT.cf.words _ h)
  have h144 := hW 144 (m.regs.get64 .rdx) (by simp [wsL, wsT, wsE])
  have h312 := hW 312 c (by simp [wsL])
  have h320 := hW 320 p (by simp [wsL])
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 t := hT.r12
  ok_split w464b_ok with a0 a1 a2cs a2di a2sp a2ww a2rg
  walk_open hp w464b hwf hT.pc hm [h144, h312, h12] [hb] as st1 hm1 hc1 hpc1
  · exfalso
    have h0 : c.toNat = 0 := by leaf_only hc1 [h144, h312, h12] [hb]
    exact hc (BitVec.eq_of_toNat_eq h0)
  · exfalso
    have h0 : c.toNat = 0 := by leaf_only hc1 [h144, h312, h12] [hb]
    exact hc (BitVec.eq_of_toNat_eq h0)
  have hc0 : c.toNat ≠ 0 := by leaf_only hc1 [h312] []
  have hc0' : c ≠ 0 := fun h => hc0 (by rw [h]; rfl)
  obtain ⟨hp0, pnw, pmap, pap, pnone, plive⟩ := hT.stg.blk hc0'
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hfw1 := frR hm1 hwf a2ww (r := 0) rfl rfl
  have hl1 := live_walk hpre (by decide) hfw1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 0 := by reg_fast [] []
  have hsp1' : (rspOf st1.data).toNat = (G m).toNat := by rw [hsp1, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = p := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 a2di]
    exact h320
  have hcf1 : CallFrame m (G m) (wsL m t c p) st1.data :=
    CallFrame.walk1 hT.cf hm1 hwf a2ww (r := 0) (sz := 392) rfl (by simp [wordsAvoid, wsL, wsT, wsE, wsX])
      (by decide)
  have gW := g1
  unfold WIN at gW
  have fR := hpre.fR
  unfold Apart at fR
  have eWin : (Alloc.win st1.data).toNat = (G m).toNat - stack := by
    unfold Alloc.win
    rw [toNat_below (by rw [hsp1']; omega_only [gW]), hsp1']
  obtain ⟨wM, wNw⟩ := part_ok hpre.fMap hpre.fNw hkm1 (b := Alloc.win st1.data) (n := stack + 8)
    (by rw [eWin]; omega_only [gW]) (by rw [eWin]; omega_only [gW, g1])
  have wM0 : Mapped m.dmem (Alloc.win st1.data) (stack + 8) :=
    mapped_sub hpre.fMap hpre.fNw (by rw [eWin]; omega_only [gW]) (by rw [eWin]; omega_only [gW, g1])
  have hfr : Fresh m.dmem st.data.dmem p (8 * c.toNat) := ⟨pnw, pnone, pmap, pap⟩
  have hn8 : 0 < 8 * c.toNat := by omega_only [hc0]
  have hP : FreePre st1.data := by
    refine ⟨⟨by rw [hsp1']; omega_only [gW], wM, wNw, by unfold Apart; rw [eWin]; omega_only [fR, gW, g1],
      hm1.df.trans (hT.cf.df.trans hpre.df)⟩, .inr ⟨8 * c.toNat, ?_⟩⟩
    rw [hrdi]
    exact ⟨(hl1 p).trans plive, pmap.of_kept hk1, pnw, pap,
      AllocZeroed.fresh_apart hfr hn8 wM0 (by omega_only []) wNw⟩
  have hapG : Apart p (8 * c.toNat) (G m) 392 := AllocZeroed.fresh_apart hfr hn8 fm (by decide) fn
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some (8 * c.toNat) := by rw [hrdi, hl1]; exact plive
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hrdi]; exact hp0
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun q => InRange (reg st1.data .rdi) (8 * c.toNat) q ∨
    InRange base size q ∨ InRange (Alloc.win st1.data) stack q) (Rf := InRange (reg st1.data .rdi) (8 * c.toNat))
    (fun d' hq => ?_) (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · have h := hq.2 (8 * c.toNat) hlv hnz
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · have ho := wsL_off hq
    rcases hx with h | h | h
    · rw [hrdi] at h
      exact hapG.notIn pnw fn (o := q.1) (w := 8) (Nat.le_refl _) (by omega_only [ho]) hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact g_reg hpre (by omega_only [ho, hj]) h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact g_not hpre (by omega_only [ho, hj]) (wNw.mono (by omega_only []))
        (by rw [eWin]; omega_only [ho, hj, gW]) h
  obtain ⟨-, -, -, hfr2, -⟩ := hq.2 (8 * c.toNat) hlv hnz
  have hinP : ∀ q, InRange (reg st1.data .rdi) (8 * c.toNat) q → m.dmem.get? q = none := fun q h => by
    rw [hrdi] at h
    have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← e]
    exact pnone _ h
  have hkm2 : Kept m.dmem st2.data.dmem := fun q hq0 =>
    hcfo.kept q (fun hr => by rw [hinP q hr] at hq0; exact absurd hq0 (by decide)) hq0
  have hNc : ∀ q, ((∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], (G m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + p.2.2) ∨ (InRange (reg st1.data .rdi) (8 * c.toNat) q ∨ InRange base size q ∨
      InRange (Alloc.win st1.data) stack q)) → Nc m q := by
    rintro q (h | h | h | h)
    · exact nc_frR hpre (by decide) h
    · exact .inr (.inr (hinP q h))
    · exact .inr (.inl h)
    · exact nc_in hpre (wNw.mono (by omega_only [])) (by rw [eWin]; omega_only [gW]) (by rw [eWin]; omega_only [gW])
        h
  have hft := hfw1.trans hfr2
  obtain ⟨-, hg2, hkp2, -⟩ := hq.2 (8 * c.toNat) hlv hnz
  have hp0m : m.dmem.get? p = none := by have := pnone 0 hn8; rwa [BitVec.add_zero] at this
  have hrk2 : RK m.dmem st2.data.dmem := fun q hq0 => by
    have hqp : q ≠ reg st1.data .rdi := fun e => by rw [e, hrdi, hp0m] at hq0; exact absurd hq0 (by decide)
    rw [hkp2 q hqp, hl1 q]
    exact hrk q hq0
  have hsub2 : Sub0 m.dmem st2.data.dmem := fun q n e => by
    have hqp : q ≠ reg st1.data .rdi := fun e' => by rw [e', hg2] at e; exact absurd e (by simp)
    rw [hkp2 q hqp, hl1 q] at e
    exact (hsub q n e).resolve_right fun e' => hqp (e'.trans hrdi.symm)
  refine Eventually.mono (fin469Rg hp hpre st2 ⟨hT.lo, hT.hi, rsp_back hsp1 hsp2,
    by show st2.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
    by show st2.data.regs.get64 .r13 = _; reg_fast [hT.r13] [], CallFrame.rebase hcfo rfl hkm2,
    (hT.frame.trans hft).mono fun q h => h.elim id fun h => nc_xt (hNc q h),
    fun t' h1 h2 => done_keep hpre ⟨h1, by have := hT.hi; omega_only [this, h2]⟩ (hT.done t' h1 h2) hft hNc⟩ hpc2)
    fun _ ⟨h, hl⟩ => ⟨h, hrk2.keep hl, hsub2.keep hl⟩


end

end

end X86.Pilot.NC10Rg
