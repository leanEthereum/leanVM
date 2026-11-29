module

public import X86.Pilot.NC10TaskMid

/-!
# `New_call_10`'s task tail (directive 464): `staged` freed, then the next task's head or the return

`w464b` tests `staged`'s capacity: zero goes on to the next task or the return (`fin39`, `finRet`), else `free`
releases the buffer (fresh since the entry, so apart from the frame and every column) and `w469b` goes on the same
way (`fin469`). `AtFin` is what those last walks need, at 464 and after `free`.
-/

namespace X86.Pilot.NC10TaskTail

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit X86.Pilot.NC10TaskCall

@[expose] public section

/-- The frame offsets of the tail's words. -/
theorem wsL_off {m : MachineData} {t : Nat} {c p : BitVec 64} {q : Nat × BitVec 64} (hq : q ∈ wsL m t c p) :
    8 ≤ q.1 ∧ q.1 + 8 ≤ 392 := by
  have h := List.mem_map_of_mem (f := Prod.fst) hq
  rw [show (wsL m t c p).map Prod.fst = [336, 344, 352, 360, 368, 376, 384, 8, 48, 120, 128, 136, 144, 160, 184, 192,
    200, 208, 216, 240, 72, 312, 320] from rfl] at h
  generalize q.1 = o at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem wsE_sub {m : MachineData} {t : Nat} {c p : BitVec 64} {q : Nat × BitVec 64} (hq : q ∈ wsE m) :
    q ∈ wsL m t c p := by
  simp [wsL, wsT, hq]

section
variable [AllocModel]

/-- The next task's index stays far below `2 ^ 64`. -/
theorem t1_lt {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < eOf m) : t + 1 < 2 ^ 64 := by
  have := hpre.big
  omega_only [this, ht]

/-- What the tail's last walk starts from, at 464 or after `free`. -/
structure AtFin (cv : Cv) (m : MachineData) (t : Nat) (c p : BitVec 64) (d : MachineData) : Prop where
  lo : sOf m ≤ t
  hi : t < eOf m
  rsp : rspOf d = G m + BitVec.ofNat 64 8
  r12 : reg d .r12 = BitVec.ofNat 64 t
  r13 : reg d .r13 = widthP m
  cf : CallFrame m (G m) (wsL m t c p) d
  frame : SameOutside m.dmem d.dmem (XT m (t + 1))
  done : ∀ t', sOf m ≤ t' → t' ≤ t → DoneR cv m t' (lenOf m t') d.dmem

end

section
variable [AllocModel] [Host]

/-- **The next task's head** from a last walk's leaf. -/
theorem fin39 {k : Nat} {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64} {d : MachineData}
    (h : AtFin cv m t c p d) {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st1 : MachineState}
    (hwf : (Env.ofMachine d [(G m, 392)] vars ret).WF) (hm1 : Match (Env.ofMachine d [(G m, 392)] vars ret) S st1.data)
    (hok : NextOk S = true) (hpc : st1.pc = Host.addrOf (k + 39)) (hne : t + 1 ≠ eOf m) :
    At39 k cv m (t + 1) st1 := by
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have big := hpre.big
  have hk : Kept m.dmem d.dmem := h.cf.kept
  unfold NextOk at hok
  ok_split hok with hkp hsp hr12 hsy hww hrg
  have hfw := frR hm1 hwf hww (r := 0) rfl rfl
  have hsv := words_walk hm1 hwf (r := 0) (sz' := 392) (by rw [hrg]; rfl) rfl hsy
  simp only [List.map_cons, List.map_nil] at hsv
  have h72 : (Sym.load 0 72 8).eval (Env.ofMachine d [(G m, 392)] vars ret) = BitVec.ofNat 64 (16384 * t) :=
    (load_eq (r := 0) rfl (fm.of_kept hk) (by decide)).trans
      (h.cf.words (72, BitVec.ofNat 64 (16384 * t)) (by simp [wsL, wsT]))
  refine ⟨hpc, by have := h.lo; omega_only [this], by have := h.hi; omega_only [this, hne], by reg_fast [h.rsp] [],
    ?_, by show st1.data.regs.get64 .r13 = _; reg_fast [h.r13] [],
    ⟨WordsAt.append (WordsAt.walk1 (WordsAt.sub h.cf.words fun q hq => wsE_sub hq) hm1 hwf hww (r := 0) (sz := 392)
      rfl (by simp [wordsAvoid, wsE, wsX]) (by decide)) fun q hq => ?_, hm1.df.trans h.cf.df, hk.trans (hm1.kept hwf)⟩,
    (h.frame.trans hfw).mono fun q hq => hq.elim id fun hq => nc_xt (nc_frR hpre (by decide) hq),
    fun t' h1 h2 => done_keep hpre ⟨h1, by have := h.hi; omega_only [this, h2]⟩ (h.done t' h1 (by omega_only [h2])) hfw
      fun q hq => nc_frR hpre (by decide) hq⟩
  · show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 hr12]
    show BinOp.apply .add .W64 (reg d .r12) (BitVec.ofNat 64 1) = _
    rw [h.r12, NC10TaskMid.addW, ← BitVec.ofNat_add]
  · simp only [List.mem_singleton] at hq
    subst hq
    refine (hsv _ (List.mem_singleton_self _)).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16384) ((Sym.load 0 72 8).eval _) = _
    rw [h72, NC10TaskMid.addW, ← BitVec.ofNat_add]
    congr 1
    omega_only []

/-- **The return** from a last walk's leaf after the last task. -/
theorem finRet {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64} {d : MachineData}
    (h : AtFin cv m t c p d) {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st1 : MachineState}
    (hwf : (Env.ofMachine d [(G m, 392)] vars ret).WF) (hm1 : Match (Env.ofMachine d [(G m, 392)] vars ret) S st1.data)
    (hok : RetOk S = true)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.load 0 384 8).eval (Env.ofMachine d [(G m, 392)] vars ret)))
    (he : t + 1 = eOf m) : AtRet cv m st1 := by
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have hk : Kept m.dmem d.dmem := h.cf.kept
  unfold RetOk at hok
  ok_split hok with hpo hsp hww hrg
  have hfw := frR hm1 hwf hww (r := 0) rfl rfl
  refine ⟨exit_ret (r := 0) (o := 384) rfl (fm.of_kept hk) (by decide) (h.cf.words (384, word m.dmem (rspOf m))
      (by simp [wsL, wsT, wsE, wsX])) hpc,
    exit_rsp hm1 rfl hsp (by rw [← g384, BitVec.add_assoc]; rfl), fun t' ht' => ?_, ?_,
    ⟨exit_saved hm1 rfl (fm.of_kept hk) hpo (fun q hq => ?_) (fun q hq hn => ?_), hk.trans (hm1.kept hwf),
      hm1.df.trans h.cf.df⟩⟩
  · exact done_keep hpre ht' (h.done t' ht'.1 (by have := ht'.2; omega_only [this, he])) hfw
      fun q hq => nc_frR hpre (by decide) hq
  · rw [← he]
    exact (h.frame.trans hfw).mono fun q hq => hq.elim id fun hq => nc_xt (nc_frR hpre (by decide) hq)
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, h.cf.words (336, reg m .rbx) (by simp [wsL, wsT, wsE, wsX])⟩
    · exact ⟨by decide, h.cf.words (344, reg m .r12) (by simp [wsL, wsT, wsE, wsX])⟩
    · exact ⟨by decide, h.cf.words (352, reg m .r13) (by simp [wsL, wsT, wsE, wsX])⟩
    · exact ⟨by decide, h.cf.words (360, reg m .r14) (by simp [wsL, wsT, wsE, wsX])⟩
    · exact ⟨by decide, h.cf.words (368, reg m .r15) (by simp [wsL, wsT, wsE, wsX])⟩
    · exact ⟨by decide, h.cf.words (376, reg m .rbp) (by simp [wsL, wsT, wsE, wsX])⟩
  · exfalso
    apply hn
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops]

/-- **After `free`** (directive 469): the next task's head or the return. -/
theorem fin469 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64}
    (st : MachineState) (hF : AtFin cv m t c p st.data) (hpc : st.pc = Host.addrOf (k + 469)) :
    Eventually (step1 Host.exe) (fun st' => At39 k cv m (t + 1) st' ∨ AtRet cv m st') st := by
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
    exact .done _ (.inl (fin39 hpre hF hwf hm1 c0 hpc1 hne))
  · have heq : t + 1 = (m.regs.get64 .rdx).toNat := by leaf_only hc1 [h144, h12] [hb]
    exact .done _ (.inr (finRet hpre hF hwf hm1 c1 hpc1 heq))

end

end

end X86.Pilot.NC10TaskTail
