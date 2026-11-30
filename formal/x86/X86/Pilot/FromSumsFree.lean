module

public import X86.Pilot.FromSumsDot

/-!
# `from_sums`: `free(eq)`, the result, the contract

`w25` keeps the value in R15:R12 and frees the table (its capacity is 1024, so the zero-capacity return is
excluded); `A31` is the point after `free` returns, the table's bytes no longer data memory, so the entry's bytes
outside the registry and the stack are as they were. `w31` stores the point's `Vec` and the value and returns.
-/

namespace X86.Pilot.FromSums

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.From_sums_9778c5b9

@[expose] public section

section
variable [XHost] [AllocModel]

/-- Back from `free`: the value in R15:R12. -/
structure A31 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = R 80 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = pvOf m
  cf : CallFrame m (R 80 m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (fun a => InRange base size a ∨ InRange (W 1024 m) (stack + 1024) a)
  lv : ∀ a, (m.dmem.get? a).isSome → live st.data.dmem a = live m.dmem a
  val : ∃ md, DotOk m md ∧ reg st.data .r15 = FieldDot.rv md 0 ∧ reg st.data .r12 = FieldDot.rv md 1

/-- The walks' environment past `dot`: the frame, the point's `Vec`, the output. -/
theorem envX {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(R 80 m, 88), (pvOf m, 24), (outOf m, 40)] (fun _ => 0) ret).WF := by
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have a1 := apartR hpre hpre.pvW
  have a2 := apartR hpre hpre.oW
  have a3 := hpre.oPv
  unfold Apart at a1 a2 a3
  env_with [⟨hFm, hFn⟩, ⟨hpre.pvMap.of_kept hk, hpre.pvNw⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩] [a1, a2, a3]

omit [AllocModel] in
/-- The match of `S25`, RSP and RBP at the table's `Vec`, R14 the point's `Vec`, RBX the output. -/
theorem matchX {m : MachineData} {d : MachineData} (ret : BitVec 64)
    (hsp : rspOf d = R 80 m + BitVec.ofNat 64 8) (hbp : reg d .rbp = R 80 m + BitVec.ofNat 64 8)
    (h14 : reg d .r14 = pvOf m) (hbx : reg d .rbx = outOf m) :
    Match (Env.ofMachine d [(R 80 m, 88), (pvOf m, 24), (outOf m, 40)] (fun _ => 0) ret) S25 d := by
  have h0 : Match (Env.ofMachine d [(R 80 m, 88), (pvOf m, 24), (outOf m, 40)] (fun _ => 0) ret)
      (init [88, 24, 40] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 8)]) d := match_ofMachine
    ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, hbp.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show d.regs.get64 .r14 = _
    rw [Env.base_eq (b := pvOf m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact h14
  · show d.regs.get64 .rbx = _
    rw [Env.base_eq (b := outOf m) (n := 40) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hbx

/-- **`free(eq)`**: from `dot`'s return to `free`'s. -/
theorem toFree {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {q : BitVec 64} (st : MachineState) (hA : A25 k m q st) :
    Eventually (stepX) (A31 k m) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hA.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hFm0 := (frame_ok hpre (d := m.dmem) fun _ h => h).1
  have hF := hA.fresh
  let E := Env.ofMachine st.data [(R 80 m, 88), (pvOf m, 24), (outOf m, 40)] (fun _ => 0)
    (Host.addrOf (k + 31)).toBitVec
  have hwf : E.WF := envX hpre hk _
  have hm : Match E S25 st.data := matchX _ hA.rsp hA.rbp hA.r14 hA.rbx
  have hl8 : E.load 0 8 8 = BitVec.ofNat 64 1024 := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w8
  walk_open hp w25 hwf hA.pc hm [hl8] [] as st1 hm1 hc1 hpc1
  ok_split w25_ok with p1 p2 p3 p4 p5 p6 p7 p8
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 80 m) 8) := by
    have h := hm1.sameOutside_range hwf p7 (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data :=
    CallFrame.walk hA.cf hm1 hwf p7 (r := 0) (sz := 88) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ p4).trans (ptr0 rfl)
  have hR : (rspOf st1.data).toNat = (rspOf m).toNat - 80 := by rw [hsp1, g2]
  have hdi : reg st1.data .rdi = q := (hm1.regs .rdi _ p2).trans hA.r13
  have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a := live_frame hpre (by decide) hf1
  have eWin : (Alloc.win st1.data).toNat = (rspOf m).toNat - 80 - stack := by
    unfold Alloc.win
    rw [toNat_below (by omega_only [hR, g0]), hR]
  obtain ⟨wM0, wN⟩ := win_part hpre (d := m.dmem) (fun _ h => h) (b := Alloc.win st1.data) (n := stack + 8)
    (by omega_only [eWin, g0]) (by omega_only [eWin, g0])
  have wG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at wG
  unfold NoWrap at b0
  rw [g1] at wG
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some 16384 := by rw [hdi, hlv1]; exact hA.lq
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hA.q0
  have hP : FreePre st1.data := by
    refine ⟨⟨by omega_only [hR, g0], wM0.of_kept hkm, wN, by unfold Apart; rw [eWin]; omega_only [wG, g0, b0],
      hm1.df.trans (hA.cf.df.trans hpre.stk.df)⟩, .inr ⟨16384, ?_⟩⟩
    rw [hdi]
    exact ⟨by rw [hlv1]; exact hA.lq, hF.2.2.1.of_kept hk1, hF.1, hF.2.2.2,
      AllocZeroed.fresh_apart hF (by decide) wM0 (by omega_only []) wN⟩
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun a => InRange (reg st1.data .rdi) 16384 a ∨
    InRange base size a ∨ InRange (Alloc.win st1.data) stack a) (Rf := InRange (reg st1.data .rdi) 16384)
    (fun d' hq => ?_) (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have h := hq.2 16384 hlv hnz
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · have ho : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with h | h | h
    · rw [hdi] at h
      exact RustAlloc.not_fresh hF (hFm0 _ (by omega)) h
    · exact not_inRange_of_apart (apartRG hpre) hFn base_nw (by omega) h
    · have hn' := hFn
      unfold NoWrap at hn'
      rw [inRange_iff (by omega_only [eWin, g0, g3]), toNat_add_ofNat _ _ (by omega_only [hn', ho, hj]), eWin,
        g2] at h
      omega_only [h, g0, ho, hj]
  obtain ⟨hnone, -, hlvo, hfr2, -⟩ := hq.2 16384 hlv hnz
  rw [hdi] at hnone hlvo hfr2 hcfo
  have hqn : ∀ a, InRange q 16384 a → m.dmem.get? a = none := fun a h => by
    obtain ⟨u, hu, rfl⟩ := inR_ex h
    exact hF.2.1 u hu
  have hkm2 : Kept m.dmem st2.data.dmem := fun a ha =>
    hcfo.kept a (fun hr => by rw [hqn a hr] at ha; exact absurd ha (by decide)) ha
  obtain ⟨md, hok, hax, hdx⟩ := hA.val
  refine ⟨hpc2, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2,
    (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ p3).trans (eval_ptr rfl 8)),
    (hcs2 .rbx rfl).trans ((reg_all hm1 p1 (by simp)).trans hA.rbx),
    (hcs2 .r14 rfl).trans ((reg_all hm1 p1 (by simp)).trans hA.r14), CallFrame.rebase hcfo rfl hkm2,
    fun a ha => ?_, fun a ha => ?_, ⟨md, hok, (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ p6).trans hax),
      (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ p5).trans hdx)⟩⟩
  · by_cases hb : InRange q 16384 a
    · obtain ⟨u, hu, rfl⟩ := inR_ex hb
      rw [hnone u hu, hF.2.1 u hu]
    · refine ((hA.fr.trans hf1).trans hfr2) a fun h => ?_
      rcases h with ((h | h | h) | h) | (h | h | h)
      · exact hb h
      · exact ha (.inl h)
      · exact ha (.inr h)
      · exact ha (.inr (inW_sub hpre (by omega_only []) (by omega_only [g0, g2]) (by omega_only [g0, g2]) h))
      · exact hb h
      · exact ha (.inl h)
      · exact ha (.inr (inW_sub hpre (by omega_only []) (by omega_only [eWin, g0]) (by omega_only [eWin, g0]) h))
  · have hne : a ≠ q := fun he => by
      have h1 := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at h1
      rw [h1] at ha
      exact absurd ha (by decide)
    rw [hlvo a hne, hlv1]
    exact hA.lv a ha

omit [XHost] [AllocModel] in
/-- The pushed registers' words, as the frame keeps them. -/
theorem popsW [AllocModel] {m d : MachineData} (hcf : CallFrame m (R 80 m) (ws m) d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 88 ∧ word d.dmem (R 80 m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩

/-- **The result and the return**. -/
theorem toRet {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : A31 k m st) : Eventually (stepX) (Ret m) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hA.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(R 80 m, 88), (pvOf m, 24), (outOf m, 40)] (fun _ => 0)
    (Host.addrOf (k + 31)).toBitVec
  have hwf : E.WF := envX hpre hk _
  have hm : Match E S25 st.data := matchX _ hA.rsp hA.rbp hA.r14 hA.rbx
  have hl : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (pvOf m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl (hpre.pvMap.of_kept hk) ho).trans (hA.fr.word fun j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with h | h
      · exact not_inRange_of_apart hpre.pvG hpre.pvNw base_nw (by omega) h
      · exact notW hpre hpre.pvNw hpre.pvW (by omega) (by omega) h)
  walk_open hp w31 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split w31_ok with x1 x2 x3 x4 x5 x6 x7 x8 x9
  have hW : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym w31.S0.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 40) (by rw [x9]; rfl) rfl ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 40) := by
    have h := hm1.sameOutside_range hwf x8 (r := 2) (sz := 40) (lo := 0) (hi := 40) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  obtain ⟨md, hok, h15, h12⟩ := hA.val
  refine .done _ ⟨exit_ret (r := 0) rfl hFm (o := 80) (by decide) (hA.cf.word_at (by simp [ws])) hpc1,
    exit_rsp hm1 rfl x1 (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_, ?_, ?_,
    ⟨md, hok, ?_, ?_⟩, (hA.fr.trans hf1).mono fun a h => ?_, fun a ha => ?_,
    exit_saved hm1 rfl hFm x2 (popsW hA.cf) ?_, hk.trans (hm1.kept hwf), hm1.df.trans hA.cf.df⟩
  · have h := hW 0 (by decide)
    rw [BitVec.add_zero, x6] at h
    rw [h]
    exact (hl 0 (by decide)).trans (by rw [BitVec.add_zero])
  · rw [hW 8 (by decide), x5]
    exact hl 8 (by decide)
  · rw [hW 16 (by decide), x7]
    exact hl 16 (by decide)
  · rw [hW 24 (by decide), x4]
    exact h15
  · rw [hW 32 (by decide), x3]
    exact h12
  · rcases h with (h | h) | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h
  · rw [MallocKit.live_eq hf1 fun i hi h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h]
    exact hA.lv a ha
  · intro r hr hn
    have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

/-- **The contract**: placed anywhere, `from_sums(point, sums)` stores the point's `Vec` and
`dot(eq_table_serial(point[..10]), sums)`. -/
theorem spec {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) EqTableSerial.Pre EqTableSerial.Post)
    (hdot : Spec (Labels.label dotL) FieldDot.Pre FieldDot.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (toEq hp heq hpre) fun st ⟨q, hA⟩ => ?_
  refine Eventually.bind (toDot hp hdot hpre st hA) fun st2 hB => ?_
  exact Eventually.bind (toFree hp hfree hpre st2 hB) fun st3 hC => toRet hp hpre st3 hC

end

end

end X86.Pilot.FromSums
