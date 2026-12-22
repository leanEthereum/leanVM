module

public import Bridge.NativeRustcVmArm.Code.Vm.SampleQueries.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateGrind.Names
public import NativeRustcVmArm.Whir.FinalLevel.Entry

/-! The single 17-bit grind and query sampling before opening the final rows. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVmArm.Transcript (load_ofMachine load_of_wordAt)

public section

abbrev QuerySetup (m0 st : MachineData) :=
  st.regs.X25 = m0.regs.X4 ∧ st.regs.X29.toBitVec = pA m0

private abbrev aenv (m0 st : MachineData) := Env.ofMachine st [(base m0 frameBytes, frameBytes + 8)]

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData} {k : Nat}

private theorem arg_wf (c : Ctx a s0 level ba b w m0) {st : MachineData} (hf : FFr m0 st) :
    (aenv m0 st).WF := by
  have hsp := base_toNat (m0 := m0) (F := frameBytes) (Nat.le_trans (by native_decide) c.hN)
  have hn := c.arg.2
  refine Env.wf_of ⟨⟨?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
  · intro j hj
    by_cases h : j < frameBytes
    · exact c.frame_mapped' hf j h
    · have haddr : base m0 frameBytes + BitVec.ofNat 64 j =
          m0.regs.SP.toBitVec + BitVec.ofNat 64 (j - frameBytes) := by
        nth_rw 1 [show j = frameBytes + (j - frameBytes) from by omega]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, base_add_eq]
      rw [haddr]
      exact hf.kept _ (c.arg.1 _ (by omega))
  · unfold NoWrap at hn ⊢
    rw [hsp]
    rw [UInt64.toNat_toBitVec] at hn
    have hF : frameBytes ≤ m0.regs.SP.toNat := Nat.le_trans (by native_decide) c.hN
    omega

private theorem sample (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hsq : ∀ a s, Spec (label NativeRustcVmArm.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    {st : MachineState} {folded : Array EW} {s2 : TState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hl : Live m0 st.data folded)
    (hs : Setup m0 st.data) (ha : ArgAt m0 st.data) (hal : Ctx.AlphaAt m0 st.data.dmem w)
    (hts : TStateAt st.data.dmem (tA m0) a s2) (hro : s2.roots = s0.roots)
    (hrun : runF s0 level b w m0 = (C2 m0.regs.X1.toNat level (mu m0) m0.regs.X6.toNat b w
      (rounds m0 w) folded).run s2)
    (cont : ∀ st' qs s3, st'.pc = Host.addrOf (k + b9Offset) → Live m0 st'.data folded →
      QuerySetup m0 st'.data → NativeRustcVm.BufWordsAt st'.data.dmem (qA m0) queryCap qs.toList →
      Ctx.AlphaAt m0 st'.data.dmem w → TStateAt st'.data.dmem (tA m0) a s3 → s3.roots = s0.roots →
      runF s0 level b w m0 = (C3 m0.regs.X1.toNat (mu m0) m0.regs.X6.toNat b w
        (rounds m0 w) folded qs).run s3 → Eventually (step1 Host.exe) (Goal a s0 level b w m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hwf := arg_wf c hl.fr
  have hm : Match (aenv m0 st.data) argS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ c.aligned, trivial⟩ (by rw [hl.fr.sp]; simp [Sym.eval])
      trivial trivial trivial trivial
  refine exec_at (inf hp b7_in_code (by simp [b7])) run_b7 hwf hpc hm fun st7 hm7 hpc7 ↦ ?_
  rw [Nat.add_assoc, b7_next] at hpc7
  have hf7 := Fr.ofBlock hl.fr hm hm7 hwf rfl rfl rfl (fun _ h ↦ by cases h)
  have hd7 : st7.data.dmem = st.data.dmem := hm7.dmem_eq hwf rfl
  have hld : (aenv m0 st.data).load 0 frameBytes 8 = pA m0 := by
    rw [load_eq_wordOf]
    change (NativeRustcVm.wordOf st.data.dmem (base m0 frameBytes + BitVec.ofNat 64 frameBytes)).toBitVec = _
    rw [base_add_eq, ha]
  have x29 : st7.data.regs.X29.toBitVec = pA m0 :=
    (reg_val hm7 (r := .X29) (v := .load 0 frameBytes 8) rfl).trans hld
  have x0 : st7.data.regs.X0.toBitVec = tA m0 :=
    (reg_val hm7 (r := .X0) (v := .reg .X24) rfl).trans (congrArg UInt64.toBitVec hl.x24)
  have x3 : st7.data.regs.X3.toBitVec = qA m0 := by
    rw [show st7.data.regs.X3.toBitVec = _ from reg_val hm7 (r := .X3) rfl]
    sym_simp
    rw [hld]
    rfl
  have x1 : st7.data.regs.X1.toNat = mu m0 + level.logInvRate := by
    have hb := c.mu5
    have hr := c.rate
    rw [← UInt64.toNat_toBitVec, show st7.data.regs.X1.toBitVec = _ from reg_val hm7 (r := .X1) rfl,
      ev_add2]
    change (st.data.regs.X19.toBitVec + st.data.regs.X27.toBitVec).toNat = _
    rw [BitVec.toNat_add, hl.x19, hs.2.2, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, ← c.levelRate]
    exact Nat.mod_eq_of_lt (by unfold mu at hb; omega)
  have x2 : st7.data.regs.X2.toNat = level.queries :=
    (congrArg UInt64.toNat ((reg_of hm7 (r := .X2) (v := .reg .X26) rfl rfl).trans hs.2.1)).trans
      c.levelQueries.symm
  have hle : frameBytes + sampleQueriesStack ≤ finalLevelStack := by native_decide
  have hP : SampleQueriesPre a s2 st7.data := by
    unfold SampleQueriesPre
    rw [x0, x2, x3]
    exact ⟨c.whirT hf7 hle, hd7 ▸ hts, c.queries,
      ⟨c.tctx.outOk hf7 hle (WhirLevels.whirOut_sub c.pout (o := queriesOff) (k := queryBufBytes) (by native_decide)).1,
        (WhirLevels.whirOut_sub c.pout (o := queriesOff) (k := queryBufBytes) (by native_decide)).2⟩⟩
  have hso : ∀ m', SampleQueriesPost a s2 st7.data m' → SameOutside st7.data.dmem m'.dmem fun q ↦
      InRange (stackBelow st7.data sampleQueriesStack) sampleQueriesStack q ∨
        InRange (qA m0) outBytes q ∨ InRange (tA m0) tstateBytes q := fun _ hq ↦
    NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ h ↦ by
      rcases h with ⟨r, hr, h⟩ | h
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact .inr (.inl (c.q_out (x3 ▸ h)))
        · have he := List.mem_singleton.mp hr
          subst r
          exact .inr (.inr (x0 ▸ h))
      · exact .inl h
  have safe : ∀ m', SampleQueriesPost a s2 st7.data m' → SameOutside st7.data.dmem m'.dmem fun q ↦
      InRange (stackBelow st7.data sampleQueriesStack) sampleQueriesStack q ∨
      InRange (loc m0 0) 0 q ∨ outs m0 q := fun m' hq ↦
    NativeRustcVm.SameOutside.mono (hso m' hq) fun _ h ↦ h.imp id
      (fun h ↦ .inr (h.imp Or.inl id))
  refine c.call hf7 hle (by native_decide) (hsq a s2) hpc7 hP
    (fun m' hq ↦ ⟨safe m' hq, hq.2.2.2⟩) fun m8 hf8 hq hcs ↦ ?_
  have hal8 := c.alpha_keep (NativeRustcVm.SameOutside.mono (hso m8 hq) fun _ h ↦
    h.imp (fun h ↦ c.in_stack hf7 hle (lo := 0) (n := 0) (by native_decide) (.inl h)) id)
    (by simpa only [hd7] using hal)
  have hl7 := hl.saved hf7 (fun r hr ↦ reg_of hm7 (kept_of (by native_decide) r hr) rfl)
    (fun _ _ ↦ by rw [hd7]) c.foldedCap
  have hl8 := hl7.saved hf8 (base_cs hcs)
    (c.same_call hf7 hle (safe m8 hq) (by native_decide) (by native_decide) (by native_decide)) c.foldedCap
  obtain ⟨h0, ⟨qs, s3, hres, hqs, hts3⟩, -, -⟩ := hq
  rw [x1, x2] at hres
  rw [x3] at hqs
  rw [x0] at hts3
  refine c.fblock hp b8_in_code (by simp [b8]) run_b8 rfl rfl rfl hf8
    fun st8 _ hpc8 hf8' hd8 hk8 ↦ ?_
  simp only [PcOk] at hpc8
  rw [cbz_ok (b := true) (show (fenv m0 m8 []).regs .X0 = _ from congrArg UInt64.toBitVec h0)] at hpc8
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b8_next] at hpc8
  exact cont st8 qs s3 hpc8
    (hl8.saved hf8' (fun r hr ↦ hk8 r (kept_of (by native_decide) r hr)) (fun _ _ ↦ by rw [hd8]) c.foldedCap)
    ⟨(hk8 .X25 rfl).trans ((hcs .X25 rfl).trans ((reg_of hm7 (r := .X25) rfl rfl).trans hs.1)),
      (congrArg UInt64.toBitVec ((hk8 .X29 rfl).trans (hcs .X29 rfl))).trans x29⟩
    (by simpa only [hd8] using hqs) (by simpa only [hd8] using hal8) (by simpa only [hd8] using hts3)
    (((NativeVm.Math.Whir.sampleQueries_keepsRoots _ _).keeps s2 _ s3 hres).trans hro)
    (by rw [hrun, C2]; exact run_bind_some hres)

theorem queries (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hgr : ∀ a s, Spec (label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hsq : ∀ a s, Spec (label NativeRustcVmArm.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    {st : MachineState} {folded : Array EW} {s1 : TState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (hl : Live m0 st.data folded)
    (hs : Setup m0 st.data) (ha : ArgAt m0 st.data) (hal : Ctx.AlphaAt m0 st.data.dmem w)
    (hts : TStateAt st.data.dmem (tA m0) a s1) (hro : s1.roots = s0.roots)
    (hrun : runF s0 level b w m0 = (C1 m0.regs.X1.toNat level (mu m0) m0.regs.X6.toNat b w
      (rounds m0 w) folded).run s1)
    (cont : ∀ st' qs s3, st'.pc = Host.addrOf (k + b9Offset) → Live m0 st'.data folded →
      QuerySetup m0 st'.data → NativeRustcVm.BufWordsAt st'.data.dmem (qA m0) queryCap qs.toList →
      Ctx.AlphaAt m0 st'.data.dmem w → TStateAt st'.data.dmem (tA m0) a s3 → s3.roots = s0.roots →
      runF s0 level b w m0 = (C3 m0.regs.X1.toNat (mu m0) m0.regs.X6.toNat b w
        (rounds m0 w) folded qs).run s3 → Eventually (step1 Host.exe) (Goal a s0 level b w m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  refine c.fblock hp b5_in_code (by simp [b5]) run_b5 rfl rfl hpc hl.fr
    fun st5 hm5 hpc5 hf5 hd5 hk5 ↦ ?_
  rw [Nat.add_assoc, b5_next] at hpc5
  have x0 : st5.data.regs.X0.toBitVec = tA m0 :=
    (reg_val hm5 (r := .X0) (v := .reg .X24) rfl).trans (congrArg UInt64.toBitVec hl.x24)
  have hle : frameBytes + grindStack ≤ finalLevelStack := by native_decide
  have hP : GrindPre a s1 st5.data := by
    unfold GrindPre; rw [x0]
    exact ⟨c.stackOk' hf5 hle, c.rcAt' hf5 hle, hd5 ▸ hts, c.tstateOk' hf5 hle⟩
  have hso : ∀ m', GrindPost a s1 st5.data m' → SameOutside st5.data.dmem m'.dmem fun q ↦
      InRange (stackBelow st5.data grindStack) grindStack q ∨ InRange (tA m0) tstateBytes q := fun _ hq ↦
    NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ h ↦ by rw [x0] at h; exact h.symm
  have safe : ∀ m', GrindPost a s1 st5.data m' → SameOutside st5.data.dmem m'.dmem fun q ↦
      InRange (stackBelow st5.data grindStack) grindStack q ∨ InRange (loc m0 0) 0 q ∨ outs m0 q :=
    fun m' hq ↦ NativeRustcVm.SameOutside.mono (hso m' hq) fun _ h ↦ h.imp id (fun h ↦ .inr (.inr h))
  refine c.call hf5 hle (by native_decide) (hgr a s1) hpc5 hP
    (fun m' hq ↦ ⟨safe m' hq, hq.2.2.2⟩) fun m6 hf6 hq hcs ↦ ?_
  have hkept := NativeRustcVm.SameOutside.mono (hso m6 hq) fun _ h ↦
    h.imp (fun h ↦ c.in_stack hf5 hle (lo := 0) (n := 0) (by native_decide) (.inl h)) id
  have ha6 := c.arg_keep hkept (by simpa only [ArgAt, hd5] using ha)
  have hal6 := c.alpha_keep (NativeRustcVm.SameOutside.mono hkept fun _ h ↦ h.imp id Or.inr)
    (by simpa only [hd5] using hal)
  have hl5 := hl.saved hf5 (fun r hr ↦ hk5 r (kept_of (by native_decide) r hr)) (fun _ _ ↦ by rw [hd5]) c.foldedCap
  have hl6 := hl5.saved hf6 (base_cs hcs)
    (c.same_call hf5 hle (safe m6 hq) (by native_decide) (by native_decide) (by native_decide)) c.foldedCap
  obtain ⟨h0, hnext, -, -⟩ := hq
  rw [x0] at hnext
  refine c.fblock hp b6_in_code (by simp [b6]) run_b6 rfl rfl rfl hf6
    fun st6 _ hpc6 hf6' hd6 hk6 ↦ ?_
  simp only [PcOk] at hpc6
  rw [cbz_ok (show (fenv m0 m6 []).regs .X0 = _ from congrArg UInt64.toBitVec h0)] at hpc6
  have hgrind : Whir.queryGrindingBits = 17 := rfl
  cases hr : (grind 17).run s1 with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte, hp.label label_26_at] at hpc6
    have he : runF s0 level b w m0 = none := by rw [hrun, C1, hgrind]; exact run_bind_none hr
    exact exit3 hp c hpc6 hf6'
      (by rw [show st6.data.regs.X0 = m6.regs.X0 from hk6 .X0 rfl, h0, hr, he])
      (by rw [he]; intro _ _ he; cases he)
  | some p =>
    obtain ⟨u, s2⟩ := p
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b6_next] at hpc6
    have kr (r : XReg) (h : calleeSaved r = true) (h' : (after b5 fS).reg r = some (.reg r)) :
        st6.data.regs.getXReg r = st.data.regs.getXReg r :=
      (hk6 r (by cases r <;> rfl)).trans ((hcs r h).trans (hk5 r h'))
    exact sample hp c hsq hpc6
      (hl6.saved hf6' (fun r hr ↦ hk6 r (kept_of (by native_decide) r hr)) (fun _ _ ↦ by rw [hd6]) c.foldedCap)
      ⟨(kr .X25 rfl rfl).trans hs.1, (kr .X26 rfl rfl).trans hs.2.1, (kr .X27 rfl rfl).trans hs.2.2⟩
      (by simpa only [ArgAt, hd6] using ha6) (by simpa only [hd6] using hal6)
      (by rw [hd6]; exact hnext u s2 hr) (((NativeVm.Math.KeepsRoots.grind _).keeps s1 _ s2 hr).trans hro)
      (by rw [hrun, C1, hgrind]; exact run_bind_some hr) cont

end

end NativeRustcVmArm.Whir.FinalLevel
