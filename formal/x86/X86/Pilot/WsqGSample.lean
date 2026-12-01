module

public import X86.Pilot.WsqSample

/-!
# `sample_queries`' outer turn, the sponge's ground word cleared

`WsqSample.stepD` also stating the word at the sponge's base is 0 at the inner head: `Sponge::sample` clears it
(`SpongeSample.Post`) and the walk to the head keeps the sponge.
-/

namespace X86.Pilot.WsqGSample

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqWalks X86.Pilot.WsqModel X86.Pilot.WsqEntry X86.Pilot.WsqSetup X86.Pilot.WsqAlloc
open X86.Pilot.WsqSample
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl rcBytes_length rhoBytes_length piBytes_length)
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending sample_spec)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **An outer turn**: `sample`, then the inner loop's first head, the ground word 0. -/
theorem stepDG {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smpL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) {d : Nat} (hd1 : 1 ≤ d) (hd64 : d < 64) {q : BitVec 64}
    {acc : List (BitVec 64)} {st : MachineState} (hO : Outer k m d q acc st) :
    Eventually (stepX) (fun st' => Inner k m d q acc (sample (spongeOf st.data.dmem (selfOf m))).2 0 st' ∧
      word st'.data.dmem (selfOf m) = 0) st := by
  obtain ⟨hB, hW, hsp, hsp8, hBm⟩ := geo hpre
  have hfx := hO.fix
  have sW := hpre.sW
  have sG := hpre.sG
  have oW := hpre.oW
  have g := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at sW sG oW g
  unfold NoWrap at b0
  pre_facts hpre
  have hlt := hfx.lt
  have hc64 := (reg m .rcx).isLt
  have hBk : Mapped st.data.dmem (B m) 152 := hBm.of_kept hfx.cf.kept
  let E := Env.ofMachine st.data [(B m, 152)] (fun _ => 0) (Host.addrOf (k + 68)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E S63 st.data := by match_auto using [S63] [hfx.rsp]
  ok_split w63_ok0 with a0 a1 a2 a3 a4 a5 a6 a7
  unfold WsqWalks.keeps at a0
  walk_leaves hp w63 hwf hO.pc hm []
  have hs1 : st'.data.regs.get64 .rdi = selfOf m := by
    rw [reg_of hm' a2]
    show E.load 0 80 8 = _
    rw [load_eq (r := 0) rfl hBk (by decide)]
    exact hfx.cf.word_at (by simp [ws, selfOf])
  have hsp1 : rspOf st'.data = B m := by unfold rspOf; rw [reg_of hm' a3]; exact ptr0 rfl
  have hfr1 := frR hm' hwf a6 (r := 0) rfl rfl
  have hcf1 := CallFrame.walk1 hfx.cf hm' hwf a6 (r := 0) rfl rfl rfl
  have hfx1 : SameOutside m.dmem st'.data.dmem (fun a => InRange (selfOf m) 328 a ∨ InRange q (8 * cntOf m) a ∨
      InRange base size a ∨ InRange (W 1080 m) (stack + 1080) a) :=
    (hfx.frame.trans hfr1).mono fun p hp => hp.elim id fun ⟨_, hq, h1, h2⟩ => by
      simp only [List.mem_singleton] at hq
      subst hq
      simp only at h1 h2
      exact .inr (.inr (.inr (b_win hpre ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))))
  have hn1 : (word st'.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by
    rw [hfr1.word fun i hi ⟨_, hq, h1, h2⟩ => by
      simp only [List.mem_singleton] at hq
      subst hq
      simp at h1 h2
      omega]
    exact hfx.n4
  have hP := smpPre hpre hs1 hsp1 hcf1.df hcf1.kept hn1 hfx.fresh hfx1
  have hFd : (SpongeSample.F st'.data).toNat = (rspOf m).toNat - 1080 := by
    unfold SpongeSample.F
    rw [hsp1, toNat_below (show 936 ≤ (B m).toNat by omega), hB]
    omega
  have hself1 : ∀ i < 328, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hfr1 _ fun ⟨_, hq, h1, h2⟩ => by
    simp only [List.mem_singleton] at hq
    subst hq
    simp at h1 h2
    omega
  have hsg1 : spongeOf st'.data.dmem (selfOf m) = spongeOf st.data.dmem (selfOf m) :=
    spongeOf_congr hfx.n4 hself1
  refine CallFrame.step (env := E) hcf1 hpc' hsm hP (X := fun a => InRange (selfOf m) 328 a ∨
    InRange (SpongeSample.F st'.data) 936 a) (fun d' hq => ⟨by
      have h := SkipSamples.smp_frame hq
      rwa [show Duplex.selfOf st'.data = selfOf m from hs1] at h, hq.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · intro p hp j hj hx
    obtain ⟨o1, o2⟩ := ws_off p hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with h | h <;> revert h <;> range_omega
  obtain ⟨hsg2, hv⟩ := sample_spec hP hq
  rw [show Duplex.selfOf st'.data = selfOf m from hs1, hsg1] at hsg2 hv
  have hfr2 : SameOutside st'.data.dmem st2.data.dmem (fun a => InRange (selfOf m) 328 a ∨
      InRange (SpongeSample.F st'.data) 936 a) := by
    have h := SkipSamples.smp_frame hq
    rwa [show Duplex.selfOf st'.data = selfOf m from hs1] at h
  have hk2 : Kept m.dmem st2.data.dmem := hcf2.kept
  have hB2 : Mapped st2.data.dmem (B m) 152 := hBm.of_kept hk2
  have hok2 : Mapped st2.data.dmem (outOf m) 24 := hpre.oMap.of_kept hk2
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  let E2 := Env.ofMachine st2.data [(B m, 152), (outOf m, 24)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_auto
  have hld : ∀ o, o + 8 ≤ 152 → (Sym.load 0 o 8).eval E2 = word st2.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hB2 ho
  have h56 : (Sym.load 0 56 8).eval E2 = outOf m := by
    rw [hld 56 (by decide)]; exact hcf2.word_at (by simp [ws, outOf])
  have hm2 : Match E2 S68 st2.data := by match_auto using [S68] [hsp2', h56]
  have h14 : st2.data.regs.get64 .r14 = reg m .rcx := by
    rw [hcs2 .r14 rfl]; exact (reg_all hm' a0 (by simp)).trans hO.r14
  have hbp : st2.data.regs.get64 .rbp = BitVec.ofNat 64 acc.length := by
    rw [hcs2 .rbp rfl]; exact (reg_all hm' a0 (by simp)).trans hO.rbp
  have hlt' : acc.length < (reg m .rcx).toNat := hlt
  ok_split w68_ok1 with b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  unfold WsqWalks.keeps at b0
  walk_leaves hp w68 hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
  · exfalso
    have h1 : (SBool.cmp .eq .W64 (.reg .r14) (.reg .rbp)).eval E2 = true := hc3.1
    simp only [SBool.eval, Sym.eval, eqN, decide_eq_true_eq] at h1
    change (st2.data.regs.get64 .r14).toNat = (st2.data.regs.get64 .rbp).toNat at h1
    rw [h14, hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hfr3 := fr2 hm3 hwf2 b13 (c1 := 144) (c2 := 0) (by decide) (by decide) (by decide)
  have hcf3 := CallFrame.walk1 hcf2 hm3 hwf2 b13 (r := 0) rfl rfl rfl
  have hFnw : NoWrap (SpongeSample.F st'.data) 936 := by unfold NoWrap; omega
  have hself3 : ∀ i < 328, st3.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      st2.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hfr3 _ (by
    rintro (h | h)
    · revert h; range_omega
    · exact absurd h (Nat.not_lt_zero _))
  have hn2 : (spongeOf st2.data.dmem (selfOf m)).pending.length ≤ 4 := by
    rw [hsg2]
    refine Nat.le_trans (sample_len _) ?_
    rw [len_pending]
    exact hfx.n4
  have hc2 : (word st2.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending]; exact hn2
  have hsg3 : spongeOf st3.data.dmem (selfOf m) = spongeOf st2.data.dmem (selfOf m) := spongeOf_congr hc2 hself3
  obtain ⟨f, hgo, hf⟩ := hO.go
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [go_step _ _ hlt] at hgo
  have hfrR3 := frR hm3 hwf2 b13 (r := 0) rfl rfl
  have hfr1' : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) := hfr1.mono fun p ⟨_, hq, h1, h2⟩ => by
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
  have hX : ∀ a, (InRange (B m) 8 a ∨ (InRange (selfOf m) 328 a ∨ InRange (SpongeSample.F st'.data) 936 a) ∨
      InRange (B m) 144 a ∨ InRange (outOf m) 0 a) → (m.dmem.get? a).isSome := by
    rintro a (h | (h | h) | h | h)
    · exact mapped_in hBm (h.mono (by decide))
    · exact mapped_in hpre.sMap h
    · exact mapped_in hpre.stk.wMap ((f_win hpre hsp1 h).mono (by omega))
    · exact mapped_in hBm (h.mono (by decide))
    · exact absurd h (Nat.not_lt_zero _)
  have hall := hfr1'.trans (hfr2.trans hfr3)
  have hk3 : Kept st.data.dmem st3.data.dmem := (hm'.kept hwf).trans (hq.2.2.2.2.1.trans (hm3.kept hwf2))
  have hnB : NoWrap (B m) 152 := by unfold NoWrap; omega
  have hlv : ∀ a, live st3.data.dmem a = live st.data.dmem a := live_eq hall fun i hi h => by
    rcases h with h | (h | h) | h | h
    · exact (b_base hpre).notIn0 hnB base_nw (by decide) hi h
    · exact hpre.sG.notIn0 hpre.sNw base_nw (Nat.le_refl _) hi h
    · exact hpre.stk.wG.notIn0 hpre.stk.wNw base_nw (by omega) hi (f_win hpre hsp1 h)
    · exact (b_base hpre).notIn0 hnB base_nw (by decide) hi h
    · exact absurd h (Nat.not_lt_zero _)
  have hfix : Fix m d q acc st3 := by
    refine ⟨?_, ?_, ?_, hcf3, ?_, ?_, hlt, hfx.q0, hfx.al, ⟨hfx.fresh.1, hfx.fresh.2.1,
      hfx.fresh.2.2.1.of_kept hk3, hfx.fresh.2.2.2⟩, ⟨by rw [hlv]; exact hfx.adds.1,
      fun a ha => by rw [hlv]; exact hfx.adds.2 a ha, hfx.adds.3⟩,
      done_keep hfx.fresh hall hX (by have := hlt; unfold cntOf at this ⊢; omega) hfx.done, ?_, ?_⟩
    · show st3.data.regs.get64 .rdi = q
      rw [reg_of hm3 b4]
      show st2.data.regs.get64 .rbx = q
      rw [hcs2 .rbx rfl, reg_of hm' a1]
      exact hfx.rdi
    · show st3.data.regs.get64 .r8 = _
      rw [reg_of hm3 b6]
      show st2.data.regs.get64 .r15 = _
      rw [hcs2 .r15 rfl, reg_of hm' a4]
      exact hfx.r8
    · unfold rspOf; rw [reg_of hm3 b5]; exact eval_ptr rfl 8
    · rw [← hfx.s24]; keep_auto [hfr1', hfr2, hfrR3]
    · rw [← hfx.s32]; keep_auto [hfr1', hfr2, hfrR3]
    · refine (hfx.frame.trans hall).mono fun a ha => ?_
      rcases ha with h | h | (h | h) | h | h
      · exact h
      · exact .inr (.inr (.inr (b_win hpre (h.mono (by decide)))))
      · exact .inl h
      · exact .inr (.inr (.inr (f_win hpre hsp1 h)))
      · exact .inr (.inr (.inr (b_win hpre h)))
      · exact absurd h (Nat.not_lt_zero _)
    · rw [word_congr (d := st2.data.dmem) (d' := st3.data.dmem) (a := selfOf m + BitVec.ofNat 64 320)
        fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself3 _ (by omega)]
      exact hc2
  have hld3 : ∀ o, o + 8 ≤ 152 → (Sym.load 0 o 8).eval E2 = word st2.data.dmem (B m + BitVec.ofNat 64 o) := hld
  have hcnt : acc.length < cntOf m := hlt
  unfold cntOf at hcnt
  have hsub : BinOp.apply .sub .W64 (reg m .rcx) (BitVec.ofNat 64 acc.length) =
      BitVec.ofNat 64 ((reg m .rcx).toNat - acc.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hj : 0 < min (128 / d) (cntOf m - acc.length) :=
    Nat.lt_min.mpr ⟨Nat.div_pos (by omega) hd1, by unfold cntOf; omega⟩
  refine .done _ ⟨⟨by rw [List.range_zero, List.map_nil, List.append_nil]; exact hfix, hpc3, hj, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ⟨f', by rw [hsg3, hsg2]; exact hgo, by omega⟩⟩, ?_⟩
  · show st3.data.regs.get64 .rbp = _
    rw [reg_all hm3 b0 (by simp)]
    exact hbp
  · exact (reg_of hm3 b11).trans rfl
  · rw [Nat.zero_mul]; exact (reg_of hm3 b10).trans rfl
  · show st3.data.regs.get64 .r12 = _
    rw [reg_of hm3 b8]
    show (if CmpOp.apply .ult .W64 (E2.load 0 72 8) (BinOp.apply .sub .W64 (E2.regs .r14) (E2.regs .rbp)) then
      E2.load 0 72 8 else BinOp.apply .sub .W64 (E2.regs .r14) (E2.regs .rbp)) = _
    rw [show E2.load 0 72 8 = _ from hld3 72 (by decide),
      hcf2.word_at (o := 72) (v := BitVec.ofNat 64 (128 / d)) (by simp [ws]),
      show E2.regs .r14 = _ from h14, show E2.regs .rbp = _ from hbp, hsub]
    simp only [CmpOp.apply, low_W64]
    exact ite_min (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (reg m .rcx).isLt)
  · show st3.data.regs.get64 .r13 = _
    rw [reg_of hm3 b9]
    exact congrArg Prod.fst hv
  · show st3.data.regs.get64 .r11 = _
    rw [reg_of hm3 b7]
    exact congrArg Prod.snd hv
  · show st3.data.regs.get64 .rdx = _
    rw [reg_of hm3 b2, hld3 40 (by decide)]
    exact hcf2.word_at (by simp [ws])
  · show st3.data.regs.get64 .rsi = _
    rw [reg_of hm3 b3, hld3 48 (by decide)]
    exact hcf2.word_at (by simp [ws])
  · rw [word_congr (d := st2.data.dmem) (d' := st3.data.dmem) (a := selfOf m) fun i hi => hself3 i (by omega)]
    have h0 := hq.1
    rwa [show Duplex.selfOf st'.data = selfOf m from hs1] at h0

end

end X86.Pilot.WsqGSample
