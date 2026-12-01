module

public import X86.Pilot.WsqSetup

/-!
# `sample_queries`' allocation: `__rust_alloc(8 count, 8)`, nonnull, then the outer loop's first head
-/

namespace X86.Pilot.WsqAlloc

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqWalks X86.Pilot.WsqModel X86.Pilot.WsqEntry X86.Pilot.WsqSetup
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem zext8 (x : BitVec 64) : UnOp.apply (.zext .W8) .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat]
  omega

theorem rw_win {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {p : BitVec 64}
    (h : InRange (RustAlloc.W d) (stack + 32) p) : InRange (W 1080 m) (stack + 1080) p := by
  obtain ⟨hB, hW, hsp0, hsp8, -⟩ := geo hpre
  have hRW : (RustAlloc.W d).toNat = (rspOf m).toNat - 144 - (stack + 32) := by
    unfold RustAlloc.W; rw [hsp, toNat_below (by omega), hB]
  have n1 : NoWrap (RustAlloc.W d) (stack + 32) := by unfold NoWrap; rw [hRW]; omega
  have n2 : NoWrap (W 1080 m) (stack + 1080) := hpre.stk.wNw.mono (by omega)
  rw [inRange_iff n1] at h
  rw [inRange_iff n2]
  omega

theorem b_base {m : MachineData} (hpre : Pre m) : Apart (B m) 152 base size := by
  have h := hpre.stk.frameG
  obtain ⟨hB, -, hsp, -, -⟩ := geo hpre
  have hR := hpre.stk.nat.2
  unfold Apart at h ⊢
  rw [hB]
  omega

/-- **The allocation**: `__rust_alloc` returns a block; the outer loop's head with nothing pushed. -/
theorem stepC {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {d : Nat} {st : MachineState} (hA : AtAlloc k m d st) :
    Eventually (stepX) (fun st' => ∃ q, Outer k m d q [] st') st := by
  obtain ⟨hB, hW, hsp, hsp8, hBm⟩ := geo hpre
  pre_facts hpre
  have g := hpre.stk.wG
  have oW := hpre.oW
  have sW := hpre.sW
  have sG := hpre.sG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g oW sW sG
  unfold NoWrap at b0
  have hc8 := hpre.c8
  unfold cntOf at hc8
  have hc0 := hA.c0
  unfold cntOf at hc0
  have hBk : Mapped st.data.dmem (B m) 152 := hBm.of_kept hA.cf.kept
  have hRW : (RustAlloc.W st.data).toNat = (rspOf m).toNat - 144 - (stack + 32) := by
    unfold RustAlloc.W; rw [hA.rsp, toNat_below (by omega), hB]
  have hwm : Mapped m.dmem (W 1080 m) (stack + 1088) := hpre.stk.wMap
  have hP : RustAlloc.Pre st.data := by
    refine ⟨by unfold RustAlloc.alignOf; rw [hA.rsi]; rfl, by rw [hA.rsp, hB]; omega,
      mapped_sub (hwm.of_kept hA.cf.kept) hpre.stk.wNw (by omega) (by omega), by unfold NoWrap; omega,
      by unfold Apart; omega, hA.cf.df.trans hpre.stk.df⟩
  refine CallFrame.step (env := Env.ofMachine st.data [] (fun _ => 0) 0) hA.cf ⟨hA.pc, hA.ret⟩ hra hP
    (X := fun q => (st.data.dmem.get? q).isSome = false ∨
    InRange base size q ∨ InRange (RustAlloc.W st.data) (stack + 32) q) (fun d' hq => ?_) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF, -, -, hfr⟩ := hok h0
    refine ⟨hfr.mono fun q h => ?_, hsv⟩
    rcases h with h | h | h
    · left
      cases hs : (st.data.dmem.get? q).isSome
      · rfl
      · exact absurd h (RustAlloc.not_fresh hF hs)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · intro p hp j hj hx
    have ho : p.1 + 8 ≤ 152 ∧ 16 ≤ p.1 := by
      simp only [ws19, ws0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j = B m + BitVec.ofNat 64 (p.1 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha] at hx
    rcases hx with h | h | h
    · rw [hBk _ (by omega)] at h; cases h
    · revert h; range_omega
    · revert h; range_omega
  · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF, hal, hadd, hfr⟩ := hok h0
    have hsz : RustAlloc.sizeOf st.data = 8 * cntOf m := by
      unfold RustAlloc.sizeOf; rw [hA.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold cntOf; omega)]
    rw [hsz] at hF hadd hfr
    have hal8 : (reg st2.data .rax).toNat % 8 = 0 := by
      have := hal; unfold RustAlloc.alignOf at this; rwa [hA.rsi] at this
    have hk2 : Kept m.dmem st2.data.dmem := hcf2.kept
    have hB2 : Mapped st2.data.dmem (B m) 152 := hBm.of_kept hk2
    have hok2 : Mapped st2.data.dmem (outOf m) 24 := hpre.oMap.of_kept hk2
    have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := by rw [hsp2, hA.rsp]
    let E := Env.ofMachine st2.data [(B m, 152), (outOf m, 24)] (fun _ => 0) 0
    have hwf : E.WF := by env_auto
    have h56 : (Sym.load 0 56 8).eval E = outOf m := by
      show E.load 0 56 8 = _
      rw [load_eq (r := 0) rfl hB2 (by decide)]
      exact hcf2.word_at (by simp [ws19, outOf])
    have hm : Match E S42 st2.data := by match_auto using [S42] [hsp2', h56]
    have hw : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → S.regions = [152, 24] → ∀ o,
        o + 8 ≤ 152 → word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E :=
      fun hm' hr o ho => hm'.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
    have h0' : (st2.data.regs.get64 .rax).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    have h14 : st2.data.regs.get64 .r14 = reg m .rcx := (hcs2 .r14 rfl).trans hA.r14
    have h15 : st2.data.regs.get64 .r15 = reg m .rdx := (hcs2 .r15 rfl).trans hA.r15
    have hbx : (st2.data.regs.get64 .rbx).toNat % 2 ^ 8 = 128 / d := by rw [hcs2 .rbx rfl]; exact hA.rbx
    have h14' : (st2.data.regs.get64 .r14).toNat ≠ 0 := by rw [h14]; exact hc0
    ok_split w42_ok2 with c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    unfold WsqWalks.keeps at c0
    walk_leaves hp w42 hwf hpc2 hm []
    -- the frames, from the entry
    have hfw := fr2 hm' hwf c13 (c1 := 144) (c2 := 0) (by decide) (by decide) (by decide)
    have hcfw := CallFrame.walk1 hcf2 hm' hwf c13 (r := 0) rfl rfl rfl
    have hraw := (hA.frame.trans hfr).trans hfw
    have hfr3 : SameOutside m.dmem st'.data.dmem (fun a => InRange (selfOf m) 328 a ∨
        InRange (reg st2.data .rax) (8 * cntOf m) a ∨ InRange base size a ∨
        InRange (W 1080 m) (stack + 1080) a) := by
      refine hraw.mono fun p hp => ?_
      rcases hp with (h | h | h | h) | h | h
      · exact .inr (.inr (.inr (b_win hpre h)))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (rw_win hpre hA.rsp h)))
      · exact .inr (.inr (.inr (b_win hpre h)))
      · exact absurd h (Nat.not_lt_zero _)
    have hself : ∀ i < 328, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
        m.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hraw _ (by
      have hn := RustAlloc.not_fresh hF (hA.cf.kept _ (hpre.sMap i hi))
      rintro ((h | h | h | h) | h | h)
      · revert h; range_omega
      · exact hn h
      · revert h; range_omega
      · revert h; range_omega
      · revert h; range_omega
      · exact absurd h (Nat.not_lt_zero _))
    have g1 : reg st'.data .rdi = reg st2.data .rax := by
      exact (reg_of hm' c3).trans rfl
    have g2 : reg st'.data .r8 = reg m .rcx := by
      exact (reg_of hm' c6).trans h14
    have g3 : rspOf st'.data = B m + BitVec.ofNat 64 8 := by
      unfold rspOf; rw [reg_of hm' c5]; exact eval_ptr rfl 8
    have g4 : CallFrame m (B m) (ws m d) st'.data := by
      refine ⟨fun p hp => ?_, hcfw.df, hcfw.kept⟩
      simp only [ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcfw.words _ (List.mem_append_left _ (List.mem_append_left _ hp))
      · rw [hw hm' c14 16 (by decide), c12]; exact h14
      · rw [hw hm' c14 40 (by decide), c7]
        show BinOp.apply .sub .W64 (E.regs .r15) (BitVec.ofNat 64 1) = _
        rw [show E.regs .r15 = _ from h15]
        rfl
      · exact hcfw.words _ (by simp)
      · exact hcfw.words _ (by simp [ws19])
      · rw [hw hm' c14 64 (by decide), c8]; exact h14
      · rw [hw hm' c14 72 (by decide), c9]
        show UnOp.apply (.zext .W8) .W32 (E.regs .rbx) = _
        rw [zext8]
        exact congrArg (BitVec.ofNat 64) hbx
      · exact hcfw.words _ (by simp [ws19])
    have g5 : word st'.data.dmem (B m + BitVec.ofNat 64 24) = reg st2.data .rax := by
      rw [hw hm' c14 24 (by decide), c11]; rfl
    have g6 : word st'.data.dmem (B m + BitVec.ofNat 64 32) = BitVec.ofNat 64 ([] : List (BitVec 64)).length := by
      rw [hw hm' c14 32 (by decide), c10]; rfl
    have g7 : Fresh m.dmem st'.data.dmem (reg st2.data .rax) (8 * cntOf m) := by
      refine ⟨hF.1, fun i hi => ?_, hF.2.2.1.of_kept (hm'.kept hwf), hF.2.2.2⟩
      have h := hF.2.1 i hi
      cases hm0 : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with
      | none => rfl
      | some x =>
        have := hA.cf.kept _ (by rw [hm0]; rfl)
        rw [h] at this
        cases this
    have g8 : Adds m.dmem st'.data.dmem (reg st2.data .rax) (8 * cntOf m) := by
      have hl3 : ∀ q, live st'.data.dmem q = live st2.data.dmem q := live_eq hfw fun i hi => by
        rintro (h | h)
        · revert h; range_omega
        · exact absurd h (Nat.not_lt_zero _)
      have hl1 : ∀ q, live st.data.dmem q = live m.dmem q := live_eq hA.frame fun i hi =>
        (b_base hpre).notIn0 (by unfold NoWrap; omega) base_nw (by decide) hi
      exact ⟨by rw [hl3]; exact hadd.1, fun q hq => by rw [hl3, hadd.2 q hq, hl1], by rw [← hl1]; exact hadd.3⟩
    have g9 : (word st'.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by
      rw [word_congr (d := m.dmem) (d' := st'.data.dmem) (a := selfOf m + BitVec.ofNat 64 320)
        fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hself _ (by omega)]
      exact hpre.n4
    have g10 : reg st'.data .rbp = BitVec.ofNat 64 ([] : List (BitVec 64)).length := by
      exact (reg_of hm' c4).trans rfl
    have g11 : reg st'.data .r14 = reg m .rcx := by
      show st'.data.regs.get64 .r14 = _; reg_auto [h14]
    have g12 : go (blOf m) d (cntOf m) (cntOf m) (spongeOf st'.data.dmem (selfOf m)) [] = res m d := by
      rw [spongeOf_congr hpre.n4 hself]; rfl
      
    have glt : ([] : List (BitVec 64)).length < cntOf m := by show 0 < cntOf m; unfold cntOf; omega
    refine .done _ ⟨reg st2.data .rax, ⟨g1, g2, g3, g4, g5, g6, glt, h0, hal8,
      g7, g8, fun t ht => absurd ht (Nat.not_lt_zero _), hfr3, g9⟩, hpc', g10, g11,
      ⟨cntOf m, g12, Nat.sub_le _ _⟩⟩
end

end X86.Pilot.WsqAlloc
