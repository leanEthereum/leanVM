module

public import X86.Pilot.LiftSteps1d

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a vector turn's `reduce` and add-in

Back from `mul_unreduced`, `Acc8::reduce` to frame 352 (`v2Step`: `wV2`, `reduce`'s contract through
`CallFrame.step`); back from it, `out`'s chunk the copy XOR the products, then the next turn, or past the last the
next pattern or the rings (`v3Step`: `wV3 k`, one walk of a decided family by `walk_cases`). This ends the patterns:
`AtR0` (directive 158) is where the rings start.
-/

namespace X86.Pilot.LiftSteps1e

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1d

@[expose] public section

theorem lw_turn : ∀ t < 8, lwOk [(0, 736 + 128 * t, 864 + 128 * t)] = true := by decide

theorem av_turn : ∀ t < 8, avOk [(0, 736 + 128 * t, 864 + 128 * t)] 0 736 = true := by decide

/-- A frame word a walk writing one range `[a, b)` misses. -/
theorem walk_one [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {a b : Nat} (hw : writesWithin S [(0, a, b)] = true)
    (hR : R[0]? = some (G m, 2816)) (hab : a ≤ b) (hb : b ≤ 2816) {o : Nat} (ho : o + 8 ≤ a ∨ b ≤ o)
    (ho' : o + 8 ≤ 2816) : fwd m st'.data.dmem o = fwd m d.dmem o := by
  rcases ho with ho | ho
  · exact walk_avoid hm hwf hw hR (lo := 0) (hi := a) (by simp [avOk]) (Nat.zero_le _) ho (by omega)
  · exact walk_avoid hm hwf hw hR (lo := b) (hi := 2816) (by simp [avOk]) ho ho' (Nat.le_refl _)

section
variable [Host]

/-- `reduce`'s precondition: the accumulator at 1760, the result at 352. -/
theorem redPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {h : Nat}
    (hh : h ≤ eOf m) (hf : SameOutside m.dmem d.dmem (Fr m h))
    (ha : AccReduce.accOf d = G m + BitVec.ofNat 64 1760) (ho : AccReduce.outOf d = G m + BitVec.ofNat 64 352)
    (hsp : rspOf d = G m + BitVec.ofNat 64 24) : AccReduce.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := sep hpre
  have eA := g_add hpre (o := 1760) (by decide)
  have eO := g_add hpre (o := 352) (by decide)
  have eK := g_add hpre (o := 24) (by decide)
  have kG := hs.kG
  have t0 := (fxG hpre).2
  unfold Apart at kG
  unfold NoWrap at t0
  have w0 := keepIn hpre hh hf (fxG hpre).2 hs.kG.symm hs.oG.symm (o := 0) (by decide)
  have w8 := keepIn hpre hh hf (fxG hpre).2 hs.kG.symm hs.oG.symm (o := 8) (by decide)
  rw [BitVec.add_zero] at w0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (fxG hpre).1.of_kept hk, (fxG hpre).2, w0.trans hpre.t0, w8.trans hpre.t1, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact (mapG hpre hk (by decide)).1
  · rw [ha]; exact (mapG hpre hk (by decide)).2
  · rw [ho]; exact (mapG hpre hk (by decide)).1
  · rw [ho]; exact (mapG hpre hk (by decide)).2
  · rw [hsp]; exact (mapG hpre hk (by decide)).1
  · rw [hsp]; exact (mapG hpre hk (by decide)).2
  · rw [ha, eA]; omega
  · rw [ho, eO]; omega
  · rw [ha, ho]; unfold Apart; rw [eA, eO]; omega
  · rw [ha, hsp]; unfold Apart; rw [eA, eK]; omega
  · rw [ha]; unfold Apart; rw [eA]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega
  · rw [ho]; unfold Apart; rw [eO]; omega
  · rw [hsp]; unfold Apart; rw [eK]; omega

/-- **Vector turn `k`'s `reduce`**: the chunk's products, reduced, at 352. -/
theorem v2Step {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {h p t : Nat} (st : MachineState) (hM : AtVM k m h p t st) :
    Eventually (step1 Host.exe) (AtVR k m h p t) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hM.base
  have hb := hM.blk
  have hk := hB.cf.kept
  have hvw := hM.vw
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 139)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  ok_split wV2_0 with s0sp s0di s0si s0kp s0ret s0ww s0rg
  refine walk_then hp wV2 hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := walk_lw hm1 hwf s0ww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun q hq j hj h => svWs_out hpre q hq j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun q h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24)
  have hacc : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rsi _ s0si).trans hvw.r13
  have hout : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 352 := (hm1.regs .rdi _ s0di).trans (eval_ptr rfl 352)
  have hPre := redPre hpre (hk.trans hk1) (Nat.le_of_lt hb1.lt) hb1.frame hacc hout hsp1
  have hX : ∀ q, InRange (AccReduce.outOf st1.data) 128 q → LW m q := fun q hq =>
    call_lw hpre (a := 352) (n := 128) (by decide) (by decide) (by rw [← hout]; exact hq)
  refine CallFrame.step hcf1 hpc1 hred hPre (X := InRange (AccReduce.outOf st1.data) 128)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) (fun q hq j hj hin => svWs_out hpre q hq j hj (hX _ hin))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hres, hf2, hsv2⟩ := hq
  have hf2' := hf2
  rw [hout] at hf2'
  have hc2 : ∀ o, (o + 8 ≤ 352 ∨ 480 ≤ o) → o + 8 ≤ 2816 → fwd m st2.data.dmem o = fwd m st1.data.dmem o :=
    fun o h1 h2 => fwd_call hpre hf2' (by decide) h1 h2
  have hc1 : ∀ o, 32 ≤ o → o + 8 ≤ 2816 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o h1 h2 => walk_avoid hm1 hwf s0ww rfl (lo := 32) (hi := 2816) (by decide) h1 h2 (by decide)
  have haccW : ∀ e < 8, ∀ c < 2, ∀ hh < 2, AccReduce.accW st1.data e c hh =
      (MulUnreduced.kar c (piW m p (8 * t + e) 0) (piW m p (8 * t + e) 1) (gLo m p h) (gHi m p h)).extractLsb'
        (64 * hh) 64 := by
    intro e he c hc hh hhh
    unfold AccReduce.accW
    rw [hacc, offA]
    show fwd m st1.data.dmem _ = _
    rw [hc1 _ (by omega) (by omega), show 1760 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * hh) =
      1760 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * hh by omega]
    exact hM.acc e he c hc hh hhh
  refine ⟨hpc2, hM.lt, hM.kl, hM.nz, fun e he c hc => ?_, fun w hw => ?_, ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩,
    ⟨?_, ?_⟩, fun x hx w hw => ?_, blk_keep hpre hb1 hf2 fun q hq => lw_T hpre (hX q hq),
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s0kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_keep hpre (cst_keep hpre hB.cst hf1 fun q h => h) hf2 hX⟩⟩
  · have h0 := hres e he c hc
    rw [hout, offA, haccW e he c hc 0 (by decide), haccW e he c hc 1 (by decide)] at h0
    unfold fwd
    rw [show 352 + 16 * e + 8 * c = 352 + (16 * e + 8 * c) by omega, h0]
    exact mulE_kar _ _ _ _ _
  · obtain ⟨c1, c2⟩ := cpO_range w hw
    rw [hc2 _ (.inl c2) (by omega), hc1 _ (by omega) (by omega)]
    exact hM.copy w hw
  · exact (hcs2 .rbx rfl).trans ((kp_reg hm1 s0kp .rbx (by simp)).trans hvw.rbx)
  · exact (hcs2 .r14 rfl).trans ((kp_reg hm1 s0kp .r14 (by simp)).trans hvw.r14)
  · exact (hcs2 .r12 rfl).trans ((kp_reg hm1 s0kp .r12 (by simp)).trans hvw.r12)
  · exact (hcs2 .r13 rfl).trans ((kp_reg hm1 s0kp .r13 (by simp)).trans hvw.r13)
  · exact (hcs2 .r15 rfl).trans ((kp_reg hm1 s0kp .r15 (by simp)).trans hvw.r15)
  · rw [hc2 _ (.inl (by omega)) (by omega), hc1 _ (by omega) (by omega)]
    exact hvw.splat j hj
  · rw [hc2 40 (.inl (by decide)) (by decide), hc1 40 (by decide) (by decide)]
    exact hM.pw.w40
  · rw [hc2 56 (.inl (by decide)) (by decide), hc1 56 (by decide) (by decide)]
    exact hM.pw.w56
  · rw [hc2 _ (.inr (by omega)) (by omega), hc1 _ (by omega) (by omega)]
    exact hM.out x hx w hw


/-- `out` after turn `t`'s add-in: chunk `t` written with the pattern's terms, the rest kept. -/
theorem out_turn {m : MachineData} {h p t : Nat} {d d' : DataMem} (hO : OutW m d (outV8 m h p t))
    (hw : ∀ i < 16, fwd m d' (736 + 128 * t + 8 * i) = patAcc m h (p + 1) (8 * t + i / 2) (i % 2))
    (hk : ∀ o, (o + 8 ≤ 736 + 128 * t ∨ 864 + 128 * t ≤ o) → o + 8 ≤ 2816 → fwd m d' o = fwd m d o)
    (ht : t < 8) : OutW m d' (outV8 m h p (t + 1)) := by
  intro x hx w hw'
  by_cases hx1 : x < 8 * t
  · rw [hk _ (.inl (by omega)) (by omega), hO x hx w hw']
    unfold outV8
    simp only [hx1, show x < 8 * (t + 1) by omega, ↓reduceIte]
  · by_cases hx2 : x < 8 * (t + 1)
    · rw [show 736 + 16 * x + 8 * w = 736 + 128 * t + 8 * (2 * (x - 8 * t) + w) by omega, hw _ (by omega),
        show 8 * t + (2 * (x - 8 * t) + w) / 2 = x by omega, show (2 * (x - 8 * t) + w) % 2 = w by omega]
      unfold outV8
      simp only [hx2, ↓reduceIte]
    · rw [hk _ (.inr (by omega)) (by omega), hO x hx w hw']
      unfold outV8
      simp only [hx1, hx2, ↓reduceIte]

/-- **Vector turn `k`'s add-in**: `out`'s chunk the copy XOR the products; the next turn, or past the last the next
pattern or the rings. -/
theorem v3Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p t : Nat} (st : MachineState)
    (hR : AtVR k m h p t st) :
    Eventually (step1 Host.exe) (fun st' => AtV k m h p (t + 1) st' ∨ AtP k m h (p + 1) st' ∨ AtR0 k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hb := hR.blk
  have hk := hB.cf.kept
  have hvw := hR.vw
  have hkl := hR.kl
  have hlt := hR.lt
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hmG := (mapG0 hpre hk).1
  have hm : Match E (SV3 t) st.data := by
    have h0 : Match E (init [2816] [(.rsp, .ptr 0 32), (.r14, .lit (128 * t))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, hvw.r14, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have leaf : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.regions = [2816] →
      (List.range 16).all (fun w => loadSym S.mem 0 (736 + 128 * t + 8 * w) 8 ==
        .bin .xor .W64 (.load 0 (cpO w) 8) (.load 0 (352 + 8 * w) 8)) = true →
      writesWithin S [(0, 736 + 128 * t, 864 + 128 * t)] = true →
      OutW m st'.data.dmem (outV8 m h p (t + 1)) ∧
        (∀ o, (o + 8 ≤ 736 + 128 * t ∨ 864 + 128 * t ≤ o) → o + 8 ≤ 2816 →
          fwd m st'.data.dmem o = fwd m st.data.dmem o) ∧ SameOutside st.data.dmem st'.data.dmem (LW m) := by
    intro S st' hm' hrg hall hww
    have hk' : ∀ o, (o + 8 ≤ 736 + 128 * t ∨ 864 + 128 * t ≤ o) → o + 8 ≤ 2816 →
        fwd m st'.data.dmem o = fwd m st.data.dmem o :=
      fun o h1 h2 => walk_one hm' hwf hww rfl (by omega) (by omega) h1 h2
    refine ⟨out_turn hR.out (fun i hi => ?_) hk' hkl, hk', walk_lw hm' hwf hww rfl (lw_turn t hkl)⟩
    obtain ⟨c1, c2⟩ := cpO_range i hi
    unfold fwd
    rw [hm'.word hwf (r := 0) (sz := 2816) (by rw [hrg]; rfl) rfl (o := 736 + 128 * t + 8 * i) (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi))]
    show BinOp.apply .xor .W64 ((Sym.load 0 (cpO i) 8).eval E) ((Sym.load 0 (352 + 8 * i) 8).eval E) = _
    rw [hL0 _ (by omega), hL0 _ (by omega), xorW, hR.copy i hi,
      show 352 + 8 * i = 352 + 16 * (i / 2) + 8 * (i % 2) by omega, hR.res _ (by omega) _ (Nat.mod_lt _ (by decide)),
      patAcc_gnz hR.nz]
  have hv3 : v3Ok t = true := ((Bool.and_eq_true _ _).mp (v_ok t hkl)).2
  unfold v3Ok at hv3
  try dsimp only at hv3
  split at hv3
  · -- The next turn.
    rename_i lf hlf
    ok_split hv3 with ht7 hstop h14 hbx hcn hwr
    obtain ⟨⟨⟨⟨hsp, hkp⟩, hall⟩, hww⟩, hrg⟩ := hwr
    have t7 := of_decide_eq_true ht7
    refine walk_cases hp hlf hwf (fun lf' hl => by
      rw [List.mem_singleton] at hl
      subst hl
      rw [hstop]
      trivial) hR.pc hm fun lf' hl st' ⟨hm', hc, hpc'⟩ => ?_
    rw [List.mem_singleton] at hl
    subst hl
    rw [hstop] at hpc'
    obtain ⟨hout, hkeep, hf⟩ := leaf _ st' hm' hrg hall hww
    exact .done _ (.inl ⟨hpc', hlt, by omega, hR.nz, ⟨(hm'.regs .rbx _ hbx).trans hvw.rbx, hm'.regs .r14 _ h14,
      (kp_reg hm' hkp .r12 (by simp)).trans hvw.r12, (kp_reg hm' hkp .r13 (by simp)).trans hvw.r13,
      (kp_reg hm' hkp .r15 (by simp)).trans hvw.r15,
      fun j hj => (hkeep _ (.inl (by omega)) (by omega)).trans (hvw.splat j hj)⟩,
      ⟨(hkeep 40 (.inl (by omega)) (by decide)).trans hR.pw.w40, (hkeep 56 (.inl (by omega)) (by decide)).trans
        hR.pw.w56⟩, hout, blk_keep hpre hb hf fun q h => lw_T hpre h,
      base_keep hpre hB hf (fun q h => h) ((hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32))
        (kp_reg hm' hkp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩)
  · -- Past the last turn: the next pattern or the rings.
    rename_i l0 l1 hlf
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hv3
    obtain ⟨⟨⟨⟨⟨ht, hs0⟩, hs1⟩, hc0⟩, hc1⟩, ⟨⟨h140, hbx0⟩, ⟨⟨⟨⟨hsp0, hkp0⟩, hall0⟩, hww0⟩, hrg0⟩⟩,
      ⟨⟨h141, hbx1⟩, ⟨⟨⟨⟨hsp1, hkp1⟩, hall1⟩, hww1⟩, hrg1⟩⟩⟩ := hv3
    subst ht
    have h56 : E.load 0 56 8 = patsP m + BitVec.ofNat 64 (1048 * patsN m) := (hL0 56 (by decide)).trans hR.pw.w56
    have hcp := cond_pat hpre (E := E) hlt hvw.rbx h56
    have hbxn : BinOp.apply .add .W64 (BitVec.ofNat 64 1048) (st.data.regs.get64 .rbx) = patA m (p + 1) := by
      rw [hvw.rbx, pat_add]
    refine walk_cases hp hlf hwf (fun lf' hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> first | (rw [hs0]; trivial) | (rw [hs1]; trivial)) hR.pc hm
      fun lf' hl st' ⟨hm', hc, hpc'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [hs0] at hpc'
      rw [hc0] at hc
      have hn := (hcp _ hc.1).mp rfl
      obtain ⟨hout, hkeep, hf⟩ := leaf _ st' hm' hrg0 hall0 hww0
      refine .done _ (.inr (.inl ⟨hpc', hn, (hm'.regs .rbx _ hbx0).trans hbxn,
        ⟨(hkeep 40 (.inl (by omega)) (by decide)).trans hR.pw.w40,
          (hkeep 56 (.inl (by omega)) (by decide)).trans hR.pw.w56⟩, fun x hx w hw => ?_,
        blk_keep hpre hb hf fun q h => lw_T hpre h,
        base_keep hpre hB hf (fun q h => h) ((hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 32))
          (kp_reg hm' hkp0 .rbp (by simp)) hm'.df (hm'.kept hwf)⟩))
      rw [hout x hx w hw]
      unfold outV8
      simp only [show x < 8 * (7 + 1) by omega, ↓reduceIte]
    · rw [hs1] at hpc'
      rw [hc1] at hc
      have hn : p + 1 = patsN m := by
        have := hcp _ hc.1
        simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
        omega
      obtain ⟨hout, hkeep, hf⟩ := leaf _ st' hm' hrg1 hall1 hww1
      refine .done _ (.inr (.inr ⟨hpc', (hkeep 40 (.inl (by omega)) (by decide)).trans hR.pw.w40,
        fun x hx w hw => ?_, blk_keep hpre hb hf fun q h => lw_T hpre h,
        base_keep hpre hB hf (fun q h => h) ((hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32))
          (kp_reg hm' hkp1 .rbp (by simp)) hm'.df (hm'.kept hwf)⟩))
      rw [hout x hx w hw, ringAcc_zero, ← hn]
      unfold outV8
      simp only [show x < 8 * (7 + 1) by omega, ↓reduceIte]
  · exact absurd hv3 (by decide)

end

end

end X86.Pilot.LiftSteps1e
