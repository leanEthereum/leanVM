module

public import X86.Pilot.NC13Steps3
public import X86.Pilot.Memcpy
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_13
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the block's tail

The messages to the scratch at 1312 (`c1Step`, `memcpy`), the scratch to block `b`'s output (`c2Step`: `wY`,
`memcpy`; blocks `s..b + 1` done, `blk_step`), the next block's head or the exit (`c3Step`: `wW`).
-/

namespace X86.Pilot.NC13Steps3b

open X86.Sym X86.Cfg X86.Code.F.New_call_13 X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3

@[expose] public section

theorem offG (b : BitVec 64) (x y : Nat) : b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Host]

/-- The saves and the return address, as numbers: above the frame, inside the stack. -/
theorem svWs_in {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    (G m).toNat + 2368 ≤ (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat ∧
      (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat < (Z m).toNat + 8200 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- `memcpy`'s red zone below a call from the frame (RSP at frame offset 24). -/
theorem zone_nat {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m + BitVec.ofNat 64 24) :
    (Memcpy.zone d).toNat = (G m).toNat - 16 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold Memcpy.zone
  rw [hsp, BitVec.toNat_sub, g_add hpre (by decide), BitVec.toNat_ofNat]
  omega

theorem zone_ok {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = G m + BitVec.ofNat 64 24) : Mapped d.dmem (Memcpy.zone d) 48 ∧ NoWrap (Memcpy.zone d) 48 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hz := zone_nat hpre hsp
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- The prologue's constants, kept by writes outside frame offsets 96..136. -/
theorem cst_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hc : Cst m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ p, X p → p.toNat < (G m).toNat + 96 ∨ (G m).toNat + 136 ≤ p.toNat) :
    Cst m d' := by
  have h : ∀ o, 96 ≤ o → o + 8 ≤ 136 → fwd m d' o = fwd m d o := fun o h1 h2 => by
    have e := g_add hpre (o := o) (by omega)
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
    refine keepW hf (by rw [e]; omega) fun p hp => ?_
    have := hX p hp
    rw [e]
    omega
  exact ⟨(h 96 (Nat.le_refl _) (by decide)).trans hc.c96, (h 104 (by decide) (by decide)).trans hc.c104,
    (h 112 (by decide) (by decide)).trans hc.c112, (h 120 (by decide) (by decide)).trans hc.c120,
    (h 128 (by decide) (by decide)).trans hc.c128⟩

/-- A walk writing inside the frame, past the constants: the saves and the constants kept, its writes in the
stack. -/
theorem walkZ [Labels] {m : MachineData} (hpre : PreX m) {st : MachineState} {d : MachineData}
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {lim : List (Nat × Nat × Nat)} (hR : R[0]? = some (G m, 2368))
    (hm : Match (Env.ofMachine st.data R vars ret) S d) (hwf : (Env.ofMachine st.data R vars ret).WF)
    (hw : writesWithin S lim = true)
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2368) && (decide (q.2.2 ≤ 96) || decide (136 ≤ q.2.1)))
      = true)
    (hB : Base m st) :
    CallFrame m (SA m) (svWs m) d ∧ Cst m d.dmem ∧ SameOutside st.data.dmem d.dmem (InRange (Z m) 8200) := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hf := hm.sameOutside_within hwf hw
  have hX : ∀ q : BitVec 64, (∃ p ∈ lim, ∃ b sz, (Env.ofMachine st.data R vars ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) → (G m).toNat ≤ q.toNat ∧
      q.toNat < (G m).toNat + 2368 ∧ ((G m).toNat + 136 ≤ q.toNat ∨ q.toNat < (G m).toNat + 96) := by
    intro q ⟨p, hp, b, sz, hb, h1, h2⟩
    have hq := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    rw [Env.ofMachine_regions, hq.1.1, hR] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    omega
  refine ⟨hB.cf.keep hf (fun p hp j hj h => svWs_G hP p hp j hj ⟨(hX _ h).1, (hX _ h).2.1⟩) hm.df (hm.kept hwf),
    cst_keep hP hB.cst hf fun p hp => ?_, hf.mono fun q hq => ?_⟩
  · have := hX p hp
    omega
  · have := hX q hq
    rw [inRange_iff (by omega)]
    omega

/-- Back from the first copy (383): the messages in the scratch at 1312. -/
structure At383 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 383)
  rbx : st.data.regs.get64 .rbx = outA m b
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (b + 1)
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 1312
  scr : ∀ t < 3, ∀ c < 4, ∀ w < 2, fwd m st.data.dmem (1312 + 64 * t + 16 * c + 8 * w) = blkMsg m b t c w
  dn : Done m b (bHi m b) st.data.dmem
  base : Base m st

/-- Back from the second copy (387): blocks `s..b + 1` done. -/
structure At387 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 387)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (b + 1)
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 1312
  ge : sOf m ≤ b
  lt : b < eOf m
  frame : SameOutside m.dmem st.data.dmem (Fr m (b + 1))
  done : Prog m st.data.dmem (b + 1)
  base : Base m st

/-- **Block `b` stored**: blocks `s..b + 1` done, the frame grown by block `b`. -/
theorem blk_step {m : MachineData} (hpre : PreX m) {b : Nat} {d d' : DataMem} (hD : Done m b (bHi m b) d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → InRange (outA m b) 192 p ∨ InRange (Z m) 8200 p)
    (hnew : ∀ t < 3, ∀ c < 4, ∀ w < 2,
      word d' (outB m + BitVec.ofNat 64 (192 * b + 64 * t + 16 * c + 8 * w)) = blkMsg m b t c w) :
    Prog m d' (b + 1) ∧ SameOutside m.dmem d' (Fr m (b + 1)) := by
  have hP := hpre.toPre
  have k0 := hP.kNw
  have hON : NoWrap (outA m (sOf m)) (192 * (eOf m - sOf m)) := hP.outNw
  have hOZ : Apart (Z m) 8200 (outA m (sOf m)) (192 * (eOf m - sOf m)) := hpre.zOut
  unfold NoWrap at k0 hON
  unfold Apart at hOZ
  have hge := hD.ge
  have hlt := hD.lt
  have eb : (outA m b).toNat = (outA m (sOf m)).toNat + 192 * (b - sOf m) :=
    outW_nat hP hge hlt (o := 0) (by decide)
  have hbnd : 192 * (b - sOf m) + 192 ≤ 192 * (eOf m - sOf m) := by
    have : b - sOf m + 1 ≤ eOf m - sOf m := by omega
    omega
  -- `X` as numbers: inside block `b`'s output or the stack.
  have hXn : ∀ p, X p → ((outA m b).toNat ≤ p.toNat ∧ p.toNat < (outA m b).toNat + 192) ∨
      ((Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200) := fun p hp => by
    rcases hX p hp with h | h
    · rw [inRange_iff (by omega)] at h
      exact .inl h
    · rw [inRange_iff (by omega)] at h
      exact .inr h
  refine ⟨⟨fun b' h1 h2 t ht c hc w hw => ?_, fun b' task t j h2 hg q hq => ?_⟩,
    (hD.frame.trans hf).mono fun p hp => ?_⟩
  · by_cases hb' : b' < b
    · have e : (outB m + BitVec.ofNat 64 (192 * b' + 64 * t + 16 * c + 8 * w)).toNat =
          (outA m (sOf m)).toNat + 192 * (b' - sOf m) + (64 * t + 16 * c + 8 * w) := by
        rw [show 192 * b' + 64 * t + 16 * c + 8 * w = 192 * b' + (64 * t + 16 * c + 8 * w) by omega]
        exact outW_nat hP h1 (by omega) (by omega)
      have : 192 * (b' - sOf m) + 192 ≤ 192 * (b - sOf m) := by
        have : b' - sOf m + 1 ≤ b - sOf m := by omega
        omega
      rw [keepW hf (by rw [e]; omega) fun p hp => by
        have := hXn p hp
        rw [e]
        omega]
      exact hD.prog.out b' h1 hb' t ht c hc w hw
    · rw [show b' = b by omega]
      exact hnew t ht c hc w hw
  · have ha := hpre.zGrp b' task t j hg
    have hn := hP.gNw b' task t j hg
    have ho : Apart (grA m t task j) 1024 (outA m (sOf m)) (192 * (eOf m - sOf m)) := hP.goAp b' task t j hg
    unfold Apart at ha ho
    unfold NoWrap at hn
    have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
      toNat_add_ofNat _ _ (by omega)
    rw [keepW hf (by rw [e]; omega) fun p hp => by
      have := hXn p hp
      rw [e]
      omega]
    by_cases hb' : b' < b
    · exact hD.prog.grp b' task t j hb' hg q hq
    · obtain rfl : b' = b := by omega
      exact hD.grp task t j hg.2.2.2.1 hg q hq
  · rcases hp with (hp | ⟨task', t, j, -, hg, hp⟩) | hp
    · rcases hp with hp | ⟨b', task, t, j, h1, hg, hp⟩ | hp
      · exact .inl hp
      · exact .inr (.inl ⟨b', task, t, j, by omega, hg, hp⟩)
      · exact .inr (.inr hp)
    · exact .inr (.inl ⟨b, task', t, j, by omega, hg, hp⟩)
    · rcases hX p hp with h | h
      · refine .inl ?_
        rw [inRange_iff (by omega)] at h ⊢
        omega
      · exact .inr (.inr h)

/-- **The first copy**: the messages to the scratch at 1312. -/
theorem c1Step {k : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : PreX m) {b : Nat} (st : MachineState) (hT : AtT k m b st) :
    Eventually (step1 Host.exe) (At383 k m b) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have hdst : Memcpy.dst st.data = G m + BitVec.ofNat 64 1312 := hT.rdi
  have hsrc : Memcpy.src st.data = G m + BitVec.ofNat 64 512 := hT.rsi
  have hlen : Memcpy.len st.data = 192 := by
    show (st.data.regs.get64 .rdx).toNat = 192
    rw [hT.rdx]
    rfl
  have hz := zone_nat hP hT.rsp
  have e1312 := g_add hP (o := 1312) (by decide)
  have e512 := g_add hP (o := 512) (by decide)
  have hpm : Memcpy.Pre st.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hP hk hT.rsp
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hT.cf.df.trans hP.df⟩
    · rw [hdst, hlen]; exact (mapG hP hk (by decide)).1
    · rw [hdst, hlen]; exact (mapG hP hk (by decide)).2
    · rw [hsrc, hlen]; exact (mapG hP hk (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hP hk (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [e1312, e512]; omega
    · rw [hdst, hlen]; unfold Apart; rw [e1312, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e512, hz]; omega
    · rw [hT.rsp, g_add hP (by decide)]; omega
  have hXn : ∀ p, (InRange (Memcpy.dst st.data) (Memcpy.len st.data) p ∨ InRange (Memcpy.zone st.data) 40 p) →
      ((G m).toNat + 1312 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1504) ∨
        ((G m).toNat - 16 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24) := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by rw [e1312]; omega), e1312] at hp
      omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.step (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 383) (l := "memcpy") hT.cf
    ⟨hT.pc, hT.ret⟩ hmc hpm (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj h => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have := hXn _ h
    have := svWs_in hP p hp j hj
    omega
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hkm2 := hk.trans hsv2.2.1
  refine ⟨hpc2, (hcs2 .rbx rfl).trans hT.rbx, (hcs2 .r14 rfl).trans hT.r14, (hcs2 .r15 rfl).trans hT.r15,
    fun t ht c hc w hw => ?_, done_keep hpre hT.dn hf2 fun p h => ?_,
    ⟨by rw [rsp_back hT.rsp hsp2], (hcs2 .rbp rfl).trans hT.rbp, hcf2, cst_keep hP hT.cst hf2 fun p h => ?_⟩⟩
  · show word st2.data.dmem (G m + BitVec.ofNat 64 (1312 + 64 * t + 16 * c + 8 * w)) = _
    rw [show 1312 + 64 * t + 16 * c + 8 * w = 1312 + (64 * t + 16 * c + 8 * w) by omega, ← offG,
      word_of_bytesOf hcopy (mapG hP hk (o := 512) (n := 192) (by decide)).1
        (mapG hP hkm2 (o := 1312) (n := 192) (by decide)).1 (o := 64 * t + 16 * c + 8 * w) (by omega), offG,
      show 512 + (64 * t + 16 * c + 8 * w) = 512 + 64 * t + 16 * c + 8 * w by omega]
    exact hT.msg t ht c hc w hw
  · have := hXn p h
    rw [inRange_iff (by omega)]
    omega
  · have := hXn p h
    omega

/-- `SY`'s state at a point with `Base` and R15 the scratch. -/
theorem matchSY [Labels] {m : MachineData} (hpre : Pre m) {st : MachineState} (hB : Base m st)
    (h15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 1312) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(G m, 2368)] vars ret) SY st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(G m, 2368)] vars ret)
      (init [2368] [(.rsp, .ptr 0 32), (.r15, .ptr 0 1312)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, h15.trans (eval_ptr rfl 1312).symm, trivial⟩
      trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)

/-- **The second copy**: the scratch to block `b`'s output; blocks `s..b + 1` done. -/
theorem c2Step {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState) (hA : At383 k m b st) :
    Eventually (step1 Host.exe) (At387 k m b) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hB := hA.base
  have hD := hA.dn
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 387)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SY st.data := matchSY hP hB hA.r15 _ _
  ok_split wY_ok with y0kp y0dx y0si y0di y0sp y015 y0ret y0ww y0rg
  refine walk_then hp wY hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hC1, hf1⟩ := walkZ hpre rfl hm1 hwf y0ww (by decide) hB
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hD1 := done_keep hpre hD hf1 fun p h => h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ y0sp).trans (eval_ptr rfl 24)
  have hdst : Memcpy.dst st1.data = outA m b := (hm1.regs .rdi _ y0di).trans hA.rbx
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 1312 := (hm1.regs .rsi _ y0si).trans (eval_ptr rfl 1312)
  have hlen : Memcpy.len st1.data = 192 := by
    show (st1.data.regs.get64 .rdx).toNat = 192
    rw [hm1.regs .rdx _ y0dx]
    rfl
  have hOM : Mapped m.dmem (outA m (sOf m)) (192 * (eOf m - sOf m)) := hP.outMap
  have hON : NoWrap (outA m (sOf m)) (192 * (eOf m - sOf m)) := hP.outNw
  have hOZ : Apart (Z m) 8200 (outA m (sOf m)) (192 * (eOf m - sOf m)) := hpre.zOut
  have u0 := hON
  unfold NoWrap at u0
  unfold Apart at hOZ
  have hge := hD.ge
  have hlt := hD.lt
  have eb : (outA m b).toNat = (outA m (sOf m)).toNat + 192 * (b - sOf m) :=
    outW_nat hP hge hlt (o := 0) (by decide)
  have hbnd : 192 * (b - sOf m) + 192 ≤ 192 * (eOf m - sOf m) := by
    have : b - sOf m + 1 ≤ eOf m - sOf m := by omega
    omega
  have hmO : Mapped st1.data.dmem (outA m b) 192 ∧ NoWrap (outA m b) 192 :=
    part_ok hOM hON hk1 (by omega) (by omega)
  have hz := zone_nat hP hsp1
  have e1312 := g_add hP (o := 1312) (by decide)
  have hpm : Memcpy.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hP hk1 hsp1
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hcf1.df.trans hP.df⟩
    · rw [hdst, hlen]; exact hmO.1
    · rw [hdst, hlen]; exact hmO.2
    · rw [hsrc, hlen]; exact (mapG hP hk1 (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hP hk1 (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [eb, e1312]; omega
    · rw [hdst, hlen]; unfold Apart; rw [eb, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e1312, hz]; omega
    · rw [hsp1, g_add hP (by decide)]; omega
  have hXn : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      ((outA m b).toNat ≤ p.toNat ∧ p.toNat < (outA m b).toNat + 192) ∨
        ((G m).toNat - 16 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24) := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by omega)] at hp
      exact .inl hp
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.step hcf1 hpc1 hmc hpm (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj h => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have := hXn _ h
    have := svWs_in hP p hp j hj
    omega
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hnew : ∀ t < 3, ∀ c < 4, ∀ w < 2,
      word st2.data.dmem (outB m + BitVec.ofNat 64 (192 * b + 64 * t + 16 * c + 8 * w)) = blkMsg m b t c w := by
    intro t ht c hc w hw
    rw [show 192 * b + 64 * t + 16 * c + 8 * w = 192 * b + (64 * t + 16 * c + 8 * w) by omega, ← offG,
      show outB m + BitVec.ofNat 64 (192 * b) = outA m b from rfl,
      word_of_bytesOf hcopy (mapG hP hk1 (o := 1312) (n := 192) (by decide)).1 (hmO.1.of_kept hsv2.2.1)
        (o := 64 * t + 16 * c + 8 * w) (by omega), offG,
      show 1312 + (64 * t + 16 * c + 8 * w) = 1312 + 64 * t + 16 * c + 8 * w by omega]
    show fwd m st1.data.dmem _ = _
    rw [walk_avoid hm1 hwf y0ww rfl (lo := 32) (hi := 2368) (by decide) (by omega) (by omega) (by decide)]
    exact hA.scr t ht c hc w hw
  obtain ⟨hdone, hfr⟩ := blk_step hpre hD1 hf2 (fun p h => by
    rcases hXn p h with h | h
    · exact .inl ((inRange_iff (by omega)).mpr h)
    · exact .inr ((inRange_iff (by omega)).mpr (by omega))) hnew
  refine ⟨hpc2, (hcs2 .r14 rfl).trans ((keep_reg hm1 y0kp .r14 (by simp)).trans hA.r14),
    (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ y015).trans (eval_ptr rfl 1312)), hge, hlt, hfr, hdone,
    ⟨by rw [rsp_back hsp1 hsp2], (hcs2 .rbp rfl).trans ((keep_reg hm1 y0kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_keep hP hC1 hf2 fun p h => ?_⟩⟩
  have := hXn p h
  omega

/-- **The next block's head, or the exit.** -/
theorem c3Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState)
    (hA : At387 k m b st) : Eventually (step1 Host.exe) (fun st' => At22 k m (b + 1) st' ∨ EX k m st') st := by
  have hP := hpre.toPre
  have hB := hA.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SY st.data := matchSY hP hB hA.r15 _ _
  have hlt := hA.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have e128 : (Sym.load 0 128 8).eval E = BitVec.ofNat 64 (eOf m) :=
    (ldG rfl hmG (by decide)).trans (hB.cst.c128.trans (toN _))
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.load 0 128 8))).eval E = c →
      (c = true ↔ b + 1 ≠ eOf m) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) ((Sym.load 0 128 8).eval E)) = true ↔ _
    rw [hA.r14, e128, eqN, lt64 (n := b + 1) (by omega), lt64 he]
    simp
  ok_split wW_ok with w0kp w0ax w0sp w015 w0mem w0rg
  have hcf : ∀ st' : MachineState, Match E wW.S0 st'.data → st'.data.dmem = st.data.dmem →
      CallFrame m (SA m) (svWs m) st'.data := fun st' hm' hd =>
    ⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hB.cf.kept⟩
  refine walk_then hp wW hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf w0mem
    refine ⟨hpc', (hm'.regs .rax _ w0ax).trans hA.r14,
      ⟨by have := hA.ge; omega, by omega, by rw [hd]; exact hA.frame, by rw [hd]; exact hA.done⟩,
      ⟨(hm'.regs .rsp _ w0sp).trans (eval_ptr rfl 32), (keep_reg hm' w0kp .rbp (by simp)).trans hB.rbp,
        hcf st' hm' hd, by rw [hd]; exact hB.cst⟩⟩
  · have hn : b + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf w0mem
    exact ⟨hpc', (keep_reg hm' w0kp .rbp (by simp)).trans hB.rbp, hcf st' hm' hd,
      by rw [hd, ← hn]; exact hA.frame, by rw [hd, ← hn]; exact hA.done⟩

end

end

end X86.Pilot.NC13Steps3b
