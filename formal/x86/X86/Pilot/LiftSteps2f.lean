module

public import X86.Pilot.LiftSteps2e
import all X86.Pilot.LiftWalks
public meta import X86.Code.F.New_call_31
public meta import X86.Sym

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the copy-out, the next block, the exit

`out` to the scratch at 1760 (`f1Step`: `wF1`, `memcpy`), the scratch to `output[h]` (`f2Step`: `wF2`, `memcpy`;
the blocks stored and the frame grow by block `h`, `blk_step`), the next block or the exit (`f3Step`: `wF3`), the
pops and the return (`exitStep`: `wX`).
-/

namespace X86.Pilot.LiftSteps2f

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

theorem shl10N (c : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (1024 * c) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 10) = 10 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- The pops of the exit: the saves at `SA`. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

theorem wX_pops : popsOk wX.S0 0 pops = true := by decide +kernel

section
variable [Host]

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
  exact part_ok (fxK hpre).1 (fxK hpre).2 hk (by omega) (by omega)

/-- Block `h`'s address as a number. -/
theorem outV_h {m : MachineData} (hpre : Pre m) {h : Nat} (h1 : sOf m ≤ h) (h2 : h < eOf m) :
    (outV m h).toNat = (outV m (sOf m)).toNat + 1024 * (h - sOf m) := by
  have e := outV_nat hpre h1 h2 (o := 0) (by decide)
  rwa [BitVec.add_zero] at e

/-- **Block `h` stored**: the blocks stored and the frame grow by one block. -/
theorem blk_step {m : MachineData} (hpre : Pre m) {h : Nat} (hge : sOf m ≤ h) (hlt : h < eOf m) {d d' : DataMem}
    (hP : Prog m d h) (hfr : SameOutside m.dmem d (Fr m h)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → InRange (outV m h) 1024 p ∨ InRange (T m) 2912 p)
    (hnew : ∀ x < 64, ∀ w < 2, word d' (outV m h + BitVec.ofNat 64 (16 * x + 8 * w)) = liftW m h x w) :
    Prog m d' (h + 1) ∧ SameOutside m.dmem d' (Fr m (h + 1)) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have kO := (sep hpre).kO
  have u0 := (fxO hpre).2
  unfold Apart at kO
  unfold NoWrap at u0
  have eh := outV_h hpre hge hlt
  have hb : 1024 * (h - sOf m) + 1024 ≤ 1024 * (eOf m - sOf m) := by
    have : h - sOf m + 1 ≤ eOf m - sOf m := by omega
    omega
  refine ⟨fun h' g1' g2' x hx w hw => ?_, (hfr.trans hf).mono fun p hp => ?_⟩
  · by_cases hh : h' < h
    · have e := outV_nat hpre g1' (by omega) (o := 16 * x + 8 * w) (by omega)
      have : 1024 * (h' - sOf m) + 1024 ≤ 1024 * (h - sOf m) := by
        have : h' - sOf m + 1 ≤ h - sOf m := by omega
        omega
      rw [keepW hf (by rw [e]; omega) fun p hp => by
        rcases hX p hp with hp | hp
        · rw [inRange_iff (by omega), eh] at hp
          rw [e]
          omega
        · rw [inRange_iff (by omega)] at hp
          rw [e]
          omega]
      exact hP h' g1' hh x hx w hw
    · rw [show h' = h by omega]
      exact hnew x hx w hw
  · have hgrow : InRange (outV m (sOf m)) (1024 * (h - sOf m)) p ∨ InRange (outV m h) 1024 p →
        InRange (outV m (sOf m)) (1024 * (h + 1 - sOf m)) p := by
      have : 1024 * (h + 1 - sOf m) = 1024 * (h - sOf m) + 1024 := by omega
      rw [inRange_iff (by omega), inRange_iff (by omega), inRange_iff (by omega), eh, this]
      omega
    rcases hp with (hp | hp) | hp
    · exact .inl (hgrow (.inl hp))
    · exact .inr hp
    · rcases hX p hp with hp | hp
      · exact .inl (hgrow (.inr hp))
      · exact .inr hp

/-- **The first copy**: `out` to the scratch at 1760. -/
theorem f1Step {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState) (hE : AtE k m h st) :
    Eventually (step1 Host.exe) (AtC1 k m h) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hE.base
  have hb := hE.blk
  have hk := hB.cf.kept
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 327)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  ok_split wF1_0 with s0sp s0di s0si s0dx s0bx s012 s014 s015 s0kp s0ret s0ww s0rg
  refine walk_then hp wF1 hwf (by walk_ret) hE.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf s0ww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun p h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24)
  have hkm := hk.trans hk1
  have hdst : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rdi _ s0di).trans (eval_ptr rfl 1760)
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 736 := (hm1.regs .rsi _ s0si).trans (eval_ptr rfl 736)
  have hlen : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx _ s0dx]
    rfl
  have hz := zone_nat hpre hsp1
  have e1760 := g_add hpre (o := 1760) (by decide)
  have e736 := g_add hpre (o := 736) (by decide)
  have hP : Memcpy.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hpre hkm hsp1
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩
    · rw [hdst, hlen]; exact (mapG hpre hkm (by decide)).1
    · rw [hdst, hlen]; exact (mapG hpre hkm (by decide)).2
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [e1760, e736]; omega
    · rw [hdst, hlen]; unfold Apart; rw [e1760, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e736, hz]; omega
    · rw [hsp1, g_add hpre (by decide)]; omega
  have hX : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      LW m p := by
    intro p hp
    unfold LW
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by rw [e1760]; omega), e1760] at hp
      omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.step hcf1 hpc1 hmc hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun p hp j hj h => svWs_out hpre p hp j hj (hX _ h)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hkm2 := hkm.trans hsv2.2.1
  refine ⟨hpc2, fun x hx w hw => ?_, ?_, ?_, ?_, ?_, blk_keep hpre hb1 hf2 fun p h => lw_T hpre (hX p h),
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s0kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_keep hpre (cst_keep hpre hB.cst hf1 fun p h => h) hf2 hX⟩⟩
  · unfold fwd
    rw [show 1760 + 16 * x + 8 * w = 1760 + (16 * x + 8 * w) by omega, ← offA,
      word_of_bytesOf hcopy (mapG hpre hkm (o := 736) (n := 1024) (by decide)).1
        (mapG hpre hkm2 (o := 1760) (n := 1024) (by decide)).1 (o := 16 * x + 8 * w) (by omega), offA]
    show fwd m st1.data.dmem _ = _
    rw [walk_avoid hm1 hwf s0ww rfl (lo := 32) (hi := 2816) (o := 736 + (16 * x + 8 * w)) (by decide) (by omega)
      (by omega) (by decide), show 736 + (16 * x + 8 * w) = 736 + 16 * x + 8 * w by omega]
    exact hE.out x hx w hw
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ s0bx]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hE.r14, addN]
  · exact (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ s012).trans (eval_ptr rfl 1760))
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ s014]
    show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 10)) = _
    rw [ldG rfl hmG (by decide), hB.cst.c96, hE.r14, shl10N]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · exact (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ s015).trans (eval_ptr rfl 736))

/-- **The second copy**: the scratch to `output[h]`; blocks `s..h + 1` stored. -/
theorem f2Step {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState) (hC : AtC1 k m h st) :
    Eventually (step1 Host.exe) (AtC2 k m h) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hC.base
  have hb := hC.blk
  have hk := hB.cf.kept
  have kO := (sep hpre).kO
  have u0 := (fxO hpre).2
  unfold Apart at kO
  unfold NoWrap at u0
  have eh := outV_h hpre hb.ge hb.lt
  have hbnd : 1024 * (h - sOf m) + 1024 ≤ 1024 * (eOf m - sOf m) := by
    have : h - sOf m + 1 ≤ eOf m - sOf m := by have := hb.lt; have := hb.ge; omega
    omega
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 331)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  ok_split wF2_0 with s0sp s0di s0si s0dx s0kp s0ret s0ww s0rg
  refine walk_then hp wF2 hwf (by walk_ret) hC.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf s0ww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun p h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24)
  have hkm := hk.trans hk1
  have hdst : Memcpy.dst st1.data = outV m h := (hm1.regs .rdi _ s0di).trans hC.r14
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rsi _ s0si).trans hC.r12
  have hlen : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx _ s0dx]
    rfl
  have hz := zone_nat hpre hsp1
  have e1760 := g_add hpre (o := 1760) (by decide)
  have hmO : Mapped st1.data.dmem (outV m h) 1024 ∧ NoWrap (outV m h) 1024 :=
    part_ok (fxO hpre).1 (fxO hpre).2 hkm (by omega) (by omega)
  have hP : Memcpy.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hpre hkm hsp1
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩
    · rw [hdst, hlen]; exact hmO.1
    · rw [hdst, hlen]; exact hmO.2
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hpre hkm (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [eh, e1760]; omega
    · rw [hdst, hlen]; unfold Apart; rw [eh, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e1760, hz]; omega
    · rw [hsp1, g_add hpre (by decide)]; omega
  have hX : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      InRange (outV m h) 1024 p ∨ InRange (T m) 2912 p := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen] at hp
      exact .inl hp
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      exact .inr ((inRange_iff (by omega)).mpr (by omega))
  have hsvX : ∀ p ∈ svWs m, ∀ j < 8, ¬(InRange (Memcpy.dst st1.data) (Memcpy.len st1.data)
      (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange (Memcpy.zone st1.data) 40 (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := by
    intro p hp j hj hin
    have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ea : (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (LiftModel.SA m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hin with h1 | h1
    · rw [hdst, hlen, inRange_iff (by omega), ea, eh] at h1
      omega
    · rw [inRange_iff (by rw [hz]; omega), ea, hz] at h1
      omega
  refine CallFrame.step hcf1 hpc1 hmc hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hsvX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hkm2 := hkm.trans hsv2.2.1
  have hnew : ∀ x < 64, ∀ w < 2, word st2.data.dmem (outV m h + BitVec.ofNat 64 (16 * x + 8 * w)) = liftW m h x w := by
    intro x hx w hw
    rw [word_of_bytesOf hcopy (mapG hpre hkm (o := 1760) (n := 1024) (by decide)).1
      (hmO.1.of_kept hsv2.2.1) (o := 16 * x + 8 * w) (by omega), offA]
    show fwd m st1.data.dmem _ = _
    rw [walk_avoid hm1 hwf s0ww rfl (lo := 32) (hi := 2816) (o := 1760 + (16 * x + 8 * w)) (by decide) (by omega)
      (by omega) (by decide), show 1760 + (16 * x + 8 * w) = 1760 + 16 * x + 8 * w by omega]
    exact hC.scr x hx w hw
  obtain ⟨hdone, hfr⟩ := blk_step hpre hb.ge hb.lt hb1.done hb1.frame hf2 hX hnew
  have hcst : Cst m st2.data.dmem := by
    have hc := cst_keep hpre hB.cst hf1 fun p h => h
    have hc1 : ∀ o, (o = 48 ∨ o = 72 ∨ o = 96 ∨ o = 104 ∨ o = 128 ∨ o = 136) →
        fwd m st2.data.dmem o = fwd m st1.data.dmem o := by
      intro o ho
      have e := g_add hpre (o := o) (by omega)
      unfold fwd
      refine keepW hf2 (by rw [e]; omega) fun p hp => ?_
      rw [e]
      rcases hp with hp | hp
      · rw [hdst, hlen, inRange_iff (by omega), eh] at hp
        omega
      · rw [inRange_iff (by rw [hz]; omega), hz] at hp
        omega
    exact ⟨(hc1 48 (by simp)).trans hc.c48, (hc1 72 (by simp)).trans hc.c72, (hc1 96 (by simp)).trans hc.c96,
      (hc1 104 (by simp)).trans hc.c104, (hc1 128 (by simp)).trans hc.c128, (hc1 136 (by simp)).trans hc.c136⟩
  exact ⟨hpc2, hb.ge, hb.lt, (hcs2 .rbx rfl).trans ((kp_reg hm1 s0kp .rbx (by simp)).trans hC.rbx),
    (hcs2 .r15 rfl).trans ((kp_reg hm1 s0kp .r15 (by simp)).trans hC.r15), hfr, hdone,
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s0kp .rbp (by simp)).trans hB.rbp), hcf2, hcst⟩⟩

/-- **The next block or the exit.** -/
theorem f3Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState)
    (hC : AtC2 k m h st) : Eventually (step1 Host.exe) (fun st' => AtH k m (h + 1) st' ∨ EX k m st') st := by
  have hB := hC.base
  have hk := hB.cf.kept
  have heB := hpre.eB
  have hlt := hC.lt
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  have e104 : (Sym.load 0 104 8).eval E = BitVec.ofNat 64 (eOf m) :=
    (ldG rfl hmG (by decide)).trans (hB.cst.c104.trans (toN _))
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 104 8))).eval E = c →
      (c = true ↔ h + 1 ≠ eOf m) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) ((Sym.load 0 104 8).eval E)) = true ↔ _
    rw [hC.rbx, e104, eqN (a := h + 1) (b := eOf m) (by omega) (by omega)]
    simp
  ok_split wF3_0 with s0sp s0si s0kp s0mem s0rg
  refine walk_then hp wF3 hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (hm'.regs .rsi _ s0si).trans hC.rbx, (kp_reg hm' s0kp .r15 (by simp)).trans hC.r15,
      ⟨by have := hC.ge; omega, by omega, by rw [hd]; exact hC.frame, by rw [hd]; exact hC.done⟩,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
  · have hn : h + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    have hb' := base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp))
      hm'.df
    exact ⟨hpc', hb'.rsp, hb'.rbp, hb'.cf, by rw [hd, ← hn]; exact hC.frame, by rw [hd, ← hn]; exact hC.done⟩

/-- **The exit**: the saves popped, the return. -/
theorem exitStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hcf := hX.cf
  have hmS : Mapped st.data.dmem (LiftModel.SA m) 56 :=
    (part_ok (fxK hpre).1 (fxK hpre).2 hcf.kept (by omega) (by omega)).1
  let E := Env.ofMachine st.data [(LiftModel.SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (LiftModel.SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with s0bx s012 s013 s014 s015 s0bp s0sp s0mem
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
  have hw : ∀ p ∈ svWs m, word st.data.dmem (LiftModel.SA m + BitVec.ofNat 64 p.1) = p.2 := hcf.words
  refine ⟨exit_ret (sz := 56) (o := 48) rfl hmS (by decide) (hw (48, word m.dmem (rspOf m)) (by simp [svWs])) hpc',
    exit_rsp hm' rfl s0sp (by rw [← sa48 m, BitVec.add_assoc]; rfl),
    fun h' h1 h2 x hx w hw' => ?_, hd ▸ hX.frame.mono fun p h => h,
    exit_saved hm' rfl hmS wX_pops (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf.kept,
    hm'.df.trans hcf.df⟩
  · rw [hd]
    exact hX.done h' h1 h2 x hx w hw'
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (0, m.regs.get64 .rbx) (by simp [svWs])⟩
    · exact ⟨by decide, hw (8, m.regs.get64 .r12) (by simp [svWs])⟩
    · exact ⟨by decide, hw (16, m.regs.get64 .r13) (by simp [svWs])⟩
    · exact ⟨by decide, hw (24, m.regs.get64 .r14) (by simp [svWs])⟩
    · exact ⟨by decide, hw (32, m.regs.get64 .r15) (by simp [svWs])⟩
    · exact ⟨by decide, hw (40, m.regs.get64 .rbp) (by simp [svWs])⟩

end

end

end X86.Pilot.LiftSteps2f
