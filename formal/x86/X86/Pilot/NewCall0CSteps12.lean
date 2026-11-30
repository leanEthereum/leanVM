module

public import X86.Pilot.NewCall0CSs
public import X86.Pilot.NewCall0CHb
public import X86.Pilot.NewCall0CSteps
import all X86.Pilot.NewCall0CW1323
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the root's calls (1323, 1553, 1560)

`s1323`: `skip_scalars(2)` failed, to the heights' free with the replay failed; else `grind_check(15)`. `s1553`:
`grind_check` failed, to the heights' free; else `skip_samples(stack_log)`. `s1560`: `next_scalar`, its tag at frame
592. Each failure fails the replay's prefix (`rp1` to `rp4`), so the replay.
-/

namespace X86.Pilot.NewCall0CSteps12

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1323 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit

@[expose] public section

/-- **`next_scalar`'s model**: the scalar absorbed when the stream holds one. -/
theorem ns_eq (z : RVKc.Strm) (x : WS) :
    ns z x = if x.2.1 < z.L then some (Model.Sponge.absorb x.1 (RVKc.c0 z x.2.1) (RVKc.c1 z x.2.1) 1, x.2.1 + 1, x.2.2)
      else none := by
  by_cases h : x.2.1 < z.L <;> simp [ns, RV2.lift, RVKc.nextScalar, opt, h]

theorem inLim1 {m : MachineData} {q : BitVec 64} (h : InLim m [(0, 8, 16)] q) :
    (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 := by
  obtain ⟨p, hp, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact ⟨h1, h2⟩

theorem eqM {x : BitVec 64} (h : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 18446744073709551615) = true) :
    x = BitVec.ofNat 64 18446744073709551615 := by
  simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h

theorem neM {x : BitVec 64} (h : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 18446744073709551615) = false) :
    x ≠ BitVec.ofNat 64 18446744073709551615 := by
  simpa only [CmpOp.apply, low_W64, beq_eq_false_iff_ne] using h

variable [AllocModel] [XHost]

/-- The frame's environment and a start state over it. -/
theorem m0 {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hB : CB m i d0 st)
    (h13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247)
    (h14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      ((init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h13.trans (eval_ptr rfl 1247).symm, h14.trans (eval_ptr rfl 1232).symm,
      hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- **To the heights' free** with the same memory, the prefix failed. -/
theorem x1615_of {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {st st1 : MachineState}
    (hs : HB m i d0 st) (hB : CB m i d0 st) (hpc : st1.pc = Host.addrOf (k + 1615))
    (he : st1.data.dmem = st.data.dmem) (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = SP m)
    (h13 : st1.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247)
    (hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hdi : st1.data.regs.get64 .rdi = word st.data.dmem (R m + BitVec.ofNat 64 32)) (hn : rp4 m i = none) :
    X1615 k m i d0 st1 :=
  ⟨hpc, cb_dmem hB he hdf hsp, h13, hbp.trans hs.rbp,
    chRes_none (rpl_rp4 hs.l8 hs.hi0 hs.rt hs.pw hs.lm hs.ck hs.lb hs.sl hn), by rw [he, hbx]; exact hs.blk,
    by rw [he, hdi]; exact hs.hb, by rw [hbx, hdi]; exact hs.ap⟩

/-- **Back from `skip_scalars(2)`** (1323 to 1553 or 1615). -/
theorem s1323 {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label X86.Code.F.Grind_check.sym) GrindCheck.PreImg RVGrind.Post2) : S1323 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1553)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1323c st.data := m0 hpre hX.cb hX.r13 hX.r14 _
  ok_split w1323c_ok with kp0 di0 sp0 r130 r140 ra0 ww0 rg0 si0 kp1 di1 sp1 r131 r141 mem1 rg1
  walk_open hp w1323c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `Ok`: `grind_check(15)`
    have h := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615) = true at h
    have hax := eqM h
    obtain ⟨y1, hy1⟩ : ∃ y, rp1 m i = some y := by
      cases e : rp1 m i with
      | none => exact absurd ((hX.er e).symm.trans hax) (by decide)
      | some y => exact ⟨y, rfl⟩
    have hT := (hX.ok y1 hy1).2
    have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    refine gr_call hgr hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
      ((reg_of hm1 si0).trans rfl) (by decide) hpc1
      fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hok her => .done _ (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
        (hcs .r14 rfl).trans ((reg_of hm1 r140).trans (eval_ptr rfl 1232)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp),
        fun y hy => ?_, fun hn => ?_, hX.hs.keep hpre hX.cb hf2
          (fun q hq => hq.elim (fun h => .inl (by have := inLim1 h; omega)) skW_hb) hk2 hlv2
          ((hcs .rbx rfl).trans (reg_all hm1 kp0 (q := .rbx) (by simp)))
          ((hcs .rbp rfl).trans (reg_all hm1 kp0 (q := .rbp) (by simp)))
          ((hcs .r12 rfl).trans (reg_all hm1 kp0 (q := .r12) (by simp)))⟩)
    · rw [rp2, hy1, Option.bind_some] at hy
      exact ⟨(hok y hy).1, (hok y hy).2.1⟩
    · rw [rp2, hy1, Option.bind_some] at hn
      exact her hn
  · -- an error: the heights' free
    have h := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615) = false at h
    have hax := neM h
    have hn : rp1 m i = none := by
      cases e : rp1 m i with
      | none => rfl
      | some y => exact absurd (hX.ok y e).1 hax
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    exact .done _ (.inr (x1615_of hX.hs hX.cb hpc1 he hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16))
      ((reg_of hm1 r131).trans (eval_ptr rfl 1247)) (reg_all hm1 kp1 (q := .rbp) (by simp))
      (reg_all hm1 kp1 (q := .rbx) (by simp)) ((reg_of hm1 di1).trans (load_eq (r := 0) rfl
        (mapR hpre hX.cb.cf.kept).1 (by decide))) (rp4_none (rp3_none (rp2_none hn)))))

/-- **Back from `grind_check(15)`** (1553 to 1615 or 1560). -/
theorem s1553 {k : Nat} (hp : Placed code k)
    (hss : Spec (Labels.label X86.Code.F.Skip_samples.sym) SkipSamples.PreImg RVSkipS.Post2) : S1553 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1560)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1553c st.data := m0 hpre hX.cb hX.r13 hX.r14 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  ok_split w1553c_ok with kp0 di0 sp0 r130 r140 mem0 rg0 si0 kp1 di1 sp1 r131 r141 ra1 ww1 rg1 si1
  walk_open hp w1553c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- an error: the heights' free
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    have hax := neM (by simpa only [Bool.not_eq_true'] using h)
    have hn : rp2 m i = none := by
      cases e : rp2 m i with
      | none => rfl
      | some y => exact absurd (hX.ok y e).1 hax
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    exact .done _ (.inl (x1615_of hX.hs hX.cb hpc1 he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbp) (by simp))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) ((reg_of hm1 di0).trans (load_eq (r := 0) rfl hmR (by decide)))
      (rp4_none (rp3_none hn))))
  · -- `Ok`: `skip_samples(stack_log)`
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    have hax := eqM (by simpa only [Bool.not_eq_false'] using h)
    obtain ⟨y2, hy2⟩ : ∃ y, rp2 m i = some y := by
      cases e : rp2 m i with
      | none => exact absurd hax (hX.er e)
      | some y => exact ⟨y, rfl⟩
    have hT := (hX.ok y2 hy2).2
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsl := hX.hs.sl
    have hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (slOf m i) :=
      (reg_of hm1 si1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hX.hs.w48)
    refine ss_call hss hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 1232)) hsi
      (by unfold slOf; omega) (by unfold slOf; omega) hpc1
      fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hT2 => .done _ (.inr ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .r14 rfl).trans ((reg_of hm1 r141).trans (eval_ptr rfl 1232)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        ⟨_, by rw [rp3, hy2]; rfl, hT2⟩, hX.hs.keep hpre hX.cb hf2
          (fun q hq => hq.elim (fun h => .inl (by have := inLim1 h; omega)) skW_hb) hk2 hlv2
          ((hcs .rbx rfl).trans (reg_all hm1 kp1 (q := .rbx) (by simp)))
          ((hcs .rbp rfl).trans (reg_all hm1 kp1 (q := .rbp) (by simp)))
          ((hcs .r12 rfl).trans (reg_all hm1 kp1 (q := .r12) (by simp)))⟩)

/-- **Back from `skip_samples`** (1560 to 1563): `next_scalar`. -/
theorem s1560 {k : Nat} (hp : Placed code k)
    (hns : Spec (Labels.label X86.Code.F.Next_scalar.sym) NextScalar.PreImg NextScalar.Post) : S1560 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1563)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1560c st.data := m0 hpre hX.cb hX.r13 hX.r14 _
  obtain ⟨y3, hy3, hT⟩ := hX.y3
  ok_split w1560c_ok with kp0 di0 sp0 r130 r140 ra0 ww0 rg0 si0
  walk_open hp w1560c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  refine ns_call hns hpre hc h0 hX.cb hT hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    ((reg_of hm1 si0).trans (eval_ptr rfl 1232)) ((reg_of hm1 di0).trans (eval_ptr rfl 592)) hpc1
    fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 hok her => .done _ ⟨hpc2, hB2,
      (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
      (hcs .r14 rfl).trans ((reg_of hm1 r140).trans (eval_ptr rfl 1232)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp), fun y hy => ?_, fun hn => ?_,
      hX.hs.keep hpre hX.cb hf2 (fun q hq => nsW_hb hq) hk2 hlv2
        ((hcs .rbx rfl).trans (reg_all hm1 kp0 (q := .rbx) (by simp)))
        ((hcs .rbp rfl).trans (reg_all hm1 kp0 (q := .rbp) (by simp)))
        ((hcs .r12 rfl).trans (reg_all hm1 kp0 (q := .r12) (by simp)))⟩
  · rw [rp4, hy3, Option.bind_some, ns_eq] at hy
    split at hy
    · rename_i hlt
      cases hy
      obtain ⟨h0w, -, -, hT2⟩ := hok hlt
      exact ⟨h0w, hT2⟩
    · cases hy
  · rw [rp4, hy3, Option.bind_some, ns_eq] at hn
    split at hn
    · cases hn
    · rename_i hle
      exact her (by omega)

end

end X86.Pilot.NewCall0CSteps12
