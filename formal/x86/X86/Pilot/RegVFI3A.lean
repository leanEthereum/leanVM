module

public import X86.Pilot.RegVFI3Kit

/-!
# `Vec<Coord>::from_iter` over `&[C]` with the registry kept: the allocation and the call

`allocStepV` and `callStepV` (by `coord`'s `PostV`), with `LvKeep` (`HeadV`, `AtCV`).
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

theorem allocStepV {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    (hn : nOf m ≠ 0) {st1 : MachineState} (hm1 : Match (EE m (Host.addrOf (k + 34)).toBitVec) wE.S2 st1.data)
    (hpc1 : Stop.Ok (EE m (Host.addrOf (k + 34)).toBitVec) k st1 (.call allocL 34)) :
    Eventually (stepX) (fun st => ∃ pb, HeadV k m pb 0 st) st1 := by
  have hs1 := hpre.stk
  obtain ⟨hW, hR⟩ := hs1.nat
  obtain ⟨g1, g2, g3⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have hn32 := hpre.n32
  have w0 := hs1.wNw
  have b0 := base_nw (self := ‹AllocModel›)
  have gk := hpre.kG
  unfold NoWrap at w0 b0
  unfold Apart at gk
  have hwf := ee_wf hpre (Kept.refl _) (Host.addrOf (k + 34)).toBitVec
  have hkm := kmap hpre (Kept.refl _)
  have hx := lenS_ee hpre (Host.addrOf (k + 34)).toBitVec
  ok_split wE_ok with s0sp s0cs s00 s08 s016 s0ww s0r hdi1 hsi1 hbx1 h131 h141 hbp1 h151 hsp1 hpu1 hww1 hr1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (B m) (ws m) st1.data := cf_entry hpre hm1 hpu1 hr1
  have hsp1' : rspOf st1.data = R 128 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 128 m) 128) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 136) (lo := 0) (hi := 128) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hdi : (reg st1.data .rdi).toNat = 32 * nOf m := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1, s32_eval hx, BitVec.toNat_ofNat]
    omega
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]; rfl
  have hpre1 := rustAllocPre hs1 hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EE m (Host.addrOf (k + 34)).toBitVec) (k := k) (i := 34) hpc1 hra hpre1
    fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs1 hsp1' hk1 hf1 hq2
  rw [hdi] at hF hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 80 ≤ p.1 ∧ p.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hkm _ (by omega)) hx
    · revert hx; range_omega
    · revert hx; range_omega
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1']; rfl)
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have hbx2 : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans (ptr0 rfl))
  have h132 : reg st2.data .r13 = BitVec.ofNat 64 (nOf m) :=
    (hreg .r13 rfl).trans ((hm1.regs .r13 _ h131).trans (nS_eval hx))
  have h142 : reg st2.data .r14 = qOf m := (hreg .r14 rfl).trans ((hm1.regs .r14 _ h141).trans
    ((ld1 hpre (Kept.refl _) (by decide)).trans (by rw [add_ofNat_zero]; rfl)))
  have hbp2 : reg st2.data .rbp = eOf m := (hreg .rbp rfl).trans ((hm1.regs .rbp _ hbp1).trans
    (ld1 hpre (Kept.refl _) (by decide)))
  have h152 : reg st2.data .r15 = itOf m := (hreg .r15 rfl).trans ((hm1.regs .r15 _ h151).trans (ptr0 rfl))
  have hwfA := ee_wf hpre hk2 0
  let EA := Env.ofMachine st2.data [(B m, 136), (itOf m, 24), (outOf m, 24)] (fun _ => 0) 0
  have hmA : Match EA SA st2.data := by
    have h0 : Match EA (init [136, 24, 24] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show reg st2.data .r15 = EA.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := itOf m) (n := 24) rfl, h152, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
    · show reg st2.data .rbx = EA.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := outOf m) (n := 24) rfl, hbx2, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
  ok_split wA_ok with a12 abp abx a15 asp akp aw16 aw24 aw32 aww ar
  have hcp2 : word st2.data.dmem (itOf m + BitVec.ofNat 64 16) = cpOf m := by
    have gi := hpre.iF
    have gg := hpre.iG
    refine hfr.word fun i hi h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h | h
    · exact RustAlloc.not_fresh hF (hpre.iMap _ (by omega)) h
    · exact not_inRange_of_apart gg hpre.iNw base_nw (by omega) h
    · exact not_inRange_of_apart gi hpre.iNw hpre.kNw (by omega) ((inW hpre h).mono (by omega))
  refine walk_then hp wA hwfA (by walk_ret) hpc2 hmA ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self,
      beq_iff_eq] at h
    exact hp0 h
  · exfalso
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at h
    have he : qOf m = eOf m := h142.symm.trans (h.trans hbp2)
    have := len24 hpre.d24
    rw [he, BitVec.sub_self] at this
    simp only [BitVec.toNat_zero] at this
    omega
  have hk3 := hm3.kept hwfA
  have hW3 : ∀ o, o + 8 ≤ 136 →
      word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S2.mem 0 o 8).eval EA :=
    fun o ho => hm3.word hwfA (r := 0) (sz := 136) (by rw [ar]; rfl) rfl ho
  have hfA : SameOutside st2.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 16) 32) :=
    hm3.sameOutside_range hwfA aww (r := 0) (sz := 136) (lo := 16) (hi := 48) rfl (by unfold NoWrap; omega)
      (by decide)
  refine ⟨?_, ?_⟩
  rotate_left
  · have hL2 : LvKeep m st2.data.dmem := fun q hq => hadd.2 q fun e => by
      have h0 := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
    exact hL2.walk hfA fun a h => nbB hpre h (by decide) (by decide)
  refine ⟨hpc3, by omega, (hm3.regs .r12 _ a12).trans (by rw [Nat.mul_zero, add_ofNat_zero]; rfl),
    (hm3.regs .rbp _ abp).trans rfl,
    (reg_all hm3 akp (q := .r14) (by simp)).trans (h142.trans (by rw [Nat.mul_zero, add_ofNat_zero])),
    (reg_all hm3 akp (q := .r13) (by simp)).trans h132,
    (hm3.regs .rbx _ abx).trans ((ld1 hpre hk2 (by decide)).trans hcp2),
    (hm3.regs .r15 _ a15).trans (eval_ptr rfl 48), (hm3.regs .rsp _ asp).trans (eval_ptr rfl 8),
    hcf2.walk hm3 hwfA aww (r := 0) (sz := 136) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    by rw [hW3 16 (by decide), aw16]; exact hbx2, by rw [hW3 24 (by decide), aw24]; exact h132,
    by rw [hW3 32 (by decide), aw32]; rfl, hF.1,
    fun i hi => ⟨hF.2.1 i hi, not_inRange_of_apart hF.2.2.2 hF.1 base_nw hi⟩, hF.2.2.1.of_kept hk3,
    fun i _ hi => absurd hi (Nat.not_lt_zero _), (hfr.trans hfA).mono fun a h => ?_⟩
  rcases h with (h | h | h) | h
  · exact .inr (.inr (Coord.fresh_none hF h))
  · exact .inr (.inl h)
  · exact .inl (inW hpre h)
  · exact .inl (inF hpre h (by decide) (by decide))

/-- **The call** of turn `j`. -/
theorem callStepV {k : Nat} (hp : Placed code k) (hco : Spec (Labels.label coordL) Coord.Pre Coord.PostV)
    {m : MachineData} (hpre : Pre m) {pb : BitVec 64} {j : Nat} {st : MachineState} (hH : HeadV k m pb j st) :
    Eventually (stepX) (AtCV k m pb j) st := by
  obtain ⟨⟨hpc, hL⟩, hLv⟩ := hH
  have hk0 := hL.cf.kept
  have hwf := el_wf hpre hk0 (Host.addrOf (k + 58)).toBitVec
  have hm : Match (EL m st (Host.addrOf (k + 58)).toBitVec) SL st.data := by
    have h0 : Match (EL m st (Host.addrOf (k + 58)).toBitVec) (init [136, 8] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hL.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show st.data.regs.get64 .rbx = (EL m st (Host.addrOf (k + 58)).toBitVec).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := cpOf m) (n := 8) rfl, hL.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wL_ok with ldx lsi ldi lsp lcs lww lr
  walk_leaves hp wL hwf hpc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨g1, g2, g3⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have gk := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at gk
  have hlen := hpre.len
  have hj : j < (csOf m).length := by have := hL.lt; omega
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by cf_walk hL.cf hm1 hwf lww
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hk01 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf01 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf lww (r := 0) (sz := 136) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wl m) :=
    (hL.frame.trans hf01).mono fun a h => h.elim id fun h => .inl (inF hpre h (by decide) (by decide))
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ lsp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hdi1 : Coord.outOf st1.data = B m + BitVec.ofNat 64 48 := (hm1.regs .rdi _ ldi).trans hL.r15
  have hsi1 : Coord.pOf st1.data = qOf m + BitVec.ofNat 64 (24 * j) := (hm1.regs .rsi _ lsi).trans hL.r14
  have hdx1 : Coord.baseOf st1.data = baseOf m := by
    refine (hm1.regs .rdx _ ldx).trans ?_
    show (EL m st (Host.addrOf (k + 58)).toBitVec).load 1 0 8 = _
    rw [load_eq (r := 1) rfl (hpre.cMap.of_kept hk0) (by decide), add_ofNat_zero]
    exact base_kept hpre hL.frame
  obtain ⟨hc, hdd, hP⟩ := recPre hpre hj hdi1 hsi1 hsp1 hk1 hfr1 (hm1.df.trans (hL.cf.df.trans hpre.df))
  have hnF1 : Coord.nF st1.data = 112 * Coord.dOf st1.data + stack + 144 := rfl
  have hF1 : (Coord.F st1.data).toNat + Coord.nF st1.data = (B m).toNat := by
    have e := Coord.f_nat hP.kLo
    have := hP.kLo
    rw [hsp1] at e this
    omega
  have hkm1 := kmap hpre hk1
  have hB48 : (B m + BitVec.ofNat 64 48).toNat = (B m).toNat + 48 := toNat_add_ofNat _ _ (by omega)
  have hX : ∀ p ∈ ws m, ∀ i < 8, ¬Coord.Wr st1.data (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi h
    have ho : 80 ≤ p.1 ∧ p.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at h
    have hbi : (B m + BitVec.ofNat 64 (p.1 + i)).toNat = (B m).toNat + (p.1 + i) := toNat_add_ofNat _ _ (by omega)
    unfold Coord.Wr at h
    rcases h with h | h | h | h
    · rw [hdi1, inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · have := hkm1 (p.1 + i) (by omega)
      rw [h] at this
      exact absurd this (by decide)
  refine CallFrame.step (env := EL m st (Host.addrOf (k + 58)).toBitVec)
    hcf1 hpc1 hco hP (X := Coord.Wr st1.data) (fun d' hq => ⟨hq.1.2.1, hq.1.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨⟨hel, hf2, hsv2⟩, hqL⟩ := hq
  rw [hc, hdx1, hdi1] at hel
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hreg : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    (hcs2 r hr).trans (reg_cs hm1 lcs hr)
  have hX2 : ∀ a, Coord.Wr st1.data a → Wl m a := fun a h => by
    unfold Coord.Wr at h
    rcases h with h | h | h | h
    · exact .inl (by rw [hdi1] at h; exact inF hpre h (by decide) (by decide))
    · refine .inl ?_
      rw [inRange_iff (by omega)] at h
      rw [inRange_iff (by omega)]
      omega
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rcases hm' : m.dmem.get? a with _ | x
      · rfl
      · have := hk1 a (by rw [hm']; rfl)
        rw [h] at this
        exact absurd this (by decide)
  have hfr2 : SameOutside m.dmem st2.data.dmem (Wl m) := (hfr1.trans hf2).mono fun a h => h.elim id (hX2 a)
  have hf02 := hf01.trans hf2
  have hXa : ∀ a, Coord.Yf m a → (st.data.dmem.get? a).isSome →
      ¬(InRange (B m + BitVec.ofNat 64 0) (8 - 0) a ∨ Coord.Wr st1.data a) := by
    intro a ha hsa h
    have hn := Coord.not_in_of_none hpre.kMap hpre.kNw ha.1
    rcases h with h | h
    · refine hn ?_
      rw [add_ofNat_zero, inRange_iff (by omega)] at h
      rw [inRange_iff (by omega)]
      omega
    · unfold Coord.Wr at h
      rcases h with h | h | h | h
      · refine hn ?_
        rw [hdi1, inRange_iff (by omega)] at h
        rw [inRange_iff (by omega)]
        omega
      · refine hn ?_
        rw [inRange_iff (by omega)] at h
        rw [inRange_iff (by omega)]
        omega
      · exact ha.2 h
      · have := hk01 a hsa
        rw [h] at this
        exact absurd this (by decide)
  have hw : ∀ o, 8 ≤ o → o + 8 ≤ 48 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf02.word fun i hi h => by
      rw [← add_ofNat_add] at h
      have hbi : (B m + BitVec.ofNat 64 (o + i)).toNat = (B m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
      rcases h with h | h
      · rw [add_ofNat_zero, inRange_iff (by omega)] at h; omega
      · unfold Coord.Wr at h
        rcases h with h | h | h | h
        · rw [hdi1, inRange_iff (by omega)] at h; omega
        · rw [inRange_iff (by omega)] at h; omega
        · rw [inRange_iff (by omega)] at h; omega
        · have := hkm1 (o + i) (by omega)
          rw [h] at this
          exact absurd this (by decide)
  have hfn := hL.fnw
  unfold NoWrap at hfn
  have hdone : ∀ i (h : i < (csOf m).length), i < j → CoordAt st2.data.dmem (Coord.Yp m pb (32 * nOf m))
      (pb + BitVec.ofNat 64 (32 * i)) ((csOf m)[i].coord (baseOf m)) := fun i h hi =>
    (hL.done i h hi).congr hf02 (fun a ha hsa => hXa a ha.1 hsa) fun i' hi' => by
      rw [← add_ofNat_add]
      exact hXa _ (hL.fy _ (by omega)) (hL.fmap _ (by omega))
  have helem : CoordAt st2.data.dmem (Coord.Yp m pb (32 * nOf m)) (B m + BitVec.ofNat 64 48)
      ((csOf m)[j].coord (baseOf m)) := hel.mono fun a ha => ⟨⟨by
        rcases hm' : m.dmem.get? a with _ | x
        · rfl
        · have := hk1 a (by rw [hm']; rfl)
          rw [ha.1] at this
          exact absurd this (by decide), ha.2⟩, Coord.not_in_of_none (hL.fmap.of_kept hk01) hL.fnw ha.1⟩
  exact .done _ ⟨⟨hpc2, ⟨hL.lt, (hreg .r12 rfl).trans hL.r12, (hreg .rbp rfl).trans hL.rbp,
    (hreg .r14 rfl).trans hL.r14, (hreg .r13 rfl).trans hL.r13, (hreg .rbx rfl).trans hL.rbx,
    (hreg .r15 rfl).trans hL.r15, rsp_back (o := 0) (by rw [hsp1, add_ofNat_zero]) hsp2, hcf2,
    (hw 16 (by decide) (by decide)).trans hL.w16, (hw 24 (by decide) (by decide)).trans hL.w24,
    (hw 32 (by decide) (by decide)).trans hL.w32, hL.fnw, hL.fy, hL.fmap.of_kept (hk01.trans hk2), hdone,
    hfr2⟩, fun _ => helem⟩,
    (hLv.walk hf01 fun a h => nbB hpre h (by decide) (by decide)).call hk1 hqL⟩

end

end X86.Pilot.FI3
