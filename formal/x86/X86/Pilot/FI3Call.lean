module

public import X86.Pilot.FI3Loop

/-!
# `Vec<Coord>::from_iter` over `&[C]` by `coord`, the call of a turn

From the head of turn `j`: `wL` reads `base` and calls `coord` on element `j` (`recPre`); back at 58 with its `Coord`
in the frame at 48 (`callStep`).
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- The loop's environment: the frame (region 0), `base`'s word (1). -/
noncomputable abbrev EL (m : MachineData) (st : MachineState) (ret : BitVec 64) : Env :=
  Env.ofMachine st.data [(B m, 136), (cpOf m, 8)] (fun _ => 0) ret

theorem el_wf {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (ret : BitVec 64) : (EL m st ret).WF := by
  obtain ⟨g1, g2, g3⟩ := geo hpre
  have hkm := kmap hpre hk
  have hcm := hpre.cMap.of_kept hk
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have g4 := hpre.cF
  unfold Apart at g4
  have hb : (B m).toNat + 136 ≤ 2 ^ 64 := by omega
  have hbc : (cpOf m).toNat + 8 ≤ (B m).toNat ∨ (B m).toNat + 136 ≤ (cpOf m).toNat := by omega
  clear g4
  env_auto

/-- `base`'s word, kept by the loop. -/
theorem base_kept {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wl m)) :
    word d (cpOf m) = baseOf m := by
  have g := hpre.cF
  have gg := hpre.cG
  have hc := hpre.cNw
  have hk := hpre.kNw
  unfold baseOf
  have h := word_congr32 hf (p := cpOf m) (n := 8) (fun i hi h => ?_) (o := 0) (by decide)
  · simpa only [BitVec.add_zero, add_ofNat_zero, BitVec.ofNat_eq_ofNat] using h
  rcases h with h | h | h
  · exact not_inRange_of_apart g hc hk hi (h.mono (by omega))
  · exact not_inRange_of_apart gg hc base_nw hi h
  · have := hpre.cMap i hi
    rw [h] at this
    exact absurd this (by decide)

/-- **The call** of turn `j`. -/
theorem callStep {k : Nat} (hp : Placed code k) (hco : Spec (Labels.label coordL) Coord.Pre Coord.Post)
    {m : MachineData} (hpre : Pre m) {pb : BitVec 64} {j : Nat} {st : MachineState} (hH : Head k m pb j st) :
    Eventually (stepX) (AtC k m pb j) st := by
  obtain ⟨hpc, hL⟩ := hH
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
    hcf1 hpc1 hco hP (X := Coord.Wr st1.data) (fun d' hq => ⟨hq.2.1, hq.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hel, hf2, hsv2⟩ := hq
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
  exact .done _ ⟨hpc2, ⟨hL.lt, (hreg .r12 rfl).trans hL.r12, (hreg .rbp rfl).trans hL.rbp,
    (hreg .r14 rfl).trans hL.r14, (hreg .r13 rfl).trans hL.r13, (hreg .rbx rfl).trans hL.rbx,
    (hreg .r15 rfl).trans hL.r15, rsp_back (o := 0) (by rw [hsp1, add_ofNat_zero]) hsp2, hcf2,
    (hw 16 (by decide) (by decide)).trans hL.w16, (hw 24 (by decide) (by decide)).trans hL.w24,
    (hw 32 (by decide) (by decide)).trans hL.w32, hL.fnw, hL.fy, hL.fmap.of_kept (hk01.trans hk2), hdone,
    hfr2⟩, fun _ => helem⟩

end

end X86.Pilot.FI3
