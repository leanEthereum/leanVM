module

public import X86.Pilot.CoordRec

/-!
# `tables::C::coord`, `S`'s loop: the recursive call

From the head of turn `j`: `wL` to the recursive call on element `j` (`recPre`), the call by the contract below the
measure, back at 76 with element `j`'s `Coord` in this frame at 32 (`AtC`).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- Back from turn `j`'s recursive call, its `Coord` in this frame at 32. -/
structure AtC (k : Nat) (m : MachineData) (q : BitVec 64) (cs : List C) (pb : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 76)
  lt : j < cs.length
  r12 : st.data.regs.get64 .r12 = pb + BitVec.ofNat 64 (32 * j)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j
  r15 : st.data.regs.get64 .r15 = q + BitVec.ofNat 64 (24 * j)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 cs.length
  r14 : st.data.regs.get64 .r14 = baseOf m
  rbx : st.data.regs.get64 .rbx = outOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  w8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 cs.length
  w16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = pb
  fnw : NoWrap pb (32 * cs.length)
  fy : ∀ i < 32 * cs.length, Yf m (pb + BitVec.ofNat 64 i)
  fmap : Mapped st.data.dmem pb (32 * cs.length)
  done : ∀ i (h : i < cs.length), i < j →
    CoordAt st.data.dmem (Yp m pb (32 * cs.length)) (pb + BitVec.ofNat 64 (32 * i)) (cs[i].coord (baseOf m))
  elem : CoordAt st.data.dmem (Yp m pb (32 * cs.length)) (B m + BitVec.ofNat 64 32) (cs[j].coord (baseOf m))
  frame : SameOutside m.dmem st.data.dmem (Wl m)

theorem envR {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(B m, 120)] (fun _ => 0) ret).WF := by
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  have hkm := kmap hpre hk
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hb : (B m).toNat + 120 ≤ 2 ^ 64 := by omega
  env_auto

/-- **The recursive call** of turn `j`. -/
theorem callStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    (hself : Spec (Labels.label selfL) (fun m' => Pre m' ∧ dOf m' < dOf m) Post) {q : BitVec 64} {cs : List C}
    (hs : SOk m q cs) {pb : BitVec 64} {j : Nat} {st : MachineState} (hH : Head k m q cs pb j st) :
    Eventually (stepX) (AtC k m q cs pb j) st := by
  have hk0 := hH.cf.kept
  have hwf := envR hpre hk0 (Host.addrOf (k + 76)).toBitVec
  have hm : Match (Env.ofMachine st.data [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 76)).toBitVec) SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with ldx lsi ldi lsp lcs lww lr
  walk_leaves hp wL hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have gk := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at gk
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by cf_walk hH.cf hm1 hwf lww
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hk01 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf01 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf lww (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wl m) :=
    (hH.frame.trans hf01).mono fun a h => h.elim id fun h => .inl (inF hpre h (by decide) (by decide))
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ lsp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hdi1 : outOf st1.data = B m + BitVec.ofNat 64 32 := (hm1.regs .rdi _ ldi).trans (eval_ptr rfl 32)
  have hsi1 : pOf st1.data = q + BitVec.ofNat 64 (24 * j) := (hm1.regs .rsi _ lsi).trans hH.r15
  have hdx1 : baseOf st1.data = baseOf m := (hm1.regs .rdx _ ldx).trans hH.r14
  obtain ⟨hc, hdd, hP⟩ := recPre hpre hs hH.lt hdi1 hsi1 hsp1 hk1 hfr1 (hm1.df.trans (hH.cf.df.trans hpre.df))
  have hnF1 : nF st1.data = 112 * dOf st1.data + stack + 144 := rfl
  have hF1 : (F st1.data).toNat + nF st1.data = (B m).toNat := by
    have e := f_nat hP.kLo
    have := hP.kLo
    rw [hsp1] at e this
    omega
  have hkm1 := kmap hpre hk1
  have hB32 : (B m + BitVec.ofNat 64 32).toNat = (B m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hX : ∀ p ∈ ws m, ∀ i < 8, ¬Wr st1.data (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi h
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at h
    have hbi : (B m + BitVec.ofNat 64 (p.1 + i)).toNat = (B m).toNat + (p.1 + i) := toNat_add_ofNat _ _ (by omega)
    unfold Wr at h
    rcases h with h | h | h | h
    · rw [hdi1, inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · rw [inRange_iff (by omega)] at h; omega
    · have := hkm1 (p.1 + i) (by omega)
      rw [h] at this
      exact absurd this (by decide)
  refine CallFrame.step (env := Env.ofMachine st.data [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 76)).toBitVec)
    hcf1 hpc1 hself ⟨hP, hdd⟩ (X := Wr st1.data) (fun d' hq => ⟨hq.2.1, hq.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hel, hf2, hsv2⟩ := hq
  rw [hc, hdx1, hdi1] at hel
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hreg : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    (hcs2 r hr).trans (reg_cs hm1 lcs hr)
  have hX2 : ∀ a, Wr st1.data a → Wl m a := fun a h => by
    unfold Wr at h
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
  have hXa : ∀ a, Yf m a → (st.data.dmem.get? a).isSome →
      ¬(InRange (B m + BitVec.ofNat 64 0) (8 - 0) a ∨ Wr st1.data a) := by
    intro a ha hsa h
    have hn := not_in_of_none hpre.kMap hpre.kNw ha.1
    rcases h with h | h
    · refine hn ?_
      rw [add_ofNat_zero, inRange_iff (by omega)] at h
      rw [inRange_iff (by omega)]
      omega
    · unfold Wr at h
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
  have hw : ∀ o, 8 ≤ o → o + 8 ≤ 32 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf02.word fun i hi h => by
      rw [← add_ofNat_add] at h
      have hbi : (B m + BitVec.ofNat 64 (o + i)).toNat = (B m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
      rcases h with h | h
      · rw [add_ofNat_zero, inRange_iff (by omega)] at h; omega
      · unfold Wr at h
        rcases h with h | h | h | h
        · rw [hdi1, inRange_iff (by omega)] at h; omega
        · rw [inRange_iff (by omega)] at h; omega
        · rw [inRange_iff (by omega)] at h; omega
        · have := hkm1 (o + i) (by omega)
          rw [h] at this
          exact absurd this (by decide)
  have hfn := hH.fnw
  unfold NoWrap at hfn
  have hj := hH.lt
  have hdone : ∀ i (h : i < cs.length), i < j → CoordAt st2.data.dmem (Yp m pb (32 * cs.length))
      (pb + BitVec.ofNat 64 (32 * i)) (cs[i].coord (baseOf m)) := fun i h hi =>
    (hH.done i h hi).congr hf02 (fun a ha hsa => hXa a ha.1 hsa) fun i' hi' => by
      rw [← add_ofNat_add]
      exact hXa _ (hH.fy _ (by omega)) (hH.fmap _ (by omega))
  have helem : CoordAt st2.data.dmem (Yp m pb (32 * cs.length)) (B m + BitVec.ofNat 64 32)
      (cs[j].coord (baseOf m)) := hel.mono fun a ha => ⟨⟨by
        rcases hm' : m.dmem.get? a with _ | x
        · rfl
        · have := hk1 a (by rw [hm']; rfl)
          rw [ha.1] at this
          exact absurd this (by decide), ha.2⟩, not_in_of_none (hH.fmap.of_kept hk01) hH.fnw ha.1⟩
  exact .done _ ⟨hpc2, hH.lt, (hreg .r12 rfl).trans hH.r12, (hreg .r13 rfl).trans hH.r13,
    (hreg .r15 rfl).trans hH.r15, (hreg .rbp rfl).trans hH.rbp, (hreg .r14 rfl).trans hH.r14,
    (hreg .rbx rfl).trans hH.rbx, rsp_back (o := 0) (by rw [hsp1, add_ofNat_zero]) hsp2, hcf2,
    (hw 8 (by decide) (by decide)).trans hH.w8, (hw 16 (by decide) (by decide)).trans hH.w16, hH.fnw, hH.fy,
    hH.fmap.of_kept (hk01.trans hk2), hdone, helem, hfr2⟩

end

end X86.Pilot.Coord
