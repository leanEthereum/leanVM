module

public import X86.Pilot.RegVCoordKit

/-!
# `tables::C::coord` with the registry kept: the entries and the allocation

`entryKV` to `entryPV`, `entrySV`, `allocStepV`: the entries and the allocation, with `LvKeep` (`RetCV`, `HeadV`).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

theorem entryKV {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 0) (hv : word m.dmem (pOf m + 8#64) = v) :
    Eventually (stepX) (RetCV m (.const v)) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 0 ".LCoord_83ad8409_1") m := ee_match hpre (t := 0) (by decide) htag
  ok_split wE0_ok with hok h8
  walk_leaves hp wE0 hwf rfl hm []
  refine .done _ (RetC.v ?_ (exitRV hpre hm' hok))
  obtain ⟨h1, h2, h3, h4, h5, h6, hr⟩ := exitR hpre hm' hok hpc'
  refine ⟨h1, h2, .const h5 h6 ?_, h3, h4⟩
  rw [outW hpre hm' hr (by decide), h8]
  exact (ld1 hpre (by decide)).trans hv

theorem entryColV {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 1) (hv : word m.dmem (pOf m + 8#64) = i) :
    Eventually (stepX) (RetCV m (.col (baseOf m + i))) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 1 ".LCoord_83ad8409_2") m := ee_match hpre (t := 1) (by decide) htag
  ok_split wE1_ok with hok h8
  walk_leaves hp wE1 hwf rfl hm []
  refine .done _ (RetC.v ?_ (exitRV hpre hm' hok))
  obtain ⟨h1, h2, h3, h4, h5, h6, hr⟩ := exitR hpre hm' hok hpc'
  refine ⟨h1, h2, .col h5 h6 ?_, h3, h4⟩
  rw [outW hpre hm' hr (by decide), h8]
  show BinOp.apply .add .W64 ((EE m).load 1 8 8) (m.regs.get64 .rdx) = _
  rw [ld1 hpre (by decide), hv]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

theorem entryGV {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i e : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 2) (hv : word m.dmem (pOf m + 8#64) = i) (he : wordN m.dmem (pOf m + 4#64) 4 = e) :
    Eventually (stepX) (RetCV m (.gcol (baseOf m + i) e)) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 2 ".LCoord_83ad8409_3") m := ee_match hpre (t := 2) (by decide) htag
  ok_split wE2_ok with hok h8 h4
  walk_leaves hp wE2 hwf rfl hm []
  refine .done _ (RetC.v ?_ (exitRV hpre hm' hok))
  obtain ⟨h1, h2, h3, h4', h5, h6, hr⟩ := exitR hpre hm' hok hpc'
  refine ⟨h1, h2, .gcol h5 h6 ?_ ?_, h3, h4'⟩
  · rw [outW hpre hm' hr (by decide), h8]
    show BinOp.apply .add .W64 ((EE m).load 1 8 8) (m.regs.get64 .rdx) = _
    rw [ld1 hpre (by decide), hv]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  · rw [wordN_walk hm' (ee_wf hpre) (r := 3) (o := 4) (w := 4) (sz := 32) (by rw [hr]; rfl) rfl (by decide)
      (by decide), h4]
    show (EE m).load 1 4 4 = e
    rw [load_eqN (r := 1) rfl hpre.dec.mapped (by decide)]
    exact he

theorem entryPV {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j e : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 3) (hv : word m.dmem (pOf m + 8#64) = i) (hj : word m.dmem (pOf m + 16#64) = j)
    (he : wordN m.dmem (pOf m + 4#64) 4 = e) :
    Eventually (stepX) (RetCV m (.prod (baseOf m + i) (baseOf m + j) e)) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 3 ".LCoord_83ad8409_4") m := ee_match hpre (t := 3) (by decide) htag
  ok_split wE3_ok with hok h8 h16 h4
  walk_leaves hp wE3 hwf rfl hm []
  refine .done _ (RetC.v ?_ (exitRV hpre hm' hok))
  obtain ⟨h1, h2, h3, h4', h5, h6, hr⟩ := exitR hpre hm' hok hpc'
  refine ⟨h1, h2, .prod h5 h6 ?_ ?_ ?_, h3, h4'⟩
  · rw [outW hpre hm' hr (by decide), h8]
    show BinOp.apply .add .W64 (m.regs.get64 .rdx) ((EE m).load 1 8 8) = _
    rw [ld1 hpre (by decide), hv]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [outW hpre hm' hr (by decide), h16]
    show BinOp.apply .add .W64 ((EE m).load 1 16 8) (m.regs.get64 .rdx) = _
    rw [ld1 hpre (by decide), hj]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  · rw [wordN_walk hm' (ee_wf hpre) (r := 3) (o := 4) (w := 4) (sz := 32) (by rw [hr]; rfl) rfl (by decide)
      (by decide), h4]
    show (EE m).load 1 4 4 = e
    rw [load_eqN (r := 1) rfl hpre.dec.mapped (by decide)]
    exact he

/-- **The allocation**: `__rust_alloc(32 n, 8)`, nonnull, then the loop's first head. -/
theorem allocStepV {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {q : BitVec 64} {cs : List C} (hs : SOk m q cs) (hq : word m.dmem (pOf m + 8#64) = q)
    (hl : word m.dmem (pOf m + 16#64) = BitVec.ofNat 64 cs.length) (hn : cs.length ≠ 0) {st1 : MachineState}
    (hm1 : Match (EE m (Host.addrOf (k + 54)).toBitVec) wE4.S2 st1.data)
    (hpc1 : Stop.Ok (EE m (Host.addrOf (k + 54)).toBitVec) k st1 (.call allocL 54)) :
    Eventually (stepX) (fun st => ∃ pb, HeadV k m q cs pb 0 st) st1 := by
  have hs1 := hpre.stk
  obtain ⟨hW, hR⟩ := hs1.nat
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hlt := hs.lt
  have w0 := hs1.wNw
  have b0 := base_nw (self := ‹AllocModel›)
  have gk := hpre.kG
  unfold NoWrap at w0 b0
  unfold Apart at gk
  have hwf := ee_wf hpre (r := (Host.addrOf (k + 54)).toBitVec)
  have hkm := kmap hpre (Kept.refl _)
  ok_split wE4_ok with s0sp s0cs s0tag s0ww s0r s08 s016 s024 hdi1 hsi1 hbx1 hbp1 h141 h151 hsp1 hpu1 hww1 hr1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (B m) (ws m) st1.data := cf_entry hpre hm1 hpu1 hr1
  have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hl16 : (EE m (Host.addrOf (k + 54)).toBitVec).load 1 16 8 = BitVec.ofNat 64 cs.length :=
    (ld1 hpre (by decide)).trans hl
  have hl8 : (EE m (Host.addrOf (k + 54)).toBitVec).load 1 8 8 = q := (ld1 hpre (by decide)).trans hq
  have hdi : (reg st1.data .rdi).toNat = 32 * cs.length := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
    show (BinOp.apply .shl .W64 ((EE m (Host.addrOf (k + 54)).toBitVec).load 1 16 8) (BitVec.ofNat 64 5)).toNat = _
    rw [hl16, shl5, BitVec.toNat_ofNat]
    omega
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]; rfl
  have hpre1 := rustAllocPre hs1 hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EE m (Host.addrOf (k + 54)).toBitVec) (k := k) (i := 54) hpc1 hra hpre1
    fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs1 hsp1' hk1 hf1 hq2
  rw [hdi] at hF hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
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
  have hbp2 : reg st2.data .rbp = BitVec.ofNat 64 cs.length :=
    (hreg .rbp rfl).trans ((hm1.regs .rbp _ hbp1).trans hl16)
  have h152 : reg st2.data .r15 = q := (hreg .r15 rfl).trans ((hm1.regs .r15 _ h151).trans hl8)
  have h142 : reg st2.data .r14 = baseOf m := (hreg .r14 rfl).trans (hm1.regs .r14 _ h141)
  have hkm2 : Mapped st2.data.dmem (B m) 120 := kmap hpre hk2
  have hom2 : Mapped st2.data.dmem (outOf m) 32 := hpre.oMap.of_kept hk2
  have g6 := hpre.ok
  unfold Apart at g6
  have hb : (B m).toNat + 120 ≤ 2 ^ 64 := by omega
  have hbo : (outOf m).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 120 ≤ (outOf m).toNat := by omega
  let EA := Env.ofMachine st2.data [(B m, 120), (outOf m, 32)] (fun _ => 0) 0
  have hwfA : EA.WF := by env_auto
  have hmA : Match EA SA st2.data := by
    have h0 : Match EA (init [120, 32] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st2.data .rbx = EA.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 32) rfl, hbx2, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wA_ok with a12 a13 asp akp aw8 aw16 aw24 aww ar
  have hpn : 0 < (st2.data.regs.get64 .rax).toNat := by
    rcases Nat.eq_zero_or_pos (st2.data.regs.get64 .rax).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hp0
    · exact h
  walk_leaves hp wA hwfA hpc2 hmA [hbp2, BitVec.and_self] as st3 hm3 hc3 hpc3
  refine .done _ ⟨reg st2.data .rax, ?_⟩
  have hk3 := hm3.kept hwfA
  have hW3 : ∀ o, o + 8 ≤ 120 →
      word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S2.mem 0 o 8).eval EA :=
    fun o ho => hm3.word hwfA (r := 0) (sz := 120) (by rw [ar]; rfl) rfl ho
  have hfA : SameOutside st2.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 8) 24) :=
    hm3.sameOutside_range hwfA aww (r := 0) (sz := 120) (lo := 8) (hi := 32) rfl (by unfold NoWrap; omega)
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
    (hm3.regs .r13 _ a13).trans rfl,
    (reg_all hm3 akp (q := .r15) (by simp)).trans (h152.trans (by rw [Nat.mul_zero, add_ofNat_zero])),
    (reg_all hm3 akp (q := .rbp) (by simp)).trans hbp2, (reg_all hm3 akp (q := .r14) (by simp)).trans h142,
    (reg_all hm3 akp (q := .rbx) (by simp)).trans hbx2, (hm3.regs .rsp _ asp).trans (eval_ptr rfl 8),
    hcf2.walk hm3 hwfA aww (r := 0) (sz := 120) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    by rw [hW3 8 (by decide), aw8]; exact hbp2, by rw [hW3 16 (by decide), aw16]; rfl, hF.1,
    fun i hi => ⟨hF.2.1 i hi, not_inRange_of_apart hF.2.2.2 hF.1 base_nw hi⟩, hF.2.2.1.of_kept hk3,
    fun i _ hi => absurd hi (Nat.not_lt_zero _), (hfr.trans hfA).mono fun a h => ?_⟩
  rcases h with (h | h | h) | h
  · exact .inr (.inr (fresh_none hF h))
  · exact .inr (.inl h)
  · exact .inl (inW hpre h)
  · exact .inl (inF hpre h (by decide) (by decide))

/-- **`S`'s entry**: the empty `Vec` returned, or the loop's first head. -/
theorem entrySV {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {q : BitVec 64} {cs : List C} (hs : SOk m q cs) (htag : TagAt m.dmem (pOf m) 4)
    (hq : word m.dmem (pOf m + 8#64) = q) (hl : word m.dmem (pOf m + 16#64) = BitVec.ofNat 64 cs.length) :
    Eventually (stepX) (fun st => (cs = [] ∧ RetCV m (.sum []) st) ∨ ∃ pb, HeadV k m q cs pb 0 st)
      ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := (Host.addrOf (k + 54)).toBitVec)
  have hm : Match (EE m (Host.addrOf (k + 54)).toBitVec) (SE 4 ".LCoord_83ad8409_5") m :=
    ee_match hpre (t := 4) (by decide) htag
  ok_split wE4_ok with s0sp s0cs s0tag s0ww s0r s08 s016 s024 hdi1 hsi1 hbx1 hbp1 h141 h151 hsp1 hpu1 hww1 hr1
  have hlt := hs.lt
  have hl16 : (EE m (Host.addrOf (k + 54)).toBitVec).load 1 16 8 = BitVec.ofNat 64 cs.length :=
    (ld1 hpre (by decide)).trans hl
  walk_leaves hp wE4 hwf rfl hm [hl16, shl5, BitVec.and_self, Bool.or_eq_false_iff]
  · have h0 : cs.length = 0 := by leaf_nat hc [hl16, shl5, BitVec.and_self, Bool.or_eq_false_iff]
    refine .done _ (.inl ⟨List.eq_nil_of_length_eq_zero h0, ?_⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exitE hpre hm' (by decide) (by decide) s0sp s0cs s0tag s0ww s0r hpc'
    refine RetC.v ⟨h1, h2, .sum (q := BitVec.ofNat 64 8) h5 h6
      ((outW hpre hm' s0r (by decide)).trans (by rw [s016]; rfl))
      ((outW hpre hm' s0r (by decide)).trans (by rw [s024]; rfl)) (by decide) (by unfold NoWrap; decide)
      (fun i hi => absurd hi (by simp)) (fun i hi => absurd hi (by simp)), h3, h4⟩
      (exitEV hpre hm' (by decide) (by decide) s0ww)
  · have hn : cs.length ≠ 0 := by leaf_nat hc [hl16, shl5, BitVec.and_self, Bool.or_eq_false_iff]
    exact Eventually.mono (allocStepV hp hra hpre hs hq hl hn hm' hpc') fun _ h => .inr h

end

end X86.Pilot.Coord
