module

public import X86.Pilot.CoordSpec

/-!
# `tables::C::coord`, the entry: the dispatch, `K`, `Col`, `G` and `P`

Every entry walk runs from the machine at the call over the frame (region 0), the `C`'s 24 bytes (1), the jump table
(2) and the output (3) (`EE`), the tag and the table's entry known (`ee_match`). `K`, `Col`, `G` and `P` write the
output and return (`exitE`).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

/-- A narrow word of a region after a walk. -/
theorem wordN_walk [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o w sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + w ≤ sz) (hw : w ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) w = (loadSym S.mem r o w).eval env := by
  have h := hm.read hwf hr hle hw
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [XHostV] [AllocModel]

/-- Returned with `cc` at the output. -/
def RetC (m : MachineData) (cc : Coord) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CoordAt st.data.dmem (Yf m) (outOf m) cc ∧
    SameOutside m.dmem st.data.dmem (Wr m) ∧ Saved m st.data

/-- The places, as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) : (F m).toNat + nF m = (rspOf m).toNat ∧
    (B m).toNat = (rspOf m).toNat - 112 ∧ Apart (pOf m) 24 (F m) (nF m + 8) ∧ Apart (pOf m) 24 (outOf m) 32 ∧
    Apart (pOf m) 24 jtT 40 := by
  have h1 := f_nat hpre.kLo
  have kLo := hpre.kLo
  have hz := hpre.dec.inZ
  refine ⟨by omega, b_nat kLo, LeafCoord.apart_of_notIn (by decide) (by omega) hpre.pNw fun i hi => (hz i hi).1,
    LeafCoord.apart_of_notIn (by decide) (by decide) hpre.pNw fun i hi => (hz i hi).2.2.1,
    LeafCoord.apart_of_notIn (by decide) (by decide) hpre.pNw fun i hi => (hz i hi).2.2.2⟩

omit [XHostV] in
theorem fb {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : F m + BitVec.ofNat 64 (nF m - 112) = B m := by
  have hn : nF m = 112 * dOf m + stack + 144 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by rw [f_nat h]; have := (rspOf m).isLt; omega), f_nat h, b_nat h]
  omega

theorem kmap {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) : Mapped d (B m) 120 := by
  have h := hpre.kMap.shift (o := nF m - 112) (n' := 120) (by unfold nF; omega)
  rw [fb hpre.kLo] at h
  exact h.of_kept hk

/-- The entry's environment. -/
noncomputable abbrev EE (m : MachineData) (r : BitVec 64 := 0) : Env :=
  Env.ofMachine m [(B m, 120), (pOf m, 24), (jtT, 40), (outOf m, 32)] (fun _ => 0) r

theorem ee_wf {m : MachineData} (hpre : Pre m) {r : BitVec 64} : (EE m r).WF := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hkm := kmap hpre (Kept.refl _)
  have hpm := hpre.dec.mapped
  have hjm := hpre.jMap
  have hom := hpre.oMap
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have g6 := hpre.ok
  have g7 := hpre.oj
  have g8 := hpre.jk
  unfold Apart at g3 g4 g5 g6 g7 g8
  have hb : (B m).toNat + 120 ≤ 2 ^ 64 := by omega
  have hbp : (pOf m).toNat + 24 ≤ (B m).toNat ∨ (B m).toNat + 120 ≤ (pOf m).toNat := by omega
  have hbj : jtT.toNat + 40 ≤ (B m).toNat ∨ (B m).toNat + 120 ≤ jtT.toNat := by omega
  have hbo : (outOf m).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 120 ≤ (outOf m).toNat := by omega
  clear g3 g6 g8 hpre_kNw
  env_auto

theorem ee_match {m : MachineData} (hpre : Pre m) {r : BitVec 64} {t : Nat} (ht : t < 5)
    (htag : TagAt m.dmem (pOf m) t) : Match (EE m r) (SE t (jtLab t)) m := by
  have h0 : Match (EE m r)
      (init [120, 24, 40, 32] [(.rsp, .ptr 0 112), (.rsi, .ptr 1 0), (.rdi, .ptr 3 0)] [(jtL, 2)]) m :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 112).trans (bk m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  refine (h0.withKnownBytes fun i hi => ?_).withKnownBytes fun i hi => ?_
  · rw [Env.base_eq (b := pOf m) (n := 24) rfl, Nat.zero_add]; exact htag i hi
  · have hj8 : Mapped m.dmem (jtT + BitVec.ofNat 64 (8 * t)) 8 := hpre.jMap.shift (by omega)
    show m.dmem.get? _ = _
    rw [Env.base_eq (b := jtT) (n := 40) rfl, add_ofNat_add, get?_of_word hj8 hi, hpre.jt t ht]
    rfl

/-- An entry walk's return, having written bytes `[lo, 112)` of the frame and `[0, hi)` of the output, the tag
`t` there. -/
theorem exitE {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) {lo hi t : Nat} (hlo : 8 ≤ lo) (hhi : hi ≤ 32)
    (hsp : S.reg .rsp = some (.ptr 0 120)) (hcs : csOk S = true) (htag : loadSym S.mem 3 0 4 = .lit t)
    (hww : writesWithin S [(0, lo, 112), (3, 0, hi)] = true) (hr : S.regions = [120, 24, 40, 32])
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 112 8).eval (EE m r))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ SameOutside m.dmem st.data.dmem (Wr m) ∧
      Saved m st.data ∧ TagAt st.data.dmem (outOf m) t ∧ Mapped st.data.dmem (outOf m) 32 := by
  have hwf := ee_wf hpre (r := r)
  have hkm := kmap hpre (Kept.refl _)
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hk := hm.kept hwf
  have hom := hpre.oMap.of_kept hk
  refine ⟨exit_ret (r := 0) rfl hkm (o := 112) (by decide) (by rw [bk]) hpc,
    exit_rsp hm rfl hsp (k := 120) (by rw [← bk m, BitVec.add_assoc]; congr 1), ?_,
    ⟨hm.calleeSaved hcs, hk, hm.df⟩, tagAt_of (hom.mono (by decide)) ?_, hom⟩
  · refine (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      refine .inr (.inl ?_)
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      refine .inl ?_
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
  · have h := wordN_walk hm hwf (r := 3) (o := 0) (w := 4) (sz := 32) (by rw [hr]; rfl) rfl (by decide) (by decide)
    rw [add_ofNat_zero, htag] at h
    exact h

theorem exitR {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) {t : Nat} (hok : retOk S t = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 112 8).eval (EE m r))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ SameOutside m.dmem st.data.dmem (Wr m) ∧
      Saved m st.data ∧ TagAt st.data.dmem (outOf m) t ∧ Mapped st.data.dmem (outOf m) 32 ∧
      S.regions = [120, 24, 40, 32] := by
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hsp, hcs⟩, htag⟩, hww⟩, hr⟩ := hok
  have h := exitE hpre hm (by decide) (by decide) hsp hcs htag hww hr hpc
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hr⟩

/-- An output word after an entry walk. -/
theorem outW {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) (hr : S.regions = [120, 24, 40, 32]) {o : Nat}
    (ho : o + 8 ≤ 32) : word st.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym S.mem 3 o 8).eval (EE m r) :=
  hm.word (ee_wf hpre) (r := 3) (sz := 32) (by rw [hr]; rfl) rfl ho

theorem ld1 {m : MachineData} (hpre : Pre m) {r : BitVec 64} {o : Nat} (ho : o + 8 ≤ 24) :
    (EE m r).load 1 o 8 = word m.dmem (pOf m + BitVec.ofNat 64 o) :=
  load_eq (r := 1) rfl hpre.dec.mapped ho

theorem entryK {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 0) (hv : word m.dmem (pOf m + 8#64) = v) :
    Eventually (stepX) (RetC m (.const v)) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 0 ".LCoord_83ad8409_1") m := ee_match hpre (t := 0) (by decide) htag
  ok_split wE0_ok with hok h8
  walk_leaves hp wE0 hwf rfl hm []
  refine .done _ ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, hr⟩ := exitR hpre hm' hok hpc'
  refine ⟨h1, h2, .const h5 h6 ?_, h3, h4⟩
  rw [outW hpre hm' hr (by decide), h8]
  exact (ld1 hpre (by decide)).trans hv

theorem entryCol {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 1) (hv : word m.dmem (pOf m + 8#64) = i) :
    Eventually (stepX) (RetC m (.col (baseOf m + i))) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 1 ".LCoord_83ad8409_2") m := ee_match hpre (t := 1) (by decide) htag
  ok_split wE1_ok with hok h8
  walk_leaves hp wE1 hwf rfl hm []
  refine .done _ ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, hr⟩ := exitR hpre hm' hok hpc'
  refine ⟨h1, h2, .col h5 h6 ?_, h3, h4⟩
  rw [outW hpre hm' hr (by decide), h8]
  show BinOp.apply .add .W64 ((EE m).load 1 8 8) (m.regs.get64 .rdx) = _
  rw [ld1 hpre (by decide), hv]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

theorem entryG {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i e : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 2) (hv : word m.dmem (pOf m + 8#64) = i) (he : wordN m.dmem (pOf m + 4#64) 4 = e) :
    Eventually (stepX) (RetC m (.gcol (baseOf m + i) e)) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 2 ".LCoord_83ad8409_3") m := ee_match hpre (t := 2) (by decide) htag
  ok_split wE2_ok with hok h8 h4
  walk_leaves hp wE2 hwf rfl hm []
  refine .done _ ?_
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

theorem entryP {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j e : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 3) (hv : word m.dmem (pOf m + 8#64) = i) (hj : word m.dmem (pOf m + 16#64) = j)
    (he : wordN m.dmem (pOf m + 4#64) 4 = e) :
    Eventually (stepX) (RetC m (.prod (baseOf m + i) (baseOf m + j) e)) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 3 ".LCoord_83ad8409_4") m := ee_match hpre (t := 3) (by decide) htag
  ok_split wE3_ok with hok h8 h16 h4
  walk_leaves hp wE3 hwf rfl hm []
  refine .done _ ?_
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

end

end X86.Pilot.Coord
