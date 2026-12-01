module

public import X86.Pilot.LayS146

/-!
# `AdditiveNttF64::layers`: after a pair's butterfly

From 174: the next pair, or the chunk's pairs done: the next chunk or the end (`s174`); with `bf146`, `s146`.
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

theorem cmp_pb (pb : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (pb + BitVec.ofNat 64 a) (pb + BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : pb + BitVec.ofNat 64 a ≠ pb + BitVec.ofNat 64 b := fun he => hab (by
      have e := congrArg BitVec.toNat ((BitVec.add_right_inj pb).mp he)
      rwa [lt64 ha, lt64 hb] at e)
    simp [hne, hab]

theorem eq0N {a : Nat} (ha : a < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 0) = decide (a = 0) := by
  rw [eqN, lt64 ha, lt64 (n := 0) (by decide)]

section
variable [AllocModel] [XHostV]

/-- **After a pair's butterfly.** -/
theorem s174 {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {pb : BitVec 64} {c p : Nat}
    {st : MachineState} (hA : At174 k m pb c p st) :
    Eventually (stepX) (fun st' => At146 k m pb c (p + 1) st' ∨ At133 k m pb (c + 1) st' ∨ At183 k m pb st') st := by
  have hc := hA.lt
  have hpl := hA.plt
  have hL := h.Llt
  have hcap := cap_lt h.g32
  have hPl := P_len m
  have hnc : ncOf m < 2 ^ 61 := by unfold ncOf; omega
  have hk := hA.mem.cf.kept
  let E := EF m st.data 0
  have hwf : E.WF := wf_F h hk 0
  have hm : Match E S174 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 168 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have l48 : E.load 0 48 8 = pb + BitVec.ofNat 64 (24 * (P m).length) := (hl 48 (by decide)).trans (bw48 hA.wds)
  have l40 : E.load 0 40 8 = BitVec.ofNat 64 (ncOf m - c) := (hl 40 (by decide)).trans hA.w40
  have l32 : E.load 0 32 8 = BitVec.ofNat 64 (128 * c + 128) := (hl 32 (by decide)).trans hA.w32
  have l56 : E.load 0 56 8 = reg m .rdx := (hl 56 (by decide)).trans (vec56 hA.mem.vec)
  have r13' : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r13) =
      pb + BitVec.ofNat 64 (24 * (p + 1)) := by
    rw [show st.data.regs.get64 .r13 = _ from hA.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm (BitVec.ofNat 64 24), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 24 * p + 24 = 24 * (p + 1) by omega]
  ok_split w174_ok with s0sp s0kp s0dx s0r13 s0mem s0rg s1sp s1kp s1dx s1cx s1r12 s1mem s1rg
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at s0kp s1kp
  obtain ⟨kbx, kbp, k12, k14, k15⟩ := s0kp
  refine walk_then hp w174 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩ <;> obtain ⟨hm1, hc1, hpc1⟩ := hl
  · have hc2 : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r13))
        (E.load 0 48 8)) = true := hc1.1
    rw [r13', l48, cmp_pb pb (by omega) (by omega)] at hc2
    have hne : p + 1 ≠ (P m).length := by
      have : ¬24 * (p + 1) = 24 * (P m).length := by simpa using hc2
      omega
    have hd := Match.dmem_eq hm1 hwf s0mem
    exact .done _ (.inl ⟨hpc1, hc, by omega, (reg_of hm1 s0sp).trans (eval_ptr rfl 8), (reg_of hm1 s0r13).trans r13',
      (reg_of hm1 k12).trans hA.r12, (reg_of hm1 k15).trans hA.r15, (reg_of hm1 kbp).trans hA.rbp,
      (reg_of hm1 kbx).trans hA.rbx, (reg_of hm1 k14).trans hA.r14, (reg_of hm1 s0dx).trans l56,
      by rw [hd]; exact hA.wds, by rw [hd]; exact hA.w32, by rw [hd]; exact hA.w40, hA.mem.congr hd hm1.df,
      by rw [hd]; exact hA.vs, by rw [hd]; exact hA.runs⟩)
  · have hc2 : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r13))
        (E.load 0 48 8)) = false := hc1.2.1
    rw [r13', l48, cmp_pb pb (by omega) (by omega)] at hc2
    have heq : p + 1 = (P m).length := by
      have : 24 * (p + 1) = 24 * (P m).length := by simpa using hc2
      omega
    have hc3 : ncOf m - c - 1 ≠ 0 := by
      have e : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.load 0 40 8) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0)) = true := hc1.1
      rw [l40, subN (a := ncOf m - c) (b := 1) (by omega), eq0N (by omega)] at e
      simpa using e
    have hd := Match.dmem_eq hm1 hwf s1mem
    refine .done _ (.inr (.inl ⟨hpc1, by omega, (reg_of hm1 s1sp).trans (eval_ptr rfl 8), ?_,
      (reg_of hm1 s1r12).trans (l32.trans (congrArg _ (by omega))), (reg_of hm1 s1kp).trans hA.r14,
      (reg_of hm1 s1dx).trans l56, by rw [hd]; exact hA.wds, hA.mem.congr hd hm1.df, by rw [hd]; exact hA.vs,
      runs_next (by rw [← heq, hd]; exact hA.runs)⟩))
    refine (reg_of hm1 s1cx).trans ?_
    show BinOp.apply .sub .W64 (E.load 0 40 8) (BitVec.ofNat 64 1) = _
    rw [l40, subN (a := ncOf m - c) (b := 1) (by omega)]
    congr 1
  · have hc2 : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r13))
        (E.load 0 48 8)) = false := hc1.2.1
    rw [r13', l48, cmp_pb pb (by omega) (by omega)] at hc2
    have heq : p + 1 = (P m).length := by
      have : 24 * (p + 1) = 24 * (P m).length := by simpa using hc2
      omega
    have hc3 : ncOf m - c - 1 = 0 := by
      have e : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.load 0 40 8) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0)) = false := hc1.1
      rw [l40, subN (a := ncOf m - c) (b := 1) (by omega), eq0N (by omega)] at e
      simpa using e
    have hd := Match.dmem_eq hm1 hwf s1mem
    exact .done _ (.inr (.inr ⟨hpc1, (reg_of hm1 s1sp).trans (eval_ptr rfl 8), hA.mem.congr hd hm1.df,
      runs_done (by rw [← heq, hd]; exact hA.runs) (by omega)⟩))

/-- **A pair's butterfly over a chunk, and on.** -/
theorem s146 {k : Nat} (hp : Placed code k) (hbf : Spec (Labels.label bfL) NttButterfly.Pre NttButterfly.Post)
    {m : MachineData} (h : Pre m) : S146Ok k m := fun _ _ _ _ hA =>
  Eventually.bind (bf146 hp hbf h hA) fun _ h1 => s174 hp h h1

end

end

end X86.Pilot.Lay
