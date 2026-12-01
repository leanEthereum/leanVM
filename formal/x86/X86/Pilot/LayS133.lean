module

public import X86.Pilot.LayMem
public import X86.Pilot.LayIface

/-!
# `AdditiveNttF64::layers`: a chunk's head

From 133: the chunk's end `min(at + RUN, L)`, then the first pair, or (no pair) the next chunk or the end (`s133`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

theorem eS_eval [Labels] {E : Env} {a L : Nat} (ha : a + 128 < 2 ^ 64) (hL : L < 2 ^ 64)
    (h12 : E.regs .r12 = BitVec.ofNat 64 a) (h16 : E.load 0 16 8 = BitVec.ofNat 64 L) :
    eS.eval E = BitVec.ofNat 64 (min (a + 128) L) := by
  simp only [eS, Sym.eval, SBool.eval, h12, h16, addN, ultN, lt64 ha, lt64 hL]
  by_cases h : a + 128 < L
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (by omega : L ≤ a + 128)]

section
variable [AllocModel] [XHostV]

/-- **A chunk's head.** -/
theorem s133 {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) : S133Ok k m := by
  intro pb c st hA
  have hc := hA.lt
  have hL := h.Llt
  have hcap := cap_lt h.g32
  have hPl := P_len m
  have hn1 : 128 * c < LOf m := by unfold ncOf at hc; omega
  have hnc : ncOf m < 2 ^ 61 := by unfold ncOf; omega
  have hk := hA.mem.cf.kept
  let E := EF m st.data 0
  have hwf : E.WF := wf_F h hk 0
  have hm : Match E S133 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 168 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have l8 : E.load 0 8 8 = BitVec.ofNat 64 (P m).length :=
    (hl 8 (by decide)).trans (bw8 hA.wds)
  have l16 : E.load 0 16 8 = BitVec.ofNat 64 (LOf m) :=
    (hl 16 (by decide)).trans (bw16 hA.wds)
  have l24 : E.load 0 24 8 = pb :=
    (hl 24 (by decide)).trans (bw24 hA.wds)
  have rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (ncOf m - c) := hA.rcx
  have r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * c) := hA.r12
  have hX1 : ∀ q, InRange (B m + BitVec.ofNat 64 32) (48 - 32) q → InRange (W m) (stack + 192) q :=
    fun q hq => inW h (by decide) (by decide) hq
  ok_split w133_ok with s0sp s0kp s0cx s0r12 s0ww s0rg s1sp s1kp s1r13 s1r15 s1bp s1bx s1w32 s1w40 s1ww s1rg
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at s0kp s1kp
  obtain ⟨k0dx, k0r14⟩ := s0kp
  obtain ⟨k1dx, k1r12, k1r14⟩ := s1kp
  walk_open hp w133 hwf hA.pc hm [l8, rcx] [hPl, hcap, hc, hnc] as st1 hm1 hc1 hpc1
  · have hP0 : (P m).length = 0 ∧ ncOf m - c - 1 ≠ 0 := by leaf_only hc1 [l8, rcx] [hPl, hcap, hc, hnc]
    have hf1 := walk_fr h hm1 hwf s0ww (lo := 32) (hi := 48) (by decide) (by decide) (by decide)
    refine .done _ (.inr (.inl ⟨hpc1, by omega, (reg_of hm1 s0sp).trans (eval_ptr rfl 8), ?_, ?_,
      (reg_of hm1 k0r14).trans hA.r14, (reg_of hm1 k0dx).trans hA.rdx,
      WordsAt.call hA.wds h.frame.2.1 (bw_off (by decide)) (by decide) hf1,
      hA.mem.walk h hm1 hwf s0ww (lo := 32) (hi := 48) (by decide) (by decide) (by decide) (by decide),
      hA.vs.frame h hA.mem.blk (P_len m) hf1 hX1, runs_next (by rw [hP0.1]; exact hA.runs.frame h hf1 hX1)⟩))
    · refine (reg_of hm1 s0cx).trans ?_
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      rw [rcx, subN (a := ncOf m - c) (b := 1) (by omega)]
      congr 1
    · refine (reg_of hm1 s0r12).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 128) = _
      rw [r12, addN]
      congr 1
  · have hP0 : (P m).length = 0 ∧ ncOf m - c - 1 = 0 := by leaf_only hc1 [l8, rcx] [hPl, hcap, hc, hnc]
    have hf1 := walk_fr h hm1 hwf s0ww (lo := 32) (hi := 48) (by decide) (by decide) (by decide)
    exact .done _ (.inr (.inr ⟨hpc1, (reg_of hm1 s0sp).trans (eval_ptr rfl 8),
      hA.mem.walk h hm1 hwf s0ww (lo := 32) (hi := 48) (by decide) (by decide) (by decide) (by decide),
      runs_done (by rw [hP0.1]; exact hA.runs.frame h hf1 hX1) (by omega)⟩))
  · have hP1 : (P m).length ≠ 0 := by leaf_only hc1 [l8] [hPl, hcap]
    have hf1 := walk_fr h hm1 hwf s1ww (lo := 32) (hi := 48) (by decide) (by decide) (by decide)
    have he : eS.eval E = BitVec.ofNat 64 (eOf m c) := eS_eval (a := 128 * c) (L := LOf m) (by omega) (by omega)
      r12 l16
    have hd : ∀ o, o + 8 ≤ 168 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w133.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 168) (o := o) (by rw [s1rg]; rfl) rfl ho
    refine .done _ (.inl ⟨hpc1, hc, by omega, (reg_of hm1 s1sp).trans (eval_ptr rfl 8), ?_,
      (reg_of hm1 k1r12).trans hA.r12, (reg_of hm1 s1r15).trans he, ?_, ?_, (reg_of hm1 k1r14).trans hA.r14,
      (reg_of hm1 k1dx).trans hA.rdx, WordsAt.call hA.wds h.frame.2.1 (bw_off (by decide)) (by decide) hf1, ?_, ?_,
      hA.mem.walk h hm1 hwf s1ww (lo := 32) (hi := 48) (by decide) (by decide) (by decide) (by decide),
      hA.vs.frame h hA.mem.blk (P_len m) hf1 hX1, hA.runs.frame h hf1 hX1⟩)
    · refine (reg_of hm1 s1r13).trans (l24.trans ?_)
      rw [Nat.mul_zero, add_ofNat_zero]
    · refine (reg_of hm1 s1bp).trans ?_
      show BinOp.apply .sub .W64 (eS.eval E) (st.data.regs.get64 .r12) = _
      rw [he, r12, subN (a := eOf m c) (b := 128 * c) (by unfold eOf; omega)]
    · refine (reg_of hm1 s1bx).trans ?_
      show BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 8) = _
      rw [r12, mulN]
      congr 1
      omega
    · rw [hd 32 (by decide), s1w32]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 128) = _
      rw [r12, addN]
    · rw [hd 40 (by decide), s1w40]
      exact rcx

end

end

end X86.Pilot.Lay
