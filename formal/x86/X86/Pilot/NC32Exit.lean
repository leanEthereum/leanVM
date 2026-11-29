module

public import X86.Pilot.NC32Head

/-!
# `New_call_32`: the scratch copied into chunk `i`, the next head or the return
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_32 X86.Pilot.NC32Walks

@[expose] public section

/-- Chunk `i`'s place as a number. -/
theorem row_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (rowA m i).toNat = (outOf m).toNat + 128 * (i - sOf m) := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  rw [row_eq h1, toNat_add_ofNat _ _ (by omega)]

/-- A chunk before `i` keeps its words through writes to the stack and chunk `i`. -/
theorem row_keep2 {m : MachineData} (hpre : Pre m) {d d' : DataMem} {i : Nat}
    (hf : SameOutside d d' fun p => InRange (F m) 320 p ∨ InRange (rowA m i) 128 p) {t : Nat}
    (h1 : sOf m ≤ t) (h2 : t < i) (h3 : i < eOf m) (h : RowOk d m t) : RowOk d' m t := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have ri := row_nat hpre (by omega) h3
  have rt := row_nat hpre h1 (by omega)
  have hw : ∀ o, o + 8 ≤ 128 → word d' (rowA m t + BitVec.ofNat 64 o) = word d (rowA m t + BitVec.ofNat 64 o) := by
    intro o ho
    refine hf.word fun b hb hin => ?_
    rcases hin with hin | hin
    · revert hin
      rw [row_eq h1, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart (hpre.oK.mono (Nat.le_refl _) (by omega)) hpre.oNw (hpre.kNw.mono (by omega))
        (by omega)
    · rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hin
      omega
  intro u hu
  rw [hw _ (by omega), hw _ (by omega)]
  exact h u hu

/-- The copy's environment: the stack, chunk `i`. -/
def EX [Labels] (d m : MachineData) (i : Nat) : Env := Env.ofMachine d [(F m, 328), (rowA m i, 128)] (fun _ => 0) 0

/-- Chunk `i`'s geometry. -/
theorem rowGeo {m : MachineData} (hpre : Pre m) {i : Nat} {d : MachineData} (hb : Body m i 8 d) :
    Mapped d.dmem (rowA m i) 128 ∧ NoWrap (rowA m i) 128 ∧ Apart (rowA m i) 128 (F m) 328 := by
  have h1 := hb.ge
  have h2 := hb.lt
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at o0
  unfold Apart at oK
  have ri := row_nat hpre h1 h2
  refine ⟨?_, by unfold NoWrap; omega_only [o0, ri, h1, h2], by unfold Apart; omega_only [oK, ri, h1, h2]⟩
  rw [row_eq h1]
  exact (hpre.oMap.shift (by omega)).of_kept hb.cf.kept

/-- What the copy's leaves keep and write. -/
theorem afterE [Labels] {m : MachineData} (hpre : Pre m) {i : Nat} {d : MachineData} (hb : Body m i 8 d)
    (hwf : (EX d m i).WF) (S : SState) (st' : MachineState) (hm' : Match (EX d m i) S st'.data)
    (hrow : rowOk S = true) (hww : writesWithin S [(0, 136, 264), (1, 0, 128)] = true)
    (hreg : S.regions = [328, 128]) :
    (∀ t, sOf m ≤ t → t < i + 1 → RowOk st'.data.dmem m t) ∧
      SameOutside m.dmem st'.data.dmem (Xr m (128 * (i + 1 - sOf m))) ∧ CallFrame m (F m) (ws m) st'.data := by
  have h1 := hb.ge
  have h2 := hb.lt
  have k0 := hpre.kNw
  unfold NoWrap at k0
  obtain ⟨-, hrn, hap⟩ := rowGeo hpre hb
  have hk : Mapped d.dmem (F m) 328 := hpre.kMap.of_kept hb.cf.kept
  have hf : SameOutside d.dmem st'.data.dmem fun p => InRange (F m) 320 p ∨ InRange (rowA m i) 128 p := by
    refine (hm'.sameOutside_within hwf hww).mono fun p ⟨q, hq, b, sz, hbq, hq1, hq2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases hbq
      exact .inl ((inRange_iff (by omega)).mpr ⟨by simp only at hq1; omega, by simp only at hq2; omega⟩)
    · cases hbq
      exact .inr ((inRange_iff hrn).mpr ⟨by simp only at hq1; omega, by simp only at hq2; omega⟩)
  have hrw : ∀ u < 16, word st'.data.dmem (rowA m i + BitVec.ofNat 64 (8 * u)) =
      word d.dmem (F m + BitVec.ofNat 64 (8 + 8 * u)) := by
    intro u hu
    have hr := List.all_eq_true.mp hrow u (List.mem_range.mpr hu)
    rw [beq_iff_eq] at hr
    rw [hm'.word hwf (r := 1) (sz := 128) (by rw [hreg]; rfl) rfl (by omega), hr]
    exact load_eq (r := 0) rfl hk (by omega)
  refine ⟨fun t ht1 ht2 => ?_, (hb.frame.trans hf).mono fun p h => ?_,
    hb.cf.walk hm' hwf hww (r := 0) (sz := 328) rfl rfl fun q hq hne b sz' hbq => ?_⟩
  · rcases Nat.lt_or_ge t i with h | h
    · exact row_keep2 hpre hf ht1 h h2 (hb.done t ht1 h)
    · obtain rfl : t = i := by omega
      intro u hu
      have e1 := hrw (2 * u) (by omega)
      have e2 := hrw (2 * u + 1) (by omega)
      rw [show 8 * (2 * u) = 16 * u by omega] at e1
      rw [show 8 * (2 * u + 1) = 16 * u + 8 by omega, show 8 + (16 * u + 8) = 16 + 16 * u by omega] at e2
      rw [e1, e2]
      exact hb.scr u hu
  · rcases h with (h | h) | h | h
    · exact .inl (h.mono (by omega))
    · exact .inr h
    · exact .inr h
    · rw [row_eq h1] at h
      exact .inl (h.widen (by omega) (hpre.oNw.mono (by omega)) (by decide))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact absurd rfl hne
    · cases hbq
      exact hap

/-- The pushes' words, as the frame keeps them. -/
theorem popsW {m d : MachineData} (hcf : CallFrame m (F m) (ws m) d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 328 ∧ word d.dmem (F m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hcf.words (272, m.regs.get64 .rbx)
    (by simp only [ws, List.mem_cons, true_or, or_true])⟩
  · exact ⟨by decide, hcf.words (280, m.regs.get64 .r12)
    (by simp only [ws, List.mem_cons, true_or, or_true])⟩
  · exact ⟨by decide, hcf.words (288, m.regs.get64 .r13)
    (by simp only [ws, List.mem_cons, true_or, or_true])⟩
  · exact ⟨by decide, hcf.words (296, m.regs.get64 .r14)
    (by simp only [ws, List.mem_cons, true_or, or_true])⟩
  · exact ⟨by decide, hcf.words (304, m.regs.get64 .r15)
    (by simp only [ws, List.mem_cons, true_or, or_true])⟩
  · exact ⟨by decide, hcf.words (312, m.regs.get64 .rbp)
    (by simp only [ws, List.mem_cons, true_or, or_true])⟩

/-- Every callee-saved register is popped. -/
theorem pops_all {q : Reg64} (hq : calleeSaved q = true) (hn : q ∉ pops.map Prod.fst) : False := by
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact hn (by simp only [pops, List.map_cons, List.map_nil, List.mem_cons]; simp)

section
variable [Host]

/-- **The copy**: the scratch into chunk `i`; the next head, or the return. -/
theorem exitStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hI : Inner k m i 8 st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  obtain ⟨hpc, hb⟩ := hI
  simp only [↓reduceIte] at hpc
  have h1 := hb.ge
  have h2 := hb.lt
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at o0
  unfold Apart at oK
  have ri := row_nat hpre h1 h2
  obtain ⟨hrm, hrn, -⟩ := rowGeo hpre hb
  have hk : Mapped st.data.dmem (F m) 328 := hpre.kMap.of_kept hb.cf.kept
  let E := EX st.data m i
  have hwf : E.WF := by env_with [⟨hk, hpre.kNw⟩, ⟨hrm, hrn⟩] [oK, ri, o0, h1, h2] using [E, EX]
  have hal : BinOp.apply .add .W64 (st.data.regs.get64 .r8)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 7)) = rowA m i := by
    have hi : i < 2 ^ 64 := by have := hpre.big; omega
    rw [hb.r8, hb.rsi, shl_ofNat _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
      show i * 2 ^ 7 = 128 * i by omega]
    rfl
  have hm : Match E SE st.data := by
    match_with using [SE] [hb.rsp] []
    show _ = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := rowA m i) (n := 128) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hal
  ok_split wE_ok with e0k e0si e0bx e0sp e0row e0ww e0rg e1sp e1pop e1row e1ww e1rg
  refine walk_then hp wE hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hne : i + 1 ≠ eOf m := by
      have h0 : (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rcx)) = true := hc.1
      simp only [CmpOp.apply, low_W64, hb.r14, hb.rcx, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h0
      intro h
      apply h0
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.big; omega)]
      exact h
    obtain ⟨hdone, hfr, hcf⟩ := afterE hpre hb hwf _ st' hm' e0row e0ww e0rg
    have hk' : ∀ q ∈ [Reg64.rcx, .rdi, .r8, .r10, .r11, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => kreg hm' e0k hq
    exact ⟨hpc', by omega, by omega, (hk' .rcx (by simp)).trans hb.rcx, (hk' .r8 (by simp)).trans hb.r8,
      (hk' .r10 (by simp)).trans hb.r10, (hk' .r11 (by simp)).trans hb.r11,
      (hm'.regs .rbx _ e0bx).trans hb.rbx, (hk' .rdi (by simp)).trans hb.rdi,
      (hm'.regs .rsi _ e0si).trans hb.r14, (hm'.regs .rsp _ e0sp).trans (eval_ptr rfl 120), hcf, hdone, hfr⟩
  · have heq : i + 1 = eOf m := by
      have h0 : (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rcx)) = false := hc.1
      simp only [CmpOp.apply, low_W64, hb.r14, hb.rcx, Bool.not_eq_false', beq_iff_eq] at h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.big; omega)] at this
      exact this
    obtain ⟨hdone, hfr, hcf⟩ := afterE hpre hb hwf _ st' hm' e1row e1ww e1rg
    exact ⟨exit_ret (r := 0) rfl hk (o := 320) (by decide)
      (hb.cf.words (320, word m.dmem (rspOf m))
        (by simp only [ws, List.mem_cons, true_or, or_true])) hpc',
      exit_rsp hm' rfl e1sp (k := 328) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t ht1 ht2 => hdone t ht1 (by omega), by rw [← heq]; exact hfr,
      exit_saved hm' rfl hk e1pop (popsW hb.cf) (fun q hq hn => (pops_all hq hn).elim), hcf.kept, hcf.df⟩

end

end

end X86.Pilot.NC32
