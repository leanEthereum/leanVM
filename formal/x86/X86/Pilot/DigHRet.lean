module

public import X86.Pilot.DigHTurnS

/-!
# `hints::digit_hints`: the return

`toRet`: after the last group, the header moved to `out`, the pops, the postcondition. `turnS`: the store's walk to
the next group's head or the return.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The return** after the last group. -/
theorem toRet {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st st' : MachineState} (hS : St k m g st)
    (hwf : (ES m st.data g).WF) (hm' : Match (ES m st.data g) wS.S1 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 96 8).eval (ES m st.data g)))
    (h1 : lenOf m - g * szOf m - gl m g = 0) : Ret m st' := by
  have hP := hS.pt
  have hM := hP.mem
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  ok_split wS_ok with st0 sww0 sks0 sbx0 ssp0 s150 st1 sww1 spop ssp1 so0 so8 so16
  have hX := sfr hpre hS hwf hm' sww1 (Z := fun q => InRange (outOf m) 24 q) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨rfl, fun _ h => h⟩))
  obtain ⟨hl', hel, hw24⟩ := slen hpre hS hwf hm' st1
  obtain ⟨hvr, hels, hfr, hc0, hp0⟩ := hM.storeOut hpre hS.room hX (hm'.kept hwf) hl' hel
  have hlast : g + 1 = nG m := (ng_last hpre.s1 hP.lt).mpr (by unfold gl at h1; omega)
  have hst2 : stOk wS.S1 = true := st1
  simp only [stOk, Bool.and_eq_true, beq_iff_eq] at hst2
  have hrg := hst2.2
  have hwo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wS.S1.mem 2 o 8).eval (ES m st.data g) :=
    fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [hrg]; rfl) rfl ho
  have hlB : ∀ o, o + 8 ≤ 104 → (ES m st.data g).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBm ho
  have hwc : word st'.data.dmem (outOf m) = word st'.data.dmem (hv m) := by
    have := hwo 0 (by decide)
    rw [BitVec.add_zero, so0] at this
    rw [this, hc0]
    exact hlB 8 (by decide)
  have hwp : ptrAt st'.data.dmem (outOf m) = ptrAt st'.data.dmem (hv m) := by
    unfold ptrAt
    rw [hwo 8 (by decide), so8]
    show (ES m st.data g).load 0 16 8 = _
    rw [hlB 16 (by decide), show word st'.data.dmem (hv m + BitVec.ofNat 64 8) = ptrAt st.data.dmem (hv m) from hp0]
    unfold ptrAt hv
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hwl : lenAt st'.data.dmem (outOf m) = lenAt st'.data.dmem (hv m) := by
    unfold lenAt
    rw [hwo 16 (by decide), so16, hhv, hw24]
    show (BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1)).toNat = _
    rw [hP.rbx, addN]
  have hcap' : capAt st'.data.dmem (outOf m) = capAt st'.data.dmem (hv m) := by unfold capAt; rw [hwc]
  have hA : capAt st'.data.dmem (hv m) ≠ 0 →
      Apart (ptrAt st'.data.dmem (hv m)) (capAt st'.data.dmem (hv m) * 16) (outOf m) 24 := fun hc => by
    obtain ⟨-, -, -, o4, -, -⟩ := hvr.vec.own hc
    exact apart_of_out o4 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) (by decide) fun i hi hin => by
      obtain ⟨j, hj, hj'⟩ := in_split hin
      have := hpre.oM i hi
      rw [hj', hvr.nb j hj not_in0] at this
      exact absurd this (by decide)
  have hret : word st.data.dmem (B m + BitVec.ofNat 64 96) = word m.dmem (rspOf m) :=
    hP.words (96, word m.dmem (rspOf m)) (by simp [ws])
  refine ⟨exit_ret (r := 0) rfl hBm (o := 96) (by decide) hret hpc',
    exit_rsp hm' rfl ssp1 (k := 104) (by unfold B; rw [show BitVec.ofNat 64 104 = BitVec.ofNat 64 96 +
      BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, r_add]), VecRel.move hvr hwc hwp hwl hA,
    by rw [hwp, hwl, hels, hlast], hfr.mono fun q hq => by rw [hwp, hcap']; exact hq,
    exit_saved hm' (r := 0) rfl hBm spop (fun p hp => ?_) (fun q hq hn => ?_), hM.kept.trans (hm'.kept hwf),
    hm'.df.trans hP.df⟩
  · have hm6 : p ∈ pushes := hp
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hP.words (48, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hP.words (56, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hP.words (64, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hP.words (72, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hP.words (80, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hP.words (88, reg m .rbp) (by simp [ws])⟩
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn


/-- **The store's walk**: to the next group's head or the return. -/
theorem turnS {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState}
    (hS : St k m g st) : Eventually stepX (fun st' => Ret m st' ∨ OH k m (g + 1) st') st := by
  obtain ⟨hwf, hm⟩ := ES_ok hpre hS
  have hP := hS.pt
  have hgle := gl_le (m := m) g
  have hgs := (ng_iff hpre.s1 g).mp hP.lt
  obtain ⟨hct, -⟩ := rem_test (ES m st.data g) (a := lenOf m - g * szOf m) (b := gl m g) (Nat.min_le_right _ _)
    (by have := len_lt m; omega) hP.r15 hS.r14
  refine walk_then hp wS hwf (by walk_ret) hS.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have h1 := hc'.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact toHead hpre hS hwf hm' hpc' h1
  · have h1 := hc'.1
    dsimp only at h1
    rw [hct] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    exact toRet hpre hS hwf hm' hpc' h1

end

end X86.Pilot.DigH
