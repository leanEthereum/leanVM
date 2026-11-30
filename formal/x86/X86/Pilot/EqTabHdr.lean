module

public import X86.Pilot.EqTabKit
public import X86.Pilot.EqTableSerial

/-!
# `multilinear::eq_table`: `low[0] = 1`, then the first outer head

From `calloc`'s return (`AtB`): the null test (the block is not null), `low[0]`'s low word, the loop's registers, the
reduction table into XMM0.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El eqT TblAt outOf rP nOf rV eqT_zero addB)
open X86.Pilot.LayerMulAdd (tV tVal tV_val)
open X86.Pilot.FromElemUsize (zero_test word_zero)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- After `calloc`: the frame, `low[0]`, the table. -/
abbrev EB (m d : MachineData) (q : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 120), (q, 16), (T2, 16)] (fun _ => 0) 0

/-- **The header**: from `calloc`'s return to the first outer head. -/
theorem hdrStep {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {q : BitVec 64}
    (st : MachineState) (hA : AtB D k m q st) : Eventually (stepX) (OHead D k m q 0) st := by
  obtain ⟨hBN, hBm, hBn, hBG, hBo, hBr⟩ := frame hpre
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hc := hA.com
  have hF := hc.fresh
  have hk := hc.cf.kept
  have t2 := hpre.t2
  have aBq : Apart q 16384 (B m) 120 := hc.apart hBm (by decide) hBn
  have aTq : Apart q 16384 T2 16 := hc.apart t2.map (by decide) t2.nw
  have aBT : Apart (B m) 120 T2 16 := (Tbl.sub t2 (by rw [hBN, kN]; omega) (by rw [hBN, kN]; omega)).symm
  obtain ⟨tw0, tw8⟩ := t2.words hpre hc.frame
  have hBm2 : Mapped st.data.dmem (B m) 120 := hBm.of_kept hk
  have tMap2 : Mapped st.data.dmem T2 16 := t2.map.of_kept hk
  have hq16 : Mapped st.data.dmem q 16 := hF.2.2.1.mono (by decide)
  have hqn : NoWrap q 16 := hF.1.mono (by decide)
  have hwf : (EB m st.data q).WF := by
    have a1 := aBq
    have a2 := aTq
    have a3 := aBT
    unfold Apart at a1 a2 a3
    exact Env.wf_of ⟨⟨hBm2, hBn⟩, ⟨hq16, hqn⟩, ⟨tMap2, t2.nw⟩, trivial⟩ (by pairwise_apart)
  have h0 : Match (EB m st.data q) (init [120, 16, 16] [(.rsp, .ptr 0 8)] [(tblL, 2)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ ⟨rfl, trivial⟩
      trivial trivial
  have hm : Match (EB m st.data q) SB st.data := by
    refine ((h0.withAlign ?_).withKnownWords ?_).withAlias ?_
    · rw [Env.base_eq (b := T2) (n := 16) rfl]
      exact t2.al
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, T2, 16, rfl, tMap2.shift (by decide), by rw [BitVec.add_zero]; exact tw0.trans rfl⟩
      · exact ⟨rfl, T2, 16, rfl, tMap2.shift (by decide), tw8.trans rfl⟩
    · show st.data.regs.get64 .rax = _
      rw [Env.base_eq (b := q) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hA.rax
  ok_split wB_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_,
    fun st' ⟨hm', hc0, hpc'⟩ => .done _ ?_, trivial⟩
  · exact absurd (hA.rax.symm.trans ((zero_test .rax true hc0.1).mp rfl)) hc.q0
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange q 8) := by
    have h := hm'.sameOutside_range hwf b2 (r := 1) (sz := 16) (lo := 0) (hi := 8) rfl (hqn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk' := hm'.kept hwf
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun j hj h =>
    not_inRange_of_apart (hF.2.2.2.symm.mono (Nat.le_refl _) (by decide)) base_nw (hF.1.mono (by decide)) hj h
  have hz : ∀ j, 8 ≤ j → j + 8 ≤ 16384 → word st'.data.dmem (q + BitVec.ofNat 64 j) = 0 := by
    intro j h1 h2
    have hFn := hF.1
    unfold NoWrap at hFn
    rw [hf.word fun i hi => ?_]
    · refine word_zero (hF.2.2.1.shift (o := j) (by omega)) fun i hi => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA.zero _ (by omega)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hF.1.mono (by decide)), toNat_add_ofNat _ _ (by omega)]
      omega
  have kr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st'.data r = reg st.data r := fun r hr =>
    hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp b11 r hr))
  refine ⟨hpc', by decide, ⟨?_, (kr .rbx (by simp)).trans hA.rbx, hm'.regs .rcx _ b5, hm'.regs .rdx _ b6,
    (hm'.regs .rsi _ b7).trans hA.r14,
    hm'.regs .rdi _ b8, (hm'.regs .r12 _ b10).trans hA.rax, (kr .r15 (by simp)).trans hA.r15⟩,
    ⟨hc.q0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, by rw [hlv]; exact hc.lq,
      fun a ha => (hlv a).trans (hc.lv a ha), (hc.frame.trans hf).mono fun a ha => ?_,
      hc.cf.walk hm' hwf b2 (r := 0) (sz := 120) rfl rfl fun qq hqq hne b sz' hbq => ?_, fun r hr => ?_⟩,
    (hm'.regs .rsp _ b9).trans (eval_ptr rfl 8), (hm'.vregs .mm0 _ b12).trans (tV_val _), fun j hj => ?_⟩
  · refine (hm'.regs .rax _ b4).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rax) = _
    rw [addB, show st.data.regs.get64 .rax = q from hA.rax]
    exact BitVec.add_comm _ _
  · rcases ha with ha | ha
    · exact ha
    · have := (inRange_iff (hqn.mono (by decide)) |>.mp ha)
      exact .inr (.inr (fresh_none hF ((inRange_iff hF.1).mpr (by have := hF.1; unfold NoWrap at this; omega))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqq
    subst hqq
    cases hbq
    show Apart q 8 (B m) 120
    exact aBq.mono (by decide) (Nat.le_refl _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (kr .rbp (by simp)).trans (hc.cs .rbp (by simp))
    · exact (kr .r13 (by simp)).trans (hc.cs .r13 (by simp))
  · rw [eqT_zero]
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte, Nat.mul_zero, BitVec.add_zero]
      refine ⟨?_, hz 8 (by decide) (by decide)⟩
      have e := hm'.word hwf (r := 1) (sz := 16) (o := 0) (by rw [b3]; rfl) rfl (by decide)
      rw [BitVec.add_zero, b1] at e
      exact e
    · simp only [h0, ↓reduceIte]
      refine ⟨by rw [hz (16 * j) (by omega) (by omega)], ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hz (16 * j + 8) (by omega) (by omega)]

end

end

end X86.Pilot.EqTab
