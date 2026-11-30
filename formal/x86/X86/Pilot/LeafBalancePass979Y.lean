module

public import X86.Pilot.LeafBalancePass979K

/-!
# `prove_balance`: back from `__rust_alloc` to the pass's `dispatch` (1071 to 1095)

Walk `wY` (null refuted): the capacity at 40, the partials' pointer at 8 and in `dispatch`'s closure (672), the call's
registers. `step1071`: `A1071` to `P1095`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem agIn {d d' : DataMem} {m : MachineData} {o n : Nat} (h : Ag d d' (fa m o) n) (i : Nat) (hi : i + 8 ≤ n) :
    word d' (fa m (o + i)) = word d (fa m (o + i)) := by
  have := h.word (o := i) hi
  rwa [at_fa] at this

/-- The walks' words through steps keeping their four frame ranges. -/
theorem wsKeep {d d' d0 : DataMem} {m : MachineData} {L : LSt} (hw : WordsAt d (B m) (wkWs m L ++ viewWs d0 m L))
    (a1 : Ag d d' (fa m 656) 16) (a2 : Ag d d' (fa m 1088) 16) (a3 : Ag d d' (fa m 1568) 96)
    (a4 : Ag d d' (fa m 1688) 40) : WordsAt d' (B m) (wkWs m L ++ viewWs d0 m L) := by
  have hW : ∀ q ∈ wkWs m L ++ viewWs d0 m L, word d (fa m q.1) = q.2 := hw
  intro q hq
  show word _ (fa m q.1) = q.2
  refine Eq.trans ?_ (hW q hq)
  simp only [wkWs, viewWs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hq
  rcases hq with hq | ⟨t, ht, hq⟩
  · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact agIn a1 0 (by decide)
    · exact agIn a1 8 (by decide)
    · exact agIn a2 0 (by decide)
    · exact agIn a2 8 (by decide)
    · exact agIn a4 0 (by decide)
    · exact agIn a4 8 (by decide)
    · exact agIn a4 16 (by decide)
    · exact agIn a4 24 (by decide)
    · exact agIn a4 32 (by decide)
  · rcases LeafBalanceRound.t3_cases ht with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact agIn a3 0 (by decide)
    · exact agIn a3 8 (by decide)
    · exact agIn a3 16 (by decide)
    · exact agIn a3 24 (by decide)
    · exact agIn a3 32 (by decide)
    · exact agIn a3 40 (by decide)
    · exact agIn a3 48 (by decide)
    · exact agIn a3 56 (by decide)
    · exact agIn a3 64 (by decide)
    · exact agIn a3 72 (by decide)
    · exact agIn a3 80 (by decide)
    · exact agIn a3 88 (by decide)

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **Back from `__rust_alloc` to the pass's `dispatch`.** -/
theorem step1071 (hK : 32 ≤ K) (hp : Placed code k) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {p : BitVec 64}
    {st : MachineState} (h : A1071 C I k K m al be point ls lam j r L chi p st) :
    Eventually stepX (P1095 C I k K m al be point ls lam j r L chi p) st := by
  have hrc := h.rc
  have hbd := hrc.bd
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by obtain ⟨g1, -⟩ := geo hpre; rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S0 st.data := by match_with using [S0] [hrsp] [hal]
  have hreg0 : E.regions[0]? = some (b0 m, 2400) := rfl
  ok_split wY_ok with k1 fc1 l72 di1 dx1 r121 si1 sp1 ww1 rg1
  walk_open hp wY hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd (h.rax.symm.trans (zeroS_of hc1.1)) h.pG.1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 40, 48), (0, 72, 80), (0, 704, 744)]) :=
    frR hm1 hwf ww1 (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
  obtain ⟨hrn, hrcE, hown1, hagL1⟩ := frameStepN hK hpre hrc.toRN h.own (by decide) (by decide) hf1 (hm1.kept hwf)
    (hsp1.trans (b0_add m)) (reg_all hm1 k1 (q := .rbp) (by simp)) hm1.df
  have wR : ∀ o, o + 40 ≤ 2400 → word st1.data.dmem (fa m o) = (loadSym wY.S1.mem 0 (o + 32) 8).eval E :=
    fun o h2 => wordE hwf hm1 rg1 hreg0 h2
  simp only [foldC, Bool.and_eq_true, beq_iff_eq] at fc1
  obtain ⟨⟨⟨⟨⟨f704, f712⟩, f720⟩, f728⟩, f736⟩, f40⟩ := fc1
  have hws : WordsAt st1.data.dmem (B m) (wkWs m L ++ viewWs st.data.dmem m L ++ pWs m L p) := by
    have hk := wsKeep h.ws (fwAg hK hpre hf1 (by decide) (by decide)) (fwAg hK hpre hf1 (by decide) (by decide))
      (fwAg hK hpre hf1 (by decide) (by decide)) (fwAg hK hpre hf1 (by decide) (by decide))
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hk q hq
    show word _ (fa m q.1) = q.2
    simp only [pWs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (wR 8 (by decide)).trans (by rw [show 8 + 32 = 40 from rfl, f40]; exact h.rax)
    · refine (wR 40 (by decide)).trans ?_
      rw [show 40 + 32 = 72 from rfl, l72]
      simp only [h.mx, ↓reduceIte]
      exact h.r12
    · exact (wR 672 (by decide)).trans (by rw [show 672 + 32 = 704 from rfl, f704]; exact ptrE hreg0 79)
    · exact (wR 680 (by decide)).trans (by rw [show 680 + 32 = 712 from rfl, f712]; exact ptrE hreg0 656)
    · exact (wR 688 (by decide)).trans (by rw [show 688 + 32 = 720 from rfl, f720]; exact ptrE hreg0 664)
    · exact (wR 696 (by decide)).trans (by rw [show 696 + 32 = 728 from rfl, f728]; exact ptrE hreg0 1088)
    · exact (wR 704 (by decide)).trans (by rw [show 704 + 32 = 736 from rfl, f736]; exact h.rax)
  exact .done _ (px1095 h.src hrn hrcE hown1
    (fun r hr => hagL1 r (List.mem_append_right _ (List.mem_append_left _ hr))) (qag_fw hK hpre hf1 (by decide))
    (fwAg hK hpre hf1 (by decide) (by decide)) (fwAg hK hpre hf1 (by decide) (by decide))
    (fwAg hK hpre hf1 (by decide) (by decide)) hws hpc1
    ((reg_of hm1 di1).trans h.r12) (callOf13 hpre hm1 si1)
    ((reg_of hm1 dx1).trans (ptrE hreg0 672)) ((reg_of hm1 r121).trans (ptrE hreg0 672))
    ((reg_all hm1 k1 (q := .rbx) (by simp)).trans h.rbx) ((reg_all hm1 k1 (q := .r15) (by simp)).trans h.r15)
    ((reg_all hm1 k1 (q := .r14) (by simp)).trans h.r14) ((reg_all hm1 k1 (q := .r13) (by simp)).trans h.r13)
    (fun h0 => absurd h0 h.mx) (fun _ => h.pG))

end

end

end X86.Pilot.LeafBalanceRound
