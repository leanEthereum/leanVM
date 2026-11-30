module

public import X86.Pilot.LeafBalancePass979A

/-!
# `prove_balance`: the setup from `r`'s splat to the pass's `dispatch` (979 to 1095)

`step979`: the divisions (`chain979`), then walk `wX3` (the views, their counts' max, the blocks): with no task straight
to the call (the partials dangling, 8); else `__rust_alloc` (`allocTo1071`) and walk `wY` (`step1071`). `s979`:
`S979`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- **The setup** (979 to 1095). -/
theorem step979 (hK : 40 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt}
    {chi : List V} {st : MachineState} (h : P979 C I k K m al be point ls lam j r L chi st) :
    Eventually stepX (fun st' => ∃ p, P1095 C I k K m al be point ls lam j r L chi p st') st := by
  have hK32 : 32 ≤ K := by omega
  have hrc := h.rc
  have hbd := hrc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK32
  obtain ⟨fM, fN⟩ := frame_ok hpre hK32 hbd
  have hwf : (E979 k m st).WF := by env_with [⟨fM, fN⟩] [] using [E979]
  obtain ⟨-, -, vM, vB, v192, hmb⟩ := x3vals hK32 hpre h
  have hreg0 : (E979 k m st).regions[0]? = some (b0 m, 2400) := rfl
  refine (chain979 hK32 hp hpre h).bind fun st2 ⟨hm2, hpc2⟩ => ?_
  ok_split wX3_S0 with k0 v0 pc0 ec0 l6880 l6960 rg0 r150 bx0 ww0 sp0 fc0 l720 di0 dx0 r120 si0
  ok_split wX3_S1 with k1 v1 pc1 ec1 l6881 l6961 rg1 r151 bx1 ww1 sp1 ra1 r121 di1 si1 wx1
  walk_open hp wX3 hwf hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · -- no task: straight to `dispatch`
    have hmx0 : mxN L = 0 := by
      have e : (SBool.cmp .eq .W64 (.bin .and .W64 mxS mxS) (.lit 0)).eval (E979 k m st) = true := hc3.1
      have e2 := congrArg BitVec.toNat ((vM.symm.trans (zeroS_of e)))
      rwa [lt64 (by omega)] at e2
    have hf1 : SameOutside st.data.dmem st3.data.dmem (FW m limX) := frR hm3 hwf ww0 (r := 0) rfl rfl
    have hrsp3 : rspOf st3.data = B m := ((reg_of hm3 sp0).trans (ptrE hreg0 0)).trans (BitVec.add_zero _)
    obtain ⟨hrn, hrcE, hown3, hagL3⟩ := frameStepN hK32 hpre hrc.toRN
      (Z := spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))
      (by simpa only [List.append_assoc] using h.own) (by decide) (by decide) hf1 (hm3.kept hwf) hrsp3
      (reg_all hm3 k0 (q := .rbp) (by simp)) hm3.df
    have hparB : parB L 8#64 = [] := by simp only [parB, hmx0, ↓reduceIte]
    have wR : ∀ o, o + 40 ≤ 2400 →
        word st3.data.dmem (fa m o) = (loadSym wX3.S0.mem 0 (o + 32) 8).eval (E979 k m st) :=
      fun o h2 => wordE hwf hm3 rg0 hreg0 h2
    simp only [foldC, Bool.and_eq_true, beq_iff_eq] at fc0
    obtain ⟨⟨⟨⟨⟨f704, f712⟩, f720⟩, f728⟩, f736⟩, f40⟩ := fc0
    have hws : WordsAt st3.data.dmem (B m) (wkWs m L ++ viewWs st.data.dmem m L ++ pWs m L 8#64) := by
      have hw := walkWs hK32 hpre h hwf hm3 rg0 v0 pc0 ec0 l6880 l6960
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hw q hq
      show word _ (fa m q.1) = q.2
      simp only [pWs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (wR 8 (by decide)).trans (by rw [show 8 + 32 = 40 from rfl, f40]; rfl)
      · refine (wR 40 (by decide)).trans ?_
        rw [show 40 + 32 = 72 from rfl, l720]
        simp only [hmx0, ↓reduceIte]
        rfl
      · exact (wR 672 (by decide)).trans (by rw [show 672 + 32 = 704 from rfl, f704]; exact ptrE hreg0 79)
      · exact (wR 680 (by decide)).trans (by rw [show 680 + 32 = 712 from rfl, f712]; exact ptrE hreg0 656)
      · exact (wR 688 (by decide)).trans (by rw [show 688 + 32 = 720 from rfl, f720]; exact ptrE hreg0 664)
      · exact (wR 696 (by decide)).trans (by rw [show 696 + 32 = 728 from rfl, f728]; exact ptrE hreg0 1088)
      · exact (wR 704 (by decide)).trans (by rw [show 704 + 32 = 736 from rfl, f736]; rfl)
    exact .done _ ⟨8#64, px1095 h.src hrn hrcE (by rw [hparB, List.append_nil]; exact hown3)
      (fun r hr => hagL3 r (List.mem_append_right _ hr)) (qag_fw hK32 hpre hf1 (by decide))
      (fwAg hK32 hpre hf1 (by decide) (by decide)) (fwAg hK32 hpre hf1 (by decide) (by decide))
      (fwAg hK32 hpre hf1 (by decide) (by decide)) hws hpc3
      ((reg_of hm3 di0).trans vB) (callOf13 hpre hm3 si0)
      ((reg_of hm3 dx0).trans (ptrE hreg0 672)) ((reg_of hm3 r120).trans (ptrE hreg0 672))
      ((reg_of hm3 bx0).trans v192) ((reg_of hm3 r150).trans vM)
      ((reg_all hm3 k0 (q := .r14) (by simp)).trans h.r14) ((reg_all hm3 k0 (q := .r13) (by simp)).trans h.r13)
      (fun _ => rfl) (fun hne => absurd hmx0 hne)⟩
  · -- `__rust_alloc(192 blocks, 8)`
    have hmx : mxN L ≠ 0 := by
      have e : (SBool.cmp .eq .W64 (.bin .and .W64 mxS mxS) (.lit 0)).eval (E979 k m st) = false := hc3.1
      have e2 := LeafBalanceDrop.cmp0and_false e
      rw [vM] at e2
      intro h0
      rw [h0] at e2
      exact e2 rfl
    have hbl : blkN L ≤ 128 := by unfold blkN; omega
    have hf1 : SameOutside st.data.dmem st3.data.dmem (FW m limX1) := frR hm3 hwf wx1 (r := 0) rfl rfl
    have hk1 := hm3.kept hwf
    have hsp1 : rspOf st3.data = b0 m + BitVec.ofNat 64 24 := (reg_of hm3 sp1).trans (eval_ptr hreg0 24)
    have hs1 : (rspOf st3.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hsi : st3.data.regs.get64 .rsi = 8#64 := by rw [reg_of hm3 si1]; rfl
    have hsize : RustAlloc.sizeOf st3.data = 192 * blkN L := by
      show (st3.data.regs.get64 .rdi).toNat = _
      rw [reg_of hm3 di1, v192, lt64 (by omega)]
    have hWn : (RustAlloc.W st3.data).toNat = (B m).toNat - 40 - stack := by
      unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
    obtain ⟨wM, wN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk1
      (b := RustAlloc.W st3.data) (n := stack + 40) (by rw [hWn, g4]; omega) (by rw [hWn, g4, g5]; omega)
    have hP : RustAlloc.Pre st3.data := by
      refine ⟨by show (st3.data.regs.get64 .rsi).toNat = 2 ^ (st3.data.regs.get64 .rsi).toNat.log2; rw [hsi]; rfl,
        by omega, wM, wN, ?_, hm3.df.trans (hbd.df.trans hpre.stk.df)⟩
      exact apart_in (LeafBalanceStepKit.stack_ok hpre).2.symm (by rw [hWn, g4]; omega)
        (by rw [hWn, g4, g5]; omega) |>.symm
    refine call_leaf hpc3 hc.ra hP fun st4 hpc4 hsp4 hq => ?_
    exact (step1071 hK32 hp hpre (allocTo1071 hK hpre h hf1 hk1 hsp1
      (walkWs hK32 hpre h hwf hm3 rg1 v1 pc1 ec1 l6881 l6961) ((reg_of hm3 r121).trans vB)
      ((reg_of hm3 bx1).trans v192) ((reg_of hm3 r151).trans vM)
      ((reg_all hm3 k1 (q := .r13) (by simp)).trans h.r13) ((reg_all hm3 k1 (q := .r14) (by simp)).trans h.r14)
      (reg_all hm3 k1 (q := .rbp) (by simp)) hm3.df hmx hsize hpc4 hsp4 hq)).mono fun st5 h5 => ⟨_, h5⟩

/-- **`S979`.** -/
theorem s979 (hK : 40 ≤ K) : S979 C I k K Kc Kg D :=
  fun hp hc _ hpre _ _ _ _ _ _ _ _ _ _ h => step979 hK hp hc hpre h

end

end

end X86.Pilot.LeafBalanceRound
