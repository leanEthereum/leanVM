module

public import NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel.Names
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Entry

/-!
# `each_row` with `final_level`'s closure: into the loop

`b3` stores the table's count at 32 and tests the queries' count: none, `Some(())`
(`exit_step`). `b4` stores the `What`s' address, the table's pairs' address and the folded
scalars' count in the frame, X26 the queries' bytes, X27 the table's count: the loop's invariant
before query `0`.
-/

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfFinalLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

variable [Host] {k : Nat}

/-- **From `b3` into the loop.** -/
theorem start_step (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (h : AtB3 m0 m)
    (cont : ∀ m', Inv rows m0 0 m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b5Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b3Offset)⟩ := by
  have hstk := hpre.1.1
  have hS : 3680 ≤ m0.regs.SP.toNat := hstk.2.1
  have hargs := hpre.2.1
  have hl := lay hpre
  have hbt : (fb m0).toNat = m0.regs.SP.toNat - 2448 := hl.base_F
  have hSPb : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hsin := pre_sin hpre
  -- `b3`
  let env3 := Env.ofMachine m [(fb m0, 2448)]
  have hwf3 : env3.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ h.fr.kept _ (Ring.frame_mapped hstk (by decide) i hi),
        Ring.base_noWrap (by omega)⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm3 : Match env3 frameS m :=
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hstk (by decide) rfl, trivial⟩
      (by rw [h.fr.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  have hk3 : b3.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b3Offset) :=
    b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk3 run_b3 hwf3 hm3 fun st6 hm6 hpc6 ↦ ?_
  have hl3 : EachRow.Lay m0 2448 eachRowFinalStack 32 40 := ⟨by decide, by decide, by decide, hS⟩
  have hs6 : SameOutside m.dmem st6.data.dmem (EachRow.Hit m0 2448 eachRowFinalStack 32 40) :=
    EachRow.hit_of_block hl3 hm6 hwf3 (by decide)
  have hfr6 : FR m0 st6.data :=
    EachRow.fr_hit hl3 h.fr (Match.sp_eq hm3 hm6 rfl) (hm6.kept hwf3) hs6 (by decide)
  have k6 : ∀ r, (after b3 frameS).reg r = some (.reg r) →
      st6.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦
    (rv hm6 (by rw [← after_eq run_b3]; exact hr)).trans rfl
  have hlen6 : WordAt st6.data.dmem (fb m0 + BitVec.ofNat 64 32) (tableOf m0).size.toUInt64 := by
    have := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm6 (r := 0) (o := 32) rfl (by decide)
      (v := .reg .X27) (by decide)
    rw [show UInt64.ofBitVec ((Sym.reg .X27).eval env3) = _ from (rfl : _ = m.regs.getXReg .X27),
      h.x27] at this
    exact this
  have hcopy6 : PairsAt st6.data.dmem (fb m0 + BitVec.ofNat 64 40) (tableOf m0).toList := by
    refine EachRow.keep_frame hl3 hs6 (.inr ⟨le_rfl, ?_⟩) h.copy
    rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords, Array.length_toList]
    have := h.tlen
    omega
  have hqs : (qsOf m0).size = m0.regs.X2.toNat := qs_size
  have hc6 : ((SBool.cmp .eq .W64 (.reg .X26) (.lit 0)).eval env3) =
      decide ((qsOf m0).size = 0) := by
    sym_simp
    show (decide ((m.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 0)) = _
    rw [h.x26, hqs]
    by_cases hz : m0.regs.X2.toNat = 0
    · simp [show m0.regs.X2 = 0 from UInt64.toNat_inj.mp hz]
    · simp only [hz, decide_false, decide_eq_false_iff_not]
      intro he
      exact hz (by rw [← UInt64.toNat_toBitVec, he]; rfl)
  simp only [PcOk, hc6] at hpc6
  by_cases hz : (qsOf m0).size = 0
  · -- no queries
    simp only [hz, decide_true, ↓reduceIte] at hpc6
    rw [show Labels.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_8 =
        Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b16Offset) from
      hp.label (j := NativeRustcVmArm.Vm.EachRowOfFinalLevel.b16Offset)
        NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_8_at] at hpc6
    obtain ⟨d6, pc6⟩ := st6
    simp only at hpc6
    subst hpc6
    exact exit_step hp hpre hfr6 true (EachRow.all_of (j := 0) (by omega)
      fun i _ hi ↦ absurd hi (Nat.not_lt_zero _))
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
  -- `b4`
  let env4 := Env.ofMachine st6.data [(fb m0, 2448), (m0.regs.SP.toBitVec, 8)]
  have hwf4 : env4.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hfr6.kept _ (Ring.frame_mapped hstk (by decide) i hi),
        Ring.base_noWrap (by omega)⟩, ⟨fun i hi ↦ hfr6.kept _ (hargs.1 i hi), hargs.2⟩, trivial⟩
      (List.pairwise_pair.mpr (Or.inl (by
        show (fb m0).toNat + 2448 ≤ m0.regs.SP.toBitVec.toNat
        omega)))
  have hm4 : Match env4 argS st6.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hstk (by decide) rfl, rfl,
        fun h ↦ absurd h (by decide), trivial⟩
      (by rw [hfr6.sp]; simp [Sym.eval])
      ⟨by
        show (st6.data.regs.getXReg .X25).toBitVec = _
        rw [k6 .X25 rfl, h.x25]
        rfl, trivial⟩ trivial trivial
      ⟨by
        show fb m0 + BitVec.ofInt 64 2448 = m0.regs.SP.toBitVec + BitVec.ofInt 64 0
        simp only [fb, base]
        bv_omega, trivial⟩
  have hk4 : b4.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b4Offset) :=
    b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk4 run_b4 hwf4 hpc6 hm4 fun st7 hm7 hpc7 ↦ ?_
  obtain ⟨d7, pc7⟩ := st7
  simp only [PcOk] at hpc7
  subst hpc7
  have hl4 : EachRow.Lay m0 2448 eachRowFinalStack 8 32 := ⟨by decide, by decide, by decide, hS⟩
  have hs7 : SameOutside st6.data.dmem d7.dmem (EachRow.Hit m0 2448 eachRowFinalStack 8 32) :=
    EachRow.hit_of_block hl4 hm7 hwf4 (by decide)
  have hfr7 : FR m0 d7 :=
    EachRow.fr_hit hl4 hfr6 (Match.sp_eq hm4 hm7 rfl) (hm7.kept hwf4) hs7 (by decide)
  have k7 : ∀ r, (after b4 argS).reg r = some (.reg r) →
      d7.regs.getXReg r = st6.data.regs.getXReg r := fun r hr ↦
    (rv hm7 (by rw [← after_eq run_b4]; exact hr)).trans rfl
  have hb0 : env4.regions[0]? = some (fb m0, 2448) := rfl
  have hlt32 : (tableOf m0).size < 32 := by have := h.tlen; omega
  have hx27' : env4.regs .X27 = (tableOf m0).size.toUInt64.toBitVec := by
    show (st6.data.regs.getXReg .X27).toBitVec = _
    rw [k6 .X27 rfl, h.x27]
  have hult : ((tableOf m0).size.toUInt64.toBitVec).ult (BitVec.ofNat 64 32) = true := by
    rw [toBitVec_ult_ofNat (by decide), natCast_toUInt64_toNat (by omega)]
    simp [hlt32]
  have hw : ∀ (o : Nat) (v : Sym), o + 8 ≤ 2448 →
      (∀ i < 8, findWrite 0 (o + i) (after b4 argS).mem = some (v, i)) →
      WordAt d7.dmem (fb m0 + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env4)) :=
    fun o v ho hv ↦ NativeRustcVmArm.Sumcheck.Match.wordAt_write hm7 hb0 ho
      (by rw [← after_eq run_b4]; exact hv)
  refine cont d7 ⟨hfr7, ⟨?_, ?_, ?_, ⟨h.tlen, ?_, ?_⟩⟩, Nat.pos_of_ne_zero hz,
    fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hw 8 (.ptr 0 2080) (by decide) (by decide)
  · have := hw 16 (.ite (.cmp .ult .W64 (.reg .X27) (.lit 32)) (.ptr 0 40) (.lit 8)) (by decide)
      (by decide)
    have hv : UInt64.ofBitVec ((Sym.ite (.cmp .ult .W64 (.reg .X27) (.lit 32)) (.ptr 0 40)
        (.lit 8)).eval env4) = UInt64.ofBitVec (fb m0 + BitVec.ofNat 64 40) := by
      sym_simp
      rw [hx27', hult]
      rfl
    rwa [hv] at this
  · have := hw 24 (.load 1 0 8) (by decide) (by decide)
    have hv : UInt64.ofBitVec ((Sym.load 1 0 8).eval env4) = whirStackArg m0 0 := by
      show UInt64.ofBitVec (env4.load 1 0 8) = _
      rw [Ring.load_eq_wordOf]
      show NativeRustcVm.wordOf st6.data.dmem (m0.regs.SP.toBitVec + BitVec.ofNat 64 0) = _
      refine NativeRustcVm.wordOf_congr fun i hi ↦ ?_
      rw [NativeRustcVm.addr_add_add]
      refine hfr6.same _ fun h' ↦ h'.elim (fun hs ↦ ?_) id
      rw [(lay hpre).stack_iff] at hs
      have := NativeRustcVm.toNat_add_ofNat (a := m0.regs.SP.toBitVec) (i := 0 + i)
        (by have := hargs.2; unfold NoWrap at this; omega)
      rw [hSPb] at this
      omega
    rwa [hv] at this
  · exact EachRow.keep_frame hl4 hs7 (.inr ⟨by decide, by simp [NativeRustcVm.length_wordBytes]⟩)
      hlen6
  · have e : off (fb m0 + BitVec.ofNat 64 32) 8 = fb m0 + BitVec.ofNat 64 40 :=
      NativeRustcVm.addr_add_add _ _ _
    rw [e]
    refine EachRow.keep_frame hl4 hs7 (.inr ⟨by decide, ?_⟩) hcopy6
    rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords, Array.length_toList]
    have := h.tlen
    omega
  · refine (rv hm7 (r := .X26) rfl).trans ?_
    show UInt64.ofBitVec (UnOp.apply (.ubfm 61 60) .W64 (st6.data.regs.getXReg .X26).toBitVec) = _
    rw [EachRow.lsl3, k6 .X26 rfl, h.x26, hqs, Nat.sub_zero]
    rfl
  · rw [k7 .X23 rfl, k6 .X23 rfl, h.x23]
    simp
  · refine (rv hm7 (r := .X27) rfl).trans ?_
    sym_simp
    show UInt64.ofBitVec (if (env4.regs .X27).ult (BitVec.ofNat 64 32) = true then env4.regs .X27
      else 0) = _
    rw [hx27', hult]
    rfl
  · rw [k7 .X19 rfl, k6 .X19 rfl, h.x19]
  · rw [k7 .X20 rfl, k6 .X20 rfl, h.x20]
  · rw [k7 .X21 rfl, k6 .X21 rfl, h.x21]
  · rw [k7 .X22 rfl, k6 .X22 rfl, h.x22]
  · rw [k7 .X24 rfl, k6 .X24 rfl, h.x24]

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
