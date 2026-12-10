module

public import NativeRustcVmArm.Code.Vm.EachRowOfNextLevel.Names
public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Entry

/-!
# `each_row` with `next_level`'s closure: into the loop

`b3` stores the table's count at 96 and tests the queries' count: none, `Some(())` with the
batched value `0` (`exit_step`). `b4` reads the closure (`μ`'s address, the high part, the batched
value's address, the query weights) and stores the frame's locals, X20 the queries' bytes, X23 the
first query weight's address plus 8, X27 the batched value's address, X19 `0`: the loop's
invariant before query `0`.
-/

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfNextLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

variable [Host] {k : Nat}

/-- **From `b3` into the loop.** -/
theorem start_step (hp : Placed code k) (hpre : EachRowNextPre a q rows m0) {m : MachineData}
    (h : AtB3 m0 m)
    (cont : ∀ m', Inv rows m0 0 m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b8Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b3Offset)⟩ := by
  have c := ctx hpre
  have hstk := c.stk
  have hcl := c.envin
  have hapcl := c.benv
  have hS : 3744 ≤ m0.regs.SP.toNat := hstk.2.1
  have hl := lay hpre
  have hbt : (fb m0).toNat = m0.regs.SP.toNat - 2512 := hl.base_F
  have hqs : (qsOf m0).size = m0.regs.X2.toNat := qs_size
  -- `b3`
  obtain ⟨hwf3, hm3⟩ := frame_env hpre h.fr
  let env3 := Env.ofMachine m [(fb m0, 2512)]
  have hk3 : b3.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b3Offset) :=
    b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk3 run_b3 hwf3 hm3 fun st6 hm6 hpc6 ↦ ?_
  have hl3 : EachRow.Lay m0 2512 eachRowNextStack 96 104 := ⟨by decide, by decide, by decide, hS⟩
  have hs6 : SameOutside m.dmem st6.data.dmem (EachRow.Hit m0 2512 eachRowNextStack 96 104) :=
    EachRow.hit_of_block hl3 hm6 hwf3 (by decide)
  have hfr6 : FR m0 st6.data :=
    EachRow.fr_hit hl3 h.fr (Match.sp_eq hm3 hm6 rfl) (hm6.kept hwf3) hs6 (by decide)
  have hbat6 : EWAt st6.data.dmem (bOf m0) 0 := bat_keep hpre h.bat hs6 fun q h ↦ hl3.hit_stack h
  have k6 : ∀ r, (after b3 frameS).reg r = some (.reg r) →
      st6.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦
    (rv hm6 (by rw [← after_eq run_b3]; exact hr)).trans rfl
  have hlen6 : WordAt st6.data.dmem (fb m0 + BitVec.ofNat 64 96) (tableOf m0).size.toUInt64 := by
    have := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm6 (r := 0) (o := 96) rfl (by decide)
      (v := .reg .X23) (by decide)
    rw [show UInt64.ofBitVec ((Sym.reg .X23).eval env3) = _ from (rfl : _ = m.regs.getXReg .X23),
      h.x23] at this
    exact this
  have hcopy6 : PairsAt st6.data.dmem (fb m0 + BitVec.ofNat 64 104) (tableOf m0).toList := by
    refine EachRow.keep_frame hl3 hs6 (.inr ⟨le_rfl, ?_⟩) h.copy
    rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords, Array.length_toList]
    have := h.tlen
    omega
  have hc6 : SBool.eval (Env.ofMachine m [(fb m0, 2512)]) (SBool.cmp .eq .W64 (.reg .X25) (.lit 0)) =
      decide ((qsOf m0).size = 0) := by
    sym_simp
    show (decide ((m.regs.getXReg .X25).toBitVec = BitVec.ofNat 64 0)) = _
    rw [h.x25, hqs]
    by_cases hz : m0.regs.X2.toNat = 0
    · simp [show m0.regs.X2 = 0 from UInt64.toNat_inj.mp hz]
    · simp only [hz, decide_false, decide_eq_false_iff_not]
      intro he
      exact hz (by rw [← UInt64.toNat_toBitVec, he]; rfl)
  simp only [PcOk, hc6] at hpc6
  by_cases hz : (qsOf m0).size = 0
  · -- no queries
    simp only [hz, decide_true, ↓reduceIte] at hpc6
    rw [show Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.label_12 =
        Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b23Offset) from
      hp.label (j := NativeRustcVmArm.Vm.EachRowOfNextLevel.b23Offset)
        NativeRustcVmArm.Vm.EachRowOfNextLevel.label_12_at] at hpc6
    obtain ⟨d6, pc6⟩ := st6
    simp only at hpc6
    subst hpc6
    refine exit_step hp hpre hfr6 (fun i hi ↦ absurd hi (by omega)) ?_
    rw [hz]
    exact hbat6
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
  -- `b4`
  let env4 := Env.ofMachine st6.data [(fb m0, 2512), (m0.regs.X7.toBitVec, 48)]
  have hwf4 : env4.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hfr6.kept _ (Ring.frame_mapped hstk (by decide) i hi),
        Ring.base_noWrap (by omega)⟩, ⟨fun i hi ↦ hfr6.kept _ (hcl.1.1 i hi), hcl.1.2⟩, trivial⟩
      (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm
        (Ring.apart_frame (F := 2512) hstk.2.1 (by decide) hcl.2)))
  have hm4 : Match env4 envS st6.data :=
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hstk (by decide) rfl, rfl,
        fun h ↦ absurd h (by decide), trivial⟩
      (by rw [hfr6.sp]; simp [Sym.eval])
      ⟨by
        show (st6.data.regs.getXReg .X24).toBitVec = _
        rw [k6 .X24 rfl, h.x24]
        simp [Sym.eval],
       by
        show (st6.data.regs.getXReg .X26).toBitVec = _
        rw [k6 .X26 rfl, h.x26]
        rfl, trivial⟩ trivial trivial trivial
  have hcw : ∀ i, i < 6 → env4.load 1 (8 * i) 8 = (nextEnv m0 i).toBitVec := by
    intro i hi
    rw [Ring.load_eq_wordOf]
    show (NativeRustcVm.wordOf st6.data.dmem
      (m0.regs.X7.toBitVec + BitVec.ofNat 64 (8 * i))).toBitVec = _
    have hsame := input_same' hpre hfr6 hcl hapcl
    rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun j hj ↦ by
      rw [NativeRustcVm.addr_add_add]; exact hsame _ (by omega)]
    rfl
  have hk4 : b4.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b4Offset) :=
    b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk4 run_b4 hwf4 hpc6 hm4 fun st7 hm7 hpc7 ↦ ?_
  obtain ⟨d7, pc7⟩ := st7
  simp only [PcOk] at hpc7
  rw [show Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.label_5 =
      Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfNextLevel.b8Offset) from
    hp.label (j := NativeRustcVmArm.Vm.EachRowOfNextLevel.b8Offset)
      NativeRustcVmArm.Vm.EachRowOfNextLevel.label_5_at] at hpc7
  subst hpc7
  have hl4 : EachRow.Lay m0 2512 eachRowNextStack 16 72 := ⟨by decide, by decide, by decide, hS⟩
  have hs7 : SameOutside st6.data.dmem d7.dmem (EachRow.Hit m0 2512 eachRowNextStack 16 72) :=
    EachRow.hit_of_block hl4 hm7 hwf4 (by decide)
  have hfr7 : FR m0 d7 :=
    EachRow.fr_hit hl4 hfr6 (Match.sp_eq hm4 hm7 rfl) (hm7.kept hwf4) hs7 (by decide)
  have k7 : ∀ r, (after b4 envS).reg r = some (.reg r) →
      d7.regs.getXReg r = st6.data.regs.getXReg r := fun r hr ↦
    (rv hm7 (by rw [← after_eq run_b4]; exact hr)).trans rfl
  have hb0 : env4.regions[0]? = some (fb m0, 2512) := rfl
  have hlt32 : (tableOf m0).size < 32 := by have := h.tlen; omega
  have hx23 : env4.regs .X23 = (tableOf m0).size.toUInt64.toBitVec := by
    show (st6.data.regs.getXReg .X23).toBitVec = _
    rw [k6 .X23 rfl, h.x23]
  have hult : ((tableOf m0).size.toUInt64.toBitVec).ult (BitVec.ofNat 64 32) = true := by
    rw [toBitVec_ult_ofNat (by decide), natCast_toUInt64_toNat (by omega)]
    simp [hlt32]
  have hw : ∀ (o : Nat) (v : Sym), o + 8 ≤ 2512 →
      (∀ i < 8, findWrite 0 (o + i) (after b4 envS).mem = some (v, i)) →
      WordAt d7.dmem (fb m0 + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env4)) :=
    fun o v ho hv ↦ NativeRustcVmArm.Sumcheck.Match.wordAt_write hm7 hb0 ho
      (by rw [← after_eq run_b4]; exact hv)
  have hwl : ∀ (o i : Nat), i < 6 → o + 8 ≤ 2512 →
      (∀ t < 8, findWrite 0 (o + t) (after b4 envS).mem = some (.load 1 (8 * i) 8, t)) →
      WordAt d7.dmem (fb m0 + BitVec.ofNat 64 o) (nextEnv m0 i) := fun o i hi ho hv ↦ by
    have := hw o (.load 1 (8 * i) 8) ho hv
    rwa [show (Sym.load 1 (8 * i) 8).eval env4 = env4.load 1 (8 * i) 8 from rfl, hcw i hi] at this
  refine cont d7 ⟨hfr7, ⟨hwl 16 5 (by decide) (by decide) (by decide), ?_, ?_,
    hwl 40 2 (by decide) (by decide) (by decide), hwl 48 1 (by decide) (by decide) (by decide),
    hwl 56 0 (by decide) (by decide) (by decide), ?_, ?_⟩, Nat.pos_of_ne_zero hz,
    fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _),
    bat_keep hpre hbat6 hs7 (fun q h ↦ hl4.hit_stack h),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hw 24 (.ptr 0 2144) (by decide) (by decide)
  · have := hw 32 (.ite (.cmp .ult .W64 (.reg .X23) (.lit 32)) (.reg .X23) (.lit 0)) (by decide)
      (by decide)
    have hv : UInt64.ofBitVec ((Sym.ite (.cmp .ult .W64 (.reg .X23) (.lit 32)) (.reg .X23)
        (.lit 0)).eval env4) = (tableOf m0).size.toUInt64 := by
      sym_simp
      rw [hx23, hult]
      rfl
    rwa [hv] at this
  · have := hw 64 (.ite (.cmp .ult .W64 (.reg .X23) (.lit 32)) (.ptr 0 104) (.lit 8)) (by decide)
      (by decide)
    have hv : UInt64.ofBitVec ((Sym.ite (.cmp .ult .W64 (.reg .X23) (.lit 32)) (.ptr 0 104)
        (.lit 8)).eval env4) = UInt64.ofBitVec (fb m0 + BitVec.ofNat 64 104) := by
      sym_simp
      rw [hx23, hult]
      rfl
    rwa [hv] at this
  · refine ⟨h.tlen, EachRow.keep_frame hl4 hs7 (.inr ⟨by decide, by
      simp [NativeRustcVm.length_wordBytes]⟩) hlen6, ?_⟩
    have e : off (fb m0 + BitVec.ofNat 64 96) 8 = fb m0 + BitVec.ofNat 64 104 :=
      NativeRustcVm.addr_add_add _ _ _
    rw [e]
    refine EachRow.keep_frame hl4 hs7 (.inr ⟨by decide, ?_⟩) hcopy6
    rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords, Array.length_toList]
    have := h.tlen
    omega
  · exact (rv hm7 (r := .X19) rfl).trans rfl
  · refine (rv hm7 (r := .X20) rfl).trans ?_
    show UInt64.ofBitVec (UnOp.apply (.ubfm 61 60) .W64 (st6.data.regs.getXReg .X25).toBitVec) = _
    rw [EachRow.lsl3, k6 .X25 rfl, h.x25, hqs, Nat.sub_zero]
    rfl
  · rw [k7 .X21 rfl, k6 .X21 rfl, h.x21]
  · rw [k7 .X22 rfl, k6 .X22 rfl, h.x22]
  · refine (hm7.regs .X23 _ rfl).trans ?_
    sym_simp
    rw [show env4.load 1 32 8 = env4.load 1 (8 * 4) 8 from rfl, hcw 4 (by decide)]
  · refine (hm7.regs .X27 _ rfl).trans ?_
    show env4.load 1 (8 * 3) 8 = _
    exact hcw 3 (by decide)

end

end NativeRustcVmArm.Whir.EachRowOfNextLevel
