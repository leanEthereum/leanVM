module

public import NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel.Names
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Exec
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Frame
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Model
public import NativeRustcVmArm.Spec.Whir

/-!
# `each_row` with `final_level`'s closure: frame, invariant, exit

The 2448-byte frame below the entry's SP (`fb`): `[8]` the `What`s' address (`fb + 2080`), `[16]`
the table's pairs' address (`fb + 40`), `[24]` the folded scalars' count, the table's count at 32
and its pairs from 40 (`Low`); the leaf at 536, the lanes at 1048 (first `subspace_table`'s
output), the `What`s at 2072, `novel_eval`'s result at 2328; X29, X30 and the callee-saved
registers from 2352 (`slots`). The loop's invariant at `.LEachRowOfFinalLevel_3` (`Inv j`): queries
`0 … j - 1` checked (`leafOk`), X23 query `j`'s address, X26 the bytes of queries left, X27 the
table's count, X19 the folded scalars. The exit (`exit_step`) returns `okWord b` for the outcome
`b`.
-/

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.EachRowOfFinalLevel
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

@[expose] public section

/-- The prologue's slots: X29, X30 and the callee-saved registers from 2352. -/
def slots : List (Nat × XReg) :=
  [(2352, .X29), (2360, .X30), (2368, .X28), (2376, .X27), (2384, .X26), (2392, .X25),
    (2400, .X24), (2408, .X23), (2416, .X22), (2424, .X21), (2432, .X20), (2440, .X19)]

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := base m0 2448

/-- Between the prologue and the epilogue. -/
abbrev FR (m0 m : MachineData) : Prop :=
  Fr m0 2448 eachRowFinalStack slots [] (fun _ ↦ False) m

/-- What the loop's steps change. -/
abbrev HitF (m0 : MachineData) : BitVec 64 → Prop := EachRow.Hit m0 2448 eachRowFinalStack 536 2352

/-- The queries. -/
abbrev qsOf (m0 : MachineData) : Array UInt64 := (eachRowArgs m0).1

/-- The folded scalars. -/
abbrev foldedOf (m0 : MachineData) : Array EW := slice m0 m0.regs.X7 (whirStackArg m0 0)

/-- Query `q`'s check. -/
abbrev okOf (rows : RowsW) (m0 : MachineData) (q : UInt64) : Bool :=
  EachRow.leafOk m0.regs.X0.toNat m0.regs.X4.toNat (eachRowArgs m0).2 (foldedOf m0) rows q

/-- The table `subspace_table` computes. -/
abbrev tableOf (m0 : MachineData) : Array (UInt64 × UInt64) := subspaceTable m0.regs.X4.toNat

/-- **The frame's locals** below the leaf. -/
structure Low (m0 : MachineData) (d : Mem 64) : Prop where
  w8 : WordAt d (fb m0 + BitVec.ofNat 64 8) (UInt64.ofBitVec (fb m0 + BitVec.ofNat 64 2080))
  w16 : WordAt d (fb m0 + BitVec.ofNat 64 16) (UInt64.ofBitVec (fb m0 + BitVec.ofNat 64 40))
  w24 : WordAt d (fb m0 + BitVec.ofNat 64 24) (whirStackArg m0 0)
  tab : BufPairsAt d (fb m0 + BitVec.ofNat 64 32) rootCap (tableOf m0).toList

/-- **The loop's invariant** at `.LEachRowOfFinalLevel_3`, before query `j`. -/
structure Inv (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 m
  low : Low m0 m.dmem
  hj : j < (qsOf m0).size
  ok : ∀ i (h : i < (qsOf m0).size), i < j → okOf rows m0 (qsOf m0)[i] = true
  x26 : m.regs.getXReg .X26 = (8 * ((qsOf m0).size - j)).toUInt64
  x23 : (m.regs.getXReg .X23).toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 (8 * j)
  x27 : m.regs.getXReg .X27 = (tableOf m0).size.toUInt64
  x19 : m.regs.getXReg .X19 = m0.regs.X7
  x20 : m.regs.getXReg .X20 = m0.regs.X6
  x21 : m.regs.getXReg .X21 = m0.regs.X5
  x22 : m.regs.getXReg .X22 = m0.regs.X3
  x24 : m.regs.getXReg .X24 = m0.regs.X0

/-- The end: back at the caller with the contract's postcondition. -/
def Done (rows : RowsW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ EachRowFinalPost rows m0 st.data

end

public section

theorem stack_eq : eachRowFinalStack = 3680 := rfl

theorem slots_ok : ∀ p ∈ slots, p.1 + 8 ≤ 536 ∨ (2352 ≤ p.1 ∧ p.1 + 8 ≤ 2448) := by decide

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 2448 := by decide

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

section Pre

variable (hpre : EachRowFinalPre a q rows m0)
include hpre

theorem pre_rows : RowsAt m0.dmem m0.regs.X3.toBitVec a q rows := hpre.1.2.1
theorem pre_rin : WhirIn m0 m0.regs.X3.toBitVec rowsBytes eachRowFinalStack := hpre.1.2.2.1
theorem pre_ain : WhirIn m0 a.addr a.size eachRowFinalStack := hpre.1.2.2.2.1
theorem pre_qin : WhirIn m0 q (8 * queryCap) eachRowFinalStack := hpre.1.2.2.2.2.1
theorem pre_sin : WhirIn m0 m0.regs.X1.toBitVec (8 * m0.regs.X2.toNat) eachRowFinalStack :=
  hpre.1.2.2.2.2.2.1
theorem pre_mu : m0.regs.X4.toNat ≤ stackCap := hpre.1.2.2.2.2.2.2.1
theorem pre_nr : m0.regs.X6.toNat ≤ roundCap := hpre.1.2.2.2.2.2.2.2.1
theorem pre_r5 : WhirIn m0 m0.regs.X5.toBitVec (roundBytes * m0.regs.X6.toNat) eachRowFinalStack :=
  hpre.1.2.2.2.2.2.2.2.2

/-- The layout. -/
theorem lay : EachRow.Lay m0 2448 eachRowFinalStack 536 2352 :=
  ⟨by decide, by decide, by decide, hpre.1.1.2.1⟩

end Pre

theorem qs_size : (qsOf m0).size = m0.regs.X2.toNat := by simp [qsOf, eachRowArgs, wordSlice]

/-- **The locals kept** by a step changing memory in `HitF`. -/
theorem Low.keep {d d' : Mem 64} (hl : EachRow.Lay m0 2448 eachRowFinalStack 536 2352)
    (h : Low m0 d) (hs : SameOutside d d' (HitF m0)) : Low m0 d' := by
  have kw : ∀ {o : Nat} {w : UInt64}, o + 8 ≤ 536 → WordAt d (fb m0 + BitVec.ofNat 64 o) w →
      WordAt d' (fb m0 + BitVec.ofNat 64 o) w := fun ho hw ↦
    EachRow.keep_low hl hs (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  obtain ⟨hl', hw, hp⟩ := h.tab
  refine ⟨kw (by decide) h.w8, kw (by decide) h.w16, kw (by decide) h.w24, hl', kw (by decide) hw,
    ?_⟩
  have e : off (fb m0 + BitVec.ofNat 64 32) 8 = fb m0 + BitVec.ofNat 64 40 :=
    NativeRustcVm.addr_add_add _ _ _
  rw [e] at hp ⊢
  refine EachRow.keep_low hl hs ?_ hp
  rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords]
  have : (tableOf m0).toList.length ≤ 31 := hl'
  omega

variable [Host] {k : Nat}

/-- **The exit** with outcome `b`: from `.LEachRowOfFinalLevel_9` (`b`) or `_10` (not `b`). -/
theorem exit_step (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (hfr : FR m0 m) (b : Bool)
    (hres : (qsOf m0).all (okOf rows m0) = b) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + if b then NativeRustcVmArm.Vm.EachRowOfFinalLevel.b16Offset
        else NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset)⟩ := by
  have hstk := hpre.1.1
  let env := Env.ofMachine m [(fb m0, 2448)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hfr.kept _ (Ring.frame_mapped hstk (by decide) i hi),
      Ring.base_noWrap (by have := hstk.2.1; rw [stack_eq] at this; omega)⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm : Match env frameS m :=
    match_ofMachine ⟨rfl, fun _ ↦ Ring.frame_aligned hstk (by decide) rfl, trivial⟩
      (by rw [hfr.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  have hk18 : b18.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b18Offset) :=
    b18_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hres' : eachRowFinal m0.regs.X0.toNat m0.regs.X4.toNat (eachRowArgs m0).2
      (slice m0 m0.regs.X7 (whirStackArg m0 0)) (eachRowArgs m0).1 rows = b := by
    rw [EachRow.eachRowFinal_eq]; exact hres
  have fin : ∀ {S₁ : SState} {st : MachineState}, Match env S₁ st.data → S₁.mem = [] →
      Ring.exitOk S₁ 2448 slots [] = true → st.pc = retOf st.data →
      (st.data.regs.X0 = okWord b) → Done rows m0 st := fun hm' hmem hok hpc hx0 ↦ by
    obtain ⟨hret, hsaved⟩ := Ring.Fr.exit hfr hm' hwf hok
    refine ⟨hpc.trans hret, ?_, ?_, hsaved⟩
    · rw [hx0, hres']
    · intro q hq
      rw [hm'.dmem_eq hwf hmem]
      exact hfr.same q fun h ↦ hq (h.elim .inr False.elim)
  cases b with
  | true =>
    have hk16 : b16.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b16Offset) :=
      b16_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_then hk16 run_b16 hwf hm fun st16 hm16 hpc16 ↦ ?_
    have hpc16' : st16.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b18Offset) := by
      rw [show Host.addrOf (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b18Offset) =
          Labels.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_10 from
        (hp.label (j := NativeRustcVmArm.Vm.EachRowOfFinalLevel.b18Offset)
          NativeRustcVmArm.Vm.EachRowOfFinalLevel.label_10_at).symm]
      exact hpc16
    exact exec_at hk18 (exec_after run_b16 run_b18t) hwf hpc16' hm16 fun st hm' hpc ↦
      .done _ (fin hm' rfl (by decide) hpc ((rv hm' (r := .X0) rfl).trans rfl))
  | false =>
    have hk17 : b17.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.EachRowOfFinalLevel.b17Offset) :=
      b17_in_code.trans hp.1 (List.cons_ne_nil _ _)
    exact exec_then hk17 run_b17 hwf hm fun st17 hm17 hpc17 ↦
      exec_at hk18 (exec_after run_b17 run_b18f) hwf hpc17 hm17 fun st hm' hpc ↦
        .done _ (fin hm' rfl (by decide) hpc ((rv hm' (r := .X0) rfl).trans rfl))

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
