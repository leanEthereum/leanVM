module

public import NativeRustcVmArm.Top.Leanvm.Basic

/-! The ten-word entry wrapper's checks, before it touches the stack. -/

namespace NativeRustcVmArm.Top.Leanvm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LeanvmVerify
open NativeRustcVm.Top (Checks)
open NativeVm NativeVm.Model NativeVm.Entry

set_option linter.concreteInstances false

local instance (a : Entry.Areas) (L n : Nat) : Decidable (CountsOk a L n) :=
  inferInstanceAs (Decidable (L < 2 ^ 32 ∧ n < 2 ^ 32 ∧ workWords ≤ a.workCount.toNat))

@[expose] public section

/-- The non-null slice address used by the wrapper, including for empty proofs. -/
def proofPtr (a : Entry.Areas) (L : Nat) : UInt64 := if L = 0 then 1 else a.proof

/-- Arguments in registers immediately before the wrapper allocates its frame. -/
structure Ready (a : Entry.Areas) (bytes : List UInt8) (words : List UInt64) (pub : Vector UInt64 4)
    (m st : MachineData) : Prop where
  saved : Saved m st
  mem : st.dmem = m.dmem
  program : st.regs.X0 = a.program
  count : st.regs.X1 = words.length.toUInt64
  proof : st.regs.X3 = proofPtr a bytes.length
  length : st.regs.X4 = bytes.length.toUInt64
  work : st.regs.X5 = a.work
  pub0 : st.regs.X9 = pub[0]
  pub1 : st.regs.X10 = pub[1]
  pub2 : st.regs.X11 = pub[2]
  pub3 : st.regs.X12 = pub[3]

end

private theorem toNat_len {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem highMask (x : BitVec 64) :
    (x &&& 18446744069414584320#64 == 0#64) = decide (x.toNat < 2 ^ 32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have split : (x &&& 4294967295#64) ||| (x &&& 18446744069414584320#64) = x := by
    rw [← BitVec.and_or_distrib_left,
      show 4294967295#64 ||| 18446744069414584320#64 = BitVec.allOnes 64 by native_decide,
      BitVec.and_allOnes]
  have low : (x &&& 4294967295#64).toNat = x.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    rw [h, BitVec.or_zero] at split
    rw [← split, low]
    exact Nat.mod_lt _ (by native_decide)
  · intro h
    have hl := BitVec.eq_of_toNat_eq (low.trans (Nat.mod_eq_of_lt h))
    rw [← hl, BitVec.and_assoc, show 4294967295#64 &&& 18446744069414584320#64 = 0#64 by native_decide,
      BitVec.and_zero]

private theorem beq0 (x : UInt64) : (x.toBitVec == 0#64) = decide (x = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨UInt64.toBitVec_inj.mp, fun h ↦ h ▸ rfl⟩

private theorem band7 (x : UInt64) :
    (x.toBitVec &&& 7#64 == 0#64) = decide (x.toNat % 8 = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_and,
    UInt64.toNat_toBitVec, show (7#64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem counts (a : Entry.Areas) {L n : Nat} (hl : L < 2 ^ 64) (hn : n < 2 ^ 64) :
    (if !(a.workCount.toBitVec.ult 100196#64) then
      ((n.toUInt64.toBitVec ||| L.toUInt64.toBitVec) &&& 18446744069414584320#64 == 0#64)
     else false) = decide (CountsOk a L n) := by
  rw [highMask, BitVec.toNat_or, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec,
    toNat_len hn, toNat_len hl, BitVec.ult, UInt64.toNat_toBitVec]
  simp only [show (100196#64).toNat = workWords from rfl]
  by_cases hw : a.workCount.toNat < workWords
  · simp [hw, CountsOk, show ¬ workWords ≤ a.workCount.toNat by omega]
  · simp only [hw, decide_false, Bool.not_false, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp only [CountsOk, show workWords ≤ a.workCount.toNat by omega, and_true, decide_eq_true_iff]
    exact ⟨fun h ↦ ⟨lt_of_le_of_lt Nat.right_le_or h, lt_of_le_of_lt Nat.left_le_or h⟩,
      fun ⟨hL, hN⟩ ↦ Nat.or_lt_two_pow hN hL⟩

private theorem short {words : List UInt64} (h : words.length < 5) (pub : Vector UInt64 4)
    (bytes : List UInt8) : Model.verify words pub bytes = false := by
  simp [Model.verify, Program.new, programHeader, show ¬ 5 ≤ words.length by omega]

private theorem cleanSaved [Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S st) (hwf : (Env.ofMachine m rs).WF)
    (hk : savedRegs.all (fun r ↦ S.reg r == some (.reg r)) = true)
    (hsp : S.sp = .sp) : Saved m st := by
  refine ⟨fun r hr ↦ ?_, UInt64.toBitVec_inj.mp (hm.sp.trans (by rw [hsp]; rfl)), hm.kept hwf⟩
  exact UInt64.toBitVec_inj.mp (hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk _ (mem_savedRegs hr))))

private theorem cleanX30 [Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S st) (hk : S.reg .X30 = some (.reg .X30)) :
    st.regs.X30 = m.regs.X30 := UInt64.toBitVec_inj.mp (hm.regs .X30 _ hk)

variable [Host] {k : Nat}

private theorem rejectAt {m : MachineData} {a : Entry.Areas} {bytes : List UInt8} {words : List UInt64}
    {pub : Vector UInt64 4} {st : MachineState} {rs : List (BitVec 64 × Nat)} {ds : List Directive}
    {j : Nat} {S T : SState}
    (hds : ds.IsInfixAt Host.prog j) (run : exec ds S = some (T, .ret))
    (hwf : (Env.ofMachine m rs).WF) (hpc : st.pc = Host.addrOf j)
    (hm : Match (Env.ofMachine m rs) S st.data)
    (h0 : T.reg .X0 = some (.lit 0))
    (hk : savedRegs.all (fun r ↦ T.reg r == some (.reg r)) = true)
    (hsp : T.sp = .sp) (hmem : T.mem = [])
    (hresult : (if Checks a bytes.length words.length then
      (if Model.verify words pub bytes then (1 : UInt64) else 0) else 0) = 0) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ LeanvmVerifyPost a bytes words pub m s.data) st := by
  refine exec_at hds run hwf hpc hm fun s hms hpcs ↦ .done _ ?_
  have hr := beq_iff_eq.mp (List.all_eq_true.mp hk .X30 (by simp [savedRegs]))
  have hret := cleanX30 hms hr
  exact ⟨(show s.pc = retOf s.data from hpcs).trans (by simp [retOf, hret]),
    (UInt64.toBitVec_inj.mp (hms.regs .X0 _ h0)).trans hresult.symm,
    fun q _ ↦ by rw [hms.dmem_eq hwf hmem]; rfl, cleanSaved hms hwf hk hsp⟩

-- All blocks before allocation refer back to the same entry context and registers.
set_option hygiene false in
local macro "entry_step" b:ident run:ident hpc:ident hm:ident : tactic => do
  let inf := Lean.mkIdent (b.getId.appendAfter "_in_code")
  `(tactic| refine exec_at (hb hp $inf (by native_decide)) $run hwf $hpc $hm fun st hm hpc ↦ ?_)

set_option hygiene false in
local macro "entry_reject" b:ident run:ident h:term : tactic => do
  let inf := Lean.mkIdent (b.getId.appendAfter "_in_code")
  `(tactic| exact rejectAt (hb hp $inf (by native_decide)) $run hwf hpc hm rfl (by native_decide) rfl rfl $h)

/-- Follow the checks to rejection, or to the actual six-argument verifier call. -/
public theorem checks (hp : Placed code k) {a : Entry.Areas} {bytes : List UInt8} {words : List UInt64}
    {pub : Vector UInt64 4} {m : MachineData} (hpre : LeanvmVerifyPre a bytes words pub m)
    (call : ∀ st, st.pc = Host.addrOf (k + b12Offset) → Ready a bytes words pub m st.data →
      Checks a bytes.length words.length → 5 ≤ words.length → st.data.regs.X30 = m.regs.X30 →
      Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ LeanvmVerifyPost a bytes words pub m s.data) st) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ LeanvmVerifyPost a bytes words pub m s.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hin := hpre.2.2.1.toContextAt
  have hwf := ctxWF hin
  have hm : Match (Env.ofMachine m [(m.regs.X0.toBitVec, 80)]) entryS m :=
    match_ofMachine ⟨rfl, by simp, trivial⟩ rfl
      ⟨by simp [Sym.eval, Env.base]; rfl, trivial⟩ trivial trivial trivial
  have hpc : (⟨m, Host.addrOf (k + b0Offset)⟩ : MachineState).pc = Host.addrOf (k + b0Offset) := rfl
  have bad : ¬ Checks a bytes.length words.length →
      (if Checks a bytes.length words.length then (if Model.verify words pub bytes then
        (1 : UInt64) else 0) else 0) = 0 := fun h ↦ ite_eq_right h
  have badArea : ¬ AreasOk a bytes.length → ¬ Checks a bytes.length words.length := fun h e ↦ h e.2
  have l8 := ctxLoad (i := 1) hin.proofLen
  have l24 := ctxLoad (i := 3) hin.programLen
  have l72 := ctxLoad (i := 9) hin.workCount
  have l64 := ctxLoad (i := 8) hin.workPtr
  have l16 := ctxLoad (i := 2) hin.programPtr
  have l0 := ctxLoad (i := 0) hin.proofPtr
  entry_step b0 run_b0 hpc hm
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, l8, l24, l72] at hpc
  rw [counts a hin.L64 hin.n64] at hpc
  by_cases hc : CountsOk a bytes.length words.length
  swap
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc
    entry_reject b1 run_b1 (bad fun h ↦ hc h.1)
  simp only [hc, decide_true, ↓reduceIte] at hpc
  rw [hp.label label_2_at] at hpc
  entry_step b2 run_b2 hpc hm
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, l64, beq0] at hpc
  by_cases hw : a.work = 0
  · simp only [hw, decide_true, ↓reduceIte] at hpc
    rw [hp.label label_13_at] at hpc
    entry_reject b14 run_b14_workPtr (bad (badArea fun h ↦ h.1 hw))
  simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b2_next] at hpc
  entry_step b3 run_b3 hpc hm
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, l64, band7] at hpc
  by_cases hwa : a.work.toNat % 8 = 0
  swap
  · simp only [hwa, decide_false, Bool.not_false, ↓reduceIte] at hpc
    rw [hp.label label_13_at] at hpc
    entry_reject b14 run_b14_workAlign (bad (badArea fun h ↦ hwa h.2.1))
  simp only [hwa, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b3_next] at hpc
  entry_step b4 run_b4 hpc hm
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, l16, beq0] at hpc
  by_cases hg : a.program = 0
  · simp only [hg, decide_true, ↓reduceIte] at hpc
    rw [hp.label label_13_at] at hpc
    entry_reject b14 run_b14_programPtr (bad (badArea fun h ↦ h.2.2.1 hg))
  simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b4_next] at hpc
  entry_step b5 run_b5 hpc hm
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, l16, band7] at hpc
  by_cases hga : a.program.toNat % 8 = 0
  swap
  · simp only [hga, decide_false, Bool.not_false, ↓reduceIte] at hpc
    rw [hp.label label_13_at] at hpc
    entry_reject b14 run_b14_programAlign (bad (badArea fun h ↦ hga h.2.2.2.1))
  simp only [hga, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b5_next] at hpc
  entry_step b6 run_b6 hpc hm
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, l8, beq0] at hpc
  have hz : bytes.length.toUInt64 = 0 ↔ bytes.length = 0 := by
    rw [← UInt64.toNat_inj, toNat_len hin.L64]; rfl
  have hz' : decide (bytes.length.toUInt64 = 0) = decide (bytes.length = 0) := by
    rw [Bool.eq_iff_iff]
    simpa only [decide_eq_true_iff] using hz
  rw [hz'] at hpc
  by_cases he : bytes.length = 0
  case' pos =>
    simp only [he, decide_true, ↓reduceIte] at hpc
    rw [hp.label label_9_at] at hpc
    entry_step b9 run_b9 hpc hm
    simp only [PcOk, Nat.add_assoc, b9_next] at hpc
    entry_step b10 run_b10_empty hpc hm
  case' neg =>
    simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b6_next] at hpc
    entry_step b7 run_b7 hpc hm
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, l0, beq0] at hpc
    by_cases hq : a.proof = 0
    · simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b7_next] at hpc
      entry_reject b8 run_b8 (bad (badArea fun h ↦ h.2.2.2.2 (by omega) hq))
    simp only [hq, decide_false, Bool.not_false, ↓reduceIte] at hpc
    rw [hp.label label_10_at] at hpc
    entry_step b10 run_b10 hpc hm
  all_goals
    have hchk : Checks a bytes.length words.length :=
      ⟨hc, hw, hwa, hg, hga, fun hpos ↦ by omega⟩
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, l24, BitVec.ult,
      UInt64.toNat_toBitVec, toNat_len hin.n64] at hpc
    change st.pc = (if !decide (words.length < 5) then _ else _) at hpc
    by_cases h5 : words.length < 5
    · simp only [h5, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b10_next] at hpc
      have hzero := show (if Checks a bytes.length words.length then (if Model.verify words pub bytes then
        (1 : UInt64) else 0) else 0) = 0 by rw [ite_eq_left hchk, short h5]; rfl
      first | entry_reject b11 run_b11_empty hzero | entry_reject b11 run_b11 hzero
    · simp only [h5, decide_false, Bool.not_false, ↓reduceIte] at hpc
      rw [hp.label label_12_at] at hpc
      have readReg : ∀ r o v, _ → _ → st.data.regs.getXReg r = v :=
        fun r o v hs hl ↦ UInt64.toBitVec_inj.mp ((hm.regs r (.load 0 o 8) hs).trans hl)
      refine call st hpc ⟨cleanSaved hm hwf (by native_decide) rfl, hm.dmem_eq hwf rfl,
        readReg .X0 16 _ rfl l16, readReg .X1 24 _ rfl l24, ?_, readReg .X4 8 _ rfl l8,
        readReg .X5 64 _ rfl l64, readReg .X9 32 _ rfl (ctxLoad (i := 4) (hin.pubWords 0 (by native_decide))),
        readReg .X10 40 _ rfl (ctxLoad (i := 5) (hin.pubWords 1 (by native_decide))),
        readReg .X11 48 _ rfl (ctxLoad (i := 6) (hin.pubWords 2 (by native_decide))),
        readReg .X12 56 _ rfl (ctxLoad (i := 7) (hin.pubWords 3 (by native_decide)))⟩
        hchk (by omega) (cleanX30 hm rfl)
      rw [proofPtr]
      first | (rw [ite_eq_left he]; exact UInt64.toBitVec_inj.mp (hm.regs .X3 (.lit 1) rfl)) |
        (rw [ite_eq_right he]; exact readReg .X3 0 _ rfl l0)

end NativeRustcVmArm.Top.Leanvm
