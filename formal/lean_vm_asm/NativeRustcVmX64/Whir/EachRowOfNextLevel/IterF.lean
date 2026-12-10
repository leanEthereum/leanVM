module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.IterE
public import NativeRustcVmX64.Whir.MathFrame
public import NativeRustcVmX64.Code.Vm.EachRowOfNextLevel.Names

/-!
# `each_row` with `next_level`'s closure: adding a row's term (x86-64)

After `EW::mul` returned row `j`'s term (RAX, RDX) with the batched value's limbs in RBX, R14 and
its address in R13 (`AtB8`): `b8` stores their sum at `&mut batched` and compares the next query's
address with the queries' end: the exit after the last query (`exit_13`), else the invariant
before query `j + 1` (`b8_step`). Row `j`'s term (`nextTerm_eq`): the query weight times the
folded row plus the scaled `novel_eval`.
-/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)
open NativeRustcVm.Transcript (off OptEWAt)

@[expose] public section

/-- Row `j`'s term. -/
abbrev termJ (rows : RowsW) (m0 : MachineData) (j : Nat) : EW :=
  EachRow.nextTerm (reg m0 .rdi).toNat (reg m0 .r8).toNat (eachRowArgs m0).2 (highOf m0)
    (qsOf m0) (leafWords rows m0) (qwOf m0) j

/-- **At `b8`**, after `EW::mul`: row `j`'s term in RAX, RDX, the batched value's limbs in RBX,
R14, its address in R13. -/
structure AtB8 (rows : RowsW) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 8 m
  hjq : j < (qsOf m0).size
  ok : ∀ i (hi : i < (qsOf m0).size), i ≤ j → (rows.leaf (qsOf m0)[i]).isSome
  mm : MidN rows m0 j m.dmem
  rax : reg m .rax = (termJ rows m0 j).c0.toBitVec
  rdx : reg m .rdx = (termJ rows m0 j).c1.toBitVec
  rbx : reg m .rbx = (parOf rows m0 j).c0.toBitVec
  r14 : reg m .r14 = (parOf rows m0 j).c1.toBitVec
  r13 : reg m .r13 = bOf m0
  r12 : reg m .r12 = BitVec.ofNat 64 (tableOf m0).size
  r15 : reg m .r15 = reg m0 .rsi + BitVec.ofNat 64 (8 * (j + 1))

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- **Row `j`'s term**: the query weight times the folded row plus the scaled `novel_eval`. -/
theorem nextTerm_eq (hjq : j < (qsOf m0).size) :
    termJ rows m0 j = (qwOf m0).getD j 0 *
      (foldJ rows m0 j hjq + scaleJ m0 ((qsOf m0)[j]'hjq)) := by
  unfold termJ EachRow.nextTerm
  rw [show (leafWords rows m0).getD j #[] = leafJ rows m0 j hjq by
      simp [Array.getD, leafJ, hjq],
    show (qsOf m0).getD j 0 = (qsOf m0)[j] by simp [Array.getD, hjq]]

/-- The leaves, every query having one. -/
theorem leafWords_size : (leafWords rows m0).size = (qsOf m0).size := Array.size_map ..

variable [Host] {k : Nat}

/-- **Adding row `j`'s term**: from `b8` to the invariant before query `j + 1` or the exit. -/
theorem b8_step (hp : Placed code k) (c : Ctx a q rows m0) {m : MachineData} (h : AtB8 rows m0 j m)
    (cont : ∀ m', Inv rows m0 (j + 1) m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b8Offset)⟩ := by
  have hl := lay c
  have hjq := h.hjq
  have hqb := qs_bound c
  have hsz := qs_size (m0 := m0)
  let env := EachRow.envE m0 m 2496 0 [(bOf m0, 16)] (fun _ ↦ 0) 0
  have hwf : env.WF := env1 c h.fr c.bin 0
  have hm : Match env bat8S m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨h.fr.match_rsp, by
        show reg m .r13 = bOf m0 + BitVec.ofInt 64 0
        rw [h.r13]
        exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hk8 : b8.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b8Offset) :=
    b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hl120 : env.load 0 120 8 = BitVec.ofNat 64 (j + 1) :=
    NativeRustcVmX64.Arrays.load_word h.mm.w120
  have hl40 : env.load 0 40 8 = qEnd m0 := NativeRustcVmX64.Arrays.load_word h.mm.low.w40
  refine exec_then hk8 run_b8 hwf (fun _ h ↦ by cases h) hm fun st hm1 hpc ↦ ?_
  rw [← after_eq run_b8] at hm1
  have hs : SameOutside m.dmem st.data.dmem (InRange (bOf m0) 16) :=
    NativeRustcVmX64.Whir.same_region_le hm1 hwf (r := 1) rfl le_rfl
      (by rw [after_eq run_b8]; decide)
  have hfr : FR m0 8 st.data :=
    h.fr.stepR ((rv hm1 (v := .ptr 0 8) rfl).trans (EachRow.eval_ptr0 8)) (hm1.kept hwf) hs
      (fun x hx ↦ .inr hx) fun p hp i hi ↦ notB c (by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)
  have w0 := NativeRustcVmX64.Transcript.wordAt_write hm1 (r := 1) (o := 0) rfl (by decide)
    (v := .bin .xor .W64 (.reg .rax) (.reg .rbx)) (by rw [after_eq run_b8]; decide)
  have w8 := NativeRustcVmX64.Transcript.wordAt_write hm1 (r := 1) (o := 8) rfl (by decide)
    (v := .bin .xor .W64 (.reg .rdx) (.reg .r14)) (by rw [after_eq run_b8]; decide)
  have hbat : EWAt st.data.dmem (bOf m0) (parOf rows m0 (j + 1)) := by
    show EWAt _ _ (EachRow.nextPartial _ _ _ _ _ _ _ (j + 1))
    rw [EachRow.nextPartial_succ]
    refine NativeRustcVm.ewAt_iff.mpr ⟨?_, ?_⟩
    · have e : (Sym.bin .xor .W64 (.reg .rax) (.reg .rbx)).eval env =
          ((parOf rows m0 j) + termJ rows m0 j).c0.toBitVec := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show reg m .rax ^^^ reg m .rbx = _
        rw [h.rax, h.rbx]
        show _ = (EW.add _ _).c0.toBitVec
        unfold EW.add
        rw [UInt64.toBitVec_xor, BitVec.xor_comm]
      rw [e, UInt64.ofBitVec_toBitVec] at w0
      have := w0
      rwa [show off (bOf m0) 0 = bOf m0 from NativeRustcVm.addr_add_zero _] at this
    · have e : (Sym.bin .xor .W64 (.reg .rdx) (.reg .r14)).eval env =
          ((parOf rows m0 j) + termJ rows m0 j).c1.toBitVec := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show reg m .rdx ^^^ reg m .r14 = _
        rw [h.rdx, h.r14]
        show _ = (EW.add _ _).c1.toBitVec
        unfold EW.add
        rw [UInt64.toBitVec_xor, BitVec.xor_comm]
      rw [e, UInt64.ofBitVec_toBitVec] at w8
      exact w8
  have hlow : Low m0 st.data.dmem := h.mm.low.keepR hs (bR c)
  simp only [PcOk] at hpc
  rw [after_eq run_b8] at hm1
  have hr15 : env.regs .r15 = reg m0 .rsi + BitVec.ofNat 64 (8 * (j + 1)) := h.r15
  have hc : (SBool.cmp .eq .W64 (.reg .r15) (.load 0 40 8)).eval env =
      decide (j + 1 = (qsOf m0).size) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hr15, hl40, qEnd]
    rw [← hsz]
    by_cases he : j + 1 = (qsOf m0).size
    · rw [he]; simp
    · rw [decide_eq_false he]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := (reg m0 .rsi).isLt
      omega
  rw [hc] at hpc
  by_cases hlast : j + 1 = (qsOf m0).size
  · simp only [hlast, decide_true, ↓reduceIte] at hpc
    rw [show Labels.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_13 =
      Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b27Offset) from
      hp.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_13_at] at hpc
    obtain ⟨d, pc⟩ := st
    simp only at hpc hfr hbat
    subst hpc
    refine exit_13 hp c hfr (fun i hi ↦ h.ok i hi (by omega)) ?_
    rw [batOf, EachRow.batchedOf_eq, leafWords_size, Nat.min_self, ← hlast]
    exact hbat
  · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    obtain ⟨d, pc⟩ := st
    simp only at hpc hfr hbat hlow hm1
    subst hpc
    refine cont d ⟨hfr, hlow, by omega, fun i hi hij ↦ h.ok i hi (by omega), hbat,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [rv hm1 (v := .reg .r15) rfl]; exact h.r15
    · rw [rv hm1 (v := .load 0 120 8) rfl]; exact hl120
    · rw [rv hm1 (v := .ptr 0 1936) rfl]
      exact EachRow.eval_ptr0 1936
    · rw [rv hm1 (v := .load 0 48 8) rfl]
      exact NativeRustcVmX64.Arrays.load_word h.mm.low.w48
    · rw [rv hm1 (v := .reg .r12) rfl]; exact h.r12

end

end NativeRustcVmX64.Whir.EachRowOfNextLevel
