module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Entry
public import NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel.Names

/-!
# `each_row` with `final_level`'s closure: into the loop (x86-64)

`b3` stores the table's count at 1352 and tests the queries' count: none, `Some(())`
(`exit_at`). `b4` stores the queries' end and the pairs' address, caps the table's count (`< 32`),
sets RBX to the leaf: the loop's invariant before query `0` (`start_step`).
-/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)
open NativeRustcVm.Transcript (off)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

theorem size_wordSlice (m : MachineData) (a : BitVec 64) (n : Nat) :
    (wordSlice m a n).size = n := by
  simp [wordSlice]

/-- The queries' count. -/
theorem qs_size : (qsOf m0).size = (reg m0 .rdx).toNat := size_wordSlice _ _ _

/-- `lea (%r15,%rbx,8)`: the queries' end. -/
theorem eval_qend [Labels] (env : Env) {a b : BitVec 64} (ha : env.regs .r15 = a)
    (hb : env.regs .rbx = b) :
    (Sym.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rbx) (.lit 8))).eval env =
      a + BitVec.ofNat 64 (8 * b.toNat) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
  rw [Nat.mul_comm]

/-- `cmpq $32; cmovae`: a count below 32 kept. -/
theorem eval_cap [Labels] (env : Env) (c v : Sym) {n : Nat} (h : env.regs .r13 = BitVec.ofNat 64 n)
    (hn : n < 32) :
    (Sym.ite (.not (.cmp .ult .W64 (.reg .r13) (.lit 32))) c v).eval env = v.eval env := by
  have hu : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 32) = true := by
    rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, h, hu, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]

variable [Host] {k : Nat}

/-- **From `b3` into the loop.** -/
theorem start_step (hp : Placed code k) (hpre : EachRowFinalPre a q rows m0) {m : MachineData}
    (h : AtB3 m0 m)
    (cont : ∀ m', Inv rows m0 0 m' →
      Eventually (step1 Host.exe) (Done rows m0) ⟨m', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have hl := lay hpre
  -- `b3`
  obtain ⟨hwf3, hm3⟩ := frame_env hpre h.fr 0
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk3 run_b3 hwf3 (fun _ h ↦ by cases h) hm3 fun st6 hm6 hpc6 ↦ ?_
  have hs6 : SameOutside m.dmem st6.data.dmem (EachRow.Hit m0 2416 eachRowFinalStack 1352 1360) :=
    EachRow.hit_of_block hl (by decide) (by decide) hm6 hwf3 (by decide)
  have hfr6 : FR m0 8 st6.data :=
    h.fr.step hl (by decide) (by decide) ((rv hm6 (v := .ptr 0 8) rfl).trans (EachRow.eval_ptr0 8))
      (hm6.kept hwf3) hs6 (by decide)
  have hcnt6 : WordAt st6.data.dmem (fb m0 + BitVec.ofNat 64 1352) (tableOf m0).size.toUInt64 := by
    have := NativeRustcVmX64.Transcript.wordAt_write hm6 (r := 0) (o := 1352) rfl (by decide)
      (v := .reg .r13) (by decide)
    rw [show (Sym.reg .r13).eval (EachRow.envE m0 m 2416 24 [] (fun _ ↦ 0) 0) =
      BitVec.ofNat 64 (tableOf m0).size from h.r13] at this
    exact this
  have hrbx : (EachRow.envE m0 m 2416 24 [] (fun _ ↦ 0) 0).regs .rbx = reg m0 .rdx := h.rbx
  simp only [PcOk] at hpc6
  split at hpc6
  · -- no queries
    rename_i hc
    rw [NativeRustcVmX64.Arrays.eval_test, Sym.eval, hrbx,
      NativeRustcVmX64.Arrays.beq_ofNat _ (by decide), decide_eq_true_iff] at hc
    rw [show Labels.label label_12 = Host.addrOf (k + b20Offset) from hp.label label_12_at]
      at hpc6
    obtain ⟨d6, pc6⟩ := st6
    simp only at hpc6 hfr6 hm6
    subst hpc6
    refine exit_at hp hpre hfr6 (b := true) ?_ ?_
    · show (reg d6 .rax).toNat % 256 = 1
      rw [rv hm6 (v := .bin .merge .W8 (.reg .rax) (.lit 1)) rfl]
      exact NativeRustcVmX64.Arrays.merge_one_mod _
    · rw [EachRow.eachRowFinal_eq, Array.all_eq_true]
      intro i hi
      rw [qs_size, hc] at hi
      exact absurd hi (Nat.not_lt_zero _)
  rename_i hc
  have hz : (qsOf m0).size ≠ 0 := fun hz ↦ hc (by
    rw [NativeRustcVmX64.Arrays.eval_test, Sym.eval, hrbx,
      NativeRustcVmX64.Arrays.beq_ofNat _ (by decide), decide_eq_true_iff, ← qs_size, hz])
  -- `b4`
  obtain ⟨hwf, hm⟩ := frame_env hpre hfr6 0
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk4 run_b4 hwf (fun _ h ↦ by cases h) hpc6 hm fun st7 hm7 hpc7 ↦ ?_
  have hs7 : SameOutside st6.data.dmem st7.data.dmem (EachRow.Hit m0 2416 eachRowFinalStack 8 24) :=
    EachRow.hit_of_block hl (by decide) (by decide) hm7 hwf (by decide)
  have hfr7 : FR m0 8 st7.data :=
    hfr6.step hl (by decide) (by decide) ((rv hm7 (v := .ptr 0 8) rfl).trans (EachRow.eval_ptr0 8))
      (hm7.kept hwf) hs7 (by decide)
  obtain ⟨d7, pc7⟩ := st7
  simp only [PcOk] at hpc7
  simp only at hfr7 hs7 hm7
  subst hpc7
  have e6 : ∀ r, (after b3 frameS).reg r = some (.reg r) → reg st6.data r = reg m r := fun r hr ↦
    rv hm6 (by rw [← after_eq run_b3]; exact hr)
  have hlen : (tableOf m0).toList.length = (tableOf m0).size := Array.length_toList
  have hr13 : reg st6.data .r13 = BitVec.ofNat 64 (tableOf m0).size := (e6 .r13 rfl).trans h.r13
  have hlt : (tableOf m0).size < 32 := by have := h.tlen; omega
  have henv : ∀ r, (EachRow.envE m0 st6.data 2416 24 [] (fun _ ↦ 0) 0).regs r = reg st6.data r :=
    fun _ ↦ rfl
  refine cont d7 ⟨hfr7, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, Nat.pos_of_ne_zero hz,
    fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_, ?_, ?_⟩
  · have := NativeRustcVmX64.Transcript.wordAt_write hm7 (r := 0) (o := 8) rfl (by decide)
      (v := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rbx) (.lit 8))) (by decide)
    rw [eval_qend _ ((henv _).trans ((e6 .r15 rfl).trans h.r15))
      ((henv _).trans ((e6 .rbx rfl).trans h.rbx))] at this
    exact this
  · have := NativeRustcVmX64.Transcript.wordAt_write hm7 (r := 0) (o := 16) rfl (by decide)
      (v := .ite (.not (.cmp .ult .W64 (.reg .r13) (.lit 32))) (.lit 8) (.reg .r14)) (by decide)
    rw [eval_cap _ _ _ hr13 hlt] at this
    rw [show (Sym.reg .r14).eval (EachRow.envE m0 st6.data 2416 24 [] (fun _ ↦ 0) 0) =
      fb m0 + BitVec.ofNat 64 1360 from (e6 .r14 rfl).trans h.r14] at this
    exact this
  · exact keepW hl (by decide) (by decide) hs7 (by decide) (by decide)
      (keepW hl (by decide) (by decide) hs6 (by decide) (by decide) h.w24)
  · exact keepW hl (by decide) (by decide) hs7 (by decide) (by decide)
      (keepW hl (by decide) (by decide) hs6 (by decide) (by decide) h.w32)
  · exact keepW hl (by decide) (by decide) hs7 (by decide) (by decide)
      (keepW hl (by decide) (by decide) hs6 (by decide) (by decide) h.w40)
  · refine ⟨by rw [hlen]; exact h.tlen, ?_, ?_⟩
    · rw [hlen]
      exact keepW hl (by decide) (by decide) hs7 (by decide) (by decide) hcnt6
    · rw [show off (fb m0 + BitVec.ofNat 64 1352) 8 = fb m0 + BitVec.ofNat 64 1360 from
        NativeRustcVm.addr_add_add _ _ _]
      have hc := h.copy
      unfold PairsAt at hc ⊢
      exact EachRow.keep_frame hl (by decide) (by decide) hs7 (by decide)
        (.inr ⟨by decide, by
          rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords, hlen]
          have := h.tlen; omega⟩)
        (EachRow.keep_frame hl (by decide) (by decide) hs6 (by decide)
          (.inr ⟨by decide, by
            rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords, hlen]
            have := h.tlen; omega⟩) hc)
  · rw [rv hm7 (v := .reg .r15) rfl]
    show reg st6.data .r15 = _
    rw [e6 .r15 rfl, h.r15]
    simp
  · rw [rv hm7 (v := .ite (.not (.cmp .ult .W64 (.reg .r13) (.lit 32))) (.lit 0) (.reg .r13)) rfl,
      eval_cap _ _ _ hr13 hlt]
    exact hr13
  · exact (rv hm7 (v := .ptr 0 1856) rfl).trans (EachRow.eval_ptr0 1856)

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
