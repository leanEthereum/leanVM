module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Entry
public import NativeRustcVmX64.Code.Vm.EachRowOfNextLevel.Names

/-!
# `each_row` with `next_level`'s closure: into the loop (x86-64)

`b3` stores the table's count at 1432 and reads the queries' count: none, `Some(())` with the
batched value `0` (`exit_at`). `b4` loads the closure's address (its first instruction), then
stores the closure's words, the table's address and the queries' end in the frame: the loop's
invariant before query `0` (`start_step`).
-/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)
open NativeRustcVm.Transcript (off)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData}

theorem size_wordSlice (m : MachineData) (x : BitVec 64) (n : Nat) :
    (wordSlice m x n).size = n := by
  simp [wordSlice]

/-- The queries' count. -/
theorem qs_size : (qsOf m0).size = (reg m0 .rdx).toNat := size_wordSlice _ _ _

/-- `leaq (%r14,%rbx,8)`: the queries' end. -/
theorem eval_qend [Labels] (env : Env) {x y : BitVec 64} (hx : env.regs .r14 = x)
    (hy : env.regs .rbx = y) :
    (Sym.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .rbx) (.lit 8))).eval env =
      x + BitVec.ofNat 64 (8 * y.toNat) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, hy]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
  rw [Nat.mul_comm]

/-- `cmpq $32; cmovae`: a count below 32 kept. -/
theorem eval_cap [Labels] (env : Env) (r : Reg64) (u v : Sym) {n : Nat}
    (h : env.regs r = BitVec.ofNat 64 n) (hn : n < 32) :
    (Sym.ite (.not (.cmp .ult .W64 (.reg r) (.lit 32))) u v).eval env = v.eval env := by
  have hu : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 32) = true := by
    rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, h, hu, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]

/-- The closure's words, in a body. -/
theorem env_word [Labels] (c : Ctx a q rows m0) {o : Nat} {m : MachineData} (hfr : FR m0 o m)
    (i : Nat) (hi : i < 6) :
    NativeRustcVm.wordOf m.dmem (stackArg m0 1 + BitVec.ofNat 64 (8 * i)) =
      UInt64.ofBitVec (nextEnv m0 i) := by
  have hs := hfr.input_same (lay c) c.envin (notB_in c c.envin c.benv)
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun j hj ↦ by
    rw [NativeRustcVm.addr_add_add]; exact hs _ (by omega)]
  rfl

/-- No queries: no leaves to find, the batched value `0`. -/
theorem no_queries (hz : (qsOf m0).size = 0) :
    leavesOf rows m0 = some (leafWords rows m0) ∧ batOf m0 (leafWords rows m0) = 0 := by
  refine ⟨arrMapM_some #[] fun i hi ↦ absurd hi (by omega), ?_⟩
  rw [batOf, EachRow.batchedOf_eq, hz, Nat.zero_min]
  rfl

variable [Host] {k : Nat}

/-- **From `b3` into the loop.** -/
theorem start_step (hp : Placed code k) (c : Ctx a q rows m0) {m : MachineData}
    (h : AtB3 m0 m)
    (cont : ∀ m', Inv rows m0 0 m' →
      Eventually (step1 Host.exe) (Done rows m0)
        ⟨m', Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b3Offset)⟩ := by
  have hl := lay c
  have hqs := qs_size (m0 := m0)
  -- `b3`
  obtain ⟨hwf3, hm3⟩ := frame_env c h.fr 0
  have hk3 : b3.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b3Offset) :=
    b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk3 run_b3 hwf3 (fun _ h ↦ by cases h) hm3 fun st6 hm6 hpc6 ↦ ?_
  have hs6 : SameOutside m.dmem st6.data.dmem
      (EachRow.Hit m0 2496 eachRowNextStack 1432 1440) :=
    EachRow.hit_of_block hl (by decide) (by decide) hm6 hwf3 (by decide)
  have hfr6 : FR m0 8 st6.data :=
    h.fr.step hl (by decide) (by decide)
      ((rv hm6 (v := .ptr 0 8) rfl).trans (EachRow.eval_ptr0 8)) (hm6.kept hwf3) hs6 (by decide)
  have hbat6 := bat_hit c (by decide) (by decide) hs6 h.bat
  have hcnt6 : WordAt st6.data.dmem (fb m0 + BitVec.ofNat 64 1432)
      (tableOf m0).size.toUInt64 := by
    have := NativeRustcVmX64.Transcript.wordAt_write hm6 (r := 0) (o := 1432) rfl (by decide)
      (v := .reg .r15) (by decide)
    rw [show (Sym.reg .r15).eval (EachRow.envE m0 m 2496 16 [] (fun _ ↦ 0) 0) =
      BitVec.ofNat 64 (tableOf m0).size from h.r15] at this
    exact this
  have hrbx : (EachRow.envE m0 m 2496 16 [] (fun _ ↦ 0) 0).regs .rbx = reg m0 .rdx := h.rbx
  simp only [PcOk] at hpc6
  split at hpc6
  · -- no queries
    rename_i hc
    rw [NativeRustcVmX64.Arrays.eval_test, Sym.eval, hrbx] at hc
    have hz : (qsOf m0).size = 0 := by
      rw [hqs]
      have := congrArg BitVec.toNat (beq_iff_eq.mp (decide_eq_true_iff.mp hc))
      simpa using this
    rw [show Labels.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_15 =
      Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b26Offset) from
      hp.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_15_at] at hpc6
    obtain ⟨d6, pc6⟩ := st6
    simp only at hpc6 hfr6 hm6 hbat6
    subst hpc6
    obtain ⟨hlv, hbv⟩ := no_queries (rows := rows) hz
    refine exit_at hp c hfr6 ?_ fun words hw ↦ ?_
    · rw [hlv]
      show (reg d6 .rax).toNat % 256 = 1
      rw [rv hm6 (v := .bin .merge .W8 (.reg .rax) (.lit 1)) rfl]
      exact NativeRustcVmX64.Arrays.merge_one_mod _
    · rw [hlv] at hw
      cases hw
      rw [hbv]
      exact hbat6
  rename_i hc
  have hz : (qsOf m0).size ≠ 0 := fun hz ↦ hc (by
    rw [NativeRustcVmX64.Arrays.eval_test, Sym.eval, hrbx]
    have : reg m0 .rdx = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hqs, hz]
      rfl
    rw [this]
    rfl)
  -- `b4`, its first instruction
  obtain ⟨hwf, hm⟩ := frame_env c hfr6 0
  have hk4 : b4.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b4Offset) :=
    b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk4a : (b4.take 1).IsInfixAt Host.prog
      (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b4Offset) :=
    (NativeRustcVmX64.Transcript.infix_take b4 1).trans hk4 (by decide)
  have hk4b : (b4.drop 1).IsInfixAt Host.prog
      (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b4Offset + (b4.take 1).length) :=
    (NativeRustcVmX64.Transcript.infix_drop b4 1).trans hk4 (by decide)
  refine exec_at hk4a run_b4a hwf (fun _ h ↦ by cases h) hpc6 hm fun st7 hm7 hpc7 ↦ ?_
  have hd7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq hwf rfl
  have hfr7 : FR m0 8 st7.data := hfr6.ofBlock hwf hm7 rfl rfl
  have e7 : ∀ r, (after (b4.take 1) frameS).reg r = some (.reg r) →
      reg st7.data r = reg st6.data r := fun r hr ↦
    rv hm7 (by rw [← after_eq run_b4a]; exact hr)
  have hrax7 : reg st7.data .rax = stackArg m0 1 :=
    (rv hm7 (v := .load 0 2512 8) rfl).trans (argW c hfr6 1 (by decide))
  -- the rest of `b4`
  let env8 := EachRow.envE m0 st7.data 2496 0 [(stackArg m0 1, 48)] (fun _ ↦ 0) 0
  have hwf8 : env8.WF := env1 c hfr7 c.envin 0
  have hm8 : Match env8 argS st7.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hfr7.match_rsp, by
        show reg st7.data .rax = stackArg m0 1 + BitVec.ofInt 64 0
        rw [hrax7]
        simp, trivial⟩ trivial trivial trivial
  have hpc7' : st7.pc = Host.addrOf
      (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b4Offset + (b4.take 1).length) := hpc7
  refine exec_at hk4b run_b4b hwf8 (fun _ h ↦ by cases h) hpc7' hm8 fun st8 hm8' hpc8 ↦ ?_
  have hs8 : SameOutside st7.data.dmem st8.data.dmem
      (EachRow.Hit m0 2496 eachRowNextStack 16 80) :=
    EachRow.hit_of_block hl (by decide) (by decide) hm8' hwf8 (by decide)
  have hfr8 : FR m0 8 st8.data :=
    hfr7.step hl (by decide) (by decide)
      ((rv hm8' (v := .ptr 0 8) rfl).trans (EachRow.eval_ptr0 8)) (hm8'.kept hwf8) hs8 (by decide)
  obtain ⟨d8, pc8⟩ := st8
  simp only [PcOk] at hpc8
  simp only at hfr8 hs8 hm8'
  subst hpc8
  rw [show Labels.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_3 =
    Host.addrOf (k + NativeRustcVmX64.Vm.EachRowOfNextLevel.b9Offset) from
    hp.label NativeRustcVmX64.Vm.EachRowOfNextLevel.label_3_at]
  have e6 : ∀ r, (after b3 frameS).reg r = some (.reg r) → reg st6.data r = reg m r :=
    fun r hr ↦ rv hm6 (by rw [← after_eq run_b3]; exact hr)
  have e8 : ∀ r, (after (b4.drop 1) argS).reg r = some (.reg r) → reg d8 r = reg st7.data r :=
    fun r hr ↦ rv hm8' (by rw [← after_eq run_b4b]; exact hr)
  have hlen : (tableOf m0).toList.length = (tableOf m0).size := Array.length_toList
  have hr15 : reg st7.data .r15 = BitVec.ofNat 64 (tableOf m0).size := by
    rw [e7 .r15 rfl, e6 .r15 rfl]; exact h.r15
  have hlt : (tableOf m0).size < 32 := by have := h.tlen; omega
  have hld : ∀ i, i < 6 → env8.load 1 (8 * i) 8 = nextEnv m0 i := fun i hi ↦ by
    rw [NativeRustcVmX64.Arrays.load8_eq]
    show (NativeRustcVm.wordOf st7.data.dmem (stackArg m0 1 + BitVec.ofNat 64 (8 * i))).toBitVec = _
    rw [env_word c hfr7 i hi]
  have wr : ∀ (o : Nat) (v : Sym) (w : BitVec 64), o + 8 ≤ 2504 →
      (∀ i < 8, findWrite 0 (o + i) (after (b4.drop 1) argS).mem = some (v, i)) →
      v.eval env8 = w →
      WordAt d8.dmem (fb m0 + BitVec.ofNat 64 o) (UInt64.ofBitVec w) := fun o v w ho hv he ↦ by
    have := NativeRustcVmX64.Transcript.wordAt_write hm8' (r := 0) (o := o) rfl ho (v := v)
      (by rw [← after_eq run_b4b]; exact hv)
    rwa [he] at this
  have hb7 := bat_hit c (by decide) (by decide) hs8 (hd7 ▸ hbat6)
  have hr12 : reg st7.data .r12 = fb m0 + BitVec.ofNat 64 1440 := by
    rw [e7 .r12 rfl, e6 .r12 rfl]; exact h.r12
  have hcap12 : (Sym.ite (.not (.cmp .ult .W64 (.reg .r15) (.lit 32))) (.lit 8) (.reg .r12)).eval
      env8 = fb m0 + BitVec.ofNat 64 1440 :=
    (eval_cap _ .r15 _ _ hr15 hlt).trans hr12
  refine cont d8 ⟨hfr8, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    Nat.pos_of_ne_zero hz, fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact wr 16 (.load 1 32 8) _ (by decide) (by rw [after_eq run_b4b]; decide)
      (hld 4 (by decide))
  · exact wr 24 (.load 1 40 8) _ (by decide) (by rw [after_eq run_b4b]; decide)
      (hld 5 (by decide))
  · exact wr 32 (.load 1 24 8) _ (by decide) (by rw [after_eq run_b4b]; decide)
      (hld 3 (by decide))
  · exact wr 40 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .rbx) (.lit 8))) _
      (by decide) (by rw [after_eq run_b4b]; decide)
      (eval_qend _ ((e7 .r14 rfl).trans ((e6 .r14 rfl).trans h.r14))
        ((e7 .rbx rfl).trans ((e6 .rbx rfl).trans h.rbx)))
  · exact wr 48 _ _ (by decide) (by rw [after_eq run_b4b]; decide) hcap12
  · exact wr 56 (.load 1 16 8) _ (by decide) (by rw [after_eq run_b4b]; decide)
      (hld 2 (by decide))
  · exact wr 64 (.load 1 8 8) _ (by decide) (by rw [after_eq run_b4b]; decide)
      (hld 1 (by decide))
  · exact wr 72 (.load 1 0 8) _ (by decide) (by rw [after_eq run_b4b]; decide)
      (hld 0 (by decide))
  · rw [hd7] at hs8
    exact keepW hl (by decide) (by decide) hs8 (by decide) (by decide)
      (keepW hl (by decide) (by decide) hs6 (by decide) (by decide) h.w80)
  · rw [hd7] at hs8
    exact keepW hl (by decide) (by decide) hs8 (by decide) (by decide)
      (keepW hl (by decide) (by decide) hs6 (by decide) (by decide) h.w88)
  · rw [hd7] at hs8
    exact keepW hl (by decide) (by decide) hs8 (by decide) (by decide)
      (keepW hl (by decide) (by decide) hs6 (by decide) (by decide) h.w96)
  · refine ⟨by rw [hlen]; exact h.tlen, ?_, ?_⟩
    · rw [hlen, hd7] at *
      exact keepW hl (by decide) (by decide) hs8 (by decide) (by decide) hcnt6
    · rw [show off (fb m0 + BitVec.ofNat 64 1432) 8 = fb m0 + BitVec.ofNat 64 1440 from
        NativeRustcVm.addr_add_add _ _ _]
      have hc := h.copy
      rw [hd7] at hs8
      unfold PairsAt at hc ⊢
      have hle : 1440 + ((pairWords (tableOf m0).toList).flatMap
          NativeRustcVm.wordBytes).length ≤ 2496 := by
        rw [NativeRustcVm.length_wordsBytes, EachRow.length_pairWords, hlen]
        have := h.tlen; omega
      exact EachRow.keep_frame hl (by decide) (by decide) hs8 (by decide)
        (.inr ⟨by decide, by omega⟩)
        (EachRow.keep_frame hl (by decide) (by decide) hs6 (by decide)
          (.inr ⟨by decide, by omega⟩) hc)
  · exact hb7
  · rw [e8 .r14 rfl, e7 .r14 rfl, e6 .r14 rfl, h.r14]
    simp
  · exact rv hm8' (v := .lit 0) rfl
  · rw [rv hm8' (v := .ptr 0 1936) rfl]
    exact EachRow.eval_ptr0 1936
  · rw [rv hm8' (v := .ite (.not (.cmp .ult .W64 (.reg .r15) (.lit 32))) (.lit 8) (.reg .r12)) rfl]
    exact hcap12
  · rw [rv hm8' (v := .ite (.not (.cmp .ult .W64 (.reg .r15) (.lit 32))) (.lit 0) (.reg .r15)) rfl,
      eval_cap _ .r15 _ _ hr15 hlt]
    exact hr15

end

end NativeRustcVmX64.Whir.EachRowOfNextLevel
