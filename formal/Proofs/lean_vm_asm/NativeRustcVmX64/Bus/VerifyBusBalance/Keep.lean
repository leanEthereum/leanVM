module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Calls

/-!
# `verify_bus_balance`'s state kept across blocks and calls (x86-64)

- `tc_keep`: the `TState` and the claims kept by changes in the stack and the bus.
- `BcAt`, `BcAt.keep`: the bus's bytecode point and claimed value, kept by changes in the stack
  and the bus outside the bytecode outputs.
- `blk_same`: a block writing only the frame changes nothing else.
- `stackArg_loc`, `tag8_false`, `tag32_false`: a stack argument the frame holds and `Some` tag tests.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout

public section

/-- Read a represented word through the frame's symbolic environment. -/
theorem load_loc {m0 d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {o : Nat} {w : UInt64} (hw : NativeRustcVm.WordAt d.dmem (loc m0 o) w) :
    (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret).load 0 o 8 = w.toBitVec :=
  load_ofMachine (r := 0) rfl hw

/-- A stack argument the frame holds, RSP at its base. -/
theorem stackArg_loc {m0 d : MachineData} (hsp : rspOf d = loc m0 0) {i : Nat} {w : UInt64}
    (h : NativeRustcVm.WordAt d.dmem (loc m0 (8 + 8 * i)) w) : stackArg d i = w.toBitVec := by
  unfold stackArg
  rw [hsp, show loc m0 0 + BitVec.ofNat 64 (8 + 8 * i) = loc m0 (8 + 8 * i) by
    rw [off_add, Nat.zero_add]]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h)

end

public section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

/-- **The `TState` and the claims kept** by changes in the stack and the bus. -/
theorem tc_keep (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64} (hk : Kept d d')
    {X : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d d' X)
    (hX : ∀ q, X q → NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨
      NativeRustcVm.InRange (reg m0 .rcx) busBytes q)
    {s : TState} {cs : Array ColumnClaimW} (hts : TStateAt d (reg m0 .rdi) a s)
    (hcl : ClaimsWAt d (reg m0 .r8) cs) :
    TStateAt d' (reg m0 .rdi) a s ∧ ClaimsWAt d' (reg m0 .r8) cs := by
  refine ⟨ts_keep h hk hs (fun q hq ↦ (hX q hq).elim .inl fun h' ↦ .inr (.inl h')) hts,
    NativeRustcVm.Tables.ClaimsWAt.of_same hcl (Same.of_sameOutside hs fun j hj hq ↦ ?_)⟩
  rcases hX _ hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange_add (pre_cl h).2.2.2.2.1 (pre_cl h).2.1
      (noWrap_stackBelow (pre_stack h)) hj (inRange_mono hq (by omega))
  · exact NativeRustcVm.Apart.not_inRange_add (pre_busCl h).symm (pre_cl h).2.1 (pre_bus h).2.1 hj
      hq

/-- The bus's bytecode point and the value the proof claims there. -/
structure BcAt (m0 : MachineData) (bp : Array EW) (bv : EW) (d : Mem 64) : Prop where
  point : NativeRustcVm.BufEWAt d (off (reg m0 .rcx) busBytecodePointOff) bytecodePointCap
    bp.toList
  value : NativeRustcVm.EWAt d (off (reg m0 .rcx) busBytecodeValueOff) bv

/-- Keep the bytecode outputs when writes stay in the stack, before them, or in scratch. -/
theorem BcAt.keep (h : VerifyBusBalancePre a s0 L pub m0) {d d' : Mem 64} {bp : Array EW} {bv : EW}
    (hb : BcAt m0 bp bv d) {X : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d d' X)
    (hX : ∀ q, X q → NativeRustcVm.InRange (stackBelow m0 NN) NN q ∨
      NativeRustcVm.InRange (reg m0 .rcx) busBytecodePointOff q ∨
      NativeRustcVm.InRange (off (reg m0 .rcx) busScratchOff) formBufBytes q) : BcAt m0 bp bv d' := by
  have hbus := pre_bus h
  have hn : (reg m0 .rcx).toNat + lit% busBytes ≤ 2 ^ 64 := by
    rw [← busBytes_eq]
    exact hbus.2.1
  have hsAddr : (off (reg m0 .rcx) busScratchOff).toNat = (reg m0 .rcx).toNat + lit% busScratchOff := by
    rw [busScratchOff_eq, toNat_off (by omega)]
  have hsWrap : NativeRustcVm.NoWrap (off (reg m0 .rcx) busScratchOff) formBufBytes := by
    have hform := NativeRustcVm.Layout.formBufBytes_eq
    unfold NativeRustcVm.NoWrap
    omega
  have hpWrap : NativeRustcVm.NoWrap (reg m0 .rcx) busBytecodePointOff := by
    unfold NativeRustcVm.NoWrap
    rw [busBytecodePointOff_eq]
    omega
  have hS : ∀ o n, lit% busBytecodePointOff ≤ o → o + n ≤ lit% busScratchOff → Same d d' (off (reg m0 .rcx) o) n :=
    fun o n ho hon ↦ Same.of_sameOutside hs fun j hj hq ↦ by
      rw [off_add] at hq
      rcases hX _ hq with hq | hq | hq
      · exact NativeRustcVm.Apart.not_inRange_add hbus.2.2.2.2.1 hbus.2.1
          (noWrap_stackBelow (pre_stack h)) (i := o + j) (by rw [busBytes_eq]; omega)
          (inRange_mono hq (by omega))
      · rw [inRange_toNat hpWrap, busBytecodePointOff_eq, toNat_off (by omega)] at hq
        omega
      · rw [inRange_toNat hsWrap, hsAddr, toNat_off (by omega)] at hq
        omega
  have hp := hS lit% busBytecodePointOff 1616 (by omega) (by omega)
  have hv := hS lit% busBytecodeValueOff 24 (by omega) (by omega)
  rw [← busBytecodePointOff_eq] at hp
  rw [← busBytecodeValueOff_eq] at hv
  exact ⟨NativeRustcVm.Layout.BufEWAt.of_same hb.point hp (by decide),
    NativeRustcVm.Layout.EWAt.of_same hb.value hv le_rfl⟩

omit [Labels] in
/-- **A block writing only the frame** changes nothing else. -/
theorem blk_same [Labels] (hS : StackOk m0 NN) {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {d d' : MachineData} (hwf : (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) S d') {lo hi : Nat} (h0 : W0 lo hi S)
    (hhi : hi ≤ 6976) : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fb m0) 6976) :=
  fun _ hq ↦ hm.get?_mem0 hwf fun hw ↦ hq (written_fb hS N_ge (fun w hw ↦
    ⟨(h0 w hw).1, by have := h0 w hw; omega⟩) hw)

omit [Labels] in
theorem frame_stack (hS : StackOk m0 NN) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fb m0) 6976 q) : NativeRustcVm.InRange (stackBelow m0 NN) NN q :=
  inRange_frame_stack (rsp_top hS) (rsp_ge hS) N_ge hq

omit [Labels] in
/-- A callee's stack below the frame's offset `c` is in the stack. -/
theorem callee_stack (hS : StackOk m0 NN) {c Nc : Nat} {st : MachineData}
    (hsp : rspOf st = loc m0 c) (hc : c ≤ 6976) (hle : 6976 - c + Nc ≤ NN) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (stackBelow st Nc) Nc q) :
    NativeRustcVm.InRange (stackBelow m0 NN) NN q := by
  have := callee_iv hS hsp hc hle hq
  have := rsp_ge hS
  have := N_ge
  rw [inRange_stack hS]
  omega

omit [Labels] in
/-- A range of the frame is in the stack. -/
theorem loc_stack (hS : StackOk m0 NN) {j n : Nat} (hjn : j + n ≤ 6976) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (loc m0 j) n q) : NativeRustcVm.InRange (stackBelow m0 NN) NN q :=
  frame_stack hS (inRange_of_off (NativeRustcVm.NoWrap.mono (frame_noWrap hS N_ge) (by omega))
    hjn hq)

/-- A call that writes only its stack and a local leaves the transcript unchanged. -/
theorem call_keep_ts (h : VerifyBusBalancePre a s0 L pub m0) {Nc o n : Nat} {d d' : MachineData}
    (fr : St m0 80 d) (hle : 6896 + Nc ≤ NN) (hon : o + n ≤ 6976) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow d Nc) Nc q ∨ NativeRustcVm.InRange (loc m0 o) n q))
    {s : TState} (ht : TStateAt d.dmem (reg m0 .rdi) a s) : TStateAt d'.dmem (reg m0 .rdi) a s :=
  ts_keep h hk hs (fun q hq ↦ .inl (hq.elim
    (callee_stack (pre_stack h) fr.frame.sp (by omega) hle) (loc_stack (pre_stack h) hon))) ht

/-- A local is disjoint from a list of intervals with certified endpoints. -/
theorem notLocalIv (h : VerifyBusBalancePre a s0 L pub m0) {o n : Nat} {ivs : List (Nat × Nat)}
    (hon : o + n ≤ 6976) (hlt : ivs.all (fun p ↦ decide (p.2 ≤ 6928)) = true)
    (hap : ivs.all (fun p ↦ decide (p.2 ≤ o) || decide (o + n ≤ p.1)) = true)
    (j : Nat) (hj : InIv ivs j) : ¬ NativeRustcVm.InRange (loc m0 o) n (loc m0 j) := by
  have := inIv_lt hlt hj
  exact loc_notIn (pre_stack h) (by omega) (by omega) (inIv_apart hap hj)

/-- The bus apart from a range of the frame. -/
theorem bus_notLoc (h : VerifyBusBalancePre a s0 L pub m0) {o n j l : Nat} (hon : o + n ≤ lit% busBytes)
    (hjl : j + l ≤ 6976) {q : BitVec 64} (hq : NativeRustcVm.InRange (off (reg m0 .rcx) o) n q) :
    ¬ NativeRustcVm.InRange (loc m0 j) l q := by
  have hbus := pre_bus h
  have hbnw : (reg m0 .rcx).toNat + lit% busBytes ≤ 2 ^ 64 := by
    rw [← busBytes_eq]
    exact hbus.2.1
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact absurd hq (by unfold NativeRustcVm.InRange; omega)
  have ho : (off (reg m0 .rcx) o).toNat = (reg m0 .rcx).toNat + o := toNat_off (by omega)
  refine not_loc (pre_stack h) (x := off (reg m0 .rcx) o) (n := n)
    (NativeRustcVm.Apart.mono hbus.2.2.2.2.1 (by rw [ho]; omega)
      (by rw [ho, busBytes_eq]; omega) (Nat.le_refl _) (Nat.le_refl _))
    (by unfold NativeRustcVm.NoWrap; rw [ho]; omega) hjl hq

end

public section
variable [Labels] {m0 : MachineData}

/-- A `Some` tag's low byte is not `0`. -/
theorem tag8_false {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {o : Nat}
    (hw : NativeRustcVm.WordAt d.dmem (loc m0 o) 1) :
    (tag8 o).eval (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) = false := by
  have hl : (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret).load 0 o 1 = BitVec.ofNat 64 1 :=
    load1_of_tag (w := 1) (.inr rfl) hw
  show CmpOp.apply .eq .W8 ((frameEnv m0 d 6976 rest (fun _ ↦ 0) ret).load 0 o 1)
    (BitVec.ofNat 64 0) = false
  rw [hl]
  rfl

/-- A `Some` tag's low half is `1`. -/
theorem tag32_false {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {o : Nat}
    (hw : NativeRustcVm.WordAt d.dmem (loc m0 o) 1) :
    (tag32 o).eval (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) = false := by
  have hl : (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret).load 0 o 4 = BitVec.ofNat 64 1 :=
    load4_of_tag (w := 1) (.inr rfl) hw
  show (!CmpOp.apply .eq .W32 ((frameEnv m0 d 6976 rest (fun _ ↦ 0) ret).load 0 o 4)
    (BitVec.ofNat 64 1)) = false
  rw [hl]
  rfl

/-- AL = `1`: `testb %al, %al` is not zero. -/
theorem alZ_false {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hal : boolRet d = 1) : alZ.eval (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) = false := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax))
    (BitVec.ofNat 64 0) = false
  rw [testAl_eq]
  unfold boolRet at hal
  simp [hal]

/-- AL = `0`: `testb %al, %al` is zero. -/
theorem alZ_true {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hal : boolRet d = 0) : alZ.eval (frameEnv m0 d 6976 rest (fun _ ↦ 0) ret) = true := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax))
    (BitVec.ofNat 64 0) = true
  rw [testAl_eq]
  unfold boolRet at hal
  simp [hal]

end

end NativeRustcVmX64.Bus.VerifyBusBalance
