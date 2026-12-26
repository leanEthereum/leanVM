module

public import ProverX64V3Clmul.KeccakGkr.SlotDrop.Slots
public meta import ProverX64V3Clmul.KeccakGkr.SlotDrop.Slots
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartMap
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartMap

/-!
# The drop of `pack_products_buckets`' remaining slots, an iterator over `PartSlot` (x86-64)

`core::ptr::drop_glue` of `map_reduce_with_state`'s iterator over `pack_products_buckets`' reduction
slots (`Map<FilterMap<vec::IntoIter<PartSlot>, …>, …>`), ingested as
`ProverX64V3Clmul.KeccakGkr.ProverPartMap`. The iterator at RDI is the `IntoIter`'s buffer, current
pointer, capacity and end (32 bytes); the function pushes four callee-saved registers and RAX and
tests whether a slot is left (`b0`), counts the slots, `(end - ptr) >> 7`, takes the cursor 56 bytes
into the first and `free` (`b1`); per slot the empty test (`b4`), its three vectors' tests and calls
of `free` (`b5` to `b10`), the jump back (`b11`), the move on (`b3`); the capacity's test (`b12`),
the tail call of `free` on the buffer (`b13`) or the return (`b14`). `b2` is the loop's alignment,
never run. The iterator is in RBX, the cursor in R14, the count in R15, `free` in R12; R13 and RBP
are not pushed and kept.

`drop_spec` proves the whole function under `FreeSpec` from `SlotDrop.Loop`'s lemmas and one slot's
drop (`slot_spec`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotDrop.PartMap

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr.ProverPartMap

@[expose] public section

/-- The drop's layout. -/
abbrev L : Lay where
  P := 40
  H := 32
  capOff := 16
  W := 128
  c := 56
  rHdr := .rbx
  rCur := .r14
  rCnt := .r15
  rFree := .r12
  tregs := [(.r13, .entry), (.rbp, .entry)]
  saved := [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)]
  bufAt := []

/-- **The drop's precondition**: `Pre` for the `len` slots left at `p` in the buffer `buf`, the
iterator's buffer, current pointer and end (`p + 128 len`) at bytes 0, 8 and 24, and each slot's
words. -/
structure MapPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (buf p cap0 : BitVec 64)
    (len nOut : Nat) (xs : Nat → PartSlot) (m : MachineData) : Prop
    extends Pre L rt S σ cap0 buf p len nOut (fun i ↦ (xs i).blocks) m where
  wbuf : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 0) buf
  wptr : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 8) p
  wend : KeccakF.WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 24) (p + BitVec.ofNat 64 (128 * len))
  hlen : 128 * len < 2 ^ 64
  slots : ∀ i < len, (xs i).At m.dmem (sb L p i)

end

set_option Elab.async false

sym_part q0 := exec b0 (eS L)
sym_part q1 := exec b1 q0.out
sym_part q3 := exec b3 nS
sym_part q4 := exec b4 (hS L)
sym_part q5 := exec b5 q4.out
sym_part q6 := exec b6 (hS L)
sym_part q7 := exec b7 (hS L)
sym_part q8 := exec b8 (hS L)
sym_part q9 := exec b9 (hS L)
sym_part q10 := exec b10 (hS L)
sym_part q11 := exec b11 (hS L)
sym_part q12 := exec b12 (tS L)
sym_part q13 := exec b13 (tS L)
sym_part q14 := exec b14 (tS L)

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.load 1 24 8) (.load 1 8 8)) label_10 := by
  decide +kernel
theorem q0_find : ∀ x ∈ L.saved, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ L.P + 8 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg L.rHdr = some (.ptr 1 0) ∧
    q0.out.reg .r13 = some (.reg .r13) ∧ q0.out.reg .rbp = some (.reg .rbp) := by decide +kernel

theorem q1_exit : q1.exit = .jump label_2 := by decide +kernel
theorem q1_mem : q1.out.mem = q0.out.mem := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 8) ∧ q1.out.reg L.rHdr = some (.ptr 1 0) ∧
    q1.out.reg .r13 = some (.reg .r13) ∧ q1.out.reg .rbp = some (.reg .rbp) ∧
    q1.out.reg L.rCnt = some (.bin .shr .W64 (.bin .sub .W64 (.load 1 24 8) (.load 1 8 8)) (.lit 7)) ∧
    q1.out.reg L.rCur = some (.bin .add .W64 (.lit 56) (.load 1 8 8)) ∧
    q1.out.reg L.rFree = some (.label "free") := by decide +kernel

theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) (.lit 0)) label_10 :=
  by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_regs : q3.out.reg L.rCnt = some (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) ∧
    q3.out.reg L.rCur = some (.bin .sub .W64 (.reg .r14) (.lit 18446744073709551488)) ∧
    ∀ r ∈ L.rFree :: tailRegs L, q3.out.reg r = some (.reg r) := by decide +kernel

theorem q4_exit : q4.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)) label_9 := by
  decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_loop : ∀ r ∈ loopRegs L, q4.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q5_exit : q5.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0))
    label_5 := by decide +kernel
theorem q5_mem : q5.out.mem = [] := by decide +kernel
theorem q5_loop : ∀ r ∈ loopRegs L, q5.out.reg r = q4.out.reg r ∧ (q4.out.reg r).isSome = true := by
  decide +kernel

theorem q6_exit : q6.exit = .call "free" := by decide +kernel
theorem q6_mem : q6.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q6_regs : q6.out.reg .rsp = some (.ptr 0 0) ∧ q6.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q6_keeps : keeps (hS L) q6.out = true := by decide +kernel

theorem q7_exit : q7.exit = .cond (.cmp .eq .W64 (.load 1 24 8) (.lit 0)) label_7 := by decide +kernel
theorem q7_mem : q7.out.mem = [] := by decide +kernel
theorem q7_loop : ∀ r ∈ loopRegs L, q7.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q8_exit : q8.exit = .call "free" := by decide +kernel
theorem q8_mem : q8.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 0) ∧ q8.out.reg .rdi = some (.load 1 32 8) := by
  decide +kernel
theorem q8_keeps : keeps (hS L) q8.out = true := by decide +kernel

theorem q9_exit : q9.exit = .cond (.cmp .eq .W64 (.load 1 48 8) (.lit 0)) label_9 := by decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_loop : ∀ r ∈ loopRegs L, q9.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q10_exit : q10.exit = .call "free" := by decide +kernel
theorem q10_mem : q10.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q10_regs : q10.out.reg .rsp = some (.ptr 0 0) ∧ q10.out.reg .rdi = some (.load 1 56 8) := by
  decide +kernel
theorem q10_keeps : keeps (hS L) q10.out = true := by decide +kernel

theorem q11_exit : q11.exit = .jump label_9 := by decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_loop : ∀ r ∈ loopRegs L, q11.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q12_exit : q12.exit = .cond (.cmp .eq .W64 (.load 1 L.capOff 8) (.lit 0)) label_11 := by
  decide +kernel
theorem q12_mem : q12.out.mem = [] := by decide +kernel
theorem q12_regs : ∀ r ∈ tailRegs L, q12.out.reg r = (tS L).reg r ∧ ((tS L).reg r).isSome = true := by
  decide +kernel

theorem q13_exit : q13.exit = .jump "free" := by decide +kernel
theorem q13_mem : q13.out.mem = [] := by decide +kernel
theorem q13_regs : q13.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 0 : Nat) : Int)) ∧
    q13.out.reg .rdi = some (.load 1 0 8) ∧ (∀ x ∈ L.saved, q13.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q13.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem q14_exit : q14.exit = .ret (.load 0 (L.P + 8) 8) := by decide +kernel
theorem q14_mem : q14.out.mem = [] := by decide +kernel
theorem q14_regs : q14.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ L.saved, q14.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q14.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b4Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b7Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b9Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b3Offset := by decide +kernel
theorem label_10_eq : label_10Offset = b12Offset := by decide +kernel
theorem label_11_eq : label_11Offset = b14Offset := by decide +kernel

theorem l_ok : L.Ok where
  cs := by decide
  cover r hr := by cases r <;> simp_all [calleeSaved]
  saved := by decide
  bufAt := by decide
  cap := by decide
  pos := by decide

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {buf p cap0 : BitVec 64} {len nOut : Nat}
  {xs : Nat → PartSlot} {m0 mp : MachineData}

/-- **A slot's drop**, from its empty test (`b4`) to the move to the next (`b3`): nothing for an
empty slot; else each of its three vectors' buffers whose capacity is not zero. -/
theorem slot_spec (V : MapPre rt S σ buf p cap0 len nOut xs m0) (P : Pushed L rt S σ buf m0 mp)
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) {i : Nat} {st : MachineState}
    (B : Body L rt S σ buf p len (fun i ↦ (xs i).blocks) m0 mp i (upTo (fun i ↦ (xs i).blocks) i) st)
    (hpc : st.pc = Host.addrOf (k + b4Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      Body L rt S σ buf p len (fun i ↦ (xs i).blocks) m0 mp i
        (upTo (fun i ↦ (xs i).blocks) (i + 1)) st') st := by
  have hL := l_ok
  have V' := V.toPre
  have hil := B.il
  obtain ⟨⟨hc0, hb0⟩, ⟨hc1, hb1⟩, ⟨hc2, hb2⟩⟩ := V.slots i hil
  have hU := upTo_succ (fun i ↦ (xs i).blocks) i
  have hpre : upTo (fun i ↦ (xs i).blocks) (i + 1) <+: upTo (fun i ↦ (xs i).blocks) len :=
    upTo_prefix _ (by omega)
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk10 : b10.IsInfixAt Host.prog (k + b10Offset) := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk11 : b11.IsInfixAt Host.prog (k + b11Offset) := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := V'.wf_h hL hil (B.toTail.kept P) B.pfx 0
  have hcap0 : (hEnv L m0 p i st.data 0).load 1 0 8 = (xs i).v0.cap :=
    B.load_slot V' P hL (o := 0) (by decide) hc0 rfl rfl
  -- `b4`: an empty slot, on to the next.
  refine B.test hdk hk4 (q4_exit ▸ q4.run) hwf (B.match_h 0) rfl q4_mem q4_loop hpc
    fun st1 B1 hm1 hpc1 ↦ ?_
  have hnone : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval
      (hEnv L m0 p i st.data 0) = ((xs i).v0.cap == noneCap) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcap0]
  rw [hnone] at hpc1
  by_cases hn : (xs i).v0.cap = noneCap
  · simp only [hn, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_9_at, label_9_eq] at hpc1
    refine .done _ ⟨hpc1, ?_⟩
    rw [hU, show (xs i).blocks = [] by simp [PartSlot.blocks, hn], List.append_nil]
    exact B1
  · simp only [beq_iff_eq, hn, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b4_next] at hpc1
    have hfin : upTo (fun i ↦ (xs i).blocks) i ++ vb (xs i).v0 ++ vb (xs i).v1 ++ vb (xs i).v2 =
        upTo (fun i ↦ (xs i).blocks) (i + 1) := by
      rw [hU]
      simp [PartSlot.blocks, hn]
    have hpre' := hfin ▸ hpre
    -- `b5`, `b6`: the first vector, tested from `b4`'s state.
    refine Eventually.bind (vec_phase V' P hL hdk hfree hk5 (q5_exit ▸ q5.run) hwf hm1
      (hm1.dmem_eq hwf q4_mem) q5_mem q5_loop (cap_test_and hcap0) (by rw [Nat.add_assoc, b5_next])
      hk6 (q6_exit ▸ q6.run) q6_mem q6_regs.1 q6_keeps q6_regs.2 (by decide) hb0 B1 hpc1
      (b := ((xs i).v0.buf, (xs i).v0.n)) (r := vb (xs i).v1 ++ vb (xs i).v2)
      fun hf ↦ vb_pfx (by simpa [vb] using hpre') hf) fun st2 ⟨hbr2, B2⟩ ↦ ?_
    have hpc2 : st2.pc = Host.addrOf (k + b7Offset) := hbr2.elim
      (fun h ↦ by rw [h.2, hp.label label_5_at, label_5_eq])
      (fun h ↦ by rw [h.2, Nat.add_assoc, b6_next])
    -- `b7`, `b8`: the second vector.
    refine Eventually.bind (vec_phase V' P hL hdk hfree hk7 (q7_exit ▸ q7.run)
      (V'.wf_h hL hil (B2.toTail.kept P) B2.pfx 0) (B2.match_h 0) rfl q7_mem q7_loop
      (cap_test (B2.load_slot V' P hL (o := 24) (by decide) hc1 rfl rfl)) (by rw [Nat.add_assoc, b7_next])
      hk8 (q8_exit ▸ q8.run) q8_mem q8_regs.1 q8_keeps q8_regs.2 (by decide) hb1 B2 hpc2
      (b := ((xs i).v1.buf, (xs i).v1.n)) (r := vb (xs i).v2)
      fun hf ↦ vb_pfx (by simpa [vb] using hpre') hf) fun st3 ⟨hbr3, B3⟩ ↦ ?_
    have hpc3 : st3.pc = Host.addrOf (k + b9Offset) := hbr3.elim
      (fun h ↦ by rw [h.2, hp.label label_7_at, label_7_eq])
      (fun h ↦ by rw [h.2, Nat.add_assoc, b8_next])
    -- `b9`, `b10`: the third vector, then `b11` back to the move on.
    refine Eventually.bind (vec_phase V' P hL hdk hfree hk9 (q9_exit ▸ q9.run)
      (V'.wf_h hL hil (B3.toTail.kept P) B3.pfx 0) (B3.match_h 0) rfl q9_mem q9_loop
      (cap_test (B3.load_slot V' P hL (o := 48) (by decide) hc2 rfl rfl)) (by rw [Nat.add_assoc, b9_next])
      hk10 (q10_exit ▸ q10.run) q10_mem q10_regs.1 q10_keeps q10_regs.2 (by decide) hb2 B3 hpc3
      (b := ((xs i).v2.buf, (xs i).v2.n)) (r := [])
      fun hf ↦ vb_pfx (by simpa [vb] using hpre') hf) fun st4 ⟨hbr4, B4⟩ ↦ ?_
    have B4' : Body L rt S σ buf p len (fun i ↦ (xs i).blocks) m0 mp i
        (upTo (fun i ↦ (xs i).blocks) (i + 1)) st4 := hfin ▸ B4
    rcases hbr4 with ⟨-, h⟩ | ⟨-, h⟩
    · refine .done _ ⟨?_, B4'⟩
      rw [h, hp.label label_9_at, label_9_eq]
    · rw [Nat.add_assoc, b10_next] at h
      refine B4'.jump hdk hk11 (q11_exit ▸ q11.run) (V'.wf_h hL hil (B4'.toTail.kept P) B4'.pfx 0) (B4'.match_h 0) rfl
        q11_mem q11_loop h fun st5 B5 hpc5 ↦ .done _ ⟨?_, B5⟩
      rw [hpc5, hp.label label_9_at, label_9_eq]

/-- **The end** (`b12`): the buffer freed by a tail call (`b13`) if its capacity is not zero, else
the return (`b14`). -/
theorem tail (V : MapPre rt S σ buf p cap0 len nOut xs m0) (P : Pushed L rt S σ buf m0 mp)
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) {st : MachineState}
    (T : Tail L rt S σ buf m0 mp (upTo (fun i ↦ (xs i).blocks) len) st)
    (hpc : st.pc = Host.addrOf (k + b12Offset)) :
    Eventually (step1 Host.exe) (Done L rt S σ cap0 buf len nOut (fun i ↦ (xs i).blocks) m0) st :=
  tail_spec V.toPre P l_ok hdk hfree (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q12_exit ▸ q12.run)
    q12_mem q12_regs (by rw [hp.label label_11_at, label_11_eq])
    (by rw [Nat.add_assoc, b12_next]; exact b13_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (q13_exit ▸ q13.run) q13_mem q13_regs.1 q13_regs.2.1 q13_regs.2.2.1 q13_regs.2.2.2
    (fun m hh _ _ ↦ KeccakF.load_of_wordAt (BytesAt.of_same V.wbuf fun j hj ↦ by
      simp only [List.length_map, List.length_range] at hj
      rw [add_add_ofNat]
      exact hh _ (by decide +revert)))
    (b14_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q14_exit ▸ q14.run) q14_mem q14_regs.1 q14_regs.2.1
    q14_regs.2.2 T hpc

/-- **The drop of `pack_products_buckets`' remaining slots meets its contract**, using `free`'s
(`FreeSpec`). -/
theorem drop_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (σ : RtState)
    (buf p cap0 : BitVec 64) (len nOut : Nat) (xs : Nat → PartSlot) :
    Spec (Kraken.label! entryLabel) (MapPre rt S σ buf p cap0 len nOut xs)
      (Post L rt S σ cap0 buf len nOut fun i ↦ (xs i).blocks) := by
  intro m0 V
  rw [hp.label entry_at, entry_eq]
  have hd : ∀ {Sx : SState}, Sx.reg .r13 = some (.reg .r13) → Sx.reg .rbp = some (.reg .rbp) →
      TregsOk L (tEnv L m0 m0 0) Sx m0 buf := by
    intro Sx h13 hbp x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, h13, rfl⟩
    · exact ⟨_, hbp, rfl⟩
  have hlen := V.hlen
  have eptr : (tEnv L m0 m0 0).load 1 8 8 = p := KeccakF.load_of_wordAt V.wptr
  have eend : (tEnv L m0 m0 0).load 1 24 8 = p + BitVec.ofNat 64 (128 * len) :=
    KeccakF.load_of_wordAt V.wend
  have hcond : (SBool.cmp .eq .W64 (.load 1 24 8) (.load 1 8 8)).eval (tEnv L m0 m0 0) =
      decide (len = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, eend, eptr]
    by_cases h : len = 0
    · simp [h]
    · have hx : BitVec.ofNat 64 (128 * len) ≠ 0#64 := fun e ↦ by
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at this
        simp at this
        omega
      simp [h, hx]
  obtain ⟨hrsp0, hhdr0, h130, hbp0⟩ := q0_regs
  obtain ⟨hrsp1, hhdr1, h131, hbp1, hcnt1, hcur1, hfree1⟩ := q1_regs
  refine entry_spec l_ok hdk V.toPre (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q0_exit ▸ q0.run)
    q0_find q0_written (fun _ h ↦ absurd h List.not_mem_nil) hrsp0 hhdr0 (hd h130 hbp0) hcond (by rw [hp.label label_10_at, label_10_eq])
    (by rw [Nat.add_assoc, b0_next]; exact b1_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (q1_exit ▸ q1.run) q1_mem hrsp1 hhdr1 (hd h131 hbp1) hcnt1 ?_ hcur1 ?_
    hfree1 (by rw [hp.label label_2_at, label_2_eq])
    (fun mp st P T hpc ↦ tail V P hp hdk hfree T hpc) fun mp st P B hpc ↦ ?_
  · -- The count: `(end - ptr) >> 7`.
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, eend, eptr]
    rw [show p + BitVec.ofNat 64 (128 * len) - p = BitVec.ofNat 64 (128 * len) by bv_omega,
      show shiftCount Width.W64 7#64 = 7 by decide]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (128 * len) >>> 7).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
    omega
  · -- The cursor: 56 bytes into the first slot.
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, eptr]
    rw [BitVec.add_comm]
    rfl
  refine loop_spec (kN := k + b3Offset) (fun i st B hpc ↦ slot_spec V P hp hdk hfree B hpc)
    (fun i st B hpc ↦ next_spec hdk (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q3_exit ▸ q3.run)
      q3_mem q3_regs.1 q3_regs.2.1 (fun env ↦ ?_) q3_regs.2.2 (by rw [hp.label label_10_at, label_10_eq])
      (by rw [Nat.add_assoc, b3_next]) (by omega) B hpc)
    (fun st T hpc ↦ tail V P hp hdk hfree T hpc) _ 0 st rfl B hpc
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show env.regs .r14 - 18446744073709551488#64 = env.regs .r14 + 128#64
  bv_omega

end

/-- info: 'ProverX64V3Clmul.KeccakGkr.SlotDrop.PartMap.drop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_spec

end ProverX64V3Clmul.KeccakGkr.SlotDrop.PartMap
