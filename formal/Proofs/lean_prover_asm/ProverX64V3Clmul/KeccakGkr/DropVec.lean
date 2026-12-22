module

public import ProverX64V3Clmul.KeccakGkr.SlotDrop.Box
public meta import ProverX64V3Clmul.KeccakGkr.SlotDrop.Box
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockVec
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockVec

/-!
# The drop of the reduction's slots, `Vec<Slot<(Box<SkipBlock>, Vec<[u64; 7]>)>>` (x86-64)

`core::ptr::drop_glue` of the vector of `skip_sums`' reduction slots (`SlotDrop.BoxSlot`), ingested
as `ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockVec`. The function saves the six callee-saved
registers and the buffer in the frame (`b0`), takes the cursor sixteen bytes into the first slot in
R13 and `free` in RBP (`b1`); per slot (`b3` to `b13`, R12 the slots left) `SlotDrop.slot_spec`'s
blocks with the box in R15 and the capacity in RBX; the move on (`b2`); the capacity's test (`b14`),
the tail call on the buffer from the frame (`b15`) or the return (`b16`).

`drop_vec_spec` proves the whole function under `FreeSpec` from `SlotDrop.Loop`'s lemmas.
-/

namespace ProverX64V3Clmul.KeccakGkr.DropVec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockVec ProverX64V3Clmul.KeccakGkr.SlotDrop

@[expose] public section

/-- The drop's layout: six pushes and the buffer's slot, the vector in R14, the cursor in R13, the
slots left in R12, `free` in RBP, the buffer at the frame's byte 8. -/
abbrev L : Lay where
  P := 56
  H := 24
  capOff := 0
  W := 128
  c := 16
  rHdr := .r14
  rCur := .r13
  rCnt := .r12
  rFree := .rbp
  tregs := []
  saved := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]
  bufAt := [8]

/-- **The drop's precondition**: `VecPre` for the blocks the slots free, and each slot's words. -/
structure BoxVecPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap0 p lenBV : BitVec 64)
    (nOut : Nat) (xs : Nat → BoxSlot) (m : MachineData) : Prop
    extends VecPre L rt S σ cap0 p lenBV nOut (fun i ↦ (xs i).blocks) m where
  slots : ∀ i < lenBV.toNat, (xs i).At m.dmem (sb L p i)

end

set_option Elab.async false

sym_part q0 := exec b0 (eS L)
sym_part q1 := exec b1 q0.out
sym_part q2 := exec b2 nS
sym_part q3 := exec b3 (hS L)
sym_part q4 := exec b4 (bAS L)
sym_part q5 := exec b5 (bS L .r15)
sym_part q6 := exec b6 (bS L .r15)
sym_part q7 := exec b7 (bS L .r15)
sym_part q8 := exec b8 (bS L .r15)
sym_part q9 := exec b9 (bS L .r15)
sym_part q10 := exec b10 (bS L .r15)
sym_part q11 := exec b11 (hS L)
sym_part q12 := exec b12 (hS L)
sym_part q13 := exec b13 (hS L)
sym_part q14 := exec b14 (tS L)
sym_part q15 := exec b15 (tS L)
sym_part q16 := exec b16 (tS L)

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0))
    label_12 := by decide +kernel
theorem q0_find : ∀ x ∈ L.saved, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_find8 : ∀ j < 8, findWrite 0 (8 + j) q0.out.mem = some (.load 1 8 8, j) := by decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ L.P + 8 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg L.rHdr = some (.ptr 1 0) := by
  decide +kernel

theorem q1_exit : q1.exit = .jump label_2 := by decide +kernel
theorem q1_mem : q1.out.mem = q0.out.mem := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 8) ∧ q1.out.reg L.rHdr = some (.ptr 1 0) ∧
    q1.out.reg L.rCnt = some (.load 1 16 8) ∧
    q1.out.reg L.rCur = some (.bin .add .W64 (.load 1 8 8) (.lit 16)) ∧
    q1.out.reg L.rFree = some (.label "free") := by decide +kernel

theorem q2_exit : q2.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) (.lit 0)) label_12 :=
  by decide +kernel
theorem q2_mem : q2.out.mem = [] := by decide +kernel
theorem q2_regs : q2.out.reg L.rCnt = some (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) ∧
    q2.out.reg L.rCur = some (.bin .sub .W64 (.reg .r13) (.lit 18446744073709551488)) ∧
    ∀ r ∈ L.rFree :: tailRegs L, q2.out.reg r = some (.reg r) := by decide +kernel

theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.load 1 8 8) (.lit 18446744073709551615)) label_11 :=
  by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_loop : ∀ r ∈ loopRegs L, q3.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel
theorem q3_cap : q3.out.reg .rbx = some (.load 1 8 8) := by decide +kernel

theorem q4_exit : q4.exit = .cond (.cmp .eq .W64 (.load 2 0 8) (.lit 0)) label_5 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_loop : ∀ r ∈ loopRegs L, q4.out.reg r = (bAS L).reg r ∧ ((bAS L).reg r).isSome = true := by
  decide +kernel
theorem q4_cap : q4.out.reg .rbx = (bAS L).reg .rbx ∧ ((bAS L).reg .rbx).isSome = true := by decide +kernel
theorem q4_box : q4.out.reg .r15 = some (.load 1 0 8) := by decide +kernel

theorem q5_exit : q5.exit = .call "free" := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧ q5.out.reg .rdi = some (.load 2 8 8) := by
  decide +kernel
theorem q5_keeps : keeps (bS L .r15) q5.out = true := by decide +kernel

theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.load 2 24 8) (.lit 0)) label_7 := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_loop : ∀ r ∈ loopRegs L, q6.out.reg r = (bS L .r15).reg r ∧ ((bS L .r15).reg r).isSome = true := by
  decide +kernel
theorem q6_box : q6.out.reg .r15 = (bS L .r15).reg .r15 ∧ q6.out.reg .rbx = (bS L .r15).reg .rbx ∧
    ((bS L .r15).reg .r15).isSome = true ∧ ((bS L .r15).reg .rbx).isSome = true := by decide +kernel

theorem q7_exit : q7.exit = .call "free" := by decide +kernel
theorem q7_mem : q7.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q7_regs : q7.out.reg .rsp = some (.ptr 0 0) ∧ q7.out.reg .rdi = some (.load 2 32 8) := by
  decide +kernel
theorem q7_keeps : keeps (bS L .r15) q7.out = true := by decide +kernel

theorem q8_exit : q8.exit = .cond (.cmp .eq .W64 (.load 2 48 8) (.lit 0)) label_9 := by decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_loop : ∀ r ∈ loopRegs L, q8.out.reg r = (bS L .r15).reg r ∧ ((bS L .r15).reg r).isSome = true := by
  decide +kernel
theorem q8_box : q8.out.reg .r15 = (bS L .r15).reg .r15 ∧ q8.out.reg .rbx = (bS L .r15).reg .rbx ∧
    ((bS L .r15).reg .r15).isSome = true ∧ ((bS L .r15).reg .rbx).isSome = true := by decide +kernel

theorem q9_exit : q9.exit = .call "free" := by decide +kernel
theorem q9_mem : q9.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q9_regs : q9.out.reg .rsp = some (.ptr 0 0) ∧ q9.out.reg .rdi = some (.load 2 56 8) := by
  decide +kernel
theorem q9_keeps : keeps (bS L .r15) q9.out = true := by decide +kernel

theorem q10_exit : q10.exit = .call "free" := by decide +kernel
theorem q10_mem : q10.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q10_regs : q10.out.reg .rsp = some (.ptr 0 0) ∧ q10.out.reg .rdi = some (.ptr 2 (-30016)) := by
  decide +kernel
theorem q10_keeps : keeps (bS L .r15) q10.out = true := by decide +kernel

theorem q11_exit : q11.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))
    label_11 := by decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_loop : ∀ r ∈ loopRegs L, q11.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q12_exit : q12.exit = .call "free" := by decide +kernel
theorem q12_mem : q12.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q12_regs : q12.out.reg .rsp = some (.ptr 0 0) ∧ q12.out.reg .rdi = some (.load 1 16 8) := by
  decide +kernel
theorem q12_keeps : keeps (hS L) q12.out = true := by decide +kernel

theorem q13_exit : q13.exit = .jump label_11 := by decide +kernel
theorem q13_mem : q13.out.mem = [] := by decide +kernel
theorem q13_loop : ∀ r ∈ loopRegs L, q13.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q14_exit : q14.exit = .cond (.cmp .eq .W64 (.load 1 L.capOff 8) (.lit 0)) label_13 := by
  decide +kernel
theorem q14_mem : q14.out.mem = [] := by decide +kernel
theorem q14_regs : ∀ r ∈ tailRegs L, q14.out.reg r = (tS L).reg r ∧ ((tS L).reg r).isSome = true := by
  decide +kernel

theorem q15_exit : q15.exit = .jump "free" := by decide +kernel
theorem q15_mem : q15.out.mem = [] := by decide +kernel
theorem q15_regs : q15.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 0 : Nat) : Int)) ∧
    q15.out.reg .rdi = some (.load 0 8 8) ∧ (∀ x ∈ L.saved, q15.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q15.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem q16_exit : q16.exit = .ret (.load 0 (L.P + 8) 8) := by decide +kernel
theorem q16_mem : q16.out.mem = [] := by decide +kernel
theorem q16_regs : q16.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ L.saved, q16.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q16.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b3Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b6Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b8Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b10Offset := by decide +kernel
theorem label_11_eq : label_11Offset = b2Offset := by decide +kernel
theorem label_12_eq : label_12Offset = b14Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b16Offset := by decide +kernel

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
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {cap0 p lenBV : BitVec 64} {nOut : Nat}
  {xs : Nat → BoxSlot} {m0 mp : MachineData}

/-- **The end** (`b14`): the buffer freed by a tail call (`b15`) if its capacity is not zero, else
the return (`b16`). -/
theorem tail (V : BoxVecPre rt S σ cap0 p lenBV nOut xs m0) (P : Pushed L rt S σ p m0 mp)
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) {st : MachineState}
    (T : Tail L rt S σ p m0 mp (upTo (fun i ↦ (xs i).blocks) lenBV.toNat) st)
    (hpc : st.pc = Host.addrOf (k + b14Offset)) :
    Eventually (step1 Host.exe) (Done L rt S σ cap0 p lenBV.toNat nOut (fun i ↦ (xs i).blocks) m0) st :=
  tail_spec V.toPre P l_ok hdk hfree (b14_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q14_exit ▸ q14.run)
    q14_mem q14_regs (by rw [hp.label label_13_at, label_13_eq])
    (by rw [Nat.add_assoc, b14_next]; exact b15_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (q15_exit ▸ q15.run) q15_mem q15_regs.1 q15_regs.2.1 q15_regs.2.2.1 q15_regs.2.2.2
    (fun _ _ _ hb ↦ KeccakF.load_of_wordAt (hb 8 List.mem_cons_self))
    (b16_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q16_exit ▸ q16.run) q16_mem q16_regs.1 q16_regs.2.1
    q16_regs.2.2 T hpc

/-- **The drop of the reduction's slots meets its contract**, using `free`'s (`FreeSpec`). -/
theorem drop_vec_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (σ : RtState)
    (cap0 p lenBV : BitVec 64) (nOut : Nat) (xs : Nat → BoxSlot) :
    Spec (Kraken.label! entryLabel) (BoxVecPre rt S σ cap0 p lenBV nOut xs)
      (Post L rt S σ cap0 p lenBV.toNat nOut fun i ↦ (xs i).blocks) := by
  intro m0 V
  rw [hp.label entry_at, entry_eq]
  have hk : ∀ {j : Nat} {bj : List Directive}, bj.IsInfixAt code j → bj ≠ [] → bj.IsInfixAt Host.prog (k + j) :=
    fun h hn ↦ h.trans hp.1 hn
  obtain ⟨hrsp0, hhdr0⟩ := q0_regs
  obtain ⟨hrsp1, hhdr1, hcnt1, hcur1, hfree1⟩ := q1_regs
  refine entry_spec l_ok hdk V.toPre (hk b0_in_code (List.cons_ne_nil _ _)) (q0_exit ▸ q0.run)
    q0_find q0_written (fun o ho ↦ ?_) hrsp0 hhdr0 (fun _ h ↦ absurd h List.not_mem_nil) V.len_test
    (by rw [hp.label label_12_at, label_12_eq])
    (by rw [Nat.add_assoc, b0_next]; exact hk b1_in_code (List.cons_ne_nil _ _))
    (q1_exit ▸ q1.run) q1_mem hrsp1 hhdr1 (fun _ h ↦ absurd h List.not_mem_nil) hcnt1
    (by rw [show (Sym.load 1 16 8).eval _ = _ from V.elen, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    hcur1 (by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (tEnv L m0 m0 0).load 1 8 8 = p from V.ep]
      rfl)
    hfree1 (by rw [hp.label label_2_at, label_2_eq])
    (fun mp st P T hpc ↦ tail V P hp hdk hfree T hpc) fun mp st P B hpc ↦ ?_
  · rw [List.mem_singleton] at ho
    subst ho
    exact ⟨_, q0_find8, V.ep⟩
  refine loop_spec (kN := k + b2Offset)
    (fun i st B hpc ↦ slot_spec V.toPre P l_ok (by decide) hdk hfree (xs := xs) rfl
      (rBox := .r15) (rCap := .rbx) ⟨rfl, rfl⟩
      (hk b3_in_code (List.cons_ne_nil _ _)) (q3_exit ▸ q3.run) q3_mem q3_loop q3_cap
      (by rw [hp.label label_11_at, label_11_eq]) (by rw [Nat.add_assoc, b3_next])
      (hk b4_in_code (List.cons_ne_nil _ _)) (q4_exit ▸ q4.run) q4_mem q4_loop q4_cap q4_box
      (by rw [hp.label label_5_at, label_5_eq]) (by rw [Nat.add_assoc, b4_next])
      (hk b5_in_code (List.cons_ne_nil _ _)) (q5_exit ▸ q5.run) q5_mem q5_regs q5_keeps
      (by rw [Nat.add_assoc, b5_next])
      (hk b6_in_code (List.cons_ne_nil _ _)) (q6_exit ▸ q6.run) q6_mem q6_loop q6_box
      (by rw [hp.label label_7_at, label_7_eq]) (by rw [Nat.add_assoc, b6_next])
      (hk b7_in_code (List.cons_ne_nil _ _)) (q7_exit ▸ q7.run) q7_mem q7_regs q7_keeps
      (by rw [Nat.add_assoc, b7_next])
      (hk b8_in_code (List.cons_ne_nil _ _)) (q8_exit ▸ q8.run) q8_mem q8_loop q8_box
      (by rw [hp.label label_9_at, label_9_eq]) (by rw [Nat.add_assoc, b8_next])
      (hk b9_in_code (List.cons_ne_nil _ _)) (q9_exit ▸ q9.run) q9_mem q9_regs q9_keeps
      (by rw [Nat.add_assoc, b9_next])
      (hk b10_in_code (List.cons_ne_nil _ _)) (q10_exit ▸ q10.run) q10_mem q10_regs q10_keeps
      (by rw [Nat.add_assoc, b10_next])
      (hk b11_in_code (List.cons_ne_nil _ _)) (q11_exit ▸ q11.run) q11_mem q11_loop
      (by rw [Nat.add_assoc, b11_next])
      (hk b12_in_code (List.cons_ne_nil _ _)) (q12_exit ▸ q12.run) q12_mem q12_regs q12_keeps
      (by rw [Nat.add_assoc, b12_next])
      (hk b13_in_code (List.cons_ne_nil _ _)) (q13_exit ▸ q13.run) q13_mem q13_loop
      (V.slots i B.il) B hpc)
    (fun i st B hpc ↦ next_spec hdk (hk b2_in_code (List.cons_ne_nil _ _)) (q2_exit ▸ q2.run)
      q2_mem q2_regs.1 q2_regs.2.1 (fun env ↦ ?_) q2_regs.2.2 (by rw [hp.label label_12_at, label_12_eq])
      (by rw [Nat.add_assoc, b2_next]) lenBV.isLt B hpc)
    (fun st T hpc ↦ tail V P hp hdk hfree T hpc) _ 0 st rfl B hpc
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show env.regs .r13 - 18446744073709551488#64 = env.regs .r13 + 128#64
  bv_omega

end

/-- info: 'ProverX64V3Clmul.KeccakGkr.DropVec.drop_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_vec_spec

end ProverX64V3Clmul.KeccakGkr.DropVec
