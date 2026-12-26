module

public import ProverX64V3Clmul.KeccakGkr.SlotDrop.Slots
public meta import ProverX64V3Clmul.KeccakGkr.SlotDrop.Slots
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsVec2
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsVec2

/-!
# The drop of a vector of one-vector `Sums` slots (x86-64)

`core::ptr::drop_glue::<Vec<Slot<(((), Vec<u64>), Sums)>>>` (`sums2Blocks`), ingested as
`ProverX64V3Clmul.KeccakGkr.ProverSumsVec2`, of layout `vecL 640 8`: the pushes, the buffer and the
length (`b0`), the cursor and `free` (`b1`); per slot the test of its vector's capacity, signed, against
zero (`b4`), the call of `free` (`b5`), the jump back (`b6`), the move on (`b3`); the capacity's test
(`b7`), the tail call (`b8`) or the return (`b9`). `b2` is the loop's alignment, never run.

`drop_spec` proves the whole function under `FreeSpec` from `SlotDrop.Loop`'s lemmas and one slot's
drop (`slot_spec`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotDrop.SumsVec2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr.ProverSumsVec2
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock (VecBuf)

@[expose] public section

/-- The drop's layout. -/
abbrev L : Lay := vecL 640 8

/-- **The drop's precondition**: `VecPre` for the blocks the slots free, and each slot's words. -/
structure Sums2Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap0 p lenBV : BitVec 64)
    (nOut : Nat) (xs : Nat → VecBuf) (m : MachineData) : Prop
    extends VecPre L rt S σ cap0 p lenBV nOut (fun i ↦ sums2Blocks (xs i)) m where
  slots : ∀ i < lenBV.toNat, VecAt m.dmem (sb L p i) 0 (xs i)

end

set_option Elab.async false

sym_part q0 := exec b0 (eS L)
sym_part q1 := exec b1 q0.out
sym_part q3 := exec b3 nS
sym_part q4 := exec b4 (hS L)
sym_part q5 := exec b5 (hS L)
sym_part q6 := exec b6 (hS L)
sym_part q7 := exec b7 (tS L)
sym_part q8 := exec b8 (tS L)
sym_part q9 := exec b9 (tS L)

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0))
    label_5 := by decide +kernel
theorem q0_find : ∀ x ∈ L.saved, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ L.P + 8 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg L.rHdr = some (.ptr 1 0) ∧
    q0.out.reg .rbx = some (.load 1 8 8) ∧ q0.out.reg .rbp = some (.reg .rbp) := by decide +kernel

theorem q1_exit : q1.exit = .jump label_2 := by decide +kernel
theorem q1_mem : q1.out.mem = q0.out.mem := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 8) ∧ q1.out.reg L.rHdr = some (.ptr 1 0) ∧
    q1.out.reg .rbx = some (.load 1 8 8) ∧ q1.out.reg .rbp = some (.reg .rbp) ∧
    q1.out.reg L.rCnt = some (.load 1 16 8) ∧
    q1.out.reg L.rCur = some (.bin .add .W64 (.load 1 8 8) (.lit 8)) ∧
    q1.out.reg L.rFree = some (.label "free") := by decide +kernel

theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) (.lit 0)) label_5 :=
  by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_regs : q3.out.reg L.rCnt = some (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) ∧
    q3.out.reg L.rCur = some (.bin .add .W64 (.lit 640) (.reg .r12)) ∧
    ∀ r ∈ L.rFree :: tailRegs L, q3.out.reg r = some (.reg r) := by decide +kernel

/-- The test of `jle`: the capacity's top bit set (with `cmpq $0`, no overflow), or zero. -/
abbrev le0 : SBool :=
  (((SBool.msb .W64 (.load 1 0 8)).beq (.cmp .subV .W64 (.load 1 0 8) (.lit 0))).not.or
    (.cmp .eq .W64 (.load 1 0 8) (.lit 0)))

theorem q4_exit : q4.exit = .cond le0 label_4 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_loop : ∀ r ∈ loopRegs L, q4.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q5_exit : q5.exit = .call "free" := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧ q5.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q5_keeps : keeps (hS L) q5.out = true := by decide +kernel

theorem q6_exit : q6.exit = .jump label_4 := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_loop : ∀ r ∈ loopRegs L, q6.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q7_exit : q7.exit = .cond (.cmp .eq .W64 (.load 1 L.capOff 8) (.lit 0)) label_6 := by
  decide +kernel
theorem q7_mem : q7.out.mem = [] := by decide +kernel
theorem q7_regs : ∀ r ∈ tailRegs L, q7.out.reg r = (tS L).reg r ∧ ((tS L).reg r).isSome = true := by
  decide +kernel

theorem q8_exit : q8.exit = .jump "free" := by decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 0 : Nat) : Int)) ∧
    q8.out.reg .rdi = some (.reg .rbx) ∧ (∀ x ∈ L.saved, q8.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q8.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem q9_exit : q9.exit = .ret (.load 0 (L.P + 8) 8) := by decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_regs : q9.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ L.saved, q9.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q9.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b4Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b3Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b7Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b9Offset := by decide +kernel

theorem l_ok : L.Ok := vecL_ok (by decide)

/-- `jle` after `cmpq $0` is taken iff the capacity's top bit is set or it is zero. -/
theorem le0_eval [Kraken.Labels] {env : Env} {v : BitVec 64} (h : env.load 1 0 8 = v) :
    le0.eval env = !!(v.msb || v == 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h, show (0#64).signed = 0 from rfl]

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {cap0 p lenBV : BitVec 64} {nOut : Nat}
  {xs : Nat → VecBuf} {m0 mp : MachineData}

/-- **A slot's drop**, from its test (`b4`) to the move to the next (`b3`): its buffer freed if
`sums2Blocks` says so. -/
theorem slot_spec (V : Sums2Pre rt S σ cap0 p lenBV nOut xs m0) (P : Pushed L rt S σ p m0 mp)
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) {i : Nat} {st : MachineState}
    (B : Body L rt S σ p p lenBV.toNat (fun i ↦ sums2Blocks (xs i)) m0 mp i
      (upTo (fun i ↦ sums2Blocks (xs i)) i) st)
    (hpc : st.pc = Host.addrOf (k + b4Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      Body L rt S σ p p lenBV.toNat (fun i ↦ sums2Blocks (xs i)) m0 mp i
        (upTo (fun i ↦ sums2Blocks (xs i)) (i + 1)) st') st := by
  have hL := l_ok
  have V' := V.toPre
  have hil := B.il
  obtain ⟨hc0, hb0⟩ := V.slots i hil
  have hU := upTo_succ (fun i ↦ sums2Blocks (xs i)) i
  have hpre : upTo (fun i ↦ sums2Blocks (xs i)) (i + 1) <+: upTo (fun i ↦ sums2Blocks (xs i)) lenBV.toNat :=
    upTo_prefix _ (by omega)
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (vec_phase V' P hL hdk hfree hk4 (q4_exit ▸ q4.run)
      (V'.wf_h hL hil (B.toTail.kept P) B.pfx 0) (B.match_h 0) rfl q4_mem q4_loop
      (le0_eval (B.load_slot V' P hL (o := 0) (by decide) hc0 rfl rfl)) (by rw [Nat.add_assoc, b4_next])
      hk5 (q5_exit ▸ q5.run) q5_mem q5_regs.1 q5_keeps q5_regs.2 (by decide) hb0 B hpc
      (b := ((xs i).buf, (xs i).n)) (r := [])
      fun hf ↦ by
        have e : sums2Blocks (xs i) = [((xs i).buf, (xs i).n)] := by rw [sums2Blocks, hf]; rfl
        have h := hU ▸ hpre
        simp only [e] at h
        exact h) fun st1 ⟨hbr1, B1⟩ ↦ ?_
  have B1' : Body L rt S σ p p lenBV.toNat (fun i ↦ sums2Blocks (xs i)) m0 mp i
      (upTo (fun i ↦ sums2Blocks (xs i)) (i + 1)) st1 := hU ▸ B1
  rcases hbr1 with ⟨-, h⟩ | ⟨-, h⟩
  · refine .done _ ⟨?_, B1'⟩
    rw [h, hp.label label_4_at, label_4_eq]
  · rw [Nat.add_assoc, b5_next] at h
    refine B1'.jump hdk hk6 (q6_exit ▸ q6.run) (V'.wf_h hL hil (B1'.toTail.kept P) B1'.pfx 0) (B1'.match_h 0) rfl
      q6_mem q6_loop h fun st2 B2 hpc2 ↦ .done _ ⟨?_, B2⟩
    rw [hpc2, hp.label label_4_at, label_4_eq]

/-- **The end** (`b7`): the buffer freed by a tail call (`b8`) if its capacity is not zero, else
the return (`b9`). -/
theorem tail (V : Sums2Pre rt S σ cap0 p lenBV nOut xs m0) (P : Pushed L rt S σ p m0 mp)
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) {st : MachineState}
    (T : Tail L rt S σ p m0 mp (upTo (fun i ↦ sums2Blocks (xs i)) lenBV.toNat) st)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) :
    Eventually (step1 Host.exe) (Done L rt S σ cap0 p lenBV.toNat nOut (fun i ↦ sums2Blocks (xs i)) m0) st :=
  tail_spec V.toPre P l_ok hdk hfree (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q7_exit ▸ q7.run)
    q7_mem q7_regs (by rw [hp.label label_6_at, label_6_eq])
    (by rw [Nat.add_assoc, b7_next]; exact b8_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (q8_exit ▸ q8.run) q8_mem q8_regs.1 q8_regs.2.1 q8_regs.2.2.1 q8_regs.2.2.2
    (fun _ _ hr _ ↦ hr (.rbx, .buf) List.mem_cons_self)
    (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q9_exit ▸ q9.run) q9_mem q9_regs.1 q9_regs.2.1
    q9_regs.2.2 T hpc

/-- **The drop of a vector of one-vector `Sums` slots meets its contract**, using `free`'s
(`FreeSpec`). -/
theorem drop_spec (hp : Placed code k) (hdk : DfKept)
    (hfree : FreeSpec rt S) (σ : RtState) (cap0 p lenBV : BitVec 64) (nOut : Nat) (xs : Nat → VecBuf) :
    Spec (Kraken.label! entryLabel) (Sums2Pre rt S σ cap0 p lenBV nOut xs)
      (Post L rt S σ cap0 p lenBV.toNat nOut fun i ↦ sums2Blocks (xs i)) := by
  intro m0 V
  rw [hp.label entry_at, entry_eq]
  have hd : ∀ {Sx : SState}, Sx.reg .rbx = some (.load 1 8 8) → Sx.reg .rbp = some (.reg .rbp) →
      TregsOk L (tEnv L m0 m0 0) Sx m0 p := by
    intro Sx hbx hbp x hx
    simp only [L, vecL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, hbx, V.ep⟩
    · exact ⟨_, hbp, rfl⟩
  obtain ⟨hrsp0, hhdr0, hbx0, hbp0⟩ := q0_regs
  obtain ⟨hrsp1, hhdr1, hbx1, hbp1, hcnt1, hcur1, hfree1⟩ := q1_regs
  refine entry_spec l_ok hdk V.toPre (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q0_exit ▸ q0.run)
    q0_find q0_written (fun _ h ↦ absurd h List.not_mem_nil) hrsp0 hhdr0 (hd hbx0 hbp0) V.len_test (by rw [hp.label label_5_at, label_5_eq])
    (by rw [Nat.add_assoc, b0_next]; exact b1_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (q1_exit ▸ q1.run) q1_mem hrsp1 hhdr1 (hd hbx1 hbp1) hcnt1
    (by rw [show (Sym.load 1 16 8).eval _ = _ from V.elen, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    hcur1 (by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (tEnv L m0 m0 0).load 1 8 8 = p from V.ep]
      rfl)
    hfree1 (by rw [hp.label label_2_at, label_2_eq])
    (fun mp st P T hpc ↦ tail V P hp hdk hfree T hpc) fun mp st P B hpc ↦ ?_
  refine loop_spec (kN := k + b3Offset) (fun i st B hpc ↦ slot_spec V P hp hdk hfree B hpc)
    (fun i st B hpc ↦ next_spec hdk (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q3_exit ▸ q3.run)
      q3_mem q3_regs.1 q3_regs.2.1 (fun env ↦ ?_) q3_regs.2.2 (by rw [hp.label label_5_at, label_5_eq])
      (by rw [Nat.add_assoc, b3_next]) lenBV.isLt B hpc)
    (fun st T hpc ↦ tail V P hp hdk hfree T hpc) _ 0 st rfl B hpc
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show 640#64 + env.regs .r12 = env.regs .r12 + 640#64
  exact BitVec.add_comm _ _

end

/-- info: 'ProverX64V3Clmul.KeccakGkr.SlotDrop.SumsVec2.drop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_spec

end ProverX64V3Clmul.KeccakGkr.SlotDrop.SumsVec2
