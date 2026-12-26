module

public import ProverX64V3Clmul.KeccakGkr.SlotDrop.Slots
public meta import ProverX64V3Clmul.KeccakGkr.SlotDrop.Slots
public import Bridge.ProverX64V3Clmul.Code.Field.BitFoldBitFoldVec
public meta import Bridge.ProverX64V3Clmul.Code.Field.BitFoldBitFoldVec

/-!
# The drop of a `Vec<BitFold>` (x86-64)

`core::ptr::drop_glue::<Vec<primitives_x86v3clmul::bit_fold::BitFold>>`, ingested as
`ProverX64V3Clmul.Field.BitFoldBitFoldVec`, of layout `vecL 56 32`: each `BitFold` is 56 bytes, its
byte tables' vector at byte `0` and its nibble entries' at byte `24` (`Contract.lean`). The pushes,
the buffer and the length (`b0`), the cursor and `free` (`b1`); per `BitFold` each vector's test and
call of `free` (`b4` to `b7`), the jump back (`b8`), the move on (`b3`); the capacity's test (`b9`),
the tail call (`b10`) or the return (`b11`). `b2` is the loop's alignment, never run.

`drop_vec_spec` proves the whole function under `FreeSpec` from `KeccakGkr.SlotDrop.Loop`'s lemmas
and one `BitFold`'s drop (`slot_spec`).
-/

namespace ProverX64V3Clmul.BitFold.DropVec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.SlotDrop ProverX64V3Clmul.Field.BitFoldBitFoldVec
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock (VecBuf)

@[expose] public section

/-- The drop's layout. -/
abbrev L : Lay := vecL 56 32

/-- A `BitFold`'s two vectors: its byte tables' and its nibble entries'. -/
structure ElemV where
  tab : VecBuf
  nib : VecBuf

/-- The blocks a `BitFold`'s drop frees, in order. -/
def ElemV.blocks (e : ElemV) : List Blk := vb e.tab ++ vb e.nib

/-- **The drop's precondition**: `VecPre` for the blocks the `BitFold`s free, and each one's vectors'
words. -/
structure ElemPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap0 p lenBV : BitVec 64)
    (nOut : Nat) (es : Nat → ElemV) (m : MachineData) : Prop
    extends VecPre L rt S σ cap0 p lenBV nOut (fun i ↦ (es i).blocks) m where
  elems : ∀ i < lenBV.toNat, VecAt m.dmem (sb L p i) 0 (es i).tab ∧ VecAt m.dmem (sb L p i) 24 (es i).nib

end

set_option Elab.async false

sym_part q0 := exec b0 (eS L)
sym_part q1 := exec b1 q0.out
sym_part q3 := exec b3 nS
sym_part q4 := exec b4 (hS L)
sym_part q5 := exec b5 (hS L)
sym_part q6 := exec b6 (hS L)
sym_part q7 := exec b7 (hS L)
sym_part q8 := exec b8 (hS L)
sym_part q9 := exec b9 (tS L)
sym_part q10 := exec b10 (tS L)
sym_part q11 := exec b11 (tS L)

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0))
    label_7 := by decide +kernel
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
    q1.out.reg L.rCur = some (.bin .add .W64 (.load 1 8 8) (.lit 32)) ∧
    q1.out.reg L.rFree = some (.label "free") := by decide +kernel

theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) (.lit 0)) label_7 :=
  by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_regs : q3.out.reg L.rCnt = some (.bin .sub .W64 (.reg L.rCnt) (.lit 1)) ∧
    q3.out.reg L.rCur = some (.bin .add .W64 (.lit 56) (.reg .r12)) ∧
    ∀ r ∈ L.rFree :: tailRegs L, q3.out.reg r = some (.reg r) := by decide +kernel

theorem q4_exit : q4.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 0)) label_4 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_loop : ∀ r ∈ loopRegs L, q4.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q5_exit : q5.exit = .call "free" := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧ q5.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q5_keeps : keeps (hS L) q5.out = true := by decide +kernel

theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.load 1 24 8) (.lit 0)) label_6 := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_loop : ∀ r ∈ loopRegs L, q6.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q7_exit : q7.exit = .call "free" := by decide +kernel
theorem q7_mem : q7.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q7_regs : q7.out.reg .rsp = some (.ptr 0 0) ∧ q7.out.reg .rdi = some (.load 1 32 8) := by
  decide +kernel
theorem q7_keeps : keeps (hS L) q7.out = true := by decide +kernel

theorem q8_exit : q8.exit = .jump label_6 := by decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_loop : ∀ r ∈ loopRegs L, q8.out.reg r = (hS L).reg r ∧ ((hS L).reg r).isSome = true := by
  decide +kernel

theorem q9_exit : q9.exit = .cond (.cmp .eq .W64 (.load 1 L.capOff 8) (.lit 0)) label_8 := by
  decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_regs : ∀ r ∈ tailRegs L, q9.out.reg r = (tS L).reg r ∧ ((tS L).reg r).isSome = true := by
  decide +kernel

theorem q10_exit : q10.exit = .jump "free" := by decide +kernel
theorem q10_mem : q10.out.mem = [] := by decide +kernel
theorem q10_regs : q10.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 0 : Nat) : Int)) ∧
    q10.out.reg .rdi = some (.reg .rbx) ∧ (∀ x ∈ L.saved, q10.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q10.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem q11_exit : q11.exit = .ret (.load 0 (L.P + 8) 8) := by decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_regs : q11.out.reg .rsp = some (.ptr 0 ((L.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ L.saved, q11.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ x ∈ L.tregs, x.2 = .entry → q11.out.reg x.1 = some (.reg x.1) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b4Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b6Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b3Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b9Offset := by decide +kernel
theorem label_8_eq : label_8Offset = b11Offset := by decide +kernel

theorem l_ok : L.Ok := vecL_ok (by decide)

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {cap0 p lenBV : BitVec 64} {nOut : Nat}
  {es : Nat → ElemV} {m0 mp : MachineData}

/-- **A `BitFold`'s drop**, from its first vector's test (`b4`) to the move to the next (`b3`):
each vector's buffer whose capacity is not zero. -/
theorem slot_spec (V : ElemPre rt S σ cap0 p lenBV nOut es m0) (P : Pushed L rt S σ p m0 mp)
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) {i : Nat} {st : MachineState}
    (B : Body L rt S σ p p lenBV.toNat (fun i ↦ (es i).blocks) m0 mp i (upTo (fun i ↦ (es i).blocks) i) st)
    (hpc : st.pc = Host.addrOf (k + b4Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      Body L rt S σ p p lenBV.toNat (fun i ↦ (es i).blocks) m0 mp i
        (upTo (fun i ↦ (es i).blocks) (i + 1)) st') st := by
  have hL := l_ok
  have V' := V.toPre
  have hil := B.il
  obtain ⟨⟨hc0, hb0⟩, ⟨hc1, hb1⟩⟩ := V.elems i hil
  have hfin : upTo (fun i ↦ (es i).blocks) i ++ vb (es i).tab ++ vb (es i).nib =
      upTo (fun i ↦ (es i).blocks) (i + 1) := by
    rw [upTo_succ]
    simp [ElemV.blocks]
  have hpre' := hfin ▸ upTo_prefix (fun i ↦ (es i).blocks) (show i + 1 ≤ lenBV.toNat by omega)
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  -- `b4`, `b5`: the tables' vector.
  refine Eventually.bind (vec_phase V' P hL hdk hfree hk4 (q4_exit ▸ q4.run)
    (V'.wf_h hL hil (B.toTail.kept P) B.pfx 0) (B.match_h 0) rfl q4_mem q4_loop
    (cap_test (B.load_slot V' P hL (o := 0) (by decide) hc0 rfl rfl)) (by rw [Nat.add_assoc, b4_next])
    hk5 (q5_exit ▸ q5.run) q5_mem q5_regs.1 q5_keeps q5_regs.2 (by decide) hb0 B hpc
    (b := ((es i).tab.buf, (es i).tab.n)) (r := vb (es i).nib)
    fun hf ↦ vb_pfx (by simpa [vb] using hpre') hf) fun st1 ⟨hbr1, B1⟩ ↦ ?_
  have hpc1 : st1.pc = Host.addrOf (k + b6Offset) := hbr1.elim
    (fun h ↦ by rw [h.2, hp.label label_4_at, label_4_eq])
    (fun h ↦ by rw [h.2, Nat.add_assoc, b5_next])
  -- `b6`, `b7`: the nibbles' vector, then `b8` back to the move on.
  refine Eventually.bind (vec_phase V' P hL hdk hfree hk6 (q6_exit ▸ q6.run)
    (V'.wf_h hL hil (B1.toTail.kept P) B1.pfx 0) (B1.match_h 0) rfl q6_mem q6_loop
    (cap_test (B1.load_slot V' P hL (o := 24) (by decide) hc1 rfl rfl)) (by rw [Nat.add_assoc, b6_next])
    hk7 (q7_exit ▸ q7.run) q7_mem q7_regs.1 q7_keeps q7_regs.2 (by decide) hb1 B1 hpc1
    (b := ((es i).nib.buf, (es i).nib.n)) (r := [])
    fun hf ↦ vb_pfx (by simpa [vb] using hpre') hf) fun st2 ⟨hbr2, B2⟩ ↦ ?_
  have B2' : Body L rt S σ p p lenBV.toNat (fun i ↦ (es i).blocks) m0 mp i
      (upTo (fun i ↦ (es i).blocks) (i + 1)) st2 := hfin ▸ B2
  rcases hbr2 with ⟨-, h⟩ | ⟨-, h⟩
  · refine .done _ ⟨?_, B2'⟩
    rw [h, hp.label label_6_at, label_6_eq]
  · rw [Nat.add_assoc, b7_next] at h
    refine B2'.jump hdk hk8 (q8_exit ▸ q8.run) (V'.wf_h hL hil (B2'.toTail.kept P) B2'.pfx 0) (B2'.match_h 0) rfl
      q8_mem q8_loop h fun st3 B3 hpc3 ↦ .done _ ⟨?_, B3⟩
    rw [hpc3, hp.label label_6_at, label_6_eq]

/-- **The end** (`b9`): the buffer freed by a tail call (`b9`) if its capacity is not zero, else
the return (`b10`). -/
theorem tail (V : ElemPre rt S σ cap0 p lenBV nOut es m0) (P : Pushed L rt S σ p m0 mp)
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) {st : MachineState}
    (T : Tail L rt S σ p m0 mp (upTo (fun i ↦ (es i).blocks) lenBV.toNat) st)
    (hpc : st.pc = Host.addrOf (k + b9Offset)) :
    Eventually (step1 Host.exe) (Done L rt S σ cap0 p lenBV.toNat nOut (fun i ↦ (es i).blocks) m0) st :=
  tail_spec V.toPre P l_ok hdk hfree (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q9_exit ▸ q9.run)
    q9_mem q9_regs (by rw [hp.label label_8_at, label_8_eq])
    (by rw [Nat.add_assoc, b9_next]; exact b10_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (q10_exit ▸ q10.run) q10_mem q10_regs.1 q10_regs.2.1 q10_regs.2.2.1 q10_regs.2.2.2
    (fun _ _ hr _ ↦ hr (.rbx, .buf) List.mem_cons_self)
    (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q11_exit ▸ q11.run) q11_mem q11_regs.1 q11_regs.2.1
    q11_regs.2.2 T hpc

/-- **The drop of a `Vec<BitFold>` meets its contract**, using `free`'s (`FreeSpec`). -/
theorem drop_vec_spec (hp : Placed code k) (hdk : DfKept)
    (hfree : FreeSpec rt S) (σ : RtState) (cap0 p lenBV : BitVec 64) (nOut : Nat) (es : Nat → ElemV) :
    Spec (Kraken.label! entryLabel) (ElemPre rt S σ cap0 p lenBV nOut es)
      (Post L rt S σ cap0 p lenBV.toNat nOut fun i ↦ (es i).blocks) := by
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
    q0_find q0_written (fun _ h ↦ absurd h List.not_mem_nil) hrsp0 hhdr0 (hd hbx0 hbp0) V.len_test (by rw [hp.label label_7_at, label_7_eq])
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
      q3_mem q3_regs.1 q3_regs.2.1 (fun env ↦ ?_) q3_regs.2.2 (by rw [hp.label label_7_at, label_7_eq])
      (by rw [Nat.add_assoc, b3_next]) lenBV.isLt B hpc)
    (fun st T hpc ↦ tail V P hp hdk hfree T hpc) _ 0 st rfl B hpc
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show 56#64 + env.regs .r12 = env.regs .r12 + 56#64
  exact BitVec.add_comm _ _

end

/-- info: 'ProverX64V3Clmul.BitFold.DropVec.drop_vec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_vec_spec

end ProverX64V3Clmul.BitFold.DropVec
