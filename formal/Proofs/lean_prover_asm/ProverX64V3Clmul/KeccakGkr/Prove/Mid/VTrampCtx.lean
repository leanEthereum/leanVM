module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampArith
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueJob
public import ProverAsm.Witness.X64.Tramp.RtTrack

/-!
# `AtInstance::value`'s trampoline: a claim and its entry (x86-64)

A claim of the value job (`Cx`): the entry state, the runtime, the job's environment and model, the
claim, `WORKER_ID`'s cell, the module's block `tb` and the `tls_index`'s offset `dtp`. `Cx.Ok` is
what the claim's precondition gives (`JobSpec`'s), with the callee's stack `S'` below the frame
and the cell's address `tb + dtp + WORKER_ID@DTPOFF`.

- `Cx.gE`: the ghosts at the entry: the pointer chain's addresses, the model's sizes, the worker,
  the accumulator's tag word and qwords;
- `Cx.regs10`: the regions of every cut but `c82` (`regions_rs10`), from the cut's ghosts (`VG`);
- `Cx.Out`: the outer memory, the runtime's and the stack below the frame; the regions are apart
  from it (`regs10_out`) and from each other (`regs10_wf`);
- `at_entry`: **the claim's entry state is at the entry cut**.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)

@[expose] public section

/-- **A claim of the value job**: the entry state, the runtime (its state `σ`, the workers'
scratches `lines` at `tbs`, `off`), the stacks, the job's environment `E` and model `M`, the claim
`c`, `WORKER_ID`'s cell, the module's block `tb` and the `tls_index`'s offset word `dtp`. -/
structure Cx where
  m0 : MachineData
  rt : Runtime
  S : Nat
  S' : Nat
  tbs : Nat → BitVec 64
  off : Nat
  σ : RtState
  lines : Nat → BitVec 64 × Nat
  E : VEnv
  M : VModel
  c : Claim
  cell : BitVec 64
  tb : BitVec 64
  dtp : Nat

namespace Cx

variable (x : Cx)

/-- The worker's accumulator. -/
abbrev slot : BitVec 64 := Prove.slotA x.E.slots x.c.worker

/-- The frame's base, `80` bytes below the entry's RSP. -/
abbrev fb : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 80

/-- The accumulator holds a value at the claim's start: its tag's low four bytes are `1`. -/
def full : Prop := wordOf x.m0.dmem x.slot 4 = 1

/-- The accumulator's tag word after the claim. -/
def tag : Nat := if wordOf x.m0.dmem x.slot 4 = 1 then slotTag x.m0.dmem x.slot else 1

/-- The accumulator's value at the claim's start, as the trampoline reads it. -/
def init : F192Unreduced :=
  if wordOf x.m0.dmem x.slot 4 = 1 then ofQ (slotQ x.m0.dmem x.slot) else uzero

/-- Step `t`'s product. -/
def stepV (t : Nat) : F192Unreduced := mulUnreduced (x.M.eqv t) (x.M.sumv t)

/-- **The accumulator after the claim's steps below `t`**. -/
def accAt (t : Nat) : F192Unreduced :=
  fold uxor x.init
    ((List.range' (x.c.start * x.M.chunk) (t - x.c.start * x.M.chunk)).map x.stepV)

/-- The ghosts at the entry. -/
def gE (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG x.m0 80 j else
  match j with
  | 18 => x.E.view
  | 19 => x.cell
  | 20 => x.E.run
  | 21 => x.E.foldRef
  | 22 => x.E.fold
  | 23 => x.E.chunkP
  | 24 => x.E.ai
  | 25 => x.slot
  | 27 => x.E.slots
  | 28 => BitVec.ofNat 64 x.M.T
  | 29 => BitVec.ofNat 64 x.c.worker
  | 30 => x.E.eq
  | 31 => BitVec.ofNat 64 x.M.eqLen
  | 32 => BitVec.ofNat 64 x.M.chunk
  | 33 => x.E.sums
  | 34 => BitVec.ofNat 64 x.M.sumsLen
  | 42 => BitVec.ofNat 64 (slotTag x.m0.dmem x.slot)
  | 46 => slotQ x.m0.dmem x.slot 0
  | 35 => slotQ x.m0.dmem x.slot 1
  | 36 => slotQ x.m0.dmem x.slot 2
  | 37 => slotQ x.m0.dmem x.slot 3
  | 38 => slotQ x.m0.dmem x.slot 4
  | 39 => slotQ x.m0.dmem x.slot 5
  | _ => 0

/-- The regions of every cut but `c82`. -/
def regs10 : List (BitVec 64 × Nat) :=
  [(x.fb, 88), (x.E.env, 16), (x.E.view, 24), (x.E.run, 24), (x.E.foldRef, 8), (x.E.fold, 32),
    (x.E.chunkP, 8), (x.E.ai, 24), (x.cell, 8), (x.slot, 56)]

/-- **The outer memory**: the runtime's and the stack below the frame. -/
def Out (a : BitVec 64) : Prop :=
  x.σ.own a ∨ InRange (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S - 80) a

/-- The frame below the return address. -/
def Fr (a : BitVec 64) : Prop := InRange x.fb 80 a

/-- **What a claim's precondition gives.** -/
structure Ok [Kraken.Labels] : Prop where
  hS : x.S' + 88 ≤ x.S
  st : StackOk x.m0 x.S
  rdi : reg x.m0 .rdi = x.E.env
  rsi : (reg x.m0 .rsi).toNat = x.c.start
  rdx : (reg x.m0 .rdx).toNat = x.c.stop
  claim : ClaimOf x.M.T x.M.tasks x.c
  cw : WordAt x.m0.dmem x.cell 8 x.c.worker
  inv : VInv x.dtp x.E x.M x.m0.dmem
  J : ∀ p, scratchRet x.m0 x.S p → ¬ VJc x.E x.M x.cell p
  cellJ : ∀ i < 8, ¬ VJ x.E x.M (x.cell + BitVec.ofNat 64 i)
  cellNW : NoWrap x.cell 8
  cellEq : x.cell = x.tb + BitVec.ofNat 64 x.dtp + addrOf workerIdDtpoff
  rtAt : RtAt x.rt x.σ x.m0.dmem
  tls : TlsScratch x.σ x.M.T x.tbs x.off x.lines x.m0.dmem
  off : ∀ p, VJc x.E x.M x.cell p ∨ scratchRet x.m0 x.S p →
    OffRt x.σ x.M.T x.tbs x.off x.lines p
  df : x.m0.df = false

end Cx

/-- **The ghosts every cut keeps**: the pointer chain's addresses, the model's sizes and the worker
(`18` to `34` but `26`), as at the entry. -/
def VG (x : Cx) (g : Nat → BitVec 64) : Prop :=
  ∀ j, 18 ≤ j → j ≤ 34 → j ≠ 26 → g j = x.gE j

end

/-! ## Words -/

public section

theorem wordOf_lt_pow (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt_pow d a n
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem wordAt_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]; exact wordOf_lt_pow d a 8

/-- A word's bytes, as the symbolic executor writes them. -/
theorem wordAt_byteOf {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) {i : Nat}
    (hi : i < 8) : d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [h.byte hi, Sym.byteOf, Nat.pow_mul]

/-- A word of a value below `2 ^ 64`. -/
theorem wordAt_ofNat {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    WordAt d a 8 (BitVec.ofNat 64 v).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordAt_lt h)]; exact h

/-- The word at `a`, read back. -/
theorem wordAt_self {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    WordAt d a 8 (BitVec.ofNat 64 (wordOf d a 8)).toNat :=
  wordAt_ofNat (v := wordOf d a 8) ⟨h, rfl⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
