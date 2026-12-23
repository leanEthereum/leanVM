module

public import ProverX64V3Clmul.Pool.Leaves.Cuts
public import ProverX64V3Clmul.Pool.Leaves.Copy
public import ProverAsm.Witness.X64.Tramp.RtTrack
public import ProverAsm.Runtime.Order

/-!
# `build_leaves`' trampoline: a claim and what its entry gives

A claim of the trampoline (`Ctx`): the machine at its entry `m0`, the runtime at `σ0` with the
workers' scratches holding `lines`, the claim's tasks `[start, stop)`, the job `y`. `Ok` is what the
claim's precondition and the job's invariant give at the entry.

The frame (region `0`) is the `fsz + 8` bytes from `fb`, `fsz` below the entry's RSP; the callee's
stack is the claim's stack below it. The outer memory `Out`: that stack, the memory the runtime
owned at the entry and the output's buffers (which the copies write).

- `input_of_bytes`: every byte `ReadsAt` reads is one of the job's inputs, since `ReadsAt` holds of
  every memory that agrees with the entry's on the inputs;
- `Ok.inputOff`: an input byte is data memory at the entry, off the claim's stack and the runtime,
  no output byte and no outer byte.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **A claim of `build_leaves`' trampoline.** -/
structure Ctx where
  /-- The machine at the trampoline's entry. -/
  m0 : MachineData
  rt : Runtime
  /-- The claim's stack, and the stack a callee gets. -/
  S : Nat
  S' : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  start : Nat
  stop : Nat
  y : LeavesJob

namespace Ctx

variable (x : Ctx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame's base: `fsz` below the entry's RSP. -/
def fb : BitVec 64 := x.rsp0 - BitVec.ofNat 64 fsz

/-- The claim's stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

/-- **The outer memory**: the claim's stack below the frame (a callee's stack), the memory the
runtime owned at the entry, the output's buffers. -/
def Out (p : BitVec 64) : Prop :=
  InRange x.lo (x.fb - x.lo).toNat p ∨ x.σ0.own p ∨ x.y.Out p

end Ctx

section
variable [Kraken.Labels]

/-- **What the entry gives**: the claim's precondition and the job's invariant. -/
structure Ok (x : Ctx) : Prop where
  rdi : reg x.m0 .rdi = x.y.data
  rsi : (reg x.m0 .rsi).toNat = x.start
  rdx : (reg x.m0 .rdx).toNat = x.stop
  claim : x.start < x.stop
  stopLe : x.stop ≤ x.y.tasks.length
  stack : StackOk x.m0 x.S
  /-- RSP at the entry, as the System V ABI leaves it after a call. -/
  align : (rspOf x.m0).toNat % 16 = 8
  /-- The claim's stack holds the frame and the callee's stack below it. -/
  big : x.S' + fsz ≤ x.S
  apart : ∀ p, scratchRet x.m0 x.S p → ¬ LeavesJ x.y p
  inv : LeavesInv x.y x.m0.dmem
  filled : LeavesFilled x.y
  df : x.m0.df = false
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem
  offRt : ∀ p, LeavesJ x.y p ∨ scratchRet x.m0 x.S p → OffRt x.σ0 x.T x.tbs x.off x.lines p

end

end

public section

/-! ## Inputs -/

/-- **A byte that every memory agreeing on `I` reads is in `I`**: else erasing it keeps the
agreement and loses the byte. -/
theorem input_of_bytes {I : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ d' : DataMem, (∀ p, I p → d'.get? p = d.get? p) → BytesAt d' a bs) {i : Nat}
    (hi : i < bs.length) : I (a + BitVec.ofNat 64 i) := by
  by_contra hc
  have hag : ∀ p, I p → (d.erase (a + BitVec.ofNat 64 i)).get? p = d.get? p := fun p hp ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, ← Std.ExtHashMap.get?_eq_getElem?]
    have : ¬ ((a + BitVec.ofNat 64 i) == p) = true := fun he ↦ hc (by
      rw [beq_iff_eq] at he; exact he ▸ hp)
    rw [ite_eq_right this]
  have := h _ hag i hi
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, ite_eq_left (beq_self_eq_true _)] at this
  cases this

/-- A `usize`'s bytes, every memory agreeing on `I` holding it, are in `I`. -/
theorem input_of_usize {I : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ d' : DataMem, (∀ p, I p → d'.get? p = d.get? p) → UsizeAt d' a n) {i : Nat}
    (hi : i < 8) : I (a + BitVec.ofNat 64 i) :=
  input_of_bytes (bs := LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64) (fun d' h' ↦ (h d' h').2) (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)

section
variable [Kraken.Labels] {x : Ctx}

/-- `ReadsAt` of every memory that agrees with the entry's on the inputs. -/
theorem Ok.reads (hx : Ok x) {d : DataMem} (h : ∀ p, x.y.inputs p → d.get? p = x.m0.dmem.get? p) :
    x.y.ReadsAt d :=
  hx.inv.2.1 d h

/-- What the job reads at the entry. -/
theorem Ok.reads0 (hx : Ok x) : x.y.ReadsAt x.m0.dmem := hx.inv.1

/-- **An input byte**: data memory at the entry, off the claim's stack and the runtime, no output
byte, no outer byte. -/
theorem Ok.inputOff (hx : Ok x) {p : BitVec 64} (hp : x.y.inputs p) :
    (x.m0.dmem.get? p).isSome ∧ ¬ scratchRet x.m0 x.S p ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ ¬ x.y.Out p := by
  have hJ : LeavesJ x.y p := .inl hp
  refine ⟨?_, fun hs ↦ hx.apart p hs hJ, hx.offRt p (.inl hJ), fun ho ↦ hx.inv.2.2.2.1 p ho hp⟩
  obtain ⟨r, hr, hin⟩ := hp
  obtain ⟨hm, hnw⟩ := hx.inv.2.2.1 r hr
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
  exact hm j hj

end

end

end ProverX64V3Clmul.Pool.Leaves
