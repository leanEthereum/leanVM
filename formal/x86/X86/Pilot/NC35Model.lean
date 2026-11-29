module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Spec.Alloc

/-!
# `Terms::project`'s pool task (`New_call_35`): the model, the outer invariants, the body's interface

The Rust (`Terms::project`, `crates/stable_prover/pcs/src/stack_open/basis.rs`): for each task of `s..e`,
`out[task] = Projection::new(..).feed(..)...finish()`, a `Vec<F128>` of `n_terms` values (`vec![ZERO; n_terms]`
from `from_elem`, then filled). The closure: 0 `&n_ranges`, 8 `&per`, 16 `&n_blocks`, 24 `&Terms`, 32 `&Sequences`,
40 `&s`, 48 the output. `n_terms` is `claims.len() + 128 rings.len()` (`Terms` words 16 and 64).

The task's body (directives 32 to 852: the projection, its run, `finish`, the frees) is the hypothesis `TaskOk`,
stated from the head (`AtH`) to the task's end (`At852`) for an extra precondition `P` and the values `V` it
leaves (`V m task i`: word `i` of the vector, two per `F128`). The contract over them is `NC35Spec.spec`.

Frame offsets are from `G m`, RSP at both cuts (RSP-relative `n` is offset `n`).
-/

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The arguments -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def outP (m : MachineData) : BitVec 64 := cw m 48
/-- Output slot `b`. -/
def outE (m : MachineData) (b : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (24 * b)
/-- `n_terms`, as the binary computes it. -/
def nTW (m : MachineData) : BitVec 64 :=
  word m.dmem (cw m 24 + BitVec.ofNat 64 16) + word m.dmem (cw m 24 + BitVec.ofNat 64 64) * BitVec.ofNat 64 128
def nT (m : MachineData) : Nat := (nTW m).toNat

/-! ## The frame -/

/-- The saves' base: RSP after the six pushes. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame's base: 5888 below the 32-aligned base under the saves (RSP inside the task). -/
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 5888
/-- Frame word at offset `o`. -/
def fwd (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (G m + BitVec.ofNat 64 o)
/-- The words `CallFrame` keeps at `SA`: the saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

variable [AllocModel]

/-- The stack the task and its callees may use, up to the return address's end: `stack + 8200` bytes. -/
def Z (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 8192)

/-- What the task may change by task `b`: the outputs before it, the registry, the stack, bytes that were not data
memory at the entry (the vectors' blocks). -/
def XT (m : MachineData) (b : Nat) (q : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (24 * (b - sOf m)) q ∨ InRange base size q ∨ InRange (Z m) (stack + 8200) q ∨
    m.dmem.get? q = none

/-- The precondition the outer layer needs: the stack, the outputs, the closure; DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 8192 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Z m) (stack + 8200)
  kNw : NoWrap (Z m) (stack + 8200)
  kG : Apart (Z m) (stack + 8200) base size
  df : m.df = false
  oMap : Mapped m.dmem (outE m (sOf m)) (24 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (24 * (eOf m - sOf m))
  oK : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) (Z m) (stack + 8200)
  oG : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) base size
  cMap : Mapped m.dmem (clOf m) 56
  cNw : NoWrap (clOf m) 56
  cK : Apart (clOf m) 56 (Z m) (stack + 8200)

/-! ## The outputs -/

/-- A block of `n` bytes allocated since the entry, live. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

def capS (m : MachineData) (d : DataMem) (b : Nat) : BitVec 64 := word d (outE m b)
def slotP (m : MachineData) (d : DataMem) (b : Nat) : BitVec 64 := word d (outE m b + BitVec.ofNat 64 8)

/-- Output slot `b`: `Vec { cap, ptr, len: n_terms }`, `cap` at least `n_terms`, a block of `16 cap` bytes when
nonzero, word `i` of the values `V m b i`. -/
structure Slot (m : MachineData) (V : MachineData → Nat → Nat → BitVec 64) (d : DataMem) (b : Nat) : Prop where
  len : word d (outE m b + BitVec.ofNat 64 16) = nTW m
  cap : nT m ≤ (capS m d b).toNat
  c63 : (capS m d b).toNat * 16 < 2 ^ 63
  blk : capS m d b ≠ 0 → Blk m d (slotP m d b) (16 * (capS m d b).toNat)
  val : ∀ i < 2 * nT m, word d (slotP m d b + BitVec.ofNat 64 (8 * i)) = V m b i

/-- Slots `s..b` done, their blocks apart. -/
structure Done (m : MachineData) (V : MachineData → Nat → Nat → BitVec 64) (d : DataMem) (b : Nat) : Prop where
  slot : ∀ b', sOf m ≤ b' → b' < b → Slot m V d b'
  ap : ∀ b1 b2, sOf m ≤ b1 → b1 < b2 → b2 < b → capS m d b1 ≠ 0 → capS m d b2 ≠ 0 →
    Apart (slotP m d b1) (16 * (capS m d b1).toNat) (slotP m d b2) (16 * (capS m d b2).toNat)

/-- The postcondition: every output slot of the range done; every byte outside `XT` as it was; the callee-saved
registers, the entry's data memory and DF kept. -/
def Post (V : MachineData → Nat → Nat → BitVec 64) (m m' : MachineData) : Prop :=
  Done m V m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧ Saved m m'

def Ret (V : MachineData → Nat → Nat → BitVec 64) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post V m st.data

/-! ## The cuts -/

/-- The frame's constants, the prologue's copies of the closure's words. -/
structure Cst (m : MachineData) (d : DataMem) : Prop where
  c16 : fwd m d 16 = cw m 24
  c48 : fwd m d 48 = cw m 32
  c320 : fwd m d 320 = cw m 0
  c328 : fwd m d 328 = cw m 48
  c344 : fwd m d 344 = cw m 16
  c352 : fwd m d 352 = cw m 8
  c360 : fwd m d 360 = cw m 40

/-- A block allocated by the task: fresh at the task's head `d0`, data memory and live in `d`. -/
structure NB (d0 d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

/-- The task's vector in the frame at 1696 (`Vec { cap, ptr, len }`), `d0` the memory at the task's head. -/
structure Res (m : MachineData) (V : MachineData → Nat → Nat → BitVec 64) (task : Nat) (d0 d : DataMem) :
    Prop where
  len : fwd m d 1712 = nTW m
  cap : nT m ≤ (fwd m d 1696).toNat
  c63 : (fwd m d 1696).toNat * 16 < 2 ^ 63
  blk : fwd m d 1696 ≠ 0 → NB d0 d (fwd m d 1704) (16 * (fwd m d 1696).toNat)
  val : ∀ i < 2 * nT m, word d (fwd m d 1704 + BitVec.ofNat 64 (8 * i)) = V m task i

section
variable [Host]

/-- **The task head** (32) of task `task`: RBX `task`, inside the range; R13 `e`, RAX `&n_ranges`, R8 `&Terms`,
R14 and R15 frame pointers, RSP the frame's base, RBP and the caller's frame words (`CallFrame`), the frame's
constants; every byte outside `XT` as at the entry. What the body may assume. -/
structure AtH (k : Nat) (m : MachineData) (task : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  lo : sOf m ≤ task
  hi : task < eOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .rdx
  rax : st.data.regs.get64 .rax = cw m 0
  r8 : st.data.regs.get64 .r8 = cw m 24
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1696
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544
  rsp : rspOf st.data = G m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m task)

/-- **The task's end** (852, after the frees): the registers the store and the next head need, the caller's frame
words, the constants; relative to the head's memory `d0`: only the stack, the registry and bytes fresh at the head
written, `d0`'s data memory and live blocks kept, the vector at 1696 (`Res`). What the body guarantees. -/
structure At852 (k : Nat) (m : MachineData) (V : MachineData → Nat → Nat → BitVec 64) (task : Nat) (d0 : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 852)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .rdx
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1696
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544
  rsp : rspOf st.data = G m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  fr : SameOutside d0 st.data.dmem (fun q => InRange (Z m) (stack + 8200) q ∨ InRange base size q ∨ d0.get? q = none)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  res : Res m V task d0 st.data.dmem

/-- **The body**, the hypothesis the spec takes: from a task's head to its end. Its proof takes the callees'
contracts (`from_elem`, `posix_memalign`, `memset`, `memcpy`, `whir_lanes::row` (two), `xmul::x_at` (two),
`end_run`, `mul_base_unreduced`, `Acc8::reduce`, `dot`, `free`) and the extra precondition `P` (the closure's
cells, `Terms`, `Sequences` read-only and apart from the stack and outputs; the Rust's invariants). -/
def TaskOk (k : Nat) (P : MachineData → Prop) (V : MachineData → Nat → Nat → BitVec 64) : Prop :=
  ∀ m, Pre m → P m → ∀ task st, AtH k m task st → Eventually (step1 Host.exe) (At852 k m V task st.data.dmem) st

/-- The loop's invariant at the head: `AtH` and the slots before done. -/
structure At32 (k : Nat) (m : MachineData) (V : MachineData → Nat → Nat → BitVec 64) (task : Nat)
    (st : MachineState) : Prop where
  h : AtH k m task st
  done : Done m V st.data.dmem task

/-- **The exit** (865): RBP, the caller's frame words, every slot done. -/
structure EX (k : Nat) (m : MachineData) (V : MachineData → Nat → Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 865)
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  done : Done m V st.data.dmem (eOf m)
  frame : SameOutside m.dmem st.data.dmem (XT m (eOf m))

end

end

end X86.Pilot.NC35Model
