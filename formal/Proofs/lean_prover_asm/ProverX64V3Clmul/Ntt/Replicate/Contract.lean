module

public import NativeRustcX64.KeccakF.Bytes
public import Bridge.Elf.X64.Spec.Got
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverX64V3Clmul.Code.Ntt.ReplicateClosure1Closure0

/-!
# `replicate`'s task on x86-64

`source::replicate(win, msg, msg_len)` (`crates/prover/pcs/src/ntt/source.rs`) fills every replica of
the window with a copy of the message, in chunks of `CHUNK = 2^14` words, by `parallel::for_each`
over the tasks `t < chunks · replicas` (`chunks = ⌈msg_len / CHUNK⌉`): task `t` copies chunk
`c = t / replicas` of the message into replica `t % replicas`, `min CHUNK (msg_len - 2^14 c)` words
by `memcpy`, but for replica 0 when the message is the window's own first replica (`in_place`).

The pool runs a range of tasks `[lo, hi)` by calling `for_each`'s closure (ingested as
`ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code`) with RDI the address of a word holding the
address of `replicate`'s closure, RSI `lo` and RDX `hi`. That closure is five words, the addresses
of what it captures (`CaptureAt`): `replicas`, `in_place` (a byte), `msg_len`, the window's base
`dst` and the message's address `msg`. The task loop divides `t` by `replicas` (a 32- or a 64-bit
`div`) and calls `memcpy` through its GOT slot, held in RBP.

`ReplPre` states what the caller (`replicate`, through the pool's dispatch) must show; these are its
obligations, not assumptions of `transform`'s statement:

- `0 < replicas`, else the division panics;
- `lo < hi → hi ≤ chunks · replicas`: the tasks are `replicate`'s;
- the window's `8 · replicas · msg_len` bytes from `dst` mapped and not wrapping around;
- the message the window's first replica (`in_place`: `msg = dst`), or `8 · msg_len` mapped bytes
  apart from the window;
- the captures' words, the GOT slot of `memcpy` (`GotAt`), the stack, the window and the message
  pairwise apart where written: the window and the stack apart from everything read;
- the stack: `replStack S` bytes, `S` of them for `memcpy` (`MemcpySpec S`), and the direction flag
  clear, as `memcpy` takes it.

`ReplPost`: each task's copy done, nothing else written but the stack below RSP, the callee-saved
registers kept, the direction flag kept. This is a package contract (untrusted).
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64

@[expose] public section

/-- The closure's label in the pinned prover. -/
def replLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicates_0E0BI_"

/-- The closure's own stack: seven pushes and the return address of its call to `memcpy`. -/
abbrev replFrame : Nat := 64

/-- The stack the closure uses, with `S` bytes for `memcpy`. -/
abbrev replStack (S : Nat) : Nat := replFrame + S

/-- `replicate`'s chunk, in words. -/
abbrev chunk : Nat := 16384

/-- What `replicate`'s closure captures, by address, and the values there. -/
structure Capture where
  /-- The closure's address (the word at RDI). -/
  cl : BitVec 64
  /-- The addresses of `replicas`, `in_place`, `msg_len`, the window's base and the message's address. -/
  pR : BitVec 64
  pI : BitVec 64
  pL : BitVec 64
  pD : BitVec 64
  pM : BitVec 64
  /-- The window's replicas. -/
  replicas : Nat
  /-- Whether the message is the window's first replica. -/
  inPlace : Bool
  /-- The message's length in words. -/
  msgLen : Nat
  /-- The window's base. -/
  dst : BitVec 64
  /-- The message's address. -/
  msg : BitVec 64

namespace Capture

variable (c : Capture)

/-- The chunks of the message. -/
def chunks : Nat := (c.msgLen + chunk - 1) / chunk

/-- Task `t` writes nothing: the message's own replica. -/
def Skip (t : Nat) : Prop := c.inPlace = true ∧ t % c.replicas = 0

/-- Task `t`'s first word of the message, `chunk · (t / replicas)`. -/
def start (t : Nat) : Nat := chunk * (t / c.replicas)

/-- Task `t`'s words, `min chunk (msg_len - start)`. -/
def len (t : Nat) : Nat := min chunk (c.msgLen - c.start t)

/-- Task `t`'s destination: its replica's word `start`. -/
def copyDst (t : Nat) : BitVec 64 := c.dst + BitVec.ofNat 64 (8 * (t % c.replicas * c.msgLen + c.start t))

/-- Task `t`'s source: the message's word `start`. -/
def copySrc (t : Nat) : BitVec 64 := c.msg + BitVec.ofNat 64 (8 * c.start t)

/-- The window's bytes. -/
def winBytes : Nat := 8 * (c.replicas * c.msgLen)

end Capture

/-- **The captures in memory**: the closure's address at `a`, its five words, the values they point
to (`in_place` a byte, `0` or `1`), each not wrapping around. -/
def CaptureAt (d : DataMem) (a : BitVec 64) (c : Capture) : Prop :=
  KeccakF.WordAt d a c.cl ∧ KeccakF.WordAt d c.cl c.pR ∧ KeccakF.WordAt d (c.cl + 8#64) c.pI ∧
    KeccakF.WordAt d (c.cl + 16#64) c.pL ∧ KeccakF.WordAt d (c.cl + 24#64) c.pD ∧
    KeccakF.WordAt d (c.cl + 32#64) c.pM ∧ KeccakF.WordAt d c.pR (BitVec.ofNat 64 c.replicas) ∧
    d.get? c.pI = some (if c.inPlace then 1 else 0) ∧ KeccakF.WordAt d c.pL (BitVec.ofNat 64 c.msgLen) ∧
    KeccakF.WordAt d c.pD c.dst ∧ KeccakF.WordAt d c.pM c.msg ∧
    c.replicas < 2 ^ 64 ∧ c.msgLen < 2 ^ 64 ∧
    NoWrap a 8 ∧ NoWrap c.cl 40 ∧ NoWrap c.pR 8 ∧ NoWrap c.pI 1 ∧ NoWrap c.pL 8 ∧ NoWrap c.pD 8 ∧
    NoWrap c.pM 8

/-- The bytes the closure reads besides the message: the word at `a`, the closure, the captures. -/
def reads (a : BitVec 64) (c : Capture) : List (BitVec 64 × Nat) :=
  [(a, 8), (c.cl, 40), (c.pR, 8), (c.pI, 1), (c.pL, 8), (c.pD, 8), (c.pM, 8)]

/-- **The closure's entry**, with `S` bytes of stack for `memcpy`: the stack and the direction flag
clear; the captures at RDI; the tasks `[lo, hi)` in RSI and RDX, `replicate`'s; the window mapped;
the message its first replica or apart from it; `memcpy`'s GOT slot; the window and the stack apart
from what is read and from each other. -/
def ReplPre [Kraken.Labels] (S : Nat) (c : Capture) (m : MachineData) : Prop :=
  let n := replStack S; let lo := (reg m .rsi).toNat; let hi := (reg m .rdx).toNat
  let stk := (stackBelow m n, n + 8); let win := (c.dst, c.winBytes)
  StackOk m n ∧ m.df = false ∧ CaptureAt m.dmem (reg m .rdi) c ∧
    0 < c.replicas ∧ (lo < hi → hi ≤ c.chunks * c.replicas) ∧
    Mapped m.dmem c.dst c.winBytes ∧ NoWrap c.dst c.winBytes ∧
    (c.inPlace = true ∧ c.msg = c.dst ∨
      Mapped m.dmem c.msg (8 * c.msgLen) ∧ NoWrap c.msg (8 * c.msgLen) ∧
        Apart c.msg (8 * c.msgLen) c.dst c.winBytes ∧ Apart c.msg (8 * c.msgLen) stk.1 stk.2) ∧
    GotAt m n [win] ["memcpy"] ∧ Apart win.1 win.2 stk.1 stk.2 ∧
    ∀ r ∈ reads (reg m .rdi) c, Apart r.1 r.2 win.1 win.2 ∧ Apart r.1 r.2 stk.1 stk.2

/-- **The closure's return**: each task's copy of `[lo, hi)` done, the message's bytes as at the
entry; memory the same but there and on the stack below RSP; the callee-saved registers and the
direction flag kept. -/
def ReplPost (S : Nat) (c : Capture) (m m' : MachineData) : Prop :=
  let n := replStack S; let lo := (reg m .rsi).toNat; let hi := (reg m .rdx).toNat
  (∀ t, lo ≤ t → t < hi → ¬c.Skip t →
      BytesAt m'.dmem (c.copyDst t) (bytesOf m.dmem (c.copySrc t) (8 * c.len t))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ (∃ t, lo ≤ t ∧ t < hi ∧ ¬c.Skip t ∧
      InRange (c.copyDst t) (8 * c.len t) p) ∨ InRange (stackBelow m n) n p) ∧
    Saved m m' ∧ m'.df = m.df

/-- **The closure's contract**, `memcpy`'s with `S` bytes of stack given. -/
def ReplSpec [Host] (S : Nat) : Prop :=
  ∀ c, Spec (Kraken.label! replLabel) (ReplPre S c) (ReplPost S c)

end

end ProverX64V3Clmul.Ntt.Replicate
