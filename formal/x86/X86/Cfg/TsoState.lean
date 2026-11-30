module

public import X86.Cfg.ConcState

/-!
# The x86-TSO machine over Kraken's step

x86-TSO (Owens, Sarkar and Sewell, TPHOLs 2009; Sewell et al., CACM 2010) on top of the machine of `ConcState`: each
thread has a FIFO store buffer between it and the shared memory. This module is trusted: it is the memory model the
multithreaded end statement is to be about.

**A thread's instruction** (`texec`) runs as Kraken's step on the thread's **view**, the memory with its own buffer
applied newest last (`TState.view`): a load reads the newest buffered store to each byte, else memory. What the step
stores does not reach memory: it is appended to the buffer as one entry (`Entry`), the bytes the instruction stored.
Those are the bytes its syntax names as its memory destination (`instrStores`), with the bytes it changed (a store
of the value already there is still a store, which a later flush can make visible over another thread's write).

**Locked instructions** (`instrLocked`: `lock cmpxchg`, `lock xadd`, `lock inc` and `lock dec`, and `xchg` with a
memory operand, which is always locked) run only with the thread's buffer empty and act on memory directly,
atomically. **External functions** (the oracle of `ConcState`) likewise run only with the caller's buffer empty: the C
library and the kernel drain it (a system call serializes; libc's allocator takes locks). Kraken has no `mfence`; it
would be a locked instruction with no access. `pause` is an ordinary instruction that does nothing.

**A flush** (`tflush`) is a move of the scheduler: the oldest entry of a buffer reaches memory. An entry is atomic
when it is one instruction's store within one aligned 8-byte block and not a string instruction's (Intel SDM vol. 3,
8.1.1 and 8.2.4: aligned stores of at most 8 bytes are atomic, a fast string operation's stores are not ordered among
themselves); any other entry tears, flushing one byte at a time in any order, which covers every order and split.

**The scheduler** (`tstep`) is adversarial, as in `cstep`: some move must be enabled (else deadlock, a fault), and
every enabled move's every outcome must satisfy the goal. A thread at a locked instruction or an external function
with a nonempty buffer is not enabled; its buffer's flushes are.

Not modelled: instruction fetch from written code (the program is fixed), loads that tear (an instruction reads its
bytes at one instant, as in x86-TSO; the discipline of `TsoOwn` keeps racing loads to aligned words), a 32-bit address
size's wrap in a string instruction's range.
-/

namespace X86.Conc

@[expose] public section

/-- A store-buffer entry: the bytes one instruction stored, and whether they reach memory at once. -/
structure Entry where
  bytes : DataMem
  atomic : Prop

/-- The x86-TSO machine: the machine of `ConcState` and a store buffer per thread, oldest entry first. -/
structure TState where
  c : CState
  buf : Nat → List Entry

/-- `m` with the entries applied, oldest first: a later entry's byte wins. -/
def bufMem : List Entry → DataMem → DataMem
  | [], m => m
  | e :: es, m => bufMem es (m ∪ e.bytes)

/-- Thread `i`'s view of memory: memory with its own buffer applied. -/
def TState.view (τ : TState) (i : Nat) : DataMem := bufMem (τ.buf i) τ.c.mem

/-- No thread has buffered stores: the machine of `ConcState`. -/
def CState.toT (σ : CState) : TState := ⟨σ, fun _ ↦ []⟩

/-- The buffers with thread `i`'s replaced. -/
def setBuf (bs : Nat → List Entry) (i : Nat) (b : List Entry) : Nat → List Entry :=
  fun j ↦ if j = i then b else bs j

/-- An entry appended to a buffer, unless it stores nothing. -/
def pushEntry (b : List Entry) (e : Entry) : List Entry := if e.bytes.isEmpty then b else b ++ [e]

/-! ## What an instruction stores, from its syntax -/

/-- A memory operand's address at address size `asz`, in registers `regs`, the instruction at `p`. -/
def memAddr [Labels] (asz : Width) (a : AddrExpr) (regs : Reg64s) (p : Std.Rco Int64) : BitVec 64 :=
  (AddrExpr.interp (address_size := ⟨asz⟩) a regs p).zeroExtend 64

/-- A general-purpose operation's memory destination, written at the operation's width (`push`, `pop`, `call` and
the string operations are `instrStores`'). `btc` is left out: it always changes the byte it writes. -/
def opMemDst {w : Width} : Operation w → Option AddrExpr
  | .mov (.mem a) _ | .movsx (.mem a) _ | .movzx (.mem a) _ | .setcc _ (.mem a) | .add (.mem a) _
  | .adc (.mem a) _ | .inc (.mem a) | .dec (.mem a) | .neg (.mem a) | .sub (.mem a) _ | .sbb (.mem a) _
  | .and (.mem a) _ | .not (.mem a) | .or (.mem a) _ | .xor (.mem a) _ | .shl (.mem a) _ | .shr (.mem a) _
  | .sar (.mem a) _ | .shld (.mem a) _ _ | .shrd (.mem a) _ _ | .rol (.mem a) _ | .ror (.mem a) _
  | .rcl (.mem a) _ | .rcr (.mem a) _ | .xchg (.mem a) _ | .movbe (.mem a) _ | .cmpxchg _ (.mem a) _
  | .xadd _ (.mem a) _ | .lockInc (.mem a) | .lockDec (.mem a) | .imul (some (.mem a)) _ _ | .imul none (.mem a) _ =>
    some a
  | _ => none

/-- A vector operation's memory destination and the bytes it writes there. -/
def avxMemDst {w : AvxWidth} : AvxOperation w → Option (AddrExpr × Nat)
  | .vextracti128 (.mem a) .. => some (a, 16)
  | .vmovOut n (.mem a) _ => some (a, n.bytes)
  | .vpextrq (.mem a) .. => some (a, 8)
  | .movups (.mem a) .. | .vmovups (.mem a) .. | .movaps (.mem a) .. | .vmovaps (.mem a) .. | .subps (.mem a) ..
  | .addps (.mem a) .. | .movdqu (.mem a) .. | .movdqa (.mem a) .. | .paddd (.mem a) .. | .pshufb (.mem a) ..
  | .pshufd (.mem a) .. | .palignr (.mem a) .. | .pblendw (.mem a) .. | .vmovdqu (.mem a) ..
  | .sha256rnds2 (.mem a) .. | .sha256msg1 (.mem a) .. | .sha256msg2 (.mem a) .. | .vmovdqu32 (.mem a) ..
  | .vmovdqa32 (.mem a) .. | .vpaddd (.mem a) .. | .vprord (.mem a) .. | .vpsrld (.mem a) ..
  | .vpternlogd (.mem a) .. | .vpshufb (.mem a) .. | .vshufps (.mem a) .. | .vpermi2q (.mem a) ..
  | .vpermi2d (.mem a) .. | .vinserti64x4 (.mem a) .. | .vpslld (.mem a) .. | .vmovdqa (.mem a) ..
  | .vpand (.mem a) .. | .vpandn (.mem a) .. | .vpor (.mem a) .. | .vpxor (.mem a) .. | .vpunpckldq (.mem a) ..
  | .vpunpckhdq (.mem a) .. | .vpunpcklqdq (.mem a) .. | .vpunpckhqdq (.mem a) .. | .vpunpcklbw (.mem a) ..
  | .vpunpckhbw (.mem a) .. | .vpunpcklwd (.mem a) .. | .vpunpckhwd (.mem a) .. | .vmovlhps (.mem a) ..
  | .vperm2i128 (.mem a) .. | .vxorps (.mem a) .. | .vpaddq (.mem a) .. | .vpsllq (.mem a) .. | .vpsrlq (.mem a) ..
  | .vpslldq (.mem a) .. | .vpshufd (.mem a) .. | .vpblendw (.mem a) .. | .vpblendvb (.mem a) ..
  | .vpclmulqdq (.mem a) .. | .vgf2p8affineqb (.mem a) .. | .vpbroadcast _ (.mem a) _
  | .vbroadcastsd (.mem a) .. | .vbroadcasti128 (.mem a) .. | .vbroadcastf128 (.mem a) .. | .vpmovx _ _ (.mem a) _
  | .vinserti128 (.mem a) .. | .vinsertf128 (.mem a) .. | .vpermq (.mem a) .. | .vpermd (.mem a) .. =>
    some (a, w.bytes)
  | _ => none

/-- A string instruction's destination bytes: `count` elements from RDI, up or down by DF. -/
def stringRange (asz w : Width) (regs : Reg64s) (df rep : Bool) : BitVec 64 × Nat :=
  let count := if rep then (regs.get (.low .rcx asz)).toNat else 1
  let ptr := (regs.get (.low .rdi asz)).zeroExtend 64
  (if df then ptr - BitVec.ofNat 64 ((count - 1) * w.bytes) else ptr, count * w.bytes)

/-- **The bytes an instruction stores to**, by its syntax, as ranges `(address, length)`, from the registers and DF
before it and the instruction's address range `p`. -/
def instrStores [Labels] (i : Instr) (regs : Reg64s) (df : Bool) (p : Std.Rco Int64) : List (BitVec 64 × Nat) :=
  match i with
  | .regular asz w op =>
    let rsp := regs.get64 .rsp
    match op with
    | .push _ => [(rsp - BitVec.ofNat 64 w.bytes, w.bytes)]
    | .call _ => [(rsp - 8#64, 8)]
    | .pop (.mem a) => [(memAddr asz a (regs.set64 .rsp (rsp + BitVec.ofNat 64 w.bytes)) p, w.bytes)]
    | .movs rep => [stringRange asz w regs df rep]
    | .stos rep => [stringRange asz w regs df rep]
    | op => match opMemDst op with
      | some a => [(memAddr asz a regs p, w.bytes)]
      | none => []
  | .avx asz _ op => match avxMemDst op with
    | some (a, n) => [(memAddr asz a regs p, n)]
    | none => []

/-- **A locked instruction**: `lock cmpxchg`, `lock xadd`, `lock inc`, `lock dec`, and `xchg` with a memory
operand. -/
def instrLocked : Instr → Bool
  | .regular _ _ (.cmpxchg true _ _) => true
  | .regular _ _ (.xadd true (.mem _) _) => true
  | .regular _ _ (.lockInc (.mem _)) => true
  | .regular _ _ (.lockDec (.mem _)) => true
  | .regular _ _ (.xchg (.mem _) _) => true
  | _ => false

/-- A string instruction, whose stores tear. -/
def instrIsString : Instr → Bool
  | .regular _ _ (.movs _) => true
  | .regular _ _ (.stos _) => true
  | _ => false

variable [Host]

/-- The instruction at `pc` and its size. -/
def instrAt (pc : Int64) : Option (Instr × Nat) :=
  (Host.exe.directivesAtAddress pc).findSome? fun d ↦ match d.directive with
    | .instr i => some (i, d.size)
    | _ => none

/-- The instruction at `pc` is locked. -/
def lockedAt (pc : Int64) : Bool := match instrAt pc with
  | some (i, _) => instrLocked i
  | none => false

/-- **The bytes thread `t`'s instruction wrote**, from its view `V` to Kraken's outcome `D`: those its syntax stores
to, and those it changed. -/
def written (t : Thread) (V D : DataMem) (p : BitVec 64) : Bool :=
  (match instrAt t.pc with
    | some (i, n) =>
      (instrStores i t.cpu.regs t.cpu.df ⟨t.pc, t.pc + Int64.ofNat n⟩).any fun r ↦ decide ((p - r.1).toNat < r.2)
    | none => false) || decide (D[p]? ≠ V[p]?)

/-- **The entry thread `t`'s instruction appends**: Kraken's outcome `D` on the bytes it wrote; atomic when they lie in
one aligned 8-byte block and the instruction is not a string instruction. -/
def entryOf (t : Thread) (V D : DataMem) : Entry :=
  let bytes := D.filter fun p _ ↦ written t V D p
  { bytes, atomic := (match instrAt t.pc with | some (i, _) => instrIsString i = false | none => True) ∧
      ∃ blk : Nat, ∀ p, p ∈ bytes → p.toNat / 8 = blk }

/-! ## Moves -/

/-- Thread `i`, which was `t`, ran an unlocked instruction to `s'`, appending `e` to its buffer. -/
def TState.exec (τ : TState) (i : Nat) (t : Thread) (s' : MachineState) (e : Entry) : TState :=
  ⟨{ τ.c with threads := setThread τ.c.threads i { t with cpu := s'.data, pc := s'.pc } },
    setBuf τ.buf i (pushEntry (τ.buf i) e)⟩

/-- The machine after an oracle step to `σ'`: a thread that did not exist before starts with an empty buffer. -/
def TState.ext (τ : TState) (σ' : CState) : TState :=
  ⟨σ', fun j ↦ if (τ.c.threads j).isSome then τ.buf j else []⟩

/-- The machine with memory `m` and thread `i`'s buffer `b`. -/
def TState.setMemBuf (τ : TState) (m : DataMem) (i : Nat) (b : List Entry) : TState :=
  ⟨{ τ.c with mem := m }, setBuf τ.buf i b⟩

/-- A scheduler's move: thread `i` runs one step, or the oldest entry of its buffer (a byte of it, if it tears)
reaches memory. -/
inductive Move where
  | exec (i : Nat)
  | flush (i : Nat)

/-- **Thread `i` runs one step**, every outcome in `P`: at an external function's entry the oracle's outcomes (at least
one); at a locked instruction Kraken's step on memory; else Kraken's step on its view, its stores appended to its
buffer (a step that unmaps a byte of its view is a fault). The first two require an empty buffer (`enabled`). -/
def texec (O : Oracle) (τ : TState) (i : Nat) (P : TState → Prop) : Prop :=
  ∀ t, τ.c.threads i = some t → t.status = .run →
    (O.isExt t.pc → (∃ σ', O.call t.pc i τ.c σ') ∧ ∀ σ', O.call t.pc i τ.c σ' → P (τ.ext σ')) ∧
    (¬ O.isExt t.pc → lockedAt t.pc = true →
      step1 Host.exe (t.view τ.c.mem) fun s' ↦ P { τ with c := τ.c.after i t s' }) ∧
    (¬ O.isExt t.pc → lockedAt t.pc = false →
      step1 Host.exe (t.view (τ.view i)) fun s' ↦
        Kept (τ.view i) s'.data.dmem ∧ P (τ.exec i t s' (entryOf t (τ.view i) s'.data.dmem)))

/-- **The oldest entry of thread `i`'s buffer reaches memory**, every outcome in `P`: all of it if atomic, else any
one of its bytes (an empty entry is dropped). A byte that is no longer data memory is a fault. -/
def tflush (τ : TState) (i : Nat) (P : TState → Prop) : Prop :=
  match τ.buf i with
  | [] => True
  | e :: es =>
    (e.atomic → (∀ p, p ∈ e.bytes → p ∈ τ.c.mem) ∧ P (τ.setMemBuf (τ.c.mem ∪ e.bytes) i es)) ∧
    (¬ e.atomic → (e.bytes.isEmpty → P (τ.setMemBuf τ.c.mem i es)) ∧
      ∀ p b, e.bytes[p]? = some b → p ∈ τ.c.mem ∧
        P (τ.setMemBuf (τ.c.mem.insert p b) i
          (if (e.bytes.erase p).isEmpty then es else { e with bytes := e.bytes.erase p } :: es)))

/-- A move can be made: a running thread whose buffer is empty or whose next step is an unlocked instruction, or a
nonempty buffer's flush. -/
def enabled (O : Oracle) (τ : TState) : Move → Prop
  | .exec i => ∃ t, τ.c.threads i = some t ∧ t.status = .run ∧
      (τ.buf i = [] ∨ (¬ O.isExt t.pc ∧ lockedAt t.pc = false))
  | .flush i => τ.buf i ≠ []

/-- A move's outcomes are in `P`. -/
def move (O : Oracle) (τ : TState) : Move → (TState → Prop) → Prop
  | .exec i => texec O τ i
  | .flush i => tflush τ i

/-- **One step of the x86-TSO machine**, the scheduler adversarial: some move is enabled, and whichever is made,
every outcome is in `P`. -/
def tstep (O : Oracle) (τ : TState) (P : TState → Prop) : Prop :=
  (∃ m, enabled O τ m) ∧ ∀ m, enabled O τ m → move O τ m P

/-- Under every schedule and every order of flushes the x86-TSO machine inevitably reaches `Q`, without a fault. -/
abbrev TEventually (O : Oracle) (Q : TState → Prop) (τ : TState) : Prop := Eventually (tstep O) Q τ

end

end X86.Conc
