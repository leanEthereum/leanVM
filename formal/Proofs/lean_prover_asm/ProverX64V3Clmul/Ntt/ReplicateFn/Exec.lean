module

public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public import ProverX64V3Clmul.Runtime.WakeLoopGot
public import ProverX64V3Clmul.Runtime.Publish
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public meta import ProverX64V3Clmul.Runtime.WakeLoopGot

/-!
# `source::replicate`'s walks (x86-64)
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.SourceReplicate
open ProverX64V3Clmul.Pool (slice)
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel inTaskDtpoffLabel inTaskTlsIndexLabel)

@[expose] public section

def frameBytes : Nat := 184

def entryS : SState := init [frameBytes] [(.rsp, .ptr 0 176)]

def divS (i j : Nat) (S : SState) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

def taskS : SState := initRo [1] [frameBytes, 20, 1] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)] []
  [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel), 2, 0)]

def lockS : SState := initRo [1, 2] [frameBytes, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

def wake0S : SState := init [640] [(.r14, .ptr 0 0)]

def callS : SState := init [frameBytes, 640] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

def joinS : SState := init [640] [(.r14, .ptr 0 0)]

def unlockS : SState := initRo [1] [640, 8] [(.r14, .ptr 0 0), (.rbx, .ptr 0 536)] [(globalPanicCountLabel, 1)]

def inl0S : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 48 8, 0, 88), (.load 0 88 8, 0, 64),
    (.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "memcpy")

def headS : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 88), (.r12, .ptr 0 64),
    (.rbp, .label "memcpy"), (.r13, .lit 16384)] [] []
    [(.load 0 96 8, 0, 23), (.load 0 104 8, 0, 56), (.load 0 112 8, 0, 72), (.load 0 120 8, 0, 80)])

def replWakeRegs : ProverX64V3Clmul.Runtime.WakeLoop.WakeRegs := ⟨.rbx, .r15, .r13, .r12, [.r14, .rbp]⟩

def doneS : SState := init [frameBytes, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 24 8, 1, 0)]

end

set_option Elab.async false

public abbrev cuts : List Nat := [68, 105, 111, 122, 127, 176, 208, 212, 238, 248, 255, 266, 267, 272,
  275, 278, 285, 292, 302, 309, 316, 322, 332, 342, 351, 362, 368, 374, 380]

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wDiv64 := run code (jumpTable code) cuts 19 (divS 0 1 wEntry.S2)
sym_walk wDiv32 := run code (jumpTable code) cuts 25 (divS 0 1 wEntry.S1)
sym_walk wTask := run code (jumpTable code) cuts 52 taskS
sym_walk wLock := run code (jumpTable code) cuts 68 lockS
sym_walk wWake0 := run code (jumpTable code) cuts 238 wake0S
sym_walk wHead := run code (jumpTable code) cuts 248 (ProverX64V3Clmul.Runtime.WakeLoop.WakeRegs.wakeS replWakeRegs)
sym_walk wPark := run code (jumpTable code) cuts 255 replWakeRegs.parkSG
sym_walk wBack := run code (jumpTable code) cuts 266 (init [])
sym_walk wCall := run code (jumpTable code) cuts 105 callS
sym_walk wJoin0 := run code (jumpTable code) cuts 109 joinS
sym_walk wClose := run code (jumpTable code) cuts 111 joinS
sym_walk wSpin := run code (jumpTable code) cuts 122 joinS
sym_walk wUnlock := run code (jumpTable code) cuts 127 unlockS
sym_walk wInl0 := run code (jumpTable code) cuts 176 inl0S
sym_walk wInlHead := run code (jumpTable code) cuts 212 headS
sym_walk wInl64 := run code (jumpTable code) cuts 223 (divS 0 1 wInlHead.S2)
sym_walk wInl32 := run code (jumpTable code) cuts 231 (divS 0 1 wInlHead.S1)
sym_walk wNext := run code (jumpTable code) cuts 208 (init [])
sym_walk wDone := run code (jumpTable code) cuts 351 doneS

/-! ## The entry's facts -/

/-- `in_place`'s test: RDX zero. -/
public abbrev rdxZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)

/-- The message's address: RDI in place, else RDX. -/
public abbrev msgS : Sym := .ite rdxZ (.reg .rdi) (.reg .rdx)

/-- `in_place`, a byte. -/
public abbrev ipS : Sym := .ite rdxZ (.lit 1) (.lit 0)

/-- The chunks, `⌈msg_len / 2^14⌉`. -/
public abbrev chunksS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.reg .rcx) (.lit 14)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.reg .rcx) (.lit 16383)) (.lit 1)) (.lit 1) (.lit 0))

/-- The frame's words at `__tls_get_addr`'s call, `q` the replicas. -/
public abbrev tlsMem (q : Sym) : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 48, 8, .ptr 0 88⟩, ⟨0, 120, 8, .ptr 0 80⟩, ⟨0, 112, 8, .ptr 0 72⟩,
    ⟨0, 104, 8, .ptr 0 56⟩, ⟨0, 96, 8, .ptr 0 23⟩, ⟨0, 88, 8, .ptr 0 64⟩, ⟨0, 80, 8, msgS⟩,
    ⟨0, 72, 8, .reg .rdi⟩, ⟨0, 23, 1, ipS⟩, ⟨0, 64, 8, q⟩, ⟨0, 56, 8, .reg .rcx⟩,
    ⟨0, 128, 8, .reg .rbx⟩, ⟨0, 136, 8, .reg .r12⟩, ⟨0, 144, 8, .reg .r13⟩, ⟨0, 152, 8, .reg .r14⟩,
    ⟨0, 160, 8, .reg .r15⟩, ⟨0, 168, 8, .reg .rbp⟩]

/-- Before each `div`: RAX the dividend, RDX `0`, RCX the divisor. -/
public theorem entryFacts : wEntry.S2.reg .rax = some (.reg .rsi) ∧ wEntry.S2.reg .rdx = some (.lit 0) ∧
    wEntry.S2.reg .rcx = some (.reg .rcx) ∧ wEntry.S1.reg .rax = some (.un .trunc .W32 (.reg .rsi)) ∧
    wEntry.S1.reg .rdx = some (.lit 0) ∧ wEntry.S1.reg .rcx = some (.reg .rcx) := by
  decide +kernel

/-- At `__tls_get_addr`'s call, after each `div`. -/
public theorem tlsFacts : wDiv64.S0.mem = tlsMem (.var 0) ∧
    wDiv32.S0.mem = tlsMem (.un .trunc .W32 (.var 0)) ∧
    wDiv64.S0.reg .r15 = some (.var 0) ∧ wDiv32.S0.reg .r15 = some (.un .trunc .W32 (.var 0)) ∧
    ∀ S ∈ [wDiv64.S0, wDiv32.S0], S.reg .rsp = some (.ptr 0 0) ∧
      S.reg .rdi = some (.label inTaskTlsIndexLabel) ∧ S.reg .rbx = some chunksS ∧
      ProverX64V3Clmul.Pool.GPowers.keepsAll S [.rbp, .r12, .r13, .r14] = true := by
  decide +kernel

/-- The `div`s. -/
public theorem divs : slice code 18 1 = [divDir .W64 .rcx] ∧ slice code 24 1 = [divDir .W32 .rcx] ∧
    slice code 222 1 = [divDir .W64 .rcx] ∧ slice code 230 1 = [divDir .W32 .rcx] := by
  decide +kernel

/-- The code's length, past the `div`s. -/
public theorem codeLen : 240 ≤ code.length := by
  decide +kernel

/-! ## `IN_TASK`'s facts -/

/-- `IN_TASK`'s address as the walk has it: RAX plus its `@DTPOFF`. -/
public abbrev itS : Sym := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)

/-- After `IN_TASK`'s set, on each path out: R14 `IN_TASK`, R15 the tasks, the byte set, its address at
`fb + 24`. -/
public theorem taskFacts : ∀ S ∈ [wTask.S2, wTask.S3], S.reg .r14 = some itS ∧
    S.reg .r15 = some (.bin .mul .W64 (.reg .r15) (.reg .rbx)) ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.mem = [⟨0, 24, 8, itS⟩, ⟨2, 0, 1, .lit 1⟩] ∧
    ProverX64V3Clmul.Pool.GPowers.keepsAll S [.rbx, .rbp, .r12, .r13] = true := by
  decide +kernel

/-- The words of the frame at `__tls_get_addr`'s call, on both paths, all below the return address. -/
public theorem tlsWrites : ∀ S ∈ [wDiv64.S0, wDiv32.S0],
    ProverX64V3Clmul.Runtime.wroteAt 0 48 8 (.ptr 0 88) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 88 8 (.ptr 0 64) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 96 8 (.ptr 0 23) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 104 8 (.ptr 0 56) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 112 8 (.ptr 0 72) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 120 8 (.ptr 0 80) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 23 1 ipS S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 56 8 (.reg .rcx) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 72 8 (.reg .rdi) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 80 8 msgS S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 128 8 (.reg .rbx) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 136 8 (.reg .r12) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 144 8 (.reg .r13) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 152 8 (.reg .r14) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 160 8 (.reg .r15) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 168 8 (.reg .rbp) S.mem ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 176) := by
  decide +kernel

/-- The replicas' word at `fb + 64`: the 64-bit `div`'s quotient, or the 32-bit one's. -/
public theorem tlsQ : ProverX64V3Clmul.Runtime.wroteAt 0 64 8 (.var 0) wDiv64.S0.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 64 8 (.un .trunc .W32 (.var 0)) wDiv32.S0.mem := by
  decide +kernel

/-! ## The end's facts -/

/-- `IN_TASK` cleared (region 1, at the frame's word `fb + 24`), the pops and `ret`. -/
public theorem doneFacts : wDone.S0.mem = [⟨1, 0, 1, .lit 0⟩] ∧ wDone.S0.reg .rsp = some (.ptr 0 184) ∧
    wDone.S0.reg .rbx = some (.load 0 128 8) ∧ wDone.S0.reg .r12 = some (.load 0 136 8) ∧
    wDone.S0.reg .r13 = some (.load 0 144 8) ∧ wDone.S0.reg .r14 = some (.load 0 152 8) ∧
    wDone.S0.reg .r15 = some (.load 0 160 8) ∧ wDone.S0.reg .rbp = some (.load 0 168 8) := by
  decide +kernel
