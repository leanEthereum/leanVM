module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable

/-!
# `fill_eq_table`'s walks (x86-64)

`MultilinearFillEqTable.code`, `fill_eq_table(r, n, out, len)`: the six pushes and `184` bytes of
locals (RSP then `F`, 232 below the entry's), `len = 2^n` asserted. Below `2^16` entries it jumps to
`fill_eq_doubling`. Else it fills `low` (`malloc`, `fill_eq_doubling` on `r`'s first ten
coordinates), `high` (`malloc`, `fill_eq_table` on the others), computes the chunk's rows from
`num_threads()`, writes the closure's words in the frame, and dispatches: `IN_TASK`
(`__tls_get_addr`), the inline path, or the publication, the wake loop, `drain` and the join. Then
`IN_TASK` cleared, `free(high)`, `free(low)`, the pops and `ret`.

Every walk's region 0 is the frame: the `248` bytes from `F - 8` (the calls' return slot) to the
entry's return address (offset `240`); RSP is `F` (offset `8`) between the entry and the epilogue.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel)

@[expose] public section

/-- The frame's region: `F - 8` to the entry's return address. -/
def frameBytes : Nat := 248

/-- The `tls_index` of `IN_TASK`'s local-dynamic access (`…@TLSLD`). -/
def inTaskTlsIndex : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- `IN_TASK`'s offset in its module's block of thread-local storage (`…@DTPOFF`). -/
def inTaskDtpoff : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The dispatch closure's vtable. -/
def vtLabel : Label := ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.8"

/-- At the entry: region 0 the frame, RSP its offset `240`; region 1 `malloc`'s GOT slot. -/
def entryS : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 240)]
    (aliases := [(.label "malloc@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "malloc")

/-- After a call: region 0 the frame, RSP its offset `8`. -/
def frS : SState := init [frameBytes] [(.rsp, .ptr 0 8)]

/-- After a call, with region 1 `malloc`'s GOT slot. -/
def mallocS : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.label "malloc@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "malloc")

/-- After the recursive call: region 1 `TOPOLOGY`'s 20 bytes. -/
def topoS : SState := initRo [1] [frameBytes, 20] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)]

/-- After `__tls_get_addr`: region 1 `TOPOLOGY`, region 2 `IN_TASK` (RAX plus its `@DTPOFF`). -/
def taskS : SState := initRo [1] [frameBytes, 20, 1] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)] []
  [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoff), 2, 0)]

/-- At `POOL` (`.LBB754_53`): region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`, region 3
the `Pool` (at `POOL`'s word). -/
def lockS : SState := initRo [1, 2] [frameBytes, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

/-- The wake loop's setup: region 0 the `Pool` (R14), region 1 `syscall`'s GOT slot. -/
def wake0S : SState :=
  (initRo [1] [640, 8] [(.r14, .ptr 0 0)] (aliases := [(.label "syscall@GOTPCREL", 1, 0)])).withKnownBytes
    1 0 8 (.label "syscall")

/-- A worker's head, RBX `24 (j - 1)`: region 0 worker `j` (R13 the workers' array). -/
def wakeS : SState := initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg .r13) (.reg .rbx), 0, -24)]

/-- A parked started worker: region 0 the frame, region 1 worker `j`, region 2 its thread's
parker word. -/
def parkS : SState := initRo [1] [frameBytes, 24, 4] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .r13) (.reg .rbx), 1, -24), (.load 1 0 8, 2, -40)]

/-- After `drain`: region 0 the `Pool` (R14). -/
def joinS : SState := init [640] [(.r14, .ptr 0 0)]

/-- The locks' release: region 0 the frame, region 1 the `Pool` (R14, and the frame's word at
`F + 16`, the dispatch lock), region 2 `GLOBAL_PANIC_COUNT`. -/
def unlockS : SState := initRo [2] [frameBytes, 640, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 24 8, 1, 536)]

/-- After the dispatch: region 1 `IN_TASK` (RBX), region 2 `free`'s GOT slot. -/
def freeS : SState :=
  (initRo [2] [frameBytes, 1, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
    (aliases := [(.label "free@GOTPCREL", 2, 0)])).withKnownBytes 2 0 8 (.label "free")

/-- After `free(high)`: region 1 `free`'s GOT slot. -/
def free2S : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.label "free@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "free")

/-- Before a call of a stop entry: region 0 the return slot, RSP its end. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- After a `div`: RAX and RDX the environment's variables `i` (quotient) and `j` (remainder). -/
def divS (i j : Nat) (S : SState) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

end

set_option Elab.async false

/-- The cuts of the dispatch: the inline path (271), `drain`'s call (199), the wake loop's head
(309) and a parked started worker (316), the join's loops (204, 215) and their end (220), the frees
(278, 284, 289), `POOL` (159), and the blocks that call a stop entry or a slow path, which the
walks end at (each stop's own walk, `stopWalks`, calls it). -/
public abbrev cuts : List Nat := [55, 159, 199, 204, 215, 220, 266, 271, 278, 284, 289, 298, 309, 316,
  328, 335, 340, 343, 348, 355, 358, 361, 368, 374, 384, 391, 398, 404, 414, 424, 433, 439, 445, 449,
  452]

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wLow := run code (jumpTable code) cuts 36 frS
sym_walk wHighA := run code (jumpTable code) cuts 44 mallocS
sym_walk wHigh := run code (jumpTable code) cuts 62 frS
sym_walk wRows := run code (jumpTable code) cuts 73 topoS
sym_walk wRowsA := run code (jumpTable code) cuts 91 (divS 0 1 wRows.S3)
sym_walk wRowsB := run code (jumpTable code) cuts 96 (divS 0 1 wRows.S2)
sym_walk wTlsAA := run code (jumpTable code) cuts 127 (divS 2 3 wRowsA.S2)
sym_walk wTlsAB := run code (jumpTable code) cuts 133 (divS 2 3 wRowsA.S1)
sym_walk wTlsBA := run code (jumpTable code) cuts 127 (divS 2 3 wRowsB.S2)
sym_walk wTlsBB := run code (jumpTable code) cuts 133 (divS 2 3 wRowsB.S1)
sym_walk wTask := run code (jumpTable code) cuts 145 taskS
sym_walk wLock := run code (jumpTable code) cuts 159 lockS
sym_walk wWake0 := run code (jumpTable code) cuts 298 wake0S
sym_walk wWake := run code (jumpTable code) cuts 309 wakeS
sym_walk wPark := run code (jumpTable code) cuts 316 parkS
sym_walk wWoke := run code (jumpTable code) cuts 327 (init [])
sym_walk wCall := run code (jumpTable code) cuts 199 frS
sym_walk wJoin0 := run code (jumpTable code) cuts 202 joinS
sym_walk wClose := run code (jumpTable code) cuts 204 joinS
sym_walk wSpin := run code (jumpTable code) cuts 215 joinS
sym_walk wUnlock := run code (jumpTable code) cuts 220 unlockS
sym_walk wInline := run code (jumpTable code) cuts 271 frS
sym_walk wFree := run code (jumpTable code) cuts 278 freeS
sym_walk wFree2 := run code (jumpTable code) cuts 284 free2S
sym_walk wExit := run code (jumpTable code) cuts 289 frS


/-! ## The tables' walks' facts -/

/-- `low`'s `fill_eq_doubling(r, 10, low, 1024)`: RAX the block, the return slot written. -/
public theorem lowFacts : wLow.S1.reg .rdi = some (.reg .r12) ∧ wLow.S1.reg .rsi = some (.lit 10) ∧
    wLow.S1.reg .rcx = some (.lit 1024) ∧ wLow.S1.reg .rdx = some (.reg .rax) ∧
    wLow.S1.reg .r14 = some (.reg .rax) ∧ wLow.S1.reg .rsp = some (.ptr 0 0) ∧
    wLow.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wLow.S1.reg .rbx = some (.reg .rbx) ∧
    wLow.S1.reg .rbp = some (.reg .rbp) ∧ wLow.S1.reg .r12 = some (.reg .r12) ∧
    wLow.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- `n - 10`, as the walks compute it. -/
public abbrev nHiS : Sym := .bin .add .W64 (.lit 18446744073709551606) (.reg .rbp)

/-- `(n - 10) & 63`, as the walks compute it. -/
public abbrev shS : Sym := .bin .and .W32 (.un .trunc .W32 nHiS) (.lit 63)

/-- `high`'s `malloc(24 · 2^(n - 10))`: `low`'s `Vec` at `F + 40`. -/
public theorem highAFacts : wHighA.S0.reg .rdi = some (.bin .shl .W64 (.lit 24) shS) ∧
    wHighA.S0.reg .rbp = some nHiS ∧ wHighA.S0.reg .r15 = some shS ∧
    wHighA.S0.reg .rsp = some (.ptr 0 0) ∧ wHighA.S0.reg .rbx = some (.reg .rbx) ∧
    wHighA.S0.reg .r12 = some (.reg .r12) ∧
    wHighA.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 64, 8, .lit 1024⟩, ⟨0, 56, 8, .reg .r14⟩,
      ⟨0, 48, 8, .lit 1024⟩] ∧
    wHighA.S1.reg .rsp = some (.ptr 0 8) ∧ (∀ w ∈ wHighA.S1.mem, w.r = 0 ∧ w.off + w.n ≤ 192) := by
  heavy_decide

/-- The recursive `fill_eq_table(r + 240, n - 10, high, 2^(n - 10))`. -/
public theorem highFacts : wHigh.S1.reg .rdi = some (.bin .add .W64 (.lit 240) (.reg .r12)) ∧
    wHigh.S1.reg .rsi = some (.reg .rbp) ∧ wHigh.S1.reg .rdx = some (.reg .rax) ∧
    wHigh.S1.reg .rcx = some (.bin .shl .W64 (.lit 1) (.reg .r15)) ∧
    wHigh.S1.reg .rsp = some (.ptr 0 0) ∧ wHigh.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    wHigh.S1.reg .r12 = some (.bin .add .W64 (.lit 240) (.reg .r12)) ∧
    wHigh.S1.reg .r13 = some (.reg .rax) ∧
    wHigh.S1.reg .r14 = some (.bin .shl .W64 (.lit 1) (.reg .r15)) ∧
    wHigh.S1.reg .rbx = some (.reg .rbx) ∧ wHigh.S1.reg .rbp = some (.reg .rbp) ∧
    wHigh.S1.reg .r15 = some (.reg .r15) ∧ wHigh.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-! The blocks that call a stop entry, each walked to its call. -/

sym_walk wStop55 := run code (jumpTable code) [] 55 stopS
sym_walk wStop266 := run code (jumpTable code) [] 266 stopS
sym_walk wStop328 := run code (jumpTable code) [] 328 stopS
sym_walk wStop335 := run code (jumpTable code) [] 335 stopS
sym_walk wStop343 := run code (jumpTable code) [] 343 stopS
sym_walk wStop348 := run code (jumpTable code) [] 348 stopS
sym_walk wStop384 := run code (jumpTable code) [] 384 stopS
sym_walk wStop445 := run code (jumpTable code) [] 445 stopS
sym_walk wStop449 := run code (jumpTable code) [] 449 stopS
sym_walk wStop452 := run code (jumpTable code) [] 452 stopS

end ProverX64V3Clmul.Mle.FillTab
