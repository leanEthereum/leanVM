module

public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Sites.FillEqTableSite
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import ProverX64V3Clmul.Runtime.WakeLoop
public meta import ProverX64V3Clmul.Runtime.WakeLoop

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
open ProverX64V3Clmul.Pool (slice)
open ProverX64V3Clmul.Pool.GPowers (keepsAll)
open ProverX64V3Clmul.Runtime (keepsOff wroteAt)
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel inTaskDtpoffLabel inTaskTlsIndexLabel)

@[expose] public section

/-- The frame's region: `F - 8` to the entry's return address. -/
def frameBytes : Nat := 248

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
  [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel), 2, 0)]

/-- At `POOL` (`.LBB754_53`): region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`, region 3
the `Pool` (at `POOL`'s word). -/
def lockS : SState := initRo [1, 2] [frameBytes, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

/-- The wake loop's setup: region 0 the `Pool` (R14), region 1 `syscall`'s GOT slot. -/
def wake0S : SState :=
  (initRo [1] [640, 8] [(.r14, .ptr 0 0)] (aliases := [(.label "syscall@GOTPCREL", 1, 0)])).withKnownBytes
    1 0 8 (.label "syscall")

/-- The wake loop's registers: the counter RBX, the limit R15, the workers' array R13, `syscall`'s
address RBP; R12 (`CLOSED`) and R14 (the `Pool`) kept for the join. -/
def fillWakeRegs : ProverX64V3Clmul.Runtime.WakeLoop.WakeRegs := ⟨.rbx, .r15, .r13, .rbp, [.r12, .r14]⟩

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

/-- The callee-saved register pushed at the frame's offset `192 + 8 j`. -/
def pushedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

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
sym_walk wWake := run code (jumpTable code) cuts 309 fillWakeRegs.wakeS
sym_walk wPark := run code (jumpTable code) cuts 316 fillWakeRegs.parkS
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

/-! ## The entry's facts

In the walk's own module: `decide +kernel` does not reduce `wEntry`'s states from another module. -/

public theorem entryTail : wEntry.S3.mem = [⟨0, 128, 8, .bin .shl .W64 (.lit 1) (.reg .rsi)⟩,
      ⟨0, 104, 8, .reg .rcx⟩, ⟨0, 192, 8, .reg .rbx⟩, ⟨0, 200, 8, .reg .r12⟩,
      ⟨0, 208, 8, .reg .r13⟩, ⟨0, 216, 8, .reg .r14⟩, ⟨0, 224, 8, .reg .r15⟩,
      ⟨0, 232, 8, .reg .rbp⟩] ∧
    wEntry.S3.reg .rsp = some (.ptr 0 240) ∧
    keepsAll wEntry.S3 [.rbx, .rbp, .r12, .r13, .r14, .r15, .rdi, .rsi, .rdx, .rcx] = true := by
  decide +kernel

public theorem entryMalloc : wEntry.S2.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .reg .rdx⟩,
      ⟨0, 128, 8, .bin .shl .W64 (.lit 1) (.reg .rsi)⟩, ⟨0, 104, 8, .reg .rcx⟩,
      ⟨0, 192, 8, .reg .rbx⟩, ⟨0, 200, 8, .reg .r12⟩, ⟨0, 208, 8, .reg .r13⟩,
      ⟨0, 216, 8, .reg .r14⟩, ⟨0, 224, 8, .reg .r15⟩, ⟨0, 232, 8, .reg .rbp⟩] ∧
    wEntry.S2.reg .rsp = some (.ptr 0 0) ∧ wEntry.S2.reg .rdi = some (.lit 24576) ∧
    wEntry.S2.reg .rbx = some (.reg .rcx) ∧ wEntry.S2.reg .rbp = some (.reg .rsi) ∧
    wEntry.S2.reg .r12 = some (.reg .rdi) ∧ keepsAll wEntry.S2 [.r13, .r14, .r15] = true := by
  decide +kernel

public theorem pushes_find : ∀ j < 6, ∀ t < 8, findWrite 0 (192 + 8 * j + t) wEntry.S2.mem =
    some (.reg (pushedAt j), t) := by
  decide +kernel

public theorem out_find : ∀ t < 8, findWrite 0 (16 + t) wEntry.S2.mem = some (.reg .rdx, t) := by
  decide +kernel

public theorem entry_writes : (∀ w ∈ wEntry.S2.mem, w.r = 0 ∧ w.off + w.n ≤ 240) ∧
    ∀ w ∈ wEntry.S3.mem, w.r = 0 ∧ w.off + w.n ≤ 240 := by
  decide +kernel

public theorem entry_stops : wEntry.S0.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel


/-! ## The tables' walks' facts -/

/-- `low`'s `fill_eq_doubling(r, 10, low, 1024)`: RAX the block, the return slot written. -/
public theorem lowFacts : wLow.S1.reg .rdi = some (.reg .r12) ∧ wLow.S1.reg .rsi = some (.lit 10) ∧
    wLow.S1.reg .rcx = some (.lit 1024) ∧ wLow.S1.reg .rdx = some (.reg .rax) ∧
    wLow.S1.reg .r14 = some (.reg .rax) ∧ wLow.S1.reg .rsp = some (.ptr 0 0) ∧
    wLow.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wLow.S1.reg .rbx = some (.reg .rbx) ∧
    wLow.S1.reg .rbp = some (.reg .rbp) ∧ wLow.S1.reg .r12 = some (.reg .r12) ∧
    wLow.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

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
  decide +kernel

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
  decide +kernel

/-! ## The rows' walks' facts -/

/-- `32 · num_threads()`, as the rows' walk computes it from `TOPOLOGY` (region 1). -/
public abbrev topoTS : Sym := .bin .shl .W64 (.bin .add .W64 (.load 1 8 8) (.load 1 0 8)) (.lit 5)

/-- `⌈a / b⌉` from the variables `q` (quotient) and `r` (remainder). -/
public abbrev ceilS (q r : Nat) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var q) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var r) (.lit 1)) (.lit 1) (.lit 0))

/-- `⌈a / b⌉` after a 32-bit `div`. -/
public abbrev ceil32S (q r : Nat) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.un .trunc .W32 (.var q)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var r) (.lit 1)) (.lit 1) (.lit 0))

/-- `max(⌈H / 32T⌉, 64)`. -/
public abbrev maxS : Sym := .ite (.not (.cmp .ult .W64 (ceilS 0 1) (.lit 65))) (ceilS 0 1) (.lit 64)

/-- The chunk's rows, `min(H, max(⌈H / 32T⌉, 64))`, `H` in R14. -/
public abbrev rowsS : Sym := .ite (.cmp .ult .W64 (.reg .r14) maxS) (.reg .r14) maxS

/-- The chunk's width, `rows · L` (`low`'s length at the frame's offset `64`). -/
public abbrev widthS : Sym := .bin .mul .W64 rowsS (.load 0 64 8)

/-- The frame's words at `__tls_get_addr`'s call. -/
public abbrev tlsMem : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 72, 8, .ptr 0 152⟩, ⟨0, 160, 8, .ptr 0 128⟩, ⟨0, 152, 8, .ptr 0 120⟩,
    ⟨0, 144, 8, .reg .rbx⟩, ⟨0, 136, 8, widthS⟩, ⟨0, 128, 8, .load 0 16 8⟩, ⟨0, 120, 8, .ptr 0 168⟩,
    ⟨0, 184, 8, .ptr 0 112⟩, ⟨0, 176, 8, .ptr 0 80⟩, ⟨0, 168, 8, .ptr 0 48⟩, ⟨0, 112, 8, rowsS⟩,
    ⟨0, 96, 8, .reg .r14⟩, ⟨0, 88, 8, .reg .r13⟩, ⟨0, 80, 8, .reg .r14⟩]

/-- The two `div`s of `H` by `32T`: 64-bit (`S3`, stuck at 90) and 32-bit (`S2`, at 95). -/
public theorem rowsFacts : wRows.S3.reg .rax = some (.reg .r14) ∧ wRows.S3.reg .rcx = some topoTS ∧
    wRows.S3.reg .rdx = some (.lit 0) ∧ wRows.S2.reg .rax = some (.un .trunc .W32 (.reg .r14)) ∧
    wRows.S2.reg .rcx = some topoTS ∧ wRows.S2.reg .rdx = some (.lit 0) ∧
    wRows.S0.reg .rsp = some (.ptr 0 8) ∧ wRows.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The two `div`s of `len` by the width, after each of the first two. -/
public theorem rowsABFacts : wRowsA.S2.reg .rax = some (.reg .rbx) ∧ wRowsA.S2.reg .rcx = some widthS ∧
    wRowsA.S2.reg .rdx = some (.lit 0) ∧ wRowsA.S1.reg .rax = some (.un .trunc .W32 (.reg .rbx)) ∧
    wRowsA.S1.reg .rcx = some widthS ∧ wRowsA.S1.reg .rdx = some (.lit 0) ∧
    wRowsA.S0.reg .rsp = some (.ptr 0 8) ∧
    wRowsB.S2.reg .rax = some (.reg .rbx) ∧ wRowsB.S2.reg .rcx = some widthS ∧
    wRowsB.S2.reg .rdx = some (.lit 0) ∧ wRowsB.S1.reg .rax = some (.un .trunc .W32 (.reg .rbx)) ∧
    wRowsB.S1.reg .rcx = some widthS ∧ wRowsB.S1.reg .rdx = some (.lit 0) ∧
    wRowsB.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- At `__tls_get_addr`'s call, on each of the four paths. -/
public theorem tlsFacts : ∀ S ∈ [wTlsAA.S0, wTlsAB.S0, wTlsBA.S0, wTlsBB.S0], S.mem = tlsMem ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.label inTaskTlsIndexLabel) ∧
    (S.reg .r15 = some (ceilS 2 3) ∨ S.reg .r15 = some (ceil32S 2 3)) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.reg .r12 = some (.reg .r12) ∧
    S.reg .r13 = some (.reg .r13) ∧ S.reg .r14 = some (.reg .r14) := by
  decide +kernel

/-- The code's length, past the `div`s. -/
public theorem codeLen : 140 ≤ code.length := by
  decide +kernel

/-- The `div`s. -/
public theorem divs : slice code 90 1 = [divDir .W64 .rcx] ∧ slice code 95 1 = [divDir .W32 .rcx] ∧
    slice code 126 1 = [divDir .W64 .rcx] ∧ slice code 132 1 = [divDir .W32 .rcx] := by
  decide +kernel

/-- After the 32-bit `div`, the walk is the 64-bit one's. -/
public theorem rowsB_eq : run code (jumpTable code) cuts 96 (divS 0 1 wRows.S2) =
    run code (jumpTable code) cuts 91 (divS 0 1 wRows.S3) := by
  decide +kernel

/-- The task count in R15 at `__tls_get_addr`'s call: from a 64-bit `div`, or a 32-bit one. -/
public theorem tlsR15 : wTlsAA.S0.reg .r15 = some (ceilS 2 3) ∧
    wTlsAB.S0.reg .r15 = some (ceil32S 2 3) := by
  decide +kernel

/-! ## The tail's walks' facts -/

/-- `IN_TASK` cleared, `free(high)`: RDI `high`'s pointer at the frame's offset `88`. -/
public theorem freeFacts : wFree.S1.reg .rdi = some (.load 0 88 8) ∧ wFree.S1.reg .rsp = some (.ptr 0 0) ∧
    wFree.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨1, 0, 1, .lit 0⟩] := by
  decide +kernel

/-- `free(low)`: RDI `low`'s pointer at the frame's offset `56`. -/
public theorem free2Facts : wFree2.S1.reg .rdi = some (.load 0 56 8) ∧
    wFree2.S1.reg .rsp = some (.ptr 0 0) ∧ wFree2.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by
  decide +kernel

/-- The pops and `ret`. -/
public theorem exitFacts : wExit.S0.reg .rbx = some (.load 0 192 8) ∧
    wExit.S0.reg .r12 = some (.load 0 200 8) ∧ wExit.S0.reg .r13 = some (.load 0 208 8) ∧
    wExit.S0.reg .r14 = some (.load 0 216 8) ∧ wExit.S0.reg .r15 = some (.load 0 224 8) ∧
    wExit.S0.reg .rbp = some (.load 0 232 8) ∧ wExit.S0.reg .rsp = some (.ptr 0 248) ∧
    wExit.S0.mem = [] := by
  decide +kernel

/-! ## `IN_TASK`'s test and set -/

/-- `IN_TASK`'s address as the walk has it: RAX plus its `@DTPOFF`. -/
public abbrev itS : Sym := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)

/-- After `IN_TASK`'s set, on each path out: RBX `IN_TASK`, the byte set, the frame untouched, the
callee-saved registers but RBX and R15 kept. -/
public theorem taskFacts : ∀ S ∈ [wTask.S1, wTask.S2, wTask.S3], S.reg .rbx = some itS ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.mem = [⟨2, 0, 1, .lit 1⟩] ∧
    keepsAll S [.rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-- The task walk's leaves. -/
public theorem taskLeaves : wTask.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-! ## The inline path -/

/-- The trampoline's call: RDI the environment (`F + 64`), RSI `0`, RDX the task count; the callee-saved
registers kept. -/
public theorem inlineFacts : wInline.S1.reg .rdi = some (.ptr 0 72) ∧ wInline.S1.reg .rsi = some (.lit 0) ∧
    wInline.S1.reg .rdx = some (.reg .r15) ∧ wInline.S1.reg .rsp = some (.ptr 0 0) ∧
    wInline.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    keepsAll wInline.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-- The walk calls the dispatch's trampoline. -/
public theorem inlineLabel : run code (jumpTable code) cuts 271 frS = some
    [⟨[(.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0), true)], wInline.S0, .at 278⟩,
     ⟨[(.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0), false)], wInline.S1,
      .call ProverAsm.Runtime.fillTrampoline 278⟩] := by
  rw [wInline]
  rfl

/-! ## The pool's path -/

/-- The workers' bytes, `24 T` (the workers' count the `Pool`'s word at `584`). -/
public abbrev wBytesS : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3)) (.lit 2))

/-- What the lock and the job's words write: the epoch, the counters `entry`, `exited` and the
claims' `0`, the job's words (the environment `F + 64`, the vtable, the task count), the dispatch
lock; in the frame the "was panicking" flag, `IN_TASK`'s and the lock's addresses. -/
public abbrev lockMem : List Write :=
  [⟨3, 0, 8, .bin .add .W64 (.load 3 0 8) (.lit 1)⟩, ⟨3, 256, 8, .lit 0⟩, ⟨3, 384, 8, .lit 0⟩,
    ⟨3, 128, 8, .lit 0⟩, ⟨3, 528, 8, .reg .r15⟩, ⟨3, 520, 8, .label vtLabel⟩, ⟨3, 512, 8, .ptr 0 72⟩,
    ⟨0, 16, 8, .reg .rbx⟩, ⟨0, 24, 8, .bin .add .W64 (.load 1 0 8) (.lit 536)⟩, ⟨0, 12, 4, .lit 0⟩,
    ⟨3, 536, 4, .lit 1⟩]

/-- The lock taken and the job published, to the wake loop: R14 the `Pool`, R12 `CLOSED`, R15 the
workers' bytes. -/
public theorem lockFacts : wLock.S4.reg .rsp = some (.ptr 0 8) ∧ wLock.S4.reg .r14 = some (.load 1 0 8) ∧
    wLock.S4.reg .r12 = some (.lit 9223372036854775808) ∧ wLock.S4.reg .r15 = some wBytesS ∧
    wLock.S4.mem = lockMem ∧ ProverX64V3Clmul.Trace.writesIn [0, 3] wLock.S4 = true := by
  decide +kernel

/-- What the lock writes, offset by offset: in the frame only offsets `12` to `32`, in the `Pool`
only the publication's offsets; the job's words, the counters, the lock, the frame's addresses. -/
public theorem lockWrites :
    keepsOff 0 248 [(12, 32)] wLock.S4.mem = true ∧
    keepsOff 3 640 [(0, 8), (128, 136), (256, 264), (384, 392), (512, 540)] wLock.S4.mem = true ∧
    wroteAt 3 512 8 (.ptr 0 72) wLock.S4.mem = true ∧
    wroteAt 3 520 8 (.label vtLabel) wLock.S4.mem = true ∧
    wroteAt 3 528 8 (.reg .r15) wLock.S4.mem = true ∧ wroteAt 3 128 8 (.lit 0) wLock.S4.mem = true ∧
    wroteAt 3 256 8 (.lit 0) wLock.S4.mem = true ∧ wroteAt 3 384 8 (.lit 0) wLock.S4.mem = true ∧
    wroteAt 3 536 4 (.lit 1) wLock.S4.mem = true ∧ wroteAt 0 16 8 (.reg .rbx) wLock.S4.mem = true ∧
    wroteAt 0 24 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) wLock.S4.mem = true := by
  decide +kernel

/-- The wake loop's setup: the workers' array in R13, `syscall` in RBP, RBX `0`, R15 `24 (T - 1)`. -/
public theorem wake0Facts : wWake0.S0.reg .rbx = some (.lit 0) ∧
    wWake0.S0.reg .rbp = some (.label "syscall") ∧ wWake0.S0.reg .r13 = some (.load 0 576 8) ∧
    wWake0.S0.reg .r15 = some (.bin .add .W64 (.lit 18446744073709551592) (.reg .r15)) ∧
    wWake0.S0.reg .r14 = some (.ptr 0 0) ∧ wWake0.S0.mem = [] ∧ keepsAll wWake0.S0 [.rsp, .r12] = true := by
  decide +kernel

/-- **The dispatch's wake loop.** -/
@[expose] public def fillWake : ProverX64V3Clmul.Runtime.WakeLoop.WakeCode code fillWakeRegs where
  jt := jumpTable code
  cuts := cuts
  head := 309
  park := 316
  back := 327
  done := 199
  h0 := wWake.S0
  h1 := wWake.S1
  h2 := wWake.S2
  wH_eq := by rw [wWake]; rfl
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := wPark.S0
  p1 := wPark.S1
  wP_eq := by rw [wPark]; rfl
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := wWoke.S0
  wO_eq := by rw [wWoke]; rfl
  o0_S := by decide +kernel
  saved := by decide

/-- `drain(p)`: RDI the `Pool` (R14), the return address pushed. -/
public theorem callFacts : wCall.S0.reg .rdi = some (.reg .r14) ∧ wCall.S0.reg .rsp = some (.ptr 0 0) ∧
    wCall.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    keepsAll wCall.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-- `entry`'s read. -/
public theorem join0Facts : wJoin0.S0.reg .rax = some (.load 0 256 8) ∧ wJoin0.S0.mem = [] ∧
    wJoin0.S0.reg .r14 = some (.ptr 0 0) ∧ keepsAll wJoin0.S0 [.rsp, .r12] = true := by
  decide +kernel

/-- `CLOSED` set, the spin passed. -/
public theorem closeFacts : wClose.S0.mem = [⟨0, 256, 8, .bin .or .W64 (.reg .rax) (.reg .r12)⟩] ∧
    wClose.S0.reg .r14 = some (.ptr 0 0) ∧ keepsAll wClose.S0 [.rsp] = true := by
  decide +kernel

/-- A leaf at a cut. Exposed: `EvalPar`'s leaf checks reduce it by `decide +kernel`. -/
@[expose] public def isAt : Stop → Bool
  | .at _ => true
  | _ => false

public theorem retOk_of_isAt [Host] {env : Env} {k : Nat} {s : Stop} (h : isAt s = true) :
    s.RetOk env k :=
  match s, h with
  | .at _, _ => trivial

/-- `entry`'s `cmpxchg` succeeded: `entry` is still RAX. -/
public abbrev cCas : SBool := .cmp .eq .W64 (.reg .rax) (.load 0 256 8)

/-- `exited` is the joined count, `entry` without `CLOSED`. -/
public abbrev cExitJ : SBool := .cmp .eq .W64 (.load 0 384 8)
  (.bin .bzhi .W64 (.reg .rax) (.bin .merge .W8 (.bin .or .W64 (.reg .rax) (.reg .r12)) (.lit 63)))

/-- The `CLOSED` loop's leaves: to the locks' release (220), `CLOSED` set; or a failed `cmpxchg`,
or `exited` short of the joined count. -/
public theorem closeLeaves : ∀ lv, run code (jumpTable code) cuts 204 joinS = some lv → ∀ lf ∈ lv,
    isAt lf.stop = true ∧ ((lf.stop = .at 220 ∧
      lf.S.mem = [⟨0, 256, 8, .bin .or .W64 (.reg .rax) (.reg .r12)⟩] ∧
      ProverX64V3Clmul.Trace.writesIn [0] lf.S = true ∧ lf.S.reg .r14 = some (.ptr 0 0) ∧
      keepsAll lf.S [.rsp] = true) ∨
      (cCas, false) ∈ lf.conds ∨ (cExitJ, false) ∈ lf.conds) := by
  intro lv h
  rw [wClose] at h
  injection h with h
  subst h
  decide +kernel

/-- A panic in progress (region 2 `GLOBAL_PANIC_COUNT`). -/
public abbrev gpcU : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
    (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The panic lock free. -/
public abbrev plU : SBool := .cmp .eq .W32 (.lit 0) (.load 1 544 4)

/-- The panic lock poisoned. -/
public abbrev ppU : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 548 1))
    (.un (.zext .W8) .W32 (.load 1 548 1))) (.lit 0)).not

/-- The dispatch lock contended. -/
public abbrev l2U : SBool := .cmp .eq .W32 (.load 1 536 4) (.lit 2)

/-- No payload. -/
public abbrev npU : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 552 8) (.load 1 552 8)) (.lit 0)

/-- The slow paths' conditions. -/
public abbrev unlockBad : List (SBool × Bool) :=
  [(gpcU, true), (ppU, true), (plU, false), (l2U, true), (npU, false)]

/-- The locks' release's leaves: to the frees (278), both locks free and no payload; or a slow
path. -/
public theorem unlockLeaves : ∀ lv, run code (jumpTable code) cuts 220 unlockS = some lv → ∀ lf ∈ lv,
    isAt lf.stop = true ∧ ((lf.stop = .at 278 ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
      lf.S.reg .rbx = some (.load 0 16 8) ∧
      lf.S.mem = [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩] ∧
      ProverX64V3Clmul.Trace.writesIn [1] lf.S = true) ∨ ∃ c ∈ unlockBad, c ∈ lf.conds) := by
  intro lv h
  rw [wUnlock] at h
  injection h with h
  subst h
  decide +kernel

/-- Both locks released, no payload, to the frees: RBX `IN_TASK` (the frame's word at `F + 8`). -/
public theorem unlockFacts : wUnlock.S4.reg .rsp = some (.ptr 0 8) ∧
    wUnlock.S4.reg .rbx = some (.load 0 16 8) ∧
    wUnlock.S4.mem = [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩] ∧
    ProverX64V3Clmul.Trace.writesIn [1] wUnlock.S4 = true := by
  decide +kernel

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
