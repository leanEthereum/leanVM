module

public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Sites.MleEvalParSite
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
public import ProverX64V3Clmul.Mle.FillTab.Exec
public import ProverX64V3Clmul.Mle.EvalPar.Cmpgt
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
public import ProverX64V3Clmul.Runtime.WakeLoop
public meta import ProverX64V3Clmul.Runtime.WakeLoop
public meta import ProverX64V3Clmul.Mle.FillTab.Exec
public meta import ProverX64V3Clmul.Mle.EvalPar.Cmpgt

/-!
# `mle_eval_par`'s walks (x86-64)

`MultilinearMleEvalPar.code`, `mle_eval_par(out, table, len, point, n)`: the six pushes and `248`
bytes of locals (RSP then `F`, `296` below the entry's), `len ≤ 2^n` asserted. A whole table below
`2^12` words jumps to `mle_eval`; an empty one stores zero. Else `low_vars = min(n, 10)` (asserted
`≥ 3` and dividing `len`), `packed_eq(point[..low_vars])` into the frame at `F + 152`, `high`
(`malloc`, `fill_eq_table` on the other coordinates) at `F + 96`, the closure's words at `F + 192`
to `F + 240`, `num_threads()` slots of 128 bytes (`posix_memalign`) cleared and their view at
`F + 120`, the environment at `F + 176`. Then the dispatch: `IN_TASK` (`__tls_get_addr`), the
inline call of the trampoline, or the publication, the wake loop, `drain` and the join. Then
`IN_TASK` cleared, the slots' values combined into the result, `free` of the slots, `high` and
`low`, the pops and `ret`.

Every walk's region 0 is the frame: the `312` bytes from `F - 8` (the calls' return slot) to the
entry's return address (offset `304`); RSP is `F` (offset `8`) between the entry and the epilogue.
The directive indices are the ingested code's (`.LBB750_<b>` is `.LMultilinearMleEvalPar_<b>`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearMleEvalPar
open ProverX64V3Clmul.Pool (slice)
open ProverX64V3Clmul.Pool.GPowers (keepsAll)
open ProverX64V3Clmul.Runtime (keepsOff wroteAt)
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel inTaskDtpoffLabel inTaskTlsIndexLabel)

@[expose] public section

/-- The frame's region: `F - 8` to the entry's return address. -/
def frameBytes : Nat := 312

/-- The dispatch closure's vtable. -/
def vtLabel : Label := ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.2"

/-- At the entry: region 0 the frame, RSP its offset `304`; region 1 the result's 24 bytes at RDI,
which the empty table's path writes. -/
def entryS : SState := init [frameBytes, 24] [(.rsp, .ptr 0 304), (.rdi, .ptr 1 0)]

/-- After a call: region 0 the frame, RSP its offset `8`. -/
def frS : SState := init [frameBytes] [(.rsp, .ptr 0 8)]

/-- After `packed_eq`, with region 1 `malloc`'s GOT slot. -/
def mallocS : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.label "malloc@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "malloc")

/-- After `fill_eq_table`: region 1 `TOPOLOGY`'s 20 bytes, region 2 `posix_memalign`'s GOT slot. -/
def topoS : SState :=
  (initRo [1, 2] [frameBytes, 20, 8] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)]
    (aliases := [(.label "posix_memalign@GOTPCREL", 2, 0)])).withKnownBytes 2 0 8 (.label "posix_memalign")

/-- After `__tls_get_addr`: region 1 `TOPOLOGY`, region 2 `IN_TASK` (RAX plus its `@DTPOFF`). -/
def taskS : SState := initRo [1] [frameBytes, 20, 1] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)] []
  [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel), 2, 0)]

/-- At `POOL` (`.LBB750_55`'s test): region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`,
region 3 the `Pool` (at `POOL`'s word). -/
def lockS : SState := initRo [1, 2] [frameBytes, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

/-- The wake loop's setup: region 0 the `Pool` (R13), region 1 `syscall`'s GOT slot. -/
def wake0S : SState :=
  (initRo [1] [640, 8] [(.r13, .ptr 0 0)] (aliases := [(.label "syscall@GOTPCREL", 1, 0)])).withKnownBytes
    1 0 8 (.label "syscall")

/-- The wake loop's registers: the counter R12, the limit RBX, the workers' array R14, `syscall`'s
address R15; RBP (`CLOSED`) and R13 (the `Pool`) kept for the join. -/
def mleWakeRegs : ProverX64V3Clmul.Runtime.WakeLoop.WakeRegs := ⟨.r12, .rbx, .r14, .r15, [.rbp, .r13]⟩

/-- After `drain`: region 0 the `Pool` (R13). -/
def joinS : SState := init [640] [(.r13, .ptr 0 0)]

/-- The locks' release: region 0 the frame, region 1 the `Pool` (R13, and the frame's word at
`F + 48`, the dispatch lock), region 2 `GLOBAL_PANIC_COUNT`. -/
def unlockS : SState := initRo [2] [frameBytes, 640, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 56 8, 1, 536)]

/-- After the dispatch: region 1 `IN_TASK` (R14). -/
def doneS : SState := init [frameBytes, 1] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- The zeroing loop's body: region 1 the four slots' tag words RDX covers (RDX at offset `384`). -/
def zero4S : SState := init [frameBytes, 512] [(.rsp, .ptr 0 8), (.rdx, .ptr 1 384)]

/-- The zeroing loop's tail: region 1 the slot at RCX plus RDX. -/
def zero1S : SState := init [frameBytes, 8] [(.rsp, .ptr 0 8)] []  []
  [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 1, 0)]

/-- The two lanes of a 128-bit vector register, its atoms. -/
def atoms2 (r : RegMm) : List Sym := [.vreg r 0, .vreg r 1]

/-- The combine loop's head: region 1 the two slots at RCX; XMM0 and XMM1 zero, XMM3 the running
value. -/
def comb2S : SState :=
  { init [frameBytes, 256] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] with
    vregs := [(.mm0, [.lit 0, .lit 0]), (.mm1, [.lit 0, .lit 0]), (.mm3, atoms2 .mm3)] }

/-- The combine loop's body (`.LBB750_113`): as `comb2S`. -/
def comb2bS : SState := comb2S

/-- The combine's last slot: region 1 the slot at RDX; XMM0 zero, XMM3 the running value. -/
def comb1S : SState :=
  { init [frameBytes, 128] [(.rsp, .ptr 0 8), (.rdx, .ptr 1 0)] with
    vregs := [(.mm0, [.lit 0, .lit 0]), (.mm3, atoms2 .mm3)] }

/-- At the frees: region 1 `free`'s GOT slot, region 2 the result's 24 bytes (the frame's word at
`F + 144`); `F + 32` 16-aligned; XMM3 the result's low 16 bytes. -/
def freeS : SState :=
  { (initRo [1] [frameBytes, 8, 24] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 40 16]
    [(.label "free@GOTPCREL", 1, 0), (.load 0 152 8, 2, 0)]).withKnownBytes 1 0 8 (.label "free") with
    vregs := [(.mm3, atoms2 .mm3)] }

/-- After `free(slots)`: as `freeS`, XMM3 unknown. -/
def free1S : SState :=
  (initRo [1] [frameBytes, 8, 24] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 40 16]
    [(.label "free@GOTPCREL", 1, 0), (.load 0 152 8, 2, 0)]).withKnownBytes 1 0 8 (.label "free")

/-- After `free(high)`: region 1 `free`'s GOT slot. -/
def free2S : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.label "free@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "free")

/-- Before a call of a stop entry: region 0 the return slot, RSP its end. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

/-- The cuts: the empty table (62), the slots (153), the zeroing loops (171, 182, 188, 193), the
dispatch's split (220), the inline path (333), `drain`'s call (259), the join's loops (264, 275)
and their end (280), the wake loop (398, 408, 415, 426), the dispatch's end (340), the combine
loop (378, 431), the frees (447, 454, 463), the epilogue (467), and the blocks that call a stop
entry or a slow path. -/
public abbrev cuts : List Nat := [58, 62, 124, 153, 171, 182, 188, 193, 220, 259, 264, 275, 280,
  328, 333, 340, 358, 378, 398, 408, 415, 426, 431, 447, 454, 463, 467, 476, 481, 486, 492, 495, 501, 504,
  507, 514, 522, 533, 540, 547, 553, 564, 574, 584, 590]

/-- The combine's cuts: `cuts` and its three `VPCMPGTQ`s (363, 370, 436), which `cmpgtAt` steps. -/
public abbrev combCuts : List Nat := 363 :: 370 :: 436 :: cuts

/-- The entry's cuts: `cuts` but the empty table's (62) and the epilogue's (467), so that the
empty table's path runs to its `ret`. -/
public abbrev entryCuts : List Nat := cuts.filter fun i ↦ i != 62 && i != 467

sym_walk wEntry := run code (jumpTable code) entryCuts 0 entryS

/-! ## The entry's leaves

`wEntry`'s leaves: `S0` the length assert (476), `S1` the empty table's `ret`, `S2` and `S3` the
`low_vars` asserts (481), `S4` the call of `packed_eq`, `S5` the tail jump to `mle_eval`. -/

@[expose] public section

/-- The callee-saved register pushed at the frame's offset `256 + 8 j`. -/
def pushedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

/-- `low_vars`, `min(n, 10)`, as the entry computes it. -/
def lvS : Sym := .ite (.cmp .ult .W64 (.reg .r8) (.lit 10)) (.reg .r8) (.lit 10)

theorem entry_stops : wEntry.S0.reg .rsp = some (.ptr 0 8) ∧ wEntry.S2.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem entry_ret : wEntry.S1.reg .rsp = some (.ptr 0 312) ∧ keeps entryS wEntry.S1 = true ∧
    (∀ w ∈ wEntry.S1.mem, (w.r = 0 ∧ w.off + w.n ≤ 304) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    ∀ t < 24, findWrite 1 t wEntry.S1.mem = some (.lit 0, t % 8) := by
  decide +kernel

theorem entry_out : wEntry.S5.reg .rsp = some (.ptr 0 304) ∧ wEntry.S5.reg .rdi = some (.ptr 1 0) ∧
    keepsAll wEntry.S5 [.rbx, .rbp, .r12, .r13, .r14, .r15, .rsi, .rdx, .rcx, .r8] = true ∧
    ∀ w ∈ wEntry.S5.mem, w.r = 0 ∧ w.off + w.n ≤ 304 := by
  decide +kernel

theorem entry_packed : wEntry.S4.reg .rsp = some (.ptr 0 0) ∧ wEntry.S4.reg .rdi = some (.ptr 0 160) ∧
    wEntry.S4.reg .rsi = some (.reg .rcx) ∧ wEntry.S4.reg .rdx = some lvS ∧
    wEntry.S4.reg .rbx = some (.reg .rsi) ∧ wEntry.S4.reg .r12 = some (.reg .rdx) ∧
    wEntry.S4.reg .r14 = some (.reg .r8) ∧ wEntry.S4.reg .r15 = some (.ptr 1 0) ∧
    keepsAll wEntry.S4 [.rbp, .r13] = true ∧ (∀ w ∈ wEntry.S4.mem, w.r = 0 ∧ w.off + w.n ≤ 304) ∧
    (∀ t < 8, findWrite 0 (40 + t) wEntry.S4.mem = some (.reg .rcx, t)) ∧
    (∀ t < 8, findWrite 0 (72 + t) wEntry.S4.mem = some (lvS, t)) ∧
    ∀ j < 6, ∀ t < 8, findWrite 0 (256 + 8 * j + t) wEntry.S4.mem = some (.reg (pushedAt j), t) := by
  decide +kernel

end

sym_walk wHighA := run code (jumpTable code) cuts 46 mallocS
sym_walk wHigh := run code (jumpTable code) cuts 70 frS
sym_walk wSlots := run code (jumpTable code) cuts 83 topoS
sym_walk wSlotsB := run code (jumpTable code) cuts 135 frS
sym_walk wZero := run code (jumpTable code) cuts 153 frS
sym_walk wZero4 := run code (jumpTable code) cuts 171 zero4S
sym_walk wZero1h := run code (jumpTable code) cuts 182 frS
sym_walk wZero1 := run code (jumpTable code) cuts 188 zero1S
sym_walk wTls := run code (jumpTable code) cuts 193 frS
sym_walk wTask := run code (jumpTable code) cuts 204 taskS
sym_walk wLock := run code (jumpTable code) cuts 220 lockS
sym_walk wWake0 := run code (jumpTable code) cuts 398 wake0S
sym_walk wWake := run code (jumpTable code) cuts 408 mleWakeRegs.wakeS
sym_walk wPark := run code (jumpTable code) cuts 415 mleWakeRegs.parkS
sym_walk wWoke := run code (jumpTable code) cuts 426 (init [])
sym_walk wCall := run code (jumpTable code) cuts 259 frS
sym_walk wJoin0 := run code (jumpTable code) cuts 262 joinS
sym_walk wClose := run code (jumpTable code) cuts 264 joinS
sym_walk wSpin := run code (jumpTable code) cuts 275 joinS
sym_walk wUnlock := run code (jumpTable code) cuts 280 unlockS
sym_walk wInline := run code (jumpTable code) cuts 333 frS
sym_walk wDone := run code (jumpTable code) cuts 340 doneS
sym_walk wComb2 := run code (jumpTable code) cuts 378 comb2S
sym_walk wBody := run code (jumpTable code) combCuts 358 comb2bS
sym_walk wBody2 := run code (jumpTable code) combCuts 364 ((cmpgtAt code 363 wBody.S0).getD wBody.S0)
sym_walk wBody3 := run code (jumpTable code) cuts 371 ((cmpgtAt code 370 wBody2.S0).getD wBody2.S0)
sym_walk wComb1 := run code (jumpTable code) combCuts 431 comb1S
sym_walk wComb1b := run code (jumpTable code) cuts 437 ((cmpgtAt code 436 wComb1.S0).getD wComb1.S0)
sym_walk wFree := run code (jumpTable code) cuts 447 freeS
sym_walk wFree1 := run code (jumpTable code) cuts 453 free1S
sym_walk wFree2 := run code (jumpTable code) cuts 454 freeS
sym_walk wFree2b := run code (jumpTable code) cuts 462 frS
sym_walk wFree3 := run code (jumpTable code) cuts 463 free2S
sym_walk wExit := run code (jumpTable code) cuts 467 frS

/-! ## The walks' facts -/

@[expose] public section

/-- `n - low_vars`, the high coordinates' count, as the walk computes it (`r14 - [F + 64]`). -/
def nHiS : Sym := .bin .sub .W64 (.reg .r14) (.load 0 72 8)

/-- `(n - low_vars) & 63`. -/
def shS : Sym := .bin .and .W32 (.un .trunc .W32 nHiS) (.lit 63)

end

/-- `high`'s `malloc(24 · 2^(n - low_vars))`, the result saved at `F + 144`. -/
public theorem highAFacts : wHighA.S1.reg .rdi = some (.bin .shl .W64 (.lit 24) shS) ∧
    wHighA.S1.reg .rbp = some (.load 0 72 8) ∧ wHighA.S1.reg .r13 = some shS ∧
    wHighA.S1.reg .r14 = some nHiS ∧ wHighA.S1.reg .rsp = some (.ptr 0 0) ∧
    keepsAll wHighA.S1 [.rbx, .r12] = true ∧
    wHighA.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 152, 8, .reg .r15⟩] ∧
    wHighA.S0.reg .rsp = some (.ptr 0 8) ∧ wHighA.S2.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- `fill_eq_table(point + 24 low_vars, n - low_vars, high, 1 << sh)`. -/
public theorem highFacts : wHigh.S1.reg .rdi = some (.bin .add .W64 (.load 0 40 8)
      (.bin .mul .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 8))) ∧
    wHigh.S1.reg .rsi = some (.reg .r14) ∧ wHigh.S1.reg .rdx = some (.reg .rax) ∧
    wHigh.S1.reg .rcx = some (.bin .shl .W64 (.lit 1) (.reg .r13)) ∧
    wHigh.S1.reg .rsp = some (.ptr 0 0) ∧ wHigh.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    wHigh.S1.reg .r14 = some (.reg .rax) ∧
    wHigh.S1.reg .r15 = some (.bin .shl .W64 (.lit 1) (.reg .r13)) ∧
    keepsAll wHigh.S1 [.rbx, .rbp, .r12, .r13] = true ∧ wHigh.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-! ## The slots' walks' facts -/

@[expose] public section

/-- `num_threads()`, `TOPOLOGY`'s two counts' sum. -/
def tS : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 8 8)

/-- The slots' bytes, `T << 7`. -/
def szS : Sym := .bin .shl .W64 tS (.lit 7)

/-- `Layout::array::<Slot>(T)`'s overflow flag. -/
def ovfS : Sym := .bin .or .W8
  (.bin .merge .W8 (.lit 9223372036854775680) (.ite (.and (.not (.cmp .ult .W64 szS (.lit 9223372036854775680)))
    (.not (.cmp .eq .W64 szS (.lit 9223372036854775680)))) (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.lit 144115188075855871) (.ite (.and (.not (.cmp .ult .W64 tS (.lit 144115188075855871)))
    (.not (.cmp .eq .W64 tS (.lit 144115188075855871)))) (.lit 1) (.lit 0)))

/-- `TOPOLOGY`'s `Once` word tested. -/
def onceC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))

end

/-- The slots' allocation: `posix_memalign(F + 120, 128, T << 7)`. -/
public theorem slotsFacts : wSlots.S2.reg .rdi = some (.ptr 0 128) ∧ wSlots.S2.reg .rsi = some (.lit 128) ∧
    wSlots.S2.reg .rdx = some szS ∧ wSlots.S2.reg .rsp = some (.ptr 0 0) ∧
    wSlots.S2.reg .rbp = some (.lit 9223372036854775808) ∧ wSlots.S2.reg .rbx = some (.lit 144115188075855868) ∧
    wSlots.S2.reg .r14 = some (.load 1 0 8) ∧ wSlots.S2.reg .r15 = some (.load 1 8 8) ∧
    keepsAll wSlots.S2 [.r12] = true ∧
    wSlots.S2.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 128, 8, .lit 0⟩, ⟨0, 16, 8, .un (.zext .W8) .W32 (.load 0 72 1)⟩,
      ⟨0, 96, 8, szS⟩, ⟨0, 40, 8, tS⟩, ⟨0, 208, 8, .ptr 0 15⟩, ⟨0, 200, 8, .ptr 0 216⟩,
      ⟨0, 248, 8, .ptr 0 72⟩, ⟨0, 240, 8, .reg .r12⟩, ⟨0, 232, 8, .reg .rbx⟩, ⟨0, 224, 8, .ptr 0 160⟩,
      ⟨0, 216, 8, .ptr 0 104⟩, ⟨0, 120, 8, .reg .r15⟩, ⟨0, 112, 8, .reg .r14⟩, ⟨0, 104, 8, .reg .r15⟩] ∧
    wSlots.S0.reg .rsp = some (.ptr 0 8) ∧ wSlots.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- After `posix_memalign`: its failure, a null result, or the slots at `F + 24`, `T` at `F + 56`. -/
public theorem slotsBFacts : wSlotsB.S0.reg .rsp = some (.ptr 0 8) ∧ wSlotsB.S1.reg .rsp = some (.ptr 0 8) ∧
    wSlotsB.S2.reg .rcx = some (.bin .add .W64 (.reg .r14) (.reg .r15)) ∧
    wSlotsB.S2.mem = [⟨0, 32, 8, .load 0 128 8⟩, ⟨0, 64, 8, .bin .add .W64 (.reg .r14) (.reg .r15)⟩] ∧
    wSlotsB.S2.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wSlotsB.S2 [.rbx, .rbp, .r12, .r14, .r15] = true := by
  decide +kernel

/-- The zeroing's split: no slot, four at a time, or one at a time. -/
public theorem zeroFacts :
    wZero.S1.reg .rax = some (.bin .and .W32 (.un .trunc .W32 (.load 0 40 8)) (.lit 3)) ∧
    wZero.S1.reg .rcx = some (.lit 0) ∧ wZero.S1.reg .rdx = some (.bin .add .W64 (.load 0 32 8) (.lit 384)) ∧
    wZero.S1.reg .rbx = some (.bin .and .W64 (.reg .rbx) (.load 0 40 8)) ∧
    wZero.S1.reg .r13 = some (.load 0 32 8) ∧ wZero.S1.reg .rsp = some (.ptr 0 8) ∧
    wZero.S2.reg .rax = some (.bin .and .W32 (.un .trunc .W32 (.load 0 40 8)) (.lit 3)) ∧
    wZero.S2.reg .rcx = some (.lit 0) ∧ wZero.S2.reg .r13 = some (.load 0 32 8) ∧
    wZero.S2.reg .rsp = some (.ptr 0 8) ∧
    wZero.S1.mem = [] ∧ wZero.S2.mem = [] ∧
    keepsAll wZero.S1 [.rbp, .r12] = true ∧ keepsAll wZero.S2 [.rbp, .r12] = true := by
  decide +kernel

/-- Four slots' tags cleared. -/
public theorem zero4Facts : ∀ S' ∈ [wZero4.S0, wZero4.S1],
    S'.mem = [⟨1, 384, 8, .lit 0⟩, ⟨1, 256, 8, .lit 0⟩, ⟨1, 128, 8, .lit 0⟩, ⟨1, 0, 8, .lit 0⟩] ∧
    S'.reg .rcx = some (.bin .add .W64 (.lit 4) (.reg .rcx)) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    keepsAll S' [.rax, .rbx, .rbp, .r12, .r13] = true := by
  decide +kernel

public theorem zero4Rdx : wZero4.S0.reg .rdx = some (.ptr 1 896) := by
  decide +kernel

/-- The last `T % 4` slots' setup. -/
public theorem zero1hFacts : wZero1h.S0.reg .rax = some (.bin .shl .W32 (.reg .rax) (.lit 7)) ∧
    wZero1h.S0.reg .rcx = some (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .rcx) (.lit 7))) ∧
    wZero1h.S0.reg .rdx = some (.lit 0) ∧ wZero1h.S0.reg .rsp = some (.ptr 0 8) ∧ wZero1h.S0.mem = [] ∧
    keepsAll wZero1h.S0 [.rbp, .r12, .r13] = true := by
  decide +kernel

/-- One slot's tag cleared. -/
public theorem zero1Facts : ∀ S' ∈ [wZero1.S0],
    S'.mem = [⟨1, 0, 8, .lit 0⟩] ∧
    S'.reg .rdx = some (.bin .sub .W64 (.reg .rdx) (.lit 18446744073709551488)) ∧
    S'.reg .rsp = some (.ptr 0 8) ∧ keepsAll S' [.rax, .rcx, .rbp, .r12, .r13] = true := by
  decide +kernel

/-- The closure's words and `__tls_get_addr` on `IN_TASK`'s `tls_index`. -/
public theorem tlsFacts : wTls.S0.reg .rdi = some (.label inTaskTlsIndexLabel) ∧
    wTls.S0.reg .rsp = some (.ptr 0 0) ∧ wTls.S0.reg .rbx = some (.load 0 40 8) ∧
    wTls.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 192, 8, .ptr 0 200⟩, ⟨0, 184, 8, .ptr 0 128⟩,
      ⟨0, 144, 8, .load 0 40 8⟩, ⟨0, 136, 8, .lit 1⟩, ⟨0, 128, 8, .reg .r13⟩] ∧
    keepsAll wTls.S0 [.rbp, .r12, .r13] = true := by
  decide +kernel

/-- `IN_TASK` set, the rows `len >> low_vars`, to the inline path or the pool's. -/
public theorem mleTaskFacts : ∀ S' ∈ [wTask.S2, wTask.S3],
    S'.reg .r14 = some (.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)) ∧
    S'.reg .r12 = some (.bin .shr .W64 (.reg .r12) (.load 0 16 8)) ∧
    S'.reg .rsp = some (.ptr 0 8) ∧ S'.mem = [⟨2, 0, 1, .lit 1⟩] ∧
    keepsAll S' [.rbx, .rbp, .r13] = true := by
  decide +kernel

/-! ## The dispatch's walks' facts -/

/-- The inline path: the trampoline on the rows `[0, R12)`, the environment `F + 176` in RDI. -/
public theorem inlineFacts : wInline.S1.reg .rdi = some (.ptr 0 184) ∧ wInline.S1.reg .rsi = some (.lit 0) ∧
    wInline.S1.reg .rdx = some (.reg .r12) ∧ wInline.S1.reg .rsp = some (.ptr 0 0) ∧
    wInline.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    keepsAll wInline.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-- The lock taken and the job published, to the wake loop: R13 the `Pool`, RBX the workers' bytes. -/
public theorem lockFacts : wLock.S4.reg .rsp = some (.ptr 0 8) ∧ wLock.S4.reg .r13 = some (.load 1 0 8) ∧
    wLock.S4.reg .rbx = some FillTab.wBytesS ∧ keepsAll wLock.S4 [.rbp, .r12, .r14] = true ∧
    ProverX64V3Clmul.Trace.writesIn [0, 3] wLock.S4 = true := by
  decide +kernel

/-- What the lock writes, offset by offset: in the frame only offsets `16` to `32` and `56` to `64`,
in the `Pool` only the publication's offsets; the job's words (the environment `F + 176`, the vtable,
the rows), the counters, the lock, the frame's `IN_TASK` and lock addresses. -/
public theorem lockWrites :
    keepsOff 0 312 [(16, 32), (56, 64)] wLock.S4.mem = true ∧
    keepsOff 3 640 [(0, 8), (128, 136), (256, 264), (384, 392), (512, 540)] wLock.S4.mem = true ∧
    wroteAt 3 512 8 (.ptr 0 184) wLock.S4.mem = true ∧
    wroteAt 3 520 8 (.label vtLabel) wLock.S4.mem = true ∧
    wroteAt 3 528 8 (.reg .r12) wLock.S4.mem = true ∧ wroteAt 3 128 8 (.lit 0) wLock.S4.mem = true ∧
    wroteAt 3 256 8 (.lit 0) wLock.S4.mem = true ∧ wroteAt 3 384 8 (.lit 0) wLock.S4.mem = true ∧
    wroteAt 3 536 4 (.lit 1) wLock.S4.mem = true ∧ wroteAt 0 16 8 (.reg .r14) wLock.S4.mem = true ∧
    wroteAt 0 56 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) wLock.S4.mem = true := by
  decide +kernel

/-- The wake loop's setup: the workers' array in R14, `syscall` in R15, R12 `0`, RBX `24 (T - 1)`. -/
public theorem wake0Facts : wWake0.S0.reg .r12 = some (.lit 0) ∧
    wWake0.S0.reg .r15 = some (.label "syscall") ∧ wWake0.S0.reg .r14 = some (.load 0 576 8) ∧
    wWake0.S0.reg .rbx = some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rbx)) ∧
    wWake0.S0.reg .r13 = some (.ptr 0 0) ∧ wWake0.S0.mem = [] ∧ keepsAll wWake0.S0 [.rsp, .rbp] = true := by
  decide +kernel

/-- **The dispatch's wake loop.** -/
@[expose] public def mleWake : ProverX64V3Clmul.Runtime.WakeLoop.WakeCode code mleWakeRegs where
  jt := jumpTable code
  cuts := cuts
  head := 408
  park := 415
  back := 426
  done := 259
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

/-- `drain(p)`: RDI the `Pool` (R13), the return address pushed. -/
public theorem callFacts : wCall.S0.reg .rdi = some (.reg .r13) ∧ wCall.S0.reg .rsp = some (.ptr 0 0) ∧
    wCall.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    keepsAll wCall.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-- `entry`'s read. -/
public theorem join0Facts : wJoin0.S0.reg .rax = some (.load 0 256 8) ∧ wJoin0.S0.mem = [] ∧
    wJoin0.S0.reg .r13 = some (.ptr 0 0) ∧ keepsAll wJoin0.S0 [.rsp, .rbp] = true := by
  decide +kernel

/-- `exited` is the joined count, `entry` without `CLOSED` (RBP). -/
public abbrev cExitJ : SBool := .cmp .eq .W64 (.load 0 384 8)
  (.bin .bzhi .W64 (.reg .rax) (.bin .merge .W8 (.bin .or .W64 (.reg .rax) (.reg .rbp)) (.lit 63)))

/-- The `CLOSED` loop's leaves: to the locks' release (280), `CLOSED` set; or a failed `cmpxchg`,
or `exited` short of the joined count. -/
public theorem closeLeaves : ∀ lv, run code (jumpTable code) cuts 264 joinS = some lv → ∀ lf ∈ lv,
    FillTab.isAt lf.stop = true ∧ ((lf.stop = .at 280 ∧
      lf.S.mem = [⟨0, 256, 8, .bin .or .W64 (.reg .rax) (.reg .rbp)⟩] ∧
      ProverX64V3Clmul.Trace.writesIn [0] lf.S = true ∧ lf.S.reg .r13 = some (.ptr 0 0) ∧
      keepsAll lf.S [.rsp] = true) ∨
      (FillTab.cCas, false) ∈ lf.conds ∨ (cExitJ, false) ∈ lf.conds) := by
  intro lv h
  rw [wClose] at h
  injection h with h
  subst h
  decide +kernel

/-- The locks' release's leaves: to the dispatch's end (340), both locks free and no payload, RBX
`T`, R13 the slots, R14 `IN_TASK` (the frame's words at `F + 32`, `F + 24`, `F + 8`); or a slow
path. -/
public theorem unlockLeaves : ∀ lv, run code (jumpTable code) cuts 280 unlockS = some lv → ∀ lf ∈ lv,
    FillTab.isAt lf.stop = true ∧ ((lf.stop = .at 340 ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
      lf.S.reg .rbx = some (.load 0 40 8) ∧ lf.S.reg .r13 = some (.load 0 32 8) ∧
      lf.S.reg .r14 = some (.load 0 16 8) ∧
      lf.S.mem = [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩] ∧
      ProverX64V3Clmul.Trace.writesIn [1] lf.S = true) ∨ ∃ c ∈ FillTab.unlockBad, c ∈ lf.conds) := by
  intro lv h
  rw [wUnlock] at h
  injection h with h
  subst h
  decide +kernel

/-! ## The combine's walks' facts -/

@[expose] public section

/-- The sign mask of a slot's tag shifted to the top bit: all ones when the tag's low bit is set. -/
def maskS (x : Sym) : Sym :=
  .ite (.msb .W64 (.bin .shl .W64 x (.lit 63))) (.lit 18446744073709551615) (.lit 0)

/-- A lane of the running value after a slot: the slot's limb under its mask, XORed in. -/
def laneS (tag v acc : Sym) : Sym := .bin .xor .W64 (.bin .and .W64 (maskS tag) v) acc

end

/-- `IN_TASK` cleared, XMM3 and RBX zero: one slot (`T = 1`) to `431`. -/
public theorem done1Facts : wDone.S1.reg .rbx = some (.lit 0) ∧ wDone.S1.reg .rdx = some (.reg .r13) ∧
    wDone.S1.reg .rsp = some (.ptr 0 8) ∧ wDone.S1.mem = [⟨1, 0, 1, .lit 0⟩] ∧
    wDone.S1.vreg .mm3 = some [.lit 0, .lit 0] ∧ wDone.S1.vreg .mm0 = some [.lit 0, .lit 0] ∧
    keepsAll wDone.S1 [.r13] = true := by
  decide +kernel

/-- `IN_TASK` cleared, XMM3 and RBX zero: pairs of slots to `378`, RAX their count, R9 `128 (T - 1)`. -/
public theorem done2Facts : wDone.S2.reg .rax = some (.bin .and .W64 (.bin .add .W64
      (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551488) (.load 0 96 8)) (.lit 7)) (.lit 1))
      (.lit 18446744073709551614)) ∧
    wDone.S2.reg .r9 = some (.bin .add .W64 (.lit 18446744073709551488) (.load 0 96 8)) ∧
    wDone.S2.reg .rbx = some (.lit 0) ∧ wDone.S2.reg .rcx = some (.reg .r13) ∧
    wDone.S2.reg .rsp = some (.ptr 0 8) ∧ wDone.S2.mem = [⟨1, 0, 1, .lit 0⟩] ∧
    wDone.S2.vreg .mm3 = some [.lit 0, .lit 0] ∧ wDone.S2.vreg .mm0 = some [.lit 0, .lit 0] ∧
    wDone.S2.vreg .mm1 = some [.lit 0, .lit 0] ∧ keepsAll wDone.S2 [.r13] = true := by
  decide +kernel

/-- A pair's tags read, and the third limbs of the tagged slots. -/
public theorem comb2Facts : ∀ S' ∈ [wComb2.S0, wComb2.S1, wComb2.S2, wComb2.S3],
    S'.reg .rcx = some (.ptr 1 0) ∧ S'.reg .rdx = some (.load 1 0 8) ∧ S'.reg .rsi = some (.load 1 128 8) ∧
    S'.reg .rsp = some (.ptr 0 8) ∧ S'.mem = [] ∧ S'.vreg .mm0 = some [.lit 0, .lit 0] ∧
    S'.vreg .mm1 = some [.lit 0, .lit 0] ∧ S'.vreg .mm3 = some (atoms2 .mm3) ∧
    keepsAll S' [.rax, .rbx, .r9, .r13] = true := by
  decide +kernel

public theorem comb2Thirds : wComb2.S0.reg .rdi = some (.lit 0) ∧ wComb2.S0.reg .r8 = some (.lit 0) ∧
    wComb2.S1.reg .rdi = some (.lit 0) ∧ wComb2.S1.reg .r8 = some (.load 1 152 8) ∧
    wComb2.S2.reg .rdi = some (.load 1 24 8) ∧ wComb2.S2.reg .r8 = some (.lit 0) ∧
    wComb2.S3.reg .rdi = some (.load 1 24 8) ∧ wComb2.S3.reg .r8 = some (.load 1 152 8) := by
  decide +kernel

/-- The pair folded in: XMM3's lanes and RBX, RAX two less, RCX the next pair. -/
public theorem bodyFacts : ∀ S' ∈ [wBody3.S0, wBody3.S1],
    S'.reg .rax = some (.bin .add .W64 (.lit 18446744073709551614) (.reg .rax)) ∧
    S'.reg .rbx = some (.bin .xor .W64 (.bin .xor .W64 (.reg .rbx) (.reg .rdi)) (.reg .r8)) ∧
    S'.reg .rcx = some (.ptr 1 256) ∧ S'.reg .rdx = some (.ptr 1 256) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.mem = [] ∧ S'.vreg .mm0 = some [.lit 0, .lit 0] ∧ S'.vreg .mm1 = some [.lit 0, .lit 0] ∧
    S'.vreg .mm3 = some [laneS (.reg .rsi) (.load 1 136 8) (laneS (.reg .rdx) (.load 1 8 8) (.vreg .mm3 0)),
      laneS (.reg .rsi) (.load 1 144 8) (laneS (.reg .rdx) (.load 1 16 8) (.vreg .mm3 1))] ∧
    keepsAll S' [.r9, .r13] = true := by
  decide +kernel

/-- The last slot folded in: XMM3's lanes, and RBX with its third limb if its tag is set. -/
public theorem comb1Facts : ∀ S' ∈ [wComb1b.S0, wComb1b.S1],
    S'.reg .rsp = some (.ptr 0 8) ∧ S'.mem = [] ∧
    S'.vreg .mm3 = some [laneS (.load 1 0 8) (.load 1 8 8) (.vreg .mm3 0),
      laneS (.load 1 0 8) (.load 1 16 8) (.vreg .mm3 1)] ∧ keepsAll S' [.r13] = true := by
  decide +kernel

/-- The three `VPCMPGTQ`s compare with zero. -/
public theorem cmpgtSome : (cmpgtAt code 363 wBody.S0).isSome ∧ (cmpgtAt code 370 wBody2.S0).isSome ∧
    (cmpgtAt code 436 wComb1.S0).isSome := by
  decide +kernel

public theorem comb1Thirds : wComb1b.S0.reg .rbx = some (.reg .rbx) ∧
    wComb1b.S1.reg .rbx = some (.bin .xor .W64 (.reg .rbx) (.load 1 24 8)) := by
  decide +kernel

/-! ## The frees' and the epilogue's facts -/

/-- `free(slots)`: XMM3 saved at `F + 32`, RDI the slots (R13). -/
public theorem freeFacts : wFree.S1.reg .rdi = some (.reg .r13) ∧ wFree.S1.reg .rsp = some (.ptr 0 0) ∧
    wFree.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 48, 8, .vreg .mm3 1⟩, ⟨0, 40, 8, .vreg .mm3 0⟩] ∧
    keepsAll wFree.S1 [.rbx] = true ∧ wFree.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- XMM3 reloaded. -/
public theorem free1Facts : wFree1.S0.vreg .mm3 = some [.load 0 40 8, .load 0 48 8] ∧
    wFree1.S0.reg .rsp = some (.ptr 0 8) ∧ wFree1.S0.mem = [] ∧ keepsAll wFree1.S0 [.rbx] = true := by
  decide +kernel

/-- The result written, `free(high)`. -/
public theorem free2Facts : ∀ S' ∈ [wFree2.S0, wFree2.S1],
    S'.mem.drop (S'.mem.length - 3) = [⟨2, 16, 8, .reg .rbx⟩, ⟨2, 8, 8, .vreg .mm3 1⟩, ⟨2, 0, 8, .vreg .mm3 0⟩] ∧
    (∀ w ∈ S'.mem, (w.r = 0 ∧ w.off + w.n ≤ 8) ∨ w.r = 2) := by
  decide +kernel

public theorem free2Call : wFree2.S1.reg .rdi = some (.load 0 112 8) ∧ wFree2.S1.reg .rsp = some (.ptr 0 0) ∧
    wFree2.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨2, 16, 8, .reg .rbx⟩, ⟨2, 8, 8, .vreg .mm3 1⟩,
      ⟨2, 0, 8, .vreg .mm3 0⟩] := by
  decide +kernel

public theorem free2bFacts : wFree2b.S0.reg .rsp = some (.ptr 0 8) ∧ wFree2b.S0.mem = [] := by
  decide +kernel

/-- `free(low)`. -/
public theorem free3Facts : wFree3.S1.reg .rdi = some (.load 0 168 8) ∧ wFree3.S1.reg .rsp = some (.ptr 0 0) ∧
    wFree3.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by
  decide +kernel

/-- The pops and `ret`. -/
public theorem exitFacts : wExit.S0.reg .rbx = some (.load 0 256 8) ∧
    wExit.S0.reg .r12 = some (.load 0 264 8) ∧ wExit.S0.reg .r13 = some (.load 0 272 8) ∧
    wExit.S0.reg .r14 = some (.load 0 280 8) ∧ wExit.S0.reg .r15 = some (.load 0 288 8) ∧
    wExit.S0.reg .rbp = some (.load 0 296 8) ∧ wExit.S0.reg .rsp = some (.ptr 0 312) ∧
    wExit.S0.mem = [] := by
  decide +kernel

sym_walk wStop58 := run code (jumpTable code) [] 58 stopS
sym_walk wStop124 := run code (jumpTable code) [] 124 stopS
sym_walk wStop476 := run code (jumpTable code) [] 476 stopS
sym_walk wStop481 := run code (jumpTable code) [] 481 stopS
sym_walk wStop486 := run code (jumpTable code) [] 486 stopS
sym_walk wStop495 := run code (jumpTable code) [] 495 stopS
sym_walk wStop533 := run code (jumpTable code) [] 533 stopS

end ProverX64V3Clmul.Mle.EvalPar
