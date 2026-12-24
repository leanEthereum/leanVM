module

public import ProverX64V3Clmul.Ntt.HandOver.Site
public import Bridge.ProverX64V3Clmul.Code.Ntt.TwiddlesAdditiveNttF64Closure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Ntt.HandOver.Site
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.TwiddlesAdditiveNttF64Closure0

/-!
# `hand_over`'s closure: the walks

The closure (`TwiddlesAdditiveNttF64Closure0.code`) pushes R15, R14, RBX, goes to its exit (`.L…_11`,
directive `64`) at once when `lo ≥ hi`, else loads the environment's word (R15) and loops over the
tasks from the head (`.L…_2`, directive `32`) as `HoSite` describes (`site`, its walks `hoCode`):
the task R14, from `lo`, incremented before the sink's call (directive `29`), the claim's end RBX
(`hi`); at the exit, the pops and the return.

The frame is region `0` (40 bytes): the sink's call's return address at `0`, the pushes at `8` to
`24`, the closure's return address at `32`.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0 (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The jump table, `jumpTable code` written out. -/
def jt : List (Nat × Nat) :=
  [(5, 64), (9, 32), (31, 64), (36, 69), (42, 52), (49, 11), (50, 60), (59, 11), (63, 19)]

/-- The walks' cuts: the head, the division by zero's panic (`.L…_8`) and the exit (`.L…_11`). -/
def cuts : List Nat := [32, 69, 64]

/-- The closure's copy of the loop. -/
def site : HoSite where
  head := 32
  d64 := 45
  d32 := 55
  ret := 30
  exit := 64
  panic := 69
  panicRet := 72
  fsz := 40
  cR := .r14
  bR := .rbx
  eR := .r15
  inc := true

/-- At the entry: the frame (RSP at its offset `32`), the word at RDI (read only). -/
def entryS : SState := initRo [1] [40, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]

end

public section

theorem code_45 : TwiddlesAdditiveNttF64Closure0.code[45]? = some (divDir .W64 .r8) := by decide +kernel
theorem code_55 : TwiddlesAdditiveNttF64Closure0.code[55]? = some (divDir .W32 .r8) := by decide +kernel
theorem code_0 : TwiddlesAdditiveNttF64Closure0.code[0]? = some (.label "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB2C_8twiddles14AdditiveNttF649hand_over0E0E0E0B2E_") := by
  decide +kernel

end

sym_walk wEntry := run code jt cuts 0 entryS
sym_walk wHead := run code jt cuts 32 site.headS
sym_walk wD64 := run code jt cuts 46 (afterDiv 0 1 wHead.S2)
sym_walk wD32 := run code jt cuts 56 (afterDiv 0 1 wHead.S1)
sym_walk wRet := run code jt cuts 30 site.retS
sym_walk wPanic := run code jt cuts 69 site.retS
sym_walk wExit := run code jt cuts 64 site.retS

public section

/-- **The closure's walks of the loop.** -/
def hoCode : HoCode code site where
  jt := jt
  cuts := cuts
  sP := wHead.S0
  s32 := wHead.S1
  s64 := wHead.S2
  wH := wHead
  okH := by decide +kernel
  c64 := code_45
  c32 := code_55
  lv64 := (run code jt cuts 46 (afterDiv 0 1 wHead.S2)).getD []
  w64 := wD64.trans (by rw [wD64]; rfl)
  ok64 := by rw [wD64]; decide +kernel
  lv32 := (run code jt cuts 56 (afterDiv 0 1 wHead.S1)).getD []
  w32 := wD32.trans (by rw [wD32]; rfl)
  ok32 := by rw [wD32]; decide +kernel
  lvR := (run code jt cuts 30 site.retS).getD []
  wR := wRet.trans (by rw [wRet]; rfl)
  okR := by rw [wRet]; decide +kernel
  lvP := (run code jt cuts 69 site.retS).getD []
  wP := wPanic.trans (by rw [wPanic]; rfl)
  okP := by rw [wPanic]; decide +kernel
  okS := by decide

/-- The entry's pushes and the loop's registers: RBX `hi`, R14 `lo`, R15 the environment's words, RSP
the frame's offset `8`. -/
theorem entry_ok : wEntry.S1.reg .rbx = some (.reg .rdx) ∧ wEntry.S1.reg .r14 = some (.reg .rsi) ∧
    wEntry.S1.reg .r15 = some (.load 1 0 8) ∧ wEntry.S1.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S1.reg .rbp = some (.reg .rbp) ∧ wEntry.S1.reg .r12 = some (.reg .r12) ∧
    wEntry.S1.reg .r13 = some (.reg .r13) ∧
    wEntry.S1.mem = [⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r14⟩, ⟨0, 24, 8, .reg .r15⟩] := by
  decide +kernel

/-- The exit: the pushed registers back, RSP the frame's offset `40`, no write, the return. -/
theorem exit_ok : wExit.S0.reg .rbx = some (.load 0 8 8) ∧ wExit.S0.reg .r14 = some (.load 0 16 8) ∧
    wExit.S0.reg .r15 = some (.load 0 24 8) ∧ wExit.S0.reg .rsp = some (.ptr 0 40) ∧
    wExit.S0.reg .rbp = some (.reg .rbp) ∧ wExit.S0.reg .r12 = some (.reg .r12) ∧
    wExit.S0.reg .r13 = some (.reg .r13) ∧ wExit.S0.mem = [] := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.HandOver
