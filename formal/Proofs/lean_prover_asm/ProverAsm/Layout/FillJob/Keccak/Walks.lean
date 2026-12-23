module

public import ProverAsm.Layout.FillJob.Keccak.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2

/-!
# `KECCAK`'s fill's trampoline: the walks between its cuts
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.Closure0Closure2

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w10 := run code jt cuts c10.i c10.S
sym_walk wHead := run code jt cuts head.i head.S
sym_walk w78 := run code jt cuts c78.i c78.S
sym_walk w2481 := run code jt cuts c2481.i c2481.S
sym_walk w2514 := run code jt cuts c2514.i c2514.S
sym_walk w2539 := run code jt cuts c2539.i c2539.S
sym_walk w2566 := run code jt cuts c2566.i c2566.S
sym_walk w2497 := run code jt cuts c2497.i c2497.S
sym_walk w2507 := run code jt cuts c2507.i c2507.S
sym_walk w52 := run code jt cuts c52.i c52.S
sym_walk w2567 := run code jt cuts c2567.i c2567.S

/-! ## The checks on the walks' leaves

The walks' states are definitions of this module, which a kernel check elsewhere cannot unfold; the
checks of the leaves' edges, calls and writes are here. -/

/-- The frame's region, whole. -/
def limF : List (Nat × Nat × Nat) := [(4, 0, 51496)]

/-- `memcpy`'s return slot. -/
def limR : List (Nat × Nat × Nat) := [(4, 0, 8)]

theorem chk_entry : writesWithin wEntry.S0 [(0, 0, 48)] = true ∧
    edgeOk2 σ10 entry c10 4 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel

theorem chk_10 : writesWithin w10.S0 limF = true ∧ edgeOk2 [] c10 c2567 5 w10.S0 limF = true ∧
    writesWithin w10.S1 limF = true ∧ edgeOk2 σH c10 head 5 w10.S1 limF = true := by decide +kernel

theorem chk_head : writesWithin wHead.S0 limR = true ∧ wHead.S0.reg .rsp = some (.ptr 4 0) ∧
    wHead.S0.reg .rdi = some (.ptr 4 16400) ∧ wHead.S0.reg .rsi = some (.var 22) ∧
    wHead.S0.reg .rdx = some (.lit 35072) ∧
    callOk2 σ78 [] [] head c78 7 wHead.S0 limR [(4, 0, 8), (4, 16400, 51472)] [] = true := by
  decide +kernel

/-- The frame word `32 t` (code offset `664`). -/
def lim672 : List (Nat × Nat × Nat) := [(4, 672, 680)]

theorem chk_78 : writesWithin w78.S0 lim672 = true ∧ edgeOk2 σ82 c78 c82 7 w78.S0 lim672 = true := by
  decide +kernel

/-- The column loop's frame words: the block's bytes twice, `t + 1` (code offsets `56`, `344`, `320`). -/
def limC : List (Nat × Nat × Nat) := [(4, 64, 72), (4, 328, 336), (4, 352, 360)]

theorem chk_2481 : writesWithin w2481.S0 limC = true ∧ edgeOk2 σC0 c2481 c2514 7 w2481.S0 limC = true := by
  decide +kernel

/-- The head's copy's frame words and the return address. -/
def limH : List (Nat × Nat × Nat) := [(4, 0, 8), (4, 72, 80), (4, 360, 368)]

theorem chk_2514 : writesWithin w2514.S0 [] = true ∧ edgeOk2 [] c2514 c52 7 w2514.S0 [] = true ∧
    edgeOk2 σCn c2514 c2514 7 w2514.S0 [] = true ∧ writesWithin w2514.S1 limH = true ∧
    w2514.S1.reg .rsp = some (.ptr 4 0) ∧ w2514.S1.reg .rdi = some dstE ∧ w2514.S1.reg .rsi = some srcE ∧
    w2514.S1.reg .rdx = some headE ∧
    callOk2 σ2539 [] [] c2514 c2539 8 w2514.S1 limH limR [] = true := by decide +kernel

theorem chk_2539 : writesWithin w2539.S0 [] = true ∧ edgeOk2 σ2497a c2539 c2497 8 w2539.S0 [] = true ∧
    writesWithin w2539.S1 [] = true ∧ edgeOk2 σ2555 c2539 c2555 8 w2539.S1 [] = true := by decide +kernel

theorem chk_2566 : writesWithin w2566.S0 [] = true ∧ edgeOk2 σ2497b c2566 c2497 8 w2566.S0 [] = true := by
  decide +kernel

/-- The tail's offset: the middle's bytes or the head's. -/
def tailOffE : Sym := .bin .or .W64 (.var 50) (.var 46)

theorem chk_2497 : writesWithin w2497.S0 limR = true ∧ w2497.S0.reg .rsp = some (.ptr 4 0) ∧
    w2497.S0.reg .rdi = some (.bin .add .W64 tailOffE (.var 48)) ∧
    w2497.S0.reg .rsi = some (.bin .add .W64 tailOffE (.var 49)) ∧
    w2497.S0.reg .rdx = some (.bin .and .W32 (.var 47) (.lit 63)) ∧
    callOk2 [] [] [] c2497 c2507 8 w2497.S0 limR limR [] = true := by decide +kernel

theorem chk_2507 : writesWithin w2507.S0 [] = true ∧ edgeOk2 [] c2507 c52 7 w2507.S0 [] = true ∧
    edgeOk2 σCn c2507 c2514 7 w2507.S0 [] = true := by decide +kernel

theorem chk_52 : writesWithin w52.S0 limF = true ∧ edgeOk2 [] c52 c2567 5 w52.S0 limF = true ∧
    edgeOk2 σT c52 head 7 w52.S0 limF = true := by decide +kernel

theorem chk_2567 : exitOk 48 c2567.toCut w2567.S0 (.var 16) [] = true := by decide +kernel

end

end ProverAsm.Contract.Layout.FillJobKeccak
