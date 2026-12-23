module

public import ProverX64V3Clmul.Ntt.HandOver.Rows
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Div

/-!
# `hand_over`'s task loop: its walks, for any copy of it

A copy of the loop (`HoSite`) in some code: from the head, the view's chunk (`0` a panic,
`panic_const_div_by_zero`), the view's count of chunks by a `div`, 64- or 32-bit, which the executor
does not follow (`step_div`, the quotient and the remainder the environment's variables `0` and
`1`); the task's chunk, or an empty one past the count; the sink's call through its vtable; after
it, the next task's head or, after the claim's last, the loop's exit.

The frame is region `0` (`fsz` bytes): the sink's call's return address at `0`, RSP at `8` at the
head. At the head the read-only regions are the environment's two words (`1`, register `eR`), the
view (`2`), the word holding the sink's captures' address (`3`), the captures (`4`), `first_row`
(`5`), `log_rows` (`6`) and the sink's vtable's `call` slot (`7`), each the load that reads its
address (`aliases`).

`HoCode` holds a copy's walks with their checks (`callOk`, `divOk`, `retOk`, `panicOk`,
`headOk`), which its instance decides.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The head's regions from `2`, each the load that reads its address. -/
def aliases : List (Sym × Nat × Int) :=
  [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0), (.load 4 16 8, 5, 0),
    (.load 4 24 8, 6, 0), (.load 4 8 8, 7, -40)]

namespace HoSite

variable (L : HoSite)

/-- At the head: the frame (RSP at its offset `8`), `eR` the environment's words. -/
def headS : SState :=
  initRo [1, 2, 3, 4, 5, 6, 7] [L.fsz, 16, 24, 8, 32, 8, 1, 8] [(.rsp, .ptr 0 8), (L.eR, .ptr 1 0)] [] []
    aliases

/-- After the sink's call, and at the panic's site: the frame, RSP at its offset `8`. -/
def retS : SState := init [L.fsz] [(.rsp, .ptr 0 8)]

/-- The first row of the sink's call: `first_row + (t << log_rows)`. -/
def rsiS : Sym :=
  .bin .add .W64 (.load 5 0 8) (.bin .shl .W64 (.reg L.cR) (.un (.zext .W8) .W32 (.load 6 0 1)))

/-- The rows' address: the window's words plus `8 · chunk · t`. -/
def rdxS : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg L.cR)) (.lit 3))

/-- The rows' count: the chunk, or the window's words left. -/
def rcxS : Sym :=
  .ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg L.cR)))
    (.load 2 8 8)).not (.load 2 8 8) (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg L.cR)))

end HoSite

/-- The count of chunks, `⌈len / chunk⌉` from the division's quotient and remainder. -/
def nS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk `0`. -/
def zeroC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 8 8) (.load 2 8 8)) (.lit 0)

/-- The 32-bit division: the window's words and the chunk below `2^32`. -/
def smallC : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 2 16 8) (.load 2 8 8)) (.lit 32)) (.lit 0)

namespace HoSite

variable (L : HoSite)

/-- The task is one of the chunks. -/
def inC : SBool := .cmp .ult .W64 (.reg L.cR) nS

/-- A leaf's conditions say the task is one of the chunks (a `jb` taken, or a `jae` not). -/
def inLeaf (cs : List (SBool × Bool)) : Bool :=
  cs == [(L.inC, true)] || cs == [(L.inC.not, false)]

/-- A leaf's conditions say the task is past the chunks. -/
def outLeaf (cs : List (SBool × Bool)) : Bool :=
  cs == [(L.inC, false)] || cs == [(L.inC.not, true)]

/-- The task's register at the sink's call. -/
def cCall : Sym := bif L.inc then .bin .add .W64 (.reg L.cR) (.lit 1) else .reg L.cR

/-- The task's register after the call, against the one at the call: the next task. -/
def cAfter : Sym := bif L.inc then .reg L.cR else .bin .add .W64 (.reg L.cR) (.lit 1)

/-- The claim's last task done. -/
def lastC : SBool := .cmp .eq .W64 (.reg L.bR) L.cAfter

/-- **The sink's call**: RDI its environment, RSI the first row, RDX the rows, RCX their count, RSP
the frame's base with the return address there, RBP, R12, R13 kept, `bR` kept, `eR` the
environment's words, `cR` the task's (`cCall`). -/
def callOk (S : SState) : Bool :=
  S.reg .rdi == some (.load 4 0 8) && S.reg .rsi == some L.rsiS && S.reg .rdx == some L.rdxS &&
    S.reg .rcx == some L.rcxS && S.reg .rsp == some (.ptr 0 0) && S.reg .rbp == some (.reg .rbp) &&
    S.reg .r12 == some (.reg .r12) && S.reg .r13 == some (.reg .r13) && S.reg L.bR == some (.reg L.bR) &&
    S.reg L.eR == some (.ptr 1 0) && S.reg L.cR == some L.cCall && S.mem == [⟨0, 0, 8, .retAddr⟩]

/-- **A division's walk's leaves**: each the sink's call through the vtable's slot, returning to
`ret`; with the task one of the chunks, `callOk`. -/
def divOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.stop == .callAt (.load 7 0 8) L.ret &&
    ((L.inLeaf lf.conds && L.callOk lf.S) || L.outLeaf lf.conds)

/-- **The walk after the sink's call**: no write, RSP the frame's `8`, the registers kept but `cR`
(`cAfter`); to the exit after the claim's last task, else to the head. -/
def retOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbp, .r12, .r13, L.bR, L.eR].all (fun r ↦ lf.S.reg r == some (.reg r)) &&
    lf.S.reg L.cR == some L.cAfter &&
    (((lf.conds == [(L.lastC, true)] || lf.conds == [(L.lastC.not, false)]) && lf.stop == .at L.exit) ||
      ((lf.conds == [(L.lastC, false)] || lf.conds == [(L.lastC.not, true)]) && lf.stop == .at L.head))

/-- **The panic's walk**: to a stop entry's call, returning to `panicRet`. -/
def panicOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ match lf.stop with
    | .call l i => decide (l ∈ ProverAsm.Runtime.stopEntries) && i == L.panicRet
    | _ => false

end HoSite

/-- **The head's leaves**: to the panic, RSP the frame's `8`; before the 32-bit division RAX the
window's words' low half; before the 64-bit one RAX the window's words; R8 the chunk, RDX `0`. -/
def headOk (sP s32 s64 : SState) : Bool :=
  sP.reg .rsp == some (.ptr 0 8) &&
    s32.reg .rax == some (.un .trunc .W32 (.load 2 16 8)) && s32.reg .r8 == some (.load 2 8 8) &&
    s32.reg .rdx == some (.lit 0) &&
    s64.reg .rax == some (.load 2 16 8) && s64.reg .r8 == some (.load 2 8 8) && s64.reg .rdx == some (.lit 0)

section
variable [Kraken.Labels]

/-- **A copy's walks** in `code`, with their checks: the head (to the panic, or to a division), the
divisions' directives and the walks after them, the walk after the sink's call, the panic's. -/
structure HoCode (code : List Directive) (L : HoSite) where
  jt : List (Nat × Nat)
  cuts : List Nat
  sP : SState
  s32 : SState
  s64 : SState
  wH : run code jt cuts L.head L.headS = some
    [⟨[(zeroC, true)], sP, .at L.panic⟩, ⟨[(smallC, true), (zeroC, false)], s32, .stuck L.d32⟩,
     ⟨[(smallC, false), (zeroC, false)], s64, .stuck L.d64⟩]
  okH : headOk sP s32 s64 = true
  c64 : code[L.d64]? = some (divDir .W64 .r8)
  c32 : code[L.d32]? = some (divDir .W32 .r8)
  lv64 : List Leaf
  w64 : run code jt cuts (L.d64 + 1) (afterDiv 0 1 s64) = some lv64
  ok64 : L.divOk lv64 = true
  lv32 : List Leaf
  w32 : run code jt cuts (L.d32 + 1) (afterDiv 0 1 s32) = some lv32
  ok32 : L.divOk lv32 = true
  lvR : List Leaf
  wR : run code jt cuts L.ret L.retS = some lvR
  okR : L.retOk lvR = true
  lvP : List Leaf
  wP : run code jt cuts L.panic L.retS = some lvP
  okP : L.panicOk lvP = true
  okS : ([L.cR, L.bR, L.eR].all fun r ↦ calleeSaved r) = true

end

end

end ProverX64V3Clmul.Ntt.HandOver
