module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0

/-!
# `DeepPass::in_place`'s closure: its cuts

The cut proof of the closure (`DeepDeepPassClosure0.code`, assembly lines 250735 to 251078) runs on these
cuts (`Cut2`), each a template at a directive (the code's directive `i` is the listing's line `i - 1`: the code
starts with the closure's label). The frame is region `0` (ghost `17`, `216` bytes): the `208` bytes below the
entry's RSP (six pushes, `sub $104`, and the `48` bytes `run_layers`' calls push) and the return address. In
the body RSP is its offset `56`, so the code's `o(%rsp)` is the region's offset `o + 56`; a call from the body
has its return address at offset `48`, `run_layers`' (after `sub $8` and five pushes) at `0`, its stack
arguments at `8` to `48`.

The frame's words (region offsets): `56` the cell's address, `64` a spill, `72` the task's words, `80` the
cell's `Vec`, `88` `a9`, `96` `a7`, `104` `a4`, `112` the table, `120` `a6`, `128` `a5`, `136` `a8`, `144` `e`,
`152` `hi`; the pushed RBX, R12, R13, R14, R15, RBP at `160` to `200`, the return address at `208`.

The regions from the head on (index, base ghost, bytes): `0` the frame; `1` the word at RDI (`5`, 8); `2`
`memset`'s GOT slot (`18`); `3` `e` (`20`, 16); `4` `clp` (`21`, 8); `5` the view (`22`, 24); `6` the captures
(`23`, 80); `7` the cell (`24`, 40); `8` `a0` (`25`); `9` the defer byte (`26`, 1, `a1 + 80`); `10` `a2` (`27`);
`11` to `14` `a4` to `a7` (`29` to `32`); `15` `a8`'s first word (`33`); `16` `log_task`'s byte (`34`, 1). With a
sink, `17` `a8`'s second word (`70`, 8, `a8 + 8`) and `18` the sink's `call` slot (`46`). A region's base ghost is fixed
from the prologue on.

A register or frame word holding an address the code loads again at each task is a ghost of its own with an
alias to its region (a template holds no load): `60` `clp`, `61` the captures, `62` `a7`, `63` `a9`, `64`
`a4`, `66` `a6`, `67` `a5`, `68` and `69` `a8`. The ghosts of values: `35` the task `t`, `36`
`__tls_get_addr`'s result, `37` the task's words' address, `38` their count, `39` the task's index in the
domain (`*a0 + t`), `41` the cell's `Vec`, `44` the sink's environment, `45` its vtable, `47` the task's
words (`*a2`), `48` the lines' length, `52` their buffer, `53` the lines needed (then the new length), `54`
the state byte, `55` the last new line's index, `56` the lines' words, `57` the last new line, `58` the
first new line's index, `65` the table, `50`, `51` the division's quotient and remainder.

The cuts (directive indices): after `__tls_get_addr` `16`, then `17` to `20`, one region step each; the task
loop's head `29` (`.L…_2`); the task's view `69` (`.L…_10`); the non-deferred task `194` (`.L…_11`), after its
`run_layers` `210`, its sink's call `215`, `216`, after it `222`; the loop's step `25` (`.L…_13`); the deferred
task: the state byte `223` (`.L…_16`), after `register` `229`, the borrow `99` (`.L…_19`), the reserve `233`
(`.L…_22`), after it `240`, the lines' zeroing `122` (`.L…_24`), after `memset` `139`, the last line `146`
(`.L…_26`), the length `152` (`.L…_27`), the call `157` (`.L…_28`), after `run_layers` `180`, the sink's call
`185`, `186`, after it `192`, the borrow's release `22` (`.L…_32`); the stop entries' calls `258`, `261`, `264`,
`267`. The exit (`.L…_14`) is no cut: the walks from the entry and from `25` reach the `ret`.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The jump table, `jumpTable code` written out. -/
def jt : List (Nat × Nat) :=
  [(10, 244), (20, 29), (28, 244), (34, 267), (40, 58), (47, 66), (56, 69), (65, 48), (77, 194), (96, 223),
    (98, 261), (106, 157), (115, 152), (121, 233), (129, 146), (159, 253), (184, 22), (192, 22), (214, 25),
    (222, 25), (225, 264), (231, 99), (232, 261), (243, 122)]

/-- The stop entries' blocks (`slice_index_fail`, `panic_already_borrowed`, `panic_access_error`,
`panic_const_div_by_zero`). -/
def stopCuts : List Nat := [258, 261, 264, 267]

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [16, 17, 18, 19, 20, 22, 25, 29, 69, 99, 122, 139, 146, 152, 157, 180, 185, 186, 192, 194, 210, 215, 216, 222,
    223, 229, 233, 240] ++
    stopCuts

/-- `-1`, as the code's literal. -/
def m1 : Nat := 18446744073709551615

/-- `SCRATCH`'s symbol (`Contract.scratchSym`). -/
def scratchLbl : Label :=
  "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL"

/-- `SCRATCH`'s `@DTPOFF`. -/
def dtpS : Sym := .label (scratchLbl ++ "@DTPOFF")

/-- The entry: the frame's `208` bytes and the return address (region 0), the word at RDI (region 1), `memset`'s
GOT slot. -/
def entry : Cut2 := Cut2.entryGot 208 [(5, 8)] ["memset"] 16

/-- The pushed registers and the return address, in the frame. -/
def savedWords : List Write :=
  [⟨0, 208, 8, .var 16⟩, ⟨0, 200, 8, .var 7⟩, ⟨0, 192, 8, .var 15⟩, ⟨0, 184, 8, .var 14⟩,
    ⟨0, 176, 8, .var 13⟩, ⟨0, 168, 8, .var 12⟩, ⟨0, 160, 8, .var 1⟩]

/-- `memset`'s GOT slot's word. -/
def gotWords1 : List Write := [⟨2, 0, 8, .label "memset"⟩]

/-- `memset`'s GOT slot's label. -/
def labs : List (Label × Nat) := [("memset@GOTPCREL", 2)]

/-- The regions of the entry. -/
def rs0 : List (Nat × Nat) := [(17, 216), (5, 8), (18, 8)]

/-- The regions from the head on. -/
def rsH : List (Nat × Nat) :=
  rs0 ++ [(20, 16), (21, 8), (22, 24), (23, 80), (24, 40), (25, 8), (26, 1), (27, 8), (29, 8), (30, 8),
    (31, 8), (32, 8), (33, 8), (34, 1)]

/-- And, with a sink, `a8`'s two words and the sink's `call` slot. -/
def rsS : List (Nat × Nat) := rsH ++ [(70, 8), (46, 8)]

/-- The read-only regions: all but the frame and the cell. -/
def roH : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- With a sink. -/
def roS : List Nat := roH ++ [17, 18]

/-- The addresses of the head's regions from `3`, as the ghost and as the load that reads them. -/
def aliasesH : List (Sym × Nat × Int) :=
  [(.var 20, 3, 0), (.var 21, 4, 0), (.var 22, 5, 0), (.var 23, 6, 0), (.var 24, 7, 0), (.var 41, 7, 8),
    (.var 25, 8, 0), (.var 26, 9, 0), (.var 27, 10, 0), (.var 29, 11, 0), (.var 30, 12, 0), (.var 31, 13, 0),
    (.var 32, 14, 0), (.var 33, 15, 0), (.var 34, 16, 0),
    (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0), (.load 3 8 8, 5, 0), (.load 4 0 8, 6, 0), (.load 6 0 8, 8, 0),
    (.load 6 8 8, 9, -80), (.load 6 16 8, 10, 0), (.load 6 32 8, 11, 0), (.load 6 40 8, 12, 0),
    (.load 6 48 8, 13, 0), (.load 6 56 8, 14, 0), (.load 6 64 8, 15, 0), (.load 6 72 8, 16, 0)]

/-- The registers' ghosts of a task from its captures: the captures (`61`) and `a7` (`62`). -/
def aliasesT : List (Sym × Nat × Int) := [(.var 61, 6, 0), (.var 62, 14, 0)]

/-- The frame's addresses of a deferred task: `a9`, `a4`, `a6`, `a5`, `a8`. -/
def aliasesD : List (Sym × Nat × Int) :=
  [(.var 62, 14, 0), (.var 63, 16, 0), (.var 64, 11, 0), (.var 66, 13, 0), (.var 67, 12, 0), (.var 68, 15, 0)]

/-- A sink's: `a8` (ghost `69`), `8` bytes below its second word (region `17`). -/
def aliasesA : List (Sym × Nat × Int) := [(.var 69, 17, -8)]

/-- And the vtable's `call` slot (region `18`, `vtable + 40`). -/
def aliasesS : List (Sym × Nat × Int) := aliasesA ++ [(.var 45, 18, -40)]

/-- The frame's words the task loop keeps: the cell, its `Vec` (ghost `41`, the cell's offset `8`), `e`, `hi`. -/
def loopWords : List Write :=
  [⟨0, 56, 8, .var 24⟩, ⟨0, 80, 8, .var 41⟩, ⟨0, 144, 8, .var 20⟩, ⟨0, 152, 8, .var 3⟩]

/-- The common fields of the cuts from the head on: the extra aliases `al` first. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := []) (ret : Nat := 0)
    (rs : List (Nat × Nat) := rsH) (al : List (Sym × Nat × Int) := []) (born : List Nat := [])
    (bounds : List (Sym × Nat) := []) (ro : List Nat := roH) (rsp : Nat := 56) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 rsp) :: regs
  words := savedWords ++ gotWords1 ++ loopWords ++ words
  aliases := al ++ aliasesH
  bounds := bounds
  dirty := [(0, 0, 208), (7, 0, 40)]
  labels := labs
  ro := ro
  born := born
  ret := ret

/-- The prologue's cuts after `__tls_get_addr`, each a step of the regions' chain from the word at RDI (`e`,
then `clp` and the view, then the captures and the cell, then the captures' targets): R15 `lo`; the frame's
`e` and `hi`. -/
def pro (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ro : List Nat) (words : List Write := []) :
    Cut2 where
  i := i
  rs := rs
  regs := [(.rsp, .ptr 0 56), (.r15, .var 4)] ++ regs
  words := savedWords ++ gotWords1 ++ [⟨0, 144, 8, .var 20⟩, ⟨0, 152, 8, .var 3⟩] ++ words
  aliases := aliasesH.filter fun a ↦ decide (a.2.1 < rs.length)
  dirty := [(0, 0, 208)]
  labels := labs
  ro := ro

/-- **After `__tls_get_addr`** (directive `16`): RAX its result. -/
def c16 : Cut2 := pro 16 rs0 [(.rax, .var 36)] [1, 2]

/-- Directive `17`: `e` a region, RCX the cell. -/
def c17 : Cut2 := pro 17 (rs0 ++ [(20, 16)]) [(.rax, .var 36), (.rcx, .var 24)] [1, 2, 3]

/-- Directive `18`: `clp` and the view regions; the cell at the frame's `56`. -/
def c18 : Cut2 :=
  pro 18 (rs0 ++ [(20, 16), (21, 8), (22, 24)]) [(.rax, .var 36)] [1, 2, 3, 4, 5] [⟨0, 56, 8, .var 24⟩]

/-- Directive `19`: the captures and the cell regions; RAX the cell's `Vec`. -/
def c19 : Cut2 :=
  pro 19 (rs0 ++ [(20, 16), (21, 8), (22, 24), (23, 80), (24, 40)]) [(.rax, .var 41)] [1, 2, 3, 4, 5, 6]
    [⟨0, 56, 8, .var 24⟩]

/-- Directive `20`: the captures' targets regions; the cell's `Vec` at the frame's `80`. -/
def c20 : Cut2 := pro 20 rsH [] roH [⟨0, 56, 8, .var 24⟩, ⟨0, 80, 8, .var 41⟩]

/-- **The task loop's head** (directive `29`): R15 the task. -/
def c29 : Cut2 := base 29 [(.r15, .var 35)]

/-- The task's registers: R13 its words' address, RBP their count, R15 the task. -/
def taskRegs : List (Reg64 × Sym) := [(.r13, .var 37), (.rbp, .var 38), (.r15, .var 35)]

/-- **The task's view** (directive `69`): RCX `clp` (ghost `60`). -/
def c69 : Cut2 := base 69 ((.rcx, .var 60) :: taskRegs) (al := [(.var 60, 4, 0)])

/-- The registers of a task from its captures: RBX the captures (non-deferred, ghost `61`) or the cell
(deferred), R12 `a7` (ghost `62`), R14 the task's index. -/
def capRegs (rbx : Sym) : List (Reg64 × Sym) := (.rbx, rbx) :: (.r12, .var 62) :: (.r14, .var 39) :: taskRegs

/-- **The non-deferred task** (directive `194`). -/
def c194 : Cut2 := base 194 (capRegs (.var 61)) (ret := 210) (al := aliasesT)

/-- **After the non-deferred `run_layers`** (directive `210`): RSP at `run_layers`' arguments. -/
def c210 : Cut2 := base 210 (capRegs (.var 61)) (rsp := 8) (al := aliasesT)

/-- With a sink, `a8`'s second word a region (`17`). -/
def rsA : List (Nat × Nat) := rsH ++ [(70, 8)]

/-- **The non-deferred sink** (directive `215`): RAX `a8` (ghost `69`), RDI the sink's environment. -/
def c215 : Cut2 :=
  base 215 ((.rax, .var 69) :: (.rdi, .var 44) :: capRegs (.var 61)) (rs := rsA) (ro := roH ++ [17])
    (al := aliasesA ++ aliasesT)

/-- **The non-deferred sink's call** (directive `216`): RAX the sink's vtable, its `call` slot a region (`18`). -/
def c216 : Cut2 :=
  base 216 ((.rax, .var 45) :: (.rdi, .var 44) :: capRegs (.var 61)) (ret := 222) (rs := rsS)
    (al := aliasesS ++ aliasesT) (ro := roS)

/-- **After the non-deferred sink's call** (directive `222`). -/
def c222 : Cut2 := base 222 (capRegs (.var 61)) (al := aliasesT)

/-- **The loop's step** (directive `25`, `.L…_13`): R15 the task done. -/
def c25 : Cut2 := base 25 [(.r15, .var 35)]

/-- The frame's words of a deferred task: the task's words, `a9`, `a4`, the table, `a6`, `a5`, `a8`. -/
def deferWords : List Write :=
  [⟨0, 72, 8, .var 47⟩, ⟨0, 88, 8, .var 63⟩, ⟨0, 104, 8, .var 64⟩, ⟨0, 112, 8, .var 65⟩,
    ⟨0, 120, 8, .var 66⟩, ⟨0, 128, 8, .var 67⟩, ⟨0, 136, 8, .var 68⟩]

/-- And `a7` at `96`, from the borrow on. -/
def borrowWords : List Write := deferWords ++ [⟨0, 96, 8, .var 62⟩]

/-- **The state byte not alive** (directive `223`, `.L…_16`): EAX the state byte, RBX the cell. -/
def c223 : Cut2 := base 223 ((.rax, .var 54) :: capRegs (.var 24)) deferWords 229 (al := aliasesD)

/-- **After `register`** (directive `229`): RBX the cell. -/
def c229 : Cut2 := base 229 (capRegs (.var 24)) deferWords (al := aliasesD)

/-- **The borrow** (directive `99`, `.L…_19`): RBX the cell. -/
def c99 : Cut2 := base 99 (capRegs (.var 24)) deferWords (al := aliasesD)

/-- The task's registers with its index. -/
def taskRegs4 : List (Reg64 × Sym) := (.r14, .var 39) :: taskRegs

/-- **The reserve** (directive `233`, `.L…_22`): RBX the old length, R12 the lines needed, RDX the lines to
add. -/
def c233 : Cut2 :=
  base 233 ([(.rbx, .var 48), (.r12, .var 53), (.rdx, .bin .sub .W64 (.var 53) (.var 48))] ++ taskRegs4)
    borrowWords 240 (al := aliasesD)

/-- **After `do_reserve_and_handle`** (directive `240`): RBX the old length, R12 the lines needed, the lines to
add at `64`. -/
def c240 : Cut2 :=
  base 240 ([(.rbx, .var 48), (.r12, .var 53)] ++ taskRegs4)
    (borrowWords ++ [⟨0, 64, 8, .bin .sub .W64 (.var 53) (.var 48)⟩]) (al := aliasesD)

/-- **The lines' zeroing** (directive `122`, `.L…_24`): RCX the old length (ghost `58`), RDX the lines to add. -/
def c122 : Cut2 :=
  base 122 ([(.rcx, .var 58), (.rdx, .bin .sub .W64 (.var 53) (.var 48)), (.rbx, .var 48), (.r12, .var 53)] ++
    taskRegs4) borrowWords 139 (al := aliasesD)

/-- **After `memset`** (directive `139`): RBX the lines to add, R12 the old length, the buffer at `64`. -/
def c139 : Cut2 :=
  base 139 ([(.rbx, .bin .sub .W64 (.var 53) (.var 48)), (.r12, .var 58)] ++ taskRegs4)
    (borrowWords ++ [⟨0, 64, 8, .var 52⟩]) (al := aliasesD)

/-- **The last new line's zeroing** (directive `146`, `.L…_26`): RDI the line (region `17`, born, `64` bytes,
32-aligned, ghost `57`), RCX its index. -/
def c146 : Cut2 :=
  base 146 ([(.rdi, .ptr 17 0), (.rcx, .var 55)] ++ taskRegs4) borrowWords (rs := rsH ++ [(57, 64)])
    (born := [17]) (bounds := [alignFactAt 17 0 32]) (al := aliasesD)

/-- **The lines' length** (directive `152`, `.L…_27`): R12 the new length. -/
def c152 : Cut2 := base 152 ((.r12, .var 53) :: taskRegs4) borrowWords (al := aliasesD)

/-- **The deferred `run_layers`' call** (directive `157`, `.L…_28`): R12 the lines' words (ghost `56`), RSI the
task's words. -/
def c157 : Cut2 :=
  base 157 ([(.r12, .var 56), (.rsi, .var 47)] ++ taskRegs4) borrowWords 180 (al := aliasesD)

/-- **After the deferred `run_layers`** (directive `180`): RBX the lines' buffer. -/
def c180 : Cut2 := base 180 ((.rbx, .var 52) :: taskRegs4) borrowWords (rsp := 8) (al := aliasesD)

/-- **The deferred sink** (directive `185`): RAX `a8`, RDI the sink's environment. -/
def c185 : Cut2 :=
  base 185 ([(.rax, .var 69), (.rdi, .var 44), (.rbx, .var 52)] ++ taskRegs4) borrowWords (rs := rsA)
    (ro := roH ++ [17]) (al := aliasesA ++ aliasesD)

/-- **The deferred sink's call** (directive `186`): RAX the sink's vtable. -/
def c186 : Cut2 :=
  base 186 ([(.rax, .var 45), (.rdi, .var 44), (.rbx, .var 52)] ++ taskRegs4) borrowWords 192 (rs := rsS)
    (al := aliasesS ++ aliasesD) (ro := roS)

/-- **After the deferred sink's call** (directive `192`). -/
def c192 : Cut2 := base 192 [(.r15, .var 35)]

/-- **The borrow's release** (directive `22`, `.L…_32`). -/
def c22 : Cut2 := base 22 [(.r15, .var 35)]

end

end ProverX64V3Clmul.Ntt.Deep
