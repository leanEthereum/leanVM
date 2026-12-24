module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0

/-!
# `DeepPass::in_place`'s closure: its cuts

The cut proof of the closure (`DeepDeepPassClosure0.code`, assembly lines 250735 to 251078) runs on these
cuts (`Cut2`), each a template at a directive. The frame is region `0` (ghost `17`, `216` bytes): the `208`
bytes below the entry's RSP (six pushes, `sub $104`, and the `48` bytes `run_layers`' calls push) and the return
address. In the body RSP is its offset `56`, so the code's `o(%rsp)` is the region's offset `o + 56`; a call from
the body has its return address at offset `48`, `run_layers`' (after `sub $8` and five pushes) at `0`, its stack
arguments at `8` to `48`.

The frame's words (region offsets): `56` the cell's address, `64` a spill, `72` the task's words, `80` the cell's
`Vec`, `88` `a9`, `96` `a7`, `104` `a4`, `112` the table, `120` `a6`, `128` `a5`, `136` `a8`, `144` `e`, `152`
`hi`; the pushed RBX, R12, R13, R14, R15, RBP at `160` to `200`, the return address at `208`.

The regions from the head on (index, base ghost, bytes): `0` the frame; `1` the word at RDI (`5`, 8); `2`
`memset`'s GOT slot (`18`); `3` `e` (`20`, 16); `4` `clp` (`21`, 8); `5` the view (`22`, 24); `6` the captures
(`23`, 80); `7` the cell (`24`, 40); `8` `a0` (`25`); `9` the defer byte (`26`, 1, `a1 + 80`); `10` `a2` (`27`);
`11` to `14` `a4` to `a7` (`29` to `32`); `15` `a8`'s first word (`33`); `16` `log_task`'s byte (`34`, 1). With a
sink, `17` `a8`'s two words (`33`, 16) and `18` the sink's `call` slot (`46`).

The ghosts of values: `35` the task `t`, `36` `__tls_get_addr`'s result, `37` the task's words' address,
`38` their count, `39` the task's index in the domain (`*a0 + t`), `28` the table's address, `47` the task's
words (`*a2`), `48` the lines' length, `49` the lines' capacity, `52` the lines' buffer, `53` the lines needed,
`45` the sink's vtable, `50`, `51` the division's quotient and remainder.

The cuts (directive indices): the entry `0`; after `__tls_get_addr` `16`; the task loop's head `29`
(`.L…_2`); the task's view `69` (`.L…_10`); the non-deferred task `194` (`.L…_11`), after its `run_layers`
`210`, its sink's call `215`, after it `222`; the loop's step `25` (`.L…_13`); the deferred task: the borrow `99`
(`.L…_19`), the state byte `223` (`.L…_16`), after `register` `229`, the reserve `233` (`.L…_22`), after it
`240`, the lines' zeroing `122` (`.L…_24`), after `memset` `139`, the last line `146` (`.L…_26`), the length
`152` (`.L…_27`), the call `157` (`.L…_28`), after `run_layers` `180`, the sink's call `185`, after it `192`,
the borrow's release `22` (`.L…_32`); the exit `244` (`.L…_14`); the stop entries' calls `253`, `261`, `264`,
`267`.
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
def stopCuts : List Nat := [253, 261, 264, 267]

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [16, 17, 18, 19, 22, 25, 29, 69, 99, 122, 139, 146, 152, 157, 180, 185, 186, 192, 194, 210, 215, 216, 222, 223, 229,
    233, 240, 244] ++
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
def rsS : List (Nat × Nat) := rsH ++ [(33, 16), (46, 8)]

/-- The read-only regions: all but the frame and the cell. -/
def roH : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- With a sink. -/
def roS : List Nat := roH ++ [17, 18]

/-- The addresses of the head's regions from `3`, as the ghost and as the load that reads them. -/
def aliasesH : List (Sym × Nat × Int) :=
  [(.var 20, 3, 0), (.var 21, 4, 0), (.var 22, 5, 0), (.var 23, 6, 0), (.var 24, 7, 0), (.var 41, 7, 8),
    (.var 25, 8, 0), (.var 26, 9, -80), (.var 27, 10, 0), (.var 29, 11, 0), (.var 30, 12, 0), (.var 31, 13, 0),
    (.var 32, 14, 0),
    (.var 33, 15, 0), (.var 34, 16, 0),
    (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0), (.load 3 8 8, 5, 0), (.load 4 0 8, 6, 0), (.load 6 0 8, 8, 0),
    (.load 6 8 8, 9, -80), (.load 6 16 8, 10, 0), (.load 6 32 8, 11, 0), (.load 6 40 8, 12, 0),
    (.load 6 48 8, 13, 0), (.load 6 56 8, 14, 0), (.load 6 64 8, 15, 0), (.load 6 72 8, 16, 0)]

/-- And the sink's: `a8`'s two words, the vtable's `call` slot (`vtable + 40`). -/
def aliasesS : List (Sym × Nat × Int) :=
  aliasesH ++ [(.var 45, 18, -40), (.load 17 8 8, 18, -40)]

/-- The frame's words the task loop keeps: the cell, its `Vec` (ghost `41`, the cell's offset `8`), `e`, `hi`. -/
def loopWords : List Write :=
  [⟨0, 56, 8, .var 24⟩, ⟨0, 80, 8, .var 41⟩, ⟨0, 144, 8, .var 20⟩, ⟨0, 152, 8, .var 3⟩]

/-- The common fields of the cuts from the head on. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := []) (ret : Nat := 0)
    (rs : List (Nat × Nat) := rsH) (aliases : List (Sym × Nat × Int) := aliasesH) (born : List Nat := [])
    (bounds : List (Sym × Nat) := []) (ro : List Nat := roH) (rsp : Nat := 56) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 rsp) :: regs
  words := savedWords ++ gotWords1 ++ loopWords ++ words
  aliases := aliases
  bounds := bounds
  dirty := [(0, 0, 208), (7, 0, 40)]
  labels := labs
  ro := ro
  born := born
  ret := ret

/-- The prologue's cuts after `__tls_get_addr`, each a step of the regions' chain from the word at RDI (`e`,
then `clp`, the view and the cell, then the captures, then their targets): RAX `__tls_get_addr`'s result, R15
`lo`; the frame's `e` and `hi`. -/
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

/-- **After `__tls_get_addr`** (directive `16`): `e` a region. -/
def c16 : Cut2 := pro 16 (rs0 ++ [(20, 16)]) [(.rax, .var 36)] [1, 2, 3]

/-- Directive `17`: `clp` and the view regions, RCX the cell. -/
def c17 : Cut2 :=
  pro 17 (rs0 ++ [(20, 16), (21, 8), (22, 24)]) [(.rax, .var 36), (.rcx, .var 24)] [1, 2, 3, 4, 5]

/-- Directive `18`: the captures and the cell regions; the cell at the frame's `56`. -/
def c18 : Cut2 :=
  pro 18 (rs0 ++ [(20, 16), (21, 8), (22, 24), (23, 80), (24, 40)]) [(.rax, .var 36)] [1, 2, 3, 4, 5, 6]
    [⟨0, 56, 8, .var 24⟩]

/-- Directive `19`: the captures' targets regions; RAX the cell's `Vec`. -/
def c19 : Cut2 :=
  pro 19 rsH [(.rax, .var 41)] roH [⟨0, 56, 8, .var 24⟩]

/-- **The task loop's head** (directive `29`): R15 the task. -/
def c29 : Cut2 := base 29 [(.r15, .var 35)]

/-- The task's registers: R13 its words' address, RBP their count, R15 the task. -/
def taskRegs : List (Reg64 × Sym) := [(.r13, .var 37), (.rbp, .var 38), (.r15, .var 35)]

/-- **The task's view** (directive `69`): RCX `clp`. -/
def c69 : Cut2 := base 69 ((.rcx, .ptr 4 0) :: taskRegs)

/-- The registers of a task from its captures: RBX the captures (non-deferred) or the cell (deferred), R12 `a7`,
R14 the task's index. -/
def capRegs (rbx : Sym) : List (Reg64 × Sym) := (.rbx, rbx) :: (.r12, .ptr 14 0) :: (.r14, .var 39) :: taskRegs

/-- **The non-deferred task** (directive `194`): RBX the captures. -/
def c194 : Cut2 := base 194 (capRegs (.ptr 6 0)) (ret := 210)

/-- **After the non-deferred `run_layers`** (directive `210`): RSP at `run_layers`' arguments. -/
def c210 : Cut2 := base 210 (capRegs (.ptr 6 0)) (rsp := 8)

/-- With a sink, `a8`'s two words a region (`17`). -/
def rsA : List (Nat × Nat) := rsH ++ [(33, 16)]

/-- **The non-deferred sink** (directive `215`): RAX `a8`'s words, RDI the sink's environment. -/
def c215 : Cut2 :=
  base 215 ((.rax, .ptr 17 0) :: (.rdi, .var 44) :: capRegs (.ptr 6 0)) (rs := rsA) (ro := roH ++ [17])

/-- **The non-deferred sink's call** (directive `216`): RAX the sink's vtable, its `call` slot a region (`18`). -/
def c216 : Cut2 :=
  base 216 ((.rax, .var 45) :: (.rdi, .var 44) :: capRegs (.ptr 6 0)) (ret := 222) (rs := rsS)
    (aliases := aliasesS) (ro := roS)

/-- **After the non-deferred sink's call** (directive `222`). -/
def c222 : Cut2 := base 222 (capRegs (.ptr 6 0))

/-- **The loop's step** (directive `25`, `.L…_13`): R15 the task done. -/
def c25 : Cut2 := base 25 [(.r15, .var 35)]

/-- The frame's words of a deferred task: the task's words, `a9`, `a4`, the table, `a6`, `a5`, `a8`. -/
def deferWords : List Write :=
  [⟨0, 72, 8, .var 47⟩, ⟨0, 88, 8, .ptr 16 0⟩, ⟨0, 104, 8, .ptr 11 0⟩, ⟨0, 112, 8, .var 28⟩,
    ⟨0, 120, 8, .ptr 13 0⟩, ⟨0, 128, 8, .ptr 12 0⟩, ⟨0, 136, 8, .ptr 15 0⟩]

/-- And `a7` at `96`, from the borrow on. -/
def borrowWords : List Write := deferWords ++ [⟨0, 96, 8, .ptr 14 0⟩]

/-- **The state byte not alive** (directive `223`, `.L…_16`): EAX the state byte, RBX the cell. -/
def c223 : Cut2 := base 223 ((.rax, .var 54) :: capRegs (.ptr 7 0)) deferWords 229

/-- **After `register`** (directive `229`): RBX the cell. -/
def c229 : Cut2 := base 229 (capRegs (.ptr 7 0)) deferWords

/-- **The borrow** (directive `99`, `.L…_19`): RBX the cell. -/
def c99 : Cut2 := base 99 (capRegs (.ptr 7 0)) deferWords

/-- The registers of the lines' growth: RBX the old length, R12 the lines needed, RDX the lines to add. -/
def growRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 48), (.r12, .var 53), (.rdx, .bin .sub .W64 (.var 53) (.var 48)), (.r14, .var 39)] ++ taskRegs

/-- **The reserve** (directive `233`, `.L…_22`). -/
def c233 : Cut2 := base 233 growRegs borrowWords 240

/-- **After `do_reserve_and_handle`** (directive `240`): RBX the old length, R12 the lines needed. -/
def c240 : Cut2 := base 240 [(.rbx, .var 48), (.r12, .var 53), (.r14, .var 39), (.r13, .var 37), (.rbp, .var 38),
  (.r15, .var 35)] (borrowWords ++ [⟨0, 64, 8, .bin .sub .W64 (.var 53) (.var 48)⟩])

/-- **The lines' zeroing** (directive `122`, `.L…_24`): RCX the old length (ghost `58`), RDX the lines to add. -/
def c122 : Cut2 :=
  base 122 [(.rcx, .var 58), (.rdx, .bin .sub .W64 (.var 53) (.var 48)), (.rbx, .var 48), (.r12, .var 53),
    (.r14, .var 39), (.r13, .var 37), (.rbp, .var 38), (.r15, .var 35)] borrowWords 139

/-- **After `memset`** (directive `139`): RBX the lines to add, R12 the old length, the buffer at `64`. -/
def c139 : Cut2 :=
  base 139 [(.rbx, .bin .sub .W64 (.var 53) (.var 48)), (.r12, .var 48), (.r14, .var 39), (.r13, .var 37),
    (.rbp, .var 38), (.r15, .var 35)] (borrowWords ++ [⟨0, 64, 8, .var 52⟩])

/-- **The last new line's zeroing** (directive `146`, `.L…_26`): RDI the line (region `17`, born, `64` bytes,
32-aligned, ghost `57`), RCX its index. -/
def c146 : Cut2 :=
  base 146 [(.rdi, .ptr 17 0), (.rcx, .var 55), (.r14, .var 39), (.r13, .var 37), (.rbp, .var 38),
    (.r15, .var 35)] borrowWords (rs := rsH ++ [(57, 64)]) (born := [17]) (bounds := [alignFactAt 17 0 32])

/-- **The lines' length** (directive `152`, `.L…_27`): R12 the new length. -/
def c152 : Cut2 :=
  base 152 [(.r12, .var 53), (.r14, .var 39), (.r13, .var 37), (.rbp, .var 38), (.r15, .var 35)] borrowWords

/-- **The deferred `run_layers`' call** (directive `157`, `.L…_28`): R12 the lines' words (ghost `56`), RSI the
task's words. -/
def c157 : Cut2 :=
  base 157 [(.r12, .var 56), (.rsi, .var 47), (.r14, .var 39), (.r13, .var 37),
    (.rbp, .var 38), (.r15, .var 35)] borrowWords 180

/-- **After the deferred `run_layers`** (directive `180`): RBX the lines' buffer. -/
def c180 : Cut2 :=
  base 180 [(.rbx, .var 52), (.r14, .var 39), (.r13, .var 37), (.rbp, .var 38), (.r15, .var 35)] borrowWords
    (rsp := 8)

/-- **The deferred sink** (directive `185`): RAX `a8`'s words, RDI the sink's environment. -/
def c185 : Cut2 :=
  base 185 [(.rax, .ptr 17 0), (.rdi, .var 44), (.rbx, .var 52), (.r14, .var 39), (.r13, .var 37),
    (.rbp, .var 38), (.r15, .var 35)] borrowWords (rs := rsA) (ro := roH ++ [17])

/-- **The deferred sink's call** (directive `186`): RAX the sink's vtable. -/
def c186 : Cut2 :=
  base 186 [(.rax, .var 45), (.rdi, .var 44), (.rbx, .var 52), (.r14, .var 39), (.r13, .var 37),
    (.rbp, .var 38), (.r15, .var 35)] borrowWords 192 (rs := rsS) (aliases := aliasesS) (ro := roS)

/-- **After the deferred sink's call** (directive `192`). -/
def c192 : Cut2 := base 192 [(.r15, .var 35)] borrowWords

/-- **The borrow's release** (directive `22`, `.L…_32`). -/
def c22 : Cut2 := base 22 [(.r15, .var 35)] borrowWords

/-- **The exit** (directive `244`, `.L…_14`). -/
def c244 : Cut2 := base 244 []

end

end ProverX64V3Clmul.Ntt.Deep
