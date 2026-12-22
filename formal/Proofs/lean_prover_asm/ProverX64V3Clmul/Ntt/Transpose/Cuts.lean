module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Closure0

/-!
# `transpose_lane_major`'s task closure: its cuts

The cut proof of the closure (`TransposeLaneMajorClosure0Closure0.code`) runs on these cuts
(`Cut2`), each a template at a directive. The frame is region `0` (ghost `17`, 184 bytes): the 176
bytes below the entry's RSP and the return address; in the body RSP is its offset `8`, so the
code's `o(%rsp)` is the region's offset `o + 8`, and a call's return address is at its offset `0`.
The regions, each with its base ghost:

- `1`, the word at RDI (`5`), which holds the closure's address;
- `2`, `3`, the GOT slots of `memcpy` and `memset` (`18`, `19`);
- `4`, the closure (`20`, 16 bytes): the captures' word's address and the view's;
- `5`, the captures' word (`21`); `6`, the view (`22`, 24 bytes): the output's address, the chunk,
  the output's length; `7`, the captures (`23`, 56 bytes);
- `8`, `SCRATCH`'s cell (`29`, 40 bytes): the borrow flag, the lines' capacity, buffer and length,
  the state byte;
- `9` to `13`, from `.L…_13` on: `tile_rows`, `row_words`, `pad`, `rows` (`24` to `27`, a word
  each) and `stream` (`28`, a byte);
- from `14` on, born: a line, a word of the lines or of the message, the stream copy's 64 bytes.

The ghosts of values: `30` the tile `t`, `31` the output's address, `32` the chunk, `33` the
output's length, `34` the message's address, `35` its length, `36` to `40` the five values,
`41` the cell's `Vec`, `42` `__tls_get_addr`'s result, `43` the tile's length (words), `44` the tile's address in the
output, `47` the lane, `48`, `49`, `52`, `53` the lane loop's pointers and counters, `54` the
lines' buffer, `57`, `59` the inner loops' counters, `60` to `66` the stream copy's, `69`, `70`,
`72`, `73` the lines' growth's.

The cuts (directive indices): the entry `0`; after `__tls_get_addr` `15`, then `16` and `17`, each
a step of the regions' chain from RDI (the closure, its words, the captures); the task loop's head
`38` (`.L…_4`); `.L…_13` `98`, which borrows the scratch; after `register` `365`; after
`do_reserve_and_handle` `379`; the lines' growth `117` (`.L…_16`); after `memset` `132`; the last
new line's zeroing `138` (`.L…_18`); the lane loop's head `192` (`.L…_26`), its inner loops `210`
(`.L…_31`, a padding lane's zeros) and `240` (`.L…_36`, a message lane's words); the copy out `306`
(`.L…_47`), by one `memcpy` `23` (`.L…_2`); the stream copy after its first `memcpy` `322`, its
loop `334` (`.L…_50`), after its last `memcpy` `354`; the tile's end `30` (`.L…_3`). The lane loop
without `tile_rows` (`255`, `.L…_38`) is a cut no run reaches. Each walk's calls return to one
directive (`Cut.ret`); the calls of stop entries are cuts of their own (`stopCuts`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The calls of stop entries (`slice_index_fail`, `panic_already_borrowed`, `panic_access_error`,
`panic_const_div_by_zero`). -/
def stopCuts : List Nat := [411, 420, 423, 426]

/-- The cuts the walks stop at. -/
def cuts : List Nat :=
  [15, 16, 17, 23, 30, 38, 98, 117, 132, 138, 192, 210, 240, 255, 306, 322, 334, 354, 365, 379] ++
    stopCuts

/-- `-1` and `-8`, as the code's literals. -/
def m1 : Nat := 18446744073709551615
def m8 : Nat := 18446744073709551608

/-- The entry: the pushes' 48 bytes, the 120 bytes below them and the return address (region 0),
the word at RDI (region 1), the GOT slots of `memcpy` and `memset`. -/
def entry : Cut2 := Cut2.entryGot 176 [(5, 8)] ["memcpy", "memset"] 15

/-- The pushed registers and the return address, in the frame. -/
def savedWords : List Write :=
  [⟨0, 176, 8, .var 16⟩, ⟨0, 168, 8, .var 7⟩, ⟨0, 160, 8, .var 15⟩, ⟨0, 152, 8, .var 14⟩,
    ⟨0, 144, 8, .var 13⟩, ⟨0, 136, 8, .var 12⟩, ⟨0, 128, 8, .var 1⟩]

/-- The GOT slots' words. -/
def gotWords2 : List Write := [⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .label "memset"⟩]

/-- The GOT slots' labels. -/
def labs : List (Label × Nat) := [("memcpy@GOTPCREL", 2), ("memset@GOTPCREL", 3)]

/-- The regions of the entry. -/
def rs0 : List (Nat × Nat) := [(17, 184), (5, 8), (18, 8), (19, 8)]

/-- The regions of the task loop's head: and the closure, its words, the captures, the cell. -/
def rsH : List (Nat × Nat) := rs0 ++ [(20, 16), (21, 8), (22, 24), (23, 56), (29, 40)]

/-- The regions from `.L…_13` on: and the five values. -/
def rsV : List (Nat × Nat) := rsH ++ [(24, 8), (25, 8), (26, 8), (27, 8), (28, 1)]

/-- The read-only regions: all but the frame and the cell. -/
def roV : List Nat := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]

/-- The addresses of the head's regions from `4`, each its region's base, as the ghost and as the
load that reads it. -/
def aliasesH : List (Sym × Nat × Int) :=
  [(.var 20, 4, 0), (.var 21, 5, 0), (.var 22, 6, 0), (.var 23, 7, 0), (.var 29, 8, 0), (.var 41, 8, 8),
    (.load 4 0 8, 5, 0), (.load 4 8 8, 6, 0), (.load 5 0 8, 7, 0)]

/-- And the values'. -/
def aliasesV : List (Sym × Nat × Int) :=
  aliasesH ++ [(.var 24, 9, 0), (.var 25, 10, 0), (.var 26, 11, 0), (.var 27, 12, 0), (.var 28, 13, 0),
    (.load 7 0 8, 9, 0), (.load 7 8 8, 10, 0), (.load 7 16 8, 11, 0), (.load 7 40 8, 12, 0),
    (.load 7 48 8, 13, 0)]

/-- The frame's words the task loop keeps (region offsets: the code's plus 8): the cell, the
cell's `Vec` (ghost `41`, the cell's offset 8), the closure, `hi`. -/
def loopWords : List Write :=
  [⟨0, 8, 8, .var 29⟩, ⟨0, 48, 8, .var 41⟩, ⟨0, 80, 8, .var 20⟩, ⟨0, 88, 8, .var 3⟩]

/-- The common fields of the cuts from `.L…_13` on. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0)
    (rs : List (Nat × Nat) := rsV) (aliases : List (Sym × Nat × Int) := []) (born : List Nat := [])
    (bounds : List (Sym × Nat) := []) (ro : List Nat := roV) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := savedWords ++ gotWords2 ++ loopWords ++ words
  aliases := (if rs.length ≤ 9 then aliasesH else aliasesV) ++ aliases
  bounds := bounds
  dirty := [(0, 0, 176), (8, 0, 40)]
  labels := labs
  ro := ro
  born := born
  ret := ret

/-- The prologue's cuts after `__tls_get_addr`: the frame's `hi`, R14 `lo`, R15 the closure's
address. -/
def pro (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym))
    (aliases : List (Sym × Nat × Int)) (ro : List Nat) : Cut2 where
  i := i
  rs := rs
  regs := [(.rsp, .ptr 0 8), (.r14, .var 4), (.r15, .var 20)] ++ regs
  words := savedWords ++ gotWords2 ++ [⟨0, 88, 8, .var 3⟩]
  aliases := aliases
  dirty := [(0, 0, 176)]
  labels := labs
  ro := ro

/-- **After `__tls_get_addr`** (directive `15`): RAX its result. -/
def c15 : Cut2 := pro 15 rs0 [(.rax, .var 42)] [] [1, 2, 3]

/-- Directive `16`: the closure a region, RBX the cell. -/
def c16 : Cut2 := pro 16 (rs0 ++ [(20, 16)]) [(.rax, .var 42), (.rbx, .var 29)] [(.var 20, 4, 0)] [1, 2, 3, 4]

/-- Directive `17`: the closure's words regions, RAX the cell's `Vec`. -/
def c17 : Cut2 :=
  pro 17 (rs0 ++ [(20, 16), (21, 8), (22, 24)]) [(.rax, .var 41), (.rbx, .var 29)]
    [(.var 20, 4, 0), (.var 21, 5, 0), (.var 22, 6, 0), (.load 4 0 8, 5, 0), (.load 4 8 8, 6, 0)]
    [1, 2, 3, 4, 5, 6]

/-- **The task loop's head** (directive `38`): RAX the tile, R15 the closure, RBX the cell. -/
def head : Cut2 where
  i := 38
  rs := rsH
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.r15, .var 20), (.rbx, .var 29)]
  words := savedWords ++ gotWords2 ++ loopWords
  aliases := aliasesH
  dirty := [(0, 0, 176), (8, 0, 40)]
  labels := labs
  ro := [1, 2, 3, 4, 5, 6, 7]
  ret := 365

/-- The frame's words from `.L…_13` on: `pad`'s address, the message's address and length,
`rows`' address, the tile's address in the output, the tile. -/
def words98 : List Write :=
  [⟨0, 72, 8, .var 26⟩, ⟨0, 112, 8, .var 34⟩, ⟨0, 32, 8, .var 35⟩, ⟨0, 64, 8, .var 27⟩,
    ⟨0, 24, 8, .var 44⟩, ⟨0, 40, 8, .var 30⟩]

/-- **`.L…_13`** (directive `98`): RBX the cell, RCX `stream`'s address, RDX `row_words`', R14
`tile_rows`', R15 the tile's length. -/
def c98 : Cut2 :=
  base 98 [(.rbx, .var 29), (.rcx, .var 28), (.rdx, .var 25), (.r14, .var 24), (.r15, .var 43)] words98 379

/-- **After `register`** (directive `365`): the registers `register`'s call kept; the values not
yet regions (a call adds none). -/
def c365 : Cut2 :=
  base 365 [(.rbx, .var 29), (.r13, .var 25), (.r12, .var 24), (.r14, .var 28), (.r15, .var 43)] words98
    (rs := rsH) (ro := [1, 2, 3, 4, 5, 6, 7])

/-- The frame's words of the lines' growth: and `stream`'s and `row_words`' addresses. -/
def words138 : List Write := words98 ++ [⟨0, 96, 8, .var 28⟩, ⟨0, 16, 8, .var 25⟩]

/-- The lines the tile needs, `⌈len / 8⌉`. -/
def needS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 43) (.lit 7)) (.lit 3)

/-- **After `do_reserve_and_handle`** (directive `379`): RBP the lines the tile needs, RBX the old
length, R13 the lines to add. -/
def c379 : Cut2 :=
  base 379 [(.rbp, needS), (.rbx, .var 69), (.r13, .var 70), (.r15, .var 43), (.r14, .var 24)] words138

/-- **The lines' growth** (directive `117`, `.L…_16`): R12 the first line to zero. -/
def c117 : Cut2 :=
  base 117 [(.rbp, needS), (.rbx, .var 69), (.r12, .var 73), (.r13, .var 70), (.r15, .var 43),
    (.r14, .var 24)] words138 132

/-- **After `memset`** (directive `132`): RBX the buffer, R12 the old length. -/
def c132 : Cut2 :=
  base 132 [(.rbx, .var 72), (.r12, .var 73), (.r13, .var 70), (.r15, .var 43), (.r14, .var 24)] words138

/-- **The last new line's zeroing** (directive `138`, `.L…_18`): RDI the line (region `14`, born,
64 bytes, 32-aligned), R12 its index. -/
def c138 : Cut2 :=
  base 138 [(.rdi, .ptr 14 0), (.r12, .var 46), (.r15, .var 43), (.r14, .var 24)] words138
    (rs := rsV ++ [(45, 64)]) (born := [14]) (bounds := [alignFactAt 14 0 32])

/-- The frame's words of the lane loop: and `8 tile_rows - 8`, `tile_rows`, `tile_rows · t`, the
buffer. -/
def wLane : List Write :=
  words98 ++ [⟨0, 96, 8, .var 28⟩,
    ⟨0, 104, 8, .bin .add .W64 (.lit m8) (.bin .mul .W64 (.var 36) (.lit 8))⟩, ⟨0, 56, 8, .var 36⟩,
    ⟨0, 120, 8, .bin .mul .W64 (.var 36) (.var 30)⟩, ⟨0, 16, 8, .var 54⟩]

/-- The lane loop's registers: R9 the lane, RSI, RBX, R10, R8 its pointers and counters, RAX
`row_words`, RDX `row_words - 1`, RDI the tile's length plus one, R11 `8 row_words`, R15 the tile's
length. -/
def laneRegs : List (Reg64 × Sym) :=
  [(.r9, .var 47), (.rsi, .var 48), (.rbx, .var 49), (.r10, .var 52), (.r8, .var 53), (.rax, .var 37),
    (.rdx, .bin .add .W64 (.var 37) (.lit m1)), (.rdi, .bin .add .W64 (.var 43) (.lit 1)),
    (.r11, .bin .mul .W64 (.var 37) (.lit 8)), (.r15, .var 43)]

/-- The lane's word of the buffer (region `14`, born): the buffer plus `8 lane`. -/
def lwAlias : Sym × Nat × Int := (.bin .add .W64 (.var 54) (.bin .mul .W64 (.var 47) (.lit 8)), 14, 0)

/-- **The lane loop's head** (directive `192`, `.L…_26`). -/
def c192 : Cut2 :=
  base 192 laneRegs wLane (rs := rsV ++ [(55, 8)]) (aliases := [lwAlias]) (born := [14])

/-- **A padding lane's zeros** (directive `210`, `.L…_31`): R12 the word (region `15`, born), RCX
the counter. -/
def c210 : Cut2 :=
  base 210 ((.r12, .ptr 15 0) :: (.rcx, .var 57) :: laneRegs) wLane (rs := rsV ++ [(55, 8), (56, 8)])
    (aliases := [lwAlias]) (born := [14, 15])

/-- **A message lane's words** (directive `240`, `.L…_36`): RBP the message's word (region `16`,
read-only), R13 the buffer's (region `15`, born), RCX and R12 the counters. -/
def c240 : Cut2 :=
  base 240 ((.rbp, .ptr 16 0) :: (.r13, .ptr 15 0) :: (.rcx, .var 57) :: (.r12, .var 59) :: laneRegs)
    wLane (rs := rsV ++ [(55, 8), (56, 8), (58, 8)]) (aliases := [lwAlias]) (born := [14, 15])
    (ro := roV ++ [16])

/-- **The lane loop without `tile_rows`** (directive `255`, `.L…_38`). -/
def c255 : Cut2 := base 255 [(.r15, .var 43)] wLane

/-- **The copy out** (directive `306`, `.L…_47`): R15 the tile's length. -/
def c306 : Cut2 := base 306 [(.r15, .var 43)] wLane 322

/-- **The copy out by one `memcpy`** (directive `23`, `.L…_2`). -/
def c23 : Cut2 := base 23 [(.r15, .var 43)] wLane 30

/-- **After the stream copy's first `memcpy`** (directive `322`): RBX its bytes, R15 the rest. -/
def c322 : Cut2 := base 322 [(.rbx, .var 60), (.r15, .var 61)] wLane 354

/-- **The stream copy's loop** (directive `334`, `.L…_50`): RAX the bound, RCX the destination,
RDX the source plus 32, RSI the destination plus 32, RDI the offset; the destination's 64 bytes
(region `14`, 32-aligned) and the source's (region `15`, born, read-only). -/
def c334 : Cut2 :=
  base 334 [(.rax, .var 66), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65),
      (.rbx, .var 60), (.r15, .var 61)] wLane 354 (rs := rsV ++ [(67, 64), (68, 64)])
    (aliases := [(.bin .add .W64 (.var 62) (.var 65), 14, 0), (.bin .add .W64 (.var 64) (.var 65), 14, 32),
      (.bin .add .W64 (.var 63) (.var 65), 15, 32)])
    (born := [15]) (bounds := [alignFactAt 14 0 32]) (ro := roV ++ [15])

/-- **After the stream copy's last `memcpy`** (directive `354`). -/
def c354 : Cut2 := base 354 [] words98

/-- **The tile's end** (directive `30`, `.L…_3`). -/
def c30 : Cut2 := base 30 [] words98

end

end ProverX64V3Clmul.Ntt.Transpose
