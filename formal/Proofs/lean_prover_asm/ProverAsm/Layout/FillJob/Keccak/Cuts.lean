module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2

/-!
# `KECCAK`'s fill's trampoline: its cuts

The cut proof of `FillCtx::runs::<137, KeccakTable::fill::{closure#0}>::{closure#2}`
(`Closure0Closure2.code`) outside the block closure's piece (`FillPieces.keccakHd` to
`FillPieces.keccakTl`) runs on these cuts (`Cut2`), each a template at a directive of the ingested
`code` (0-based, `code[i]?`, not a line of the `.s` file). The regions, common to all from the
task loop's head on:

- `0`, the entry frame (ghost `17`, 56 bytes): the five pushed callee-saved registers, the pushed
  RBP and the return address;
- `1`, the environment's five words (ghost `5`, RDI at the entry): `hp`, `pad`, `np`, `clo`, `wo`;
- `2`, `3`, the GOT slot of `memcpy` and `clmul`'s mask `.LCPI420_13` (ghosts `18`, `19`);
- `4`, the frame (ghost `20`, 51496 bytes): the 51488 bytes from the 32-aligned RSP and the 8
  bytes below them, where a call pushes its return address; frame offset `o` of the code is region
  offset `o + 8`;
- `5`, `6`, the height's and the trace rows' count's words (ghosts `21`, `23`);
- `7`, from the column loop's head on, the column's entry of the windows' array (ghost `44`).

The other ghosts: `22`, `24`, `25` the padding block, the closure and the windows' array; `26` the
task `t`; `27` to `31` the task's frame words `32 t`, `-32 t`, `256 t`, `256 t + 63`, `-256 t`; `32`
the height; `33` the block's row count; `34` `32 t`; `35` the trace rows' count; `40` the column;
`41` its buffer's address plus `32`; `42` the block's bytes; `43` the same, as the code recomputes
it; `45` the window; `46` the head's bytes; `47` the bytes after the head; `48`, `49` the
destination and the source; `50`, `61` the aligned middle's bytes; `70`, `72` the middle's
destination and source plus `32`.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.Closure0Closure2

@[expose] public section

/-- `clmul`'s mask of the bits `3` modulo `4`, `.LCPI420_13`'s word. -/
def mask3W : Nat := 0x8888888888888888

/-- The label of `clmul`'s mask. -/
def cpiL : Label := ".LCPI420_13"

/-- The jumps of the code outside the piece, each with its target (`jumpTable code` there). -/
def jt : List (Nat × Nat) :=
  [(17, 13), (21, 2567), (50, 62), (61, 2567), (2495, 2514), (2513, 52), (2518, 2509), (2541, 2497),
    (2565, 2555), (2566, 2497)]

/-- The cuts the walks stop at. -/
def cuts : List Nat := [10, 62, 82, 2481, 2514, 2555, 2566, 2497, 52, 2567]

/-- The entry: the pushes' 48 bytes and the return address (region 0), the environment's words
(region 1, RDI), `memcpy`'s GOT slot and `clmul`'s mask. -/
def entry : Cut2 :=
  Cut2.entry 48 [(5, 40)] [(gotLabel "memcpy", 8), (cpiL, 8)]
    [⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .lit mask3W⟩] 0 [1, 2, 3]

/-- The pushed registers and the return address, in the entry frame. -/
def savedWords : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The label regions' words: `memcpy`'s slot and the mask. -/
def labWords : List Write := [⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .lit mask3W⟩]

/-- The label regions. -/
def labs : List (Label × Nat) := [(gotLabel "memcpy", 2), (cpiL, 3)]

/-- The regions from directive `10` on. -/
def rs10 : List (Nat × Nat) := [(17, 56), (5, 40), (18, 8), (19, 8), (20, 51496)]

/-- The regions from the task loop's head on. -/
def rsH : List (Nat × Nat) := rs10 ++ [(21, 8), (23, 8)]

/-- The regions in the column loop. -/
def rsC : List (Nat × Nat) := rsH ++ [(44, 16)]

/-- The frame is 32-aligned at its offset `8`. -/
def frameAlign : Sym × Nat := alignFactAt 4 8 32

/-- `clmul`'s mask's slot (frame offset `2912`) is 32-aligned. -/
def maskAlign : Sym × Nat := alignFactAt 4 2920 32

/-- After the frame's alignment (directive `10`): RSP `32` below the aligned base. -/
def c10 : Cut2 where
  i := 10
  rs := rs10
  regs := [(.rsp, .ptr 4 51464), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .var 4), (.rdx, .var 3)]
  words := savedWords ++ labWords
  bounds := [frameAlign, maskAlign]
  dirty := [(0, 0, 48)]
  labels := labs
  ro := [1, 2, 3]

/-- The edge to `c10`: the frame from the aligned RSP, less `51488` and the call's slot. -/
def σ10 : List (Nat × Sym) :=
  [(20, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 51496))]

/-- The environment's words in the frame (region offsets: the code's plus 8): the claim's stop,
`hp`, `pad`, `np`, `clo`, `wo`, and `clmul`'s mask four times. -/
def envWords : List Write :=
  [⟨4, 984, 8, .var 3⟩, ⟨4, 976, 8, .var 21⟩, ⟨4, 968, 8, .var 22⟩, ⟨4, 960, 8, .var 23⟩,
    ⟨4, 952, 8, .var 24⟩, ⟨4, 664, 8, .var 25⟩, ⟨4, 2920, 8, .lit mask3W⟩, ⟨4, 2928, 8, .lit mask3W⟩,
    ⟨4, 2936, 8, .lit mask3W⟩, ⟨4, 2944, 8, .lit mask3W⟩]

/-- The task's frame words: `32 t`, `-32 t`, `256 t`, `256 t + 63`, `-256 t`. -/
def taskWords : List Write :=
  [⟨4, 32, 8, .var 27⟩, ⟨4, 320, 8, .var 28⟩, ⟨4, 336, 8, .var 29⟩, ⟨4, 648, 8, .var 30⟩,
    ⟨4, 656, 8, .var 31⟩]

/-- The height's and the rows' count's addresses, as ghosts: each its region's base. -/
def baseAliases : List (Sym × Nat × Int) := [(.var 21, 5, 0), (.var 23, 6, 0)]

/-- The common fields of the cuts from the head on. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsH
  regs := [(.rsp, .ptr 4 8), (.rbp, .ptr 0 40)] ++ regs
  words := savedWords ++ labWords ++ envWords ++ taskWords ++ words
  bounds := [frameAlign]
  aliases := baseAliases
  dirty := [(0, 0, 48), (4, 0, 51496)]
  labels := labs
  ro := [1, 2, 3, 5, 6]
  ret := ret

/-- **The task loop's head** (directive `62`, `.LBB420_5`): RAX the task, EDX `32`. -/
def head : Cut2 := base 62 [(.rax, .var 26), (.rdx, .lit 32)] [] 78

/-- The edge to the head from `c10`: the environment's words, the claim's first task. -/
def σH : List (Nat × Sym) :=
  [(21, .load 1 0 8), (22, .load 1 8 8), (23, .load 1 16 8), (24, .load 1 24 8), (25, .load 1 32 8),
    (26, .var 4), (27, .bin .shl .W64 (.var 4) (.lit 5)),
    (28, .un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 5))), (29, .bin .shl .W64 (.var 4) (.lit 8)),
    (30, .bin .add .W64 (.lit 63) (.bin .shl .W64 (.var 4) (.lit 8))),
    (31, .un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 8)))]

/-- The registers the block's piece starts with and keeps. -/
def pieceRegs : List (Reg64 × Sym) := [(.rbx, .var 26), (.r12, .var 32), (.r13, .lit 32), (.r14, .var 33)]

/-- After the padding's copy (directive `78`): RBX the task, R12 the height, R13 `32`, R14 the
block's row count, R15 `32 t`. -/
def c78 : Cut2 := base 78 (pieceRegs ++ [(.r15, .var 34)]) []

/-- The task's rows left, `height - 32 t`. -/
def leftE : Sym := .bin .sub .W64 (.load 5 0 8) (.bin .shl .W64 (.var 26) (.lit 5))

/-- The edge to `c78`: the height, the block's row count `min 32 (height - 32 t)`, `32 t`. -/
def σ78 : List (Nat × Sym) :=
  [(32, .load 5 0 8), (33, .ite (SBool.cmp .ult .W64 leftE (.lit 32)).not (.lit 32) leftE),
    (34, .bin .shl .W64 (.var 26) (.lit 5))]

/-- `32 t`, stored after the padding's copy. -/
def t32Word : Write := ⟨4, 672, 8, .var 34⟩

/-- **The block's piece's start** (directive `82`): RCX and RDX the trace rows' count. -/
def c82 : Cut2 := base 82 (pieceRegs ++ [(.r15, .var 34), (.rcx, .var 35), (.rdx, .var 35)]) [t32Word]

/-- The edge to `c82`: the trace rows' count. -/
def σ82 : List (Nat × Sym) := [(35, .load 6 0 8)]

/-- **The block's piece's end** (directive `2481`, `.LBB420_229`). -/
def c2481 : Cut2 := base 2481 pieceRegs [t32Word]

/-- The column loop's frame words: `t + 1`, the block's bytes twice. -/
def colWords : List Write :=
  [t32Word, ⟨4, 328, 8, .bin .add .W64 (.var 26) (.lit 1)⟩, ⟨4, 64, 8, .var 43⟩, ⟨4, 352, 8, .var 42⟩]

/-- Column `c`'s entry of the windows' array (`wo + 16 c`), both ways the code adds. -/
def tagA : Sym := .bin .add .W64 (.var 25) (.bin .shl .W64 (.var 40) (.lit 4))
def tagB : Sym := .bin .add .W64 (.bin .shl .W64 (.var 40) (.lit 4)) (.var 25)

/-- The common fields of the cuts in the column loop. -/
def colBase (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  { base i ([(.rbx, .var 40), (.r13, .var 41)] ++ regs) (colWords ++ words) ret with
    rs := rsC
    aliases := baseAliases ++ [(.var 44, 7, 0), (tagA, 7, 0), (tagB, 7, 0)]
    ro := [1, 2, 3, 5, 6, 7] }

/-- **The column loop's head** (directive `2514`, `.LBB420_232`): RCX the windows' array, R15 the
block's bytes. -/
def c2514 : Cut2 := colBase 2514 [(.rcx, .var 25), (.r15, .var 42)] [] 2539

/-- The task's rows left, as the column loop recomputes it: `-32 t + height`. -/
def left2E : Sym := .bin .add .W64 (.var 28) (.var 32)

/-- The edge from the piece's end to the first column: the block's bytes, twice. -/
def σC0 : List (Nat × Sym) :=
  [(40, .lit 0), (41, .ptr 4 16432), (42, .bin .shl .W64 (.var 33) (.lit 3)),
    (43, .bin .shl .W32 (.ite (SBool.cmp .ult .W64 left2E (.lit 32)).not (.lit 32) left2E) (.lit 3)),
    (44, .var 25)]

/-- The edge to the next column. -/
def σCn : List (Nat × Sym) :=
  [(40, .bin .add .W64 (.var 40) (.lit 1)), (41, .bin .add .W64 (.lit 256) (.var 41)),
    (44, .bin .add .W64 (.var 25) (.bin .shl .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 4)))]

/-- The window's destination `W + 8 · 32 t`. -/
def dstE : Sym := .bin .add .W64 (.load 7 8 8) (.bin .mul .W64 (.var 34) (.lit 8))

/-- The head's bytes: up to the destination's next 64-byte boundary, at most the block's bytes. -/
def headE : Sym :=
  .ite (SBool.cmp .ult .W64 (.var 42) (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) dstE)
    (.lit 18446744073709551552)) dstE)) (.var 42)
    (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) dstE) (.lit 18446744073709551552)) dstE)

/-- The column's buffer: `16392 + RSP + 256 c`. -/
def srcE : Sym := .bin .add .W64 (.lit 16392) (.bin .add .W64 (.ptr 4 8) (.bin .shl .W64 (.var 40) (.lit 8)))

/-- The edge to the head's copy's return. -/
def σ2539 : List (Nat × Sym) :=
  [(45, .load 7 8 8), (46, headE), (47, .bin .sub .W64 (.var 42) headE), (48, dstE), (49, srcE)]

/-- The middle's bytes. -/
def midE : Sym := .bin .and .W64 (.var 47) (.lit 18446744073709551552)

/-- The head's bytes as the streaming loop's setup recomputes them. -/
def head2E : Sym :=
  .ite (SBool.cmp .ult .W64 (.var 43) (.bin .sub .W64 (.bin .add .W64 (.var 31)
    (.bin .and .W64 (.bin .add .W64 (.var 30) (.var 45)) (.lit 18446744073709551552))) (.var 45))) (.var 43)
    (.bin .sub .W64 (.bin .add .W64 (.var 31)
      (.bin .and .W64 (.bin .add .W64 (.var 30) (.var 45)) (.lit 18446744073709551552))) (.var 45))

/-- The edge to the streaming loop. -/
def σ2555 : List (Nat × Sym) :=
  [(61, midE), (70, .bin .add .W64 head2E (.bin .add .W64 (.var 29) (.var 45))),
    (72, .bin .add .W64 head2E (.var 41))]

/-- The edge to the tail's copy with no middle. -/
def σ2497a : List (Nat × Sym) := [(50, midE)]

/-- The edge to the tail's copy after the streaming loop. -/
def σ2497b : List (Nat × Sym) := [(50, .var 61)]

/-- The head's copy's frame words: the destination and the source. -/
def copyWords : List Write := [⟨4, 72, 8, .var 48⟩, ⟨4, 360, 8, .var 49⟩]

/-- After the head's copy (directive `2539`): R12 the window, R14 the head's bytes, R15 the bytes
after them. -/
def c2539 : Cut2 := colBase 2539 [(.r12, .var 45), (.r14, .var 46), (.r15, .var 47)] copyWords

/-- **The streaming loop's start** (directive `2555`, `.LBB420_235`): R12 the middle's destination,
RCX its source plus `32`, RAX its bytes, RDX `0`. -/
def c2555 : Cut2 :=
  colBase 2555 [(.r14, .var 46), (.r15, .var 47), (.r12, .var 70), (.rcx, .var 72), (.rax, .var 61),
    (.rdx, .lit 0)] copyWords

/-- **After the streaming loop** (directive `2566`). -/
def c2566 : Cut2 :=
  colBase 2566 [(.r14, .var 46), (.r15, .var 47), (.rax, .var 61)] copyWords

/-- **The tail's copy** (directive `2497`, `.LBB420_230`): RAX the middle's bytes. -/
def c2497 : Cut2 := colBase 2497 [(.r14, .var 46), (.r15, .var 47), (.rax, .var 50)] copyWords 2507

/-- After the tail's copy (directive `2507`). -/
def c2507 : Cut2 := colBase 2507 [] copyWords

/-- **A task's end** (directive `52`, `.LBB420_4`): `t + 1` in the frame. -/
def c52 : Cut2 := base 52 [] [t32Word, ⟨4, 328, 8, .bin .add .W64 (.var 26) (.lit 1)⟩]

/-- The edge from a task's end to the next task. -/
def σT : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.var 26) (.lit 1)), (27, .bin .add .W64 (.lit 32) (.var 27)),
    (28, .bin .add .W64 (.lit 18446744073709551584) (.var 28)), (29, .bin .add .W64 (.lit 256) (.var 29)),
    (30, .bin .add .W64 (.lit 256) (.var 30)), (31, .bin .add .W64 (.lit 18446744073709551360) (.var 31))]

/-- **The epilogue** (directive `2567`, `.LBB420_236`). -/
def c2567 : Cut2 where
  i := 2567
  rs := rs10
  regs := [(.rbp, .ptr 0 40)]
  words := savedWords
  bounds := [frameAlign]
  dirty := [(0, 0, 48), (4, 0, 51496)]
  labels := labs
  ro := [1, 2, 3]

end

end ProverAsm.Contract.Layout.FillJobKeccak
