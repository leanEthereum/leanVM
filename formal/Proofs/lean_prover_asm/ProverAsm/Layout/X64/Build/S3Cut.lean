module

public import ProverAsm.Layout.X64.Build.S2Cut

/-!
# The build fragment's third segment (S3): its start cut `c3`

S3 starts at `.LBB325_250` (directive 1552), where `split_stack`'s pad tail ends (D2's dispatch, its serial
`memset`s, or no tail). D2 ends at `c3`, so its edges into `c3` are D2's. `c3` holds what S3 to S6 read of the state
before them, as liveness from 1552 to the call of `drop_glue::<Trace>` (2656) finds it, less the words only a panic
reads.

Regions: the dispatch's (`rsD`: the frame, the execution, the `Blocks`, the GOT slots, `IN_TASK`, the statics,
the tables' vtables, the program's header, the `Pool`, `.LCPI325_0`), as D2 keeps them for D3's dispatch, and from
`rD = rsD.length` on, as D2's end (`c1552`) has them:

| region | ghost | bytes | what |
| --- | --- | --- | --- |
| `rOut` | 98 | 864 | the output words' `Vec<Vec<F64>>` buffer, `36 · 24` bytes (`72(%rsp)`, R12), born |
| `rIn` | 99 | 648 | the input words' buffer, `27 · 24` bytes (`896(%rsp)`), born |
| `rD + 2` | 165 | 16 | `.LCPI325_1`, read-only |
| `rWin` | 173 | 3360 | the windows, `N_COLUMNS = 210` of 16 bytes (`80(%rsp)`), born |

The windows and the output and input words' buffers are S2's (its ghosts 173, 98 and 99). The windows' number, the
frame word `88(%rsp)`, is `210`: the `Layout`'s placements' length (S1's ghost 41).

Ghosts (each edge into `c3` gives them over its source): the program 12, `log_inv_rate` 13, the result 14, the
program's `log2` `Reg64.rbp.idx`, the program's length 21, `g_powers`' buffer 22, the thread's block of
thread-local storage 23, the memory's length 24, `cycles` 25, `n` 26, the `Blocks`' words 27 to 29, the `Layout`'s
26 words 30 to 55 (as S1's), the dispatch's 80 to 87 (as D1's); `taus[KECCAK] & 63` 62 (`104(%rsp)`),
`steps = 2^{taus[KECCAK]}` 63 (R13), the stack `q`'s buffer 67 (`448(%rsp)`) and its length in words 68
(`904(%rsp)`), the memory's log-size 69 (`2144(%rsp)`, `tzcnt` of its length). S3's and D3's other ghosts are from
200 on.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `N_COLUMNS`: the windows' number, `nColumnsRs`. -/
def nCols : Nat := 210

/-- The first region past the dispatch's. -/
abbrev rD : Nat := rsD.length

/-- The output words' buffer's region. -/
abbrev rOut : Nat := rD

/-- The input words' buffer's region. -/
abbrev rIn : Nat := rD + 1

/-- The windows' region. -/
abbrev rWin : Nat := rD + 3

/-- S3's start regions: the dispatch's, the output and input words' buffers, `.LCPI325_1`, the windows. -/
def rs3 : List (Nat × Nat) := rsD ++ [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)]

/-- S3's dirty ranges: D2's, the words' buffers and the windows. -/
def dirty3 : List (Nat × Nat × Nat) := dirtyD ++ [(rOut, 0, 864), (rIn, 0, 648), (rWin, 0, 16 * nCols)]

/-- The words live at S3's start (frame slot `o(%rsp)` at offset `o + 8`): the output words' buffer `72`, the
windows `80` and their number `88`, `taus[KECCAK] & 63` `104`, the program's length `112`, `IN_TASK` `128`,
`log_inv_rate` `136`, the execution `192`, the program `224`, `q`'s buffer `448`, the memory's length `456`, the
trace `464` (the execution's `56`), the `Layout` `480` to `688`, the input words' buffer `896`, `q`'s length `904`,
the `Blocks`' buffer `912`, the bound `2^63 - 8` `920`, the `Blocks`' capacity `1256`, `g_powers`' `Vec` `1264` to
`1280` (capacity `n`, the buffer, length `n`), the `Blocks`' length `1336`, the program's `log2` `1696`, the result
`1816`, the memory's log-size `2144`, `cycles` `2152`; the GOT slots (`inW`), the statics and the `Pool` between
two dispatches. -/
def w3 : List Write :=
  inW ++ wStatics ++ wPool ++
    [⟨0, 80, 8, .ptr rOut 0⟩, ⟨0, 88, 8, .ptr rWin 0⟩, ⟨0, 96, 8, .lit nCols⟩, ⟨0, 112, 8, .var 62⟩,
    ⟨0, 136, 8, inTaskS⟩, ⟨0, 144, 8, .var Reg64.r13.idx⟩,
    ⟨0, 232, 8, .var Reg64.r12.idx⟩, ⟨0, 456, 8, .var 67⟩, ⟨0, 464, 8, .var 24⟩, ⟨0, 472, 8, .ptr 1 56⟩] ++
    (List.range 26).map (fun i => ⟨0, 488 + 8 * i, 8, .var (30 + i)⟩) ++
    [⟨0, 904, 8, .ptr rIn 0⟩, ⟨0, 912, 8, .var 68⟩, ⟨0, 920, 8, .var 28⟩, ⟨0, 928, 8, .lit 9223372036854775800⟩,
    ⟨0, 1264, 8, .var 27⟩, ⟨0, 1272, 8, .var 26⟩, ⟨0, 1280, 8, .var 22⟩, ⟨0, 1288, 8, .var 26⟩,
    ⟨0, 1344, 8, .var 29⟩, ⟨0, 1704, 8, .var Reg64.rbp.idx⟩, ⟨0, 1824, 8, .var Reg64.r14.idx⟩,
    ⟨0, 2152, 8, .var 69⟩, ⟨0, 2160, 8, .var 25⟩]

/-- **S3's start** (`.LBB325_250`, 1552): RSP 8 into the frame, R12 the output words' buffer, R13 `steps`; the
program (ghost `Reg64.r12.idx`, `224(%rsp)`) its header's region, S1's last. -/
def c3 : Cut2 where
  i := 1552
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr rOut 0), (.r13, .var 63)]
  words := w3
  bounds := boundsD
  aliases := aliasD ++ [(.label ".LCPI325_1", rD + 2, 0), (.var Reg64.r12.idx, rs1.length - 1, 0)]
  dirty := dirty3
  born := [rPool, rOut, rIn, rWin]
  labels := labs1
  ro := roD ++ [rD + 2]

/-! ## S3's other cuts and D3's start -/

/-- The words of S3's cuts after the windows' copies: `IN_TASK` clear (1559), `232(%rsp)` the `KECCAK` states'
length `50 · steps` (ghost 62 the shift), `1680(%rsp)` `q_keccak`'s window's buffer (ghost 204, taken at 1752). -/
def w3L : List Write :=
  w3 ++ [⟨4, 0, 1, .lit 0⟩, ⟨0, 240, 8, .bin .shl .W64 (.lit 50) (.var 62)⟩, ⟨0, 1688, 8, .var 204⟩]

/-- **The spare slots' loop, past its bound check** (1781): RDI the window's index (ghost 200, below `210`), R8 the
loop's counter plus `88` (201), RAX what is left of `q_keccak`'s window (202), RCX the next slot's buffer (203), RSI a
slot's bytes `8 · steps`, RBX the windows, R11 the execution, R12 the `Blocks`' length (29), R13 `steps`, R14
`N_COLUMNS`. -/
def c3L : Cut2 where
  i := 1781
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rax, .var 202), (.rbx, .ptr rWin 0), (.rcx, .var 203),
    (.rsi, .bin .mul .W64 (.var 63) (.lit 8)), (.rdi, .var 200), (.r8, .var 201), (.r11, .ptr 1 0), (.r12, .var 29),
    (.r13, .var 63), (.r14, .lit nCols)]
  words := w3L
  bounds := boundsD ++ [(.var 200, nCols)]
  aliases := c3.aliases
  dirty := c3.dirty
  born := c3.born
  labels := labs1
  ro := c3.ro

/-- `1704(%rsp)`: the execution's word `240` (ghost 205), the `KECCAK` rows, checked equal to the `Blocks`' length. -/
def wBL : List Write := [⟨0, 1712, 8, .var 205⟩]

/-- The blocks of `512` rows, `⌈rows / 512⌉` (R15 from 1815). -/
def nBlk : Sym := .bin .shr .W64 (.bin .add .W64 (.var 29) (.lit 511)) (.lit 9)

/-- **After `block_lanes_into`** (1829): RBP the rows rounded up to a power of two, at least `512` (ghost 212), RBX
its blocks (213), R13 its log (214), R14 `64` less it (215), R15 the blocks; `block_lanes_into`'s result at
`2192(%rsp)` (ghosts 208 to 210). -/
def c3B : Cut2 where
  i := 1829
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 213), (.rbp, .var 212), (.r12, .var 29), (.r13, .var 214), (.r14, .var 215),
    (.r15, nBlk)]
  words := w3L ++ wBL ++ [⟨0, 2200, 8, .var 208⟩, ⟨0, 2208, 8, .var 209⟩, ⟨0, 2216, 8, .var 210⟩]
  bounds := boundsD
  aliases := c3.aliases
  dirty := c3.dirty
  born := c3.born
  labels := labs1
  ro := c3.ro

/-- **D3's start** (1856), `write_committed`'s `run`: RAX `&304(%rsp)`, RBX and RBP as at `c3B` (213, 212), R12 the
rows, R13 the padding block's buffer if any (ghost 211), R15 the blocks; the padding's `Vec` at `160(%rsp)` (its
capacity, `-1` for none, ghost 206), `848(%rsp)` (buffer or `0`, 207; length, 208), `296(%rsp)` and `2136(%rsp)` the
rounded rows' log (214), `304(%rsp)` the depth `12`; the serial `for_each` returns to 2009. -/
def cD3 : Cut2 where
  i := 1856
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 0 312), (.rbx, .var 213), (.rbp, .var 212), (.r12, .var 29), (.r13, .var 211),
    (.r15, nBlk)]
  words := w3L ++ wBL ++ [⟨0, 168, 8, .var 206⟩, ⟨0, 304, 8, .var 214⟩, ⟨0, 312, 8, .lit 12⟩, ⟨0, 856, 8, .var 207⟩,
    ⟨0, 864, 8, .var 208⟩, ⟨0, 2144, 8, .var 214⟩]
  bounds := boundsD
  aliases := c3.aliases
  dirty := c3.dirty
  born := c3.born
  labels := labs1
  ro := c3.ro
  ret := 2009

/-- S3's cuts' directives. -/
def cuts3 : List Nat := [1781, 1829, 1856] ++ stopSites

end

end ProverAsm.Layout.X64.Build
