module

public import ProverAsm.Layout.X64.Build.Cuts

/-!
# The build fragment's third segment (S3): its start cut `c3`

S3 starts at `.LBB325_250` (directive 1552), where `split_stack`'s pad tail ends (D2's dispatch, its serial
`memset`s, or no tail). D2 ends at `c3`, so its edges into `c3` are D2's. `c3` holds what S3 to S6 read of the state
before them, as liveness from 1552 to the call of `drop_glue::<Trace>` (2656) finds it, less the words only a panic
reads.

Regions:

| region | ghost | bytes | what |
| --- | --- | --- | --- |
| 0 | 17 | 2896 | the frame, from the callees' return slot |
| 1 | 18 | 296 | the execution (`192(%rsp)`), read-only |
| 2 | 56 | 1 | the thread's `IN_TASK` (`128(%rsp)`), set by D2 |
| 3 | 60 | 3360 | the windows, `N_COLUMNS = 210` of 16 bytes (`80(%rsp)`), born |
| 4 | 65 | 864 | the output words' `Vec<Vec<F64>>` buffer, `36 · 24` bytes (`72(%rsp)`, R12), born, read-only |
| 5 | 66 | 648 | the input words' buffer, `27 · 24` bytes (`896(%rsp)`), born, read-only |
| 6 | 57 | 8 | `free`'s GOT slot, read-only |
| 7 | 58 | 8 | `syscall`'s GOT slot, read-only |
| 8 | 70 | 8 | `memcpy`'s GOT slot, read-only |

The windows' number, the frame word `88(%rsp)`, is `210`: the `Layout`'s placements' length (S1's ghost 41).

Ghosts (each edge into `c3` gives them over its source): the program 12, `log_inv_rate` 13, the result 14, the
program's `log2` `Reg64.rbp.idx`, the program's length 21, `g_powers`' buffer 22, the memory's length 24, `cycles`
25, `n` 26, the `Blocks`' words 27 to 29, the `Layout`'s 26 words 30 to 55 (as S1's); `taus[KECCAK] & 63` 62
(`104(%rsp)`), `steps = 2^{taus[KECCAK]}` 63 (R13), the stack `q`'s buffer 67 (`448(%rsp)`) and its length in words
68 (`904(%rsp)`), the memory's log-size 69 (`2144(%rsp)`, `tzcnt` of its length).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `N_COLUMNS`: the windows' number, `nColumnsRs`. -/
def nCols : Nat := 210

/-- S3's start regions. -/
def rs3 : List (Nat × Nat) :=
  [(17, 2896), (18, 296), (56, 1), (60, 16 * nCols), (65, 864), (66, 648), (57, 8), (58, 8), (70, 8)]

/-- S3's label regions: the GOT slots of `free`, `syscall` and `memcpy`. -/
def labs3 : List (Label × Nat) := [(gotLabel "free", 6), (gotLabel "syscall", 7), (gotLabel "memcpy", 8)]

/-- The words live at S3's start (frame slot `o(%rsp)` at offset `o + 8`): the output words' buffer `72`, the
windows `80` and their number `88`, `taus[KECCAK] & 63` `104`, the program's length `112`, `IN_TASK` `128`,
`log_inv_rate` `136`, the execution `192`, the program `224`, `q`'s buffer `448`, the memory's length `456`, the
trace `464` (the execution's `56`), the `Layout` `480` to `688`, the input words' buffer `896`, `q`'s length `904`,
the `Blocks`' buffer `912`, the bound `2^63 - 8` `920`, the `Blocks`' capacity `1256`, `g_powers`' `Vec` `1264` to
`1280` (capacity `n`, the buffer, length `n`), the `Blocks`' length `1336`, the program's `log2` `1696`, the result
`1816`, the memory's log-size `2144`, `cycles` `2152`; the GOT slots. -/
def w3 : List Write :=
  [⟨0, 80, 8, .ptr 4 0⟩, ⟨0, 88, 8, .ptr 3 0⟩, ⟨0, 96, 8, .lit nCols⟩, ⟨0, 112, 8, .var 62⟩,
    ⟨0, 120, 8, .var 21⟩, ⟨0, 136, 8, .ptr 2 0⟩, ⟨0, 144, 8, .var Reg64.r13.idx⟩, ⟨0, 200, 8, .ptr 1 0⟩,
    ⟨0, 232, 8, .var Reg64.r12.idx⟩, ⟨0, 456, 8, .var 67⟩, ⟨0, 464, 8, .var 24⟩, ⟨0, 472, 8, .ptr 1 56⟩] ++
    (List.range 26).map (fun i => ⟨0, 488 + 8 * i, 8, .var (30 + i)⟩) ++
    [⟨0, 904, 8, .ptr 5 0⟩, ⟨0, 912, 8, .var 68⟩, ⟨0, 920, 8, .var 28⟩, ⟨0, 928, 8, .lit 9223372036854775800⟩,
    ⟨0, 1264, 8, .var 27⟩, ⟨0, 1272, 8, .var 26⟩, ⟨0, 1280, 8, .var 22⟩, ⟨0, 1288, 8, .var 26⟩,
    ⟨0, 1344, 8, .var 29⟩, ⟨0, 1704, 8, .var Reg64.rbp.idx⟩, ⟨0, 1824, 8, .var Reg64.r14.idx⟩,
    ⟨0, 2152, 8, .var 69⟩, ⟨0, 2160, 8, .var 25⟩,
    ⟨6, 0, 8, .label "free"⟩, ⟨7, 0, 8, .label "syscall"⟩, ⟨8, 0, 8, .label "memcpy"⟩]

/-- **S3's start** (`.LBB325_250`, 1552): RSP 8 into the frame, R12 the output words' buffer, R13 `steps`. -/
def c3 : Cut2 where
  i := 1552
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 4 0), (.r13, .var 63)]
  words := w3
  bounds := frameAligned
  dirty := dirtyB ++ [(2, 0, 1), (3, 0, 16 * nCols), (4, 0, 864), (5, 0, 648)]
  born := [3, 4, 5]
  labels := labs3
  ro := [1, 4, 5, 6, 7, 8]

end

end ProverAsm.Layout.X64.Build
