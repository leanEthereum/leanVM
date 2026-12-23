module

public import ProverAsm.Layout.X64.Build.D3Cuts
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# The tables' loop (S4): its cuts

S4 runs from `c4` (2009) to `c5` (2158, D4's start). It clears `IN_TASK`, frees the padding block's buffer (if
any, to `cF1`, 2022) and the `Blocks`' buffer (if any, to `cF2`, 2027), lays out the six tables' `(data, vtable)`
pairs at `960(%rsp)` and walks them (`.LBB325_334`, 2060): for table `k`, `n_committed_columns` (`*24`, to `cN k`,
2068), `padding` into `320(%rsp)` (`*40`, to `cPd k`, 2076), the `FillCtx` at `1344(%rsp)`, `fill` of the windows
from `GLOBAL_COLUMN_BASES[k]` (`*48`, to `cFl k`, 2113), the check that it filled every column, and `free` of the
padding row (to `cRf k`, 2125). Then it checks the first four windows' lengths against the memory's (to `c5`).

The loop is unrolled: each cut of the loop is one of `k < 6` (RBX `GLOBAL_COLUMN_BASES[k]` or `96 - 16 k`, R14 `8 k`),
so that each vtable call resolves through the vtable's region (`tableVtables`, BuildKit's label regions). Ghosts
from 221: the program's word `8` (221, `288(%rsp)`), the column count (222), the padding row's `Vec` (223 to 225),
`filled` (226), the first four windows' buffers (227 to 230).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Build.X64 (TableVtable tableVtables)

@[expose] public section

/-- `GLOBAL_COLUMN_BASES` (`.222`): table `k`'s first window. -/
def columnBases : List Nat := [6, 21, 36, 44, 59, 73]

/-- The tables' data pointers: `Arith`'s `is_xor` bytes (`XOR`, `MUL`), the zero-sized ones (`1`). -/
def tableData : List Sym :=
  [.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", .label ".Lanon.d74135bdccc798679365a46b1d65ca28.126",
    .lit 1, .lit 1, .lit 1, .lit 1]

/-- Table `k`'s vtable. -/
def vtOf (k : Nat) : Label := ((tableVtables[k]?).map (·.vtable)).getD ""

/-- The tables' pairs at `960(%rsp)` (`+ 8`). -/
def wPairs : List Write :=
  (List.range 6).flatMap fun k =>
    [⟨0, 968 + 16 * k, 8, tableData.getD k (.lit 0)⟩, ⟨0, 976 + 16 * k, 8, .label (vtOf k)⟩]

/-- The frame offsets D3's job and the loop overwrite: `160(%rsp)`, the job's words at `320` and `1344` to `1392`,
`928`, `2192`. -/
def clobS4 (o : Nat) : Bool :=
  o == 168 || o == 328 || o == 336 || o == 344 || o == 936 || o == 2200 || (1352 ≤ o && o ≤ 1400)

/-- The words of S4's cuts from `cF2` on: D3's but those, `IN_TASK` clear, the `Pool` between two dispatches;
`2192(%rsp)` `2`, `2224(%rsp)` `0`, the pairs, `288(%rsp)` the program's word `8`. -/
def wS4 : List Write :=
  wD3.filter (fun w => !(w.r == 0 && clobS4 w.off)) ++ [⟨4, 0, 1, .lit 0⟩] ++ wPool ++
    [⟨0, 2200, 8, .lit 2⟩, ⟨0, 2232, 8, .lit 0⟩, ⟨0, 296, 8, .var 221⟩] ++ wPairs

/-- The words of `c4`'s frees: D3's, `IN_TASK` clear, the `Pool`. -/
def wF4 : List Write := wD3 ++ [⟨4, 0, 1, .lit 0⟩] ++ wPool

/-- **After the padding block's `free`** (`.LBB325_330`, 2022): R14 the program; the `Blocks`' `free` returns to
2027. -/
def cF1 : Cut2 := { cutD3 2022 [(.rsp, .ptr 0 8), (.r14, .var Reg64.r12.idx)] wF4 with ret := 2027 }

/-- **After the `Blocks`' `free`** (`.LBB325_332`, 2027): R14 the program. -/
def cF2 : Cut2 := cutD3 2027 [(.rsp, .ptr 0 8), (.r14, .var Reg64.r12.idx)] wF4

/-- `96(%rsp)`: what is left of the pairs' bytes at table `k`. -/
def wLeft (k : Nat) : Write := ⟨0, 104, 8, .lit (96 - 16 * k)⟩

/-- **The loop's head at table `k`** (`.LBB325_334`, 2060): RBX `96 - 16 k`, R14 `8 k`. -/
def cH (k : Nat) : Cut2 :=
  { cutD3 2060 [(.rsp, .ptr 0 8), (.rbx, .lit (96 - 16 * k)), (.r14, .lit (8 * k))] wS4 with ret := 2068 }

/-- Table `k`'s registers across its calls: RBX its first window, R12 its data, R14 `8 k`, R15 its vtable. -/
def regsT (k : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .lit (columnBases.getD k 0)), (.r12, tableData.getD k (.lit 0)), (.r14, .lit (8 * k)),
    (.r15, .label (vtOf k))]

/-- **After `n_committed_columns`** (2068): RAX the column count (ghost 222). -/
def cN (k : Nat) : Cut2 := { cutD3 2068 (regsT k ++ [(.rax, .var 222)]) (wS4 ++ [wLeft k]) with ret := 2076 }

/-- **After `padding`** (2076): RBP `gpow`'s buffer, R13 the table's log-height (the `Layout`'s word `112 + 8 k`);
`160(%rsp)` the column count, `104(%rsp)` `gpow`'s length, the padding row's `Vec` at `320(%rsp)` (223 to 225). -/
def cPd (k : Nat) : Cut2 :=
  { cutD3 2076 (regsT k ++ [(.rbp, .var 22), (.r13, .var (44 + k))])
    (wS4 ++ [wLeft k, ⟨0, 168, 8, .var 222⟩, ⟨0, 112, 8, .var 26⟩, ⟨0, 328, 8, .var 223⟩, ⟨0, 336, 8, .var 224⟩,
      ⟨0, 344, 8, .var 225⟩]) with ret := 2113 }

/-- **`fill`'s return** (2113), the `Pool`'s words not yet stated (the dispatch writes the `Pool`, and leaves it
between two dispatches, `PoolAt`): R14 the column count; `120(%rsp)` `8 k`, the `FillCtx`'s padding row at
`1344(%rsp)`, `filled` at `1440(%rsp)` (ghost 226). -/
def cFlP (k : Nat) : Cut2 :=
  { cutD3 2113 [(.rsp, .ptr 0 8), (.r14, .var 222)]
    (wS4.filter (fun w => w.r != rPool) ++ [wLeft k, ⟨0, 128, 8, .lit (8 * k)⟩, ⟨0, 168, 8, .var 222⟩,
      ⟨0, 1352, 8, .var 223⟩, ⟨0, 1360, 8, .var 224⟩, ⟨0, 1448, 8, .var 226⟩]) with ret := 2125 }

/-- **After `fill`** (2113): `cFlP k`'s words and the `Pool`'s (`wPool`). -/
def cFl (k : Nat) : Cut2 := { cFlP k with words := (cFlP k).words ++ wPool }

/-- **After the padding row's `free`** (2125): RBX `96 - 16 k`, R12 the output words' buffer (`72(%rsp)`,
reloaded at 2118). -/
def cRf (k : Nat) : Cut2 :=
  cutD3 2125 [(.rsp, .ptr 0 8), (.rbx, .lit (96 - 16 * k)), (.r12, .ptr rOut 0)] (wS4 ++ [⟨0, 128, 8, .lit (8 * k)⟩])

/-- **D4's start** (2158): RAX `&2168(%rsp)`, RDI the memory's length, R12 the output words' buffer, R13
`&1264(%rsp)`, R15 the windows;
`2168(%rsp)` `16`, `928(%rsp)` and `936(%rsp)` their addresses, the first four windows' buffers at `960(%rsp)`
(ghosts 227 to 230); the memory image's closure, called directly, returns to 2336. -/
def c5 : Cut2 :=
  { cutD3 2158 [(.rsp, .ptr 0 8), (.rax, .ptr 0 2176), (.rdi, .var 24), (.r12, .ptr rOut 0), (.r13, .ptr 0 1272),
      (.r15, .ptr rWin 0)]
    (wS4.filter (fun w => !(w.r == 0 && 968 ≤ w.off && w.off < 1064)) ++
      [⟨0, 2176, 8, .lit 16⟩, ⟨0, 936, 8, .ptr 0 2176⟩, ⟨0, 944, 8, .ptr 0 1272⟩, ⟨0, 968, 8, .var 227⟩,
        ⟨0, 976, 8, .var 228⟩, ⟨0, 984, 8, .var 229⟩, ⟨0, 992, 8, .var 230⟩]) with ret := 2336 }

/-- S4's cuts' directives. -/
def cuts4 : List Nat := [2022, 2027, 2060, 2068, 2076, 2113, 2125, 2158] ++ stopSites

end

end ProverAsm.Layout.X64.Build
