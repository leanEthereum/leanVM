module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1

/-!
# `tables`' phase F: the cuts of `store[1]` and `store[2]`

`store[1]` (directives 2247 to 2381) and `store[2]` (2388 to 2521) run the same code: `col(v, 0)`,
`prod(f_pc, v, 0)` and `prod(f_fp, v, 0)` built inline (`v` the column `v3_1`, ghost 36, or `v3_2`, ghost 37, in
R14), then `Form::sum` of the three unrolled into three `add`s, the accumulator at the frame's 88, the element at 112
(RBP), the sum at 280. The cuts are those of `store[0]`'s inline forms (`fM1` to `fB6`): each `malloc`'s return, each
null test's other side, a record cut before each next `malloc`; then each `add`'s return. `store[2]`'s directives are
`store[1]`'s plus 141 up to its last `malloc`, plus 140 from its first `add` on.

From the first `add` to the third, `prod(f_fp, v, 0)` is a record at the frame's 472 whose root, R15, is the ghost 52:
the third `add`'s leaf writes the form at 112 from R15.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The cut directives of `store[1]` and `store[2]`. -/
def cutsS : List Nat :=
  [2247, 2249, 2253, 2255, 2266, 2268, 2270, 2280, 2282, 2293, 2295, 2297, 2307, 2309, 2355, 2370, 2381,
    2388, 2390, 2394, 2396, 2407, 2409, 2411, 2421, 2423, 2434, 2436, 2438, 2448, 2450, 2495, 2510, 2521]

/-- The frame offsets a leaf moves forms to: `o` to `o'` for each `(o, o')` of `ps`, the others kept. -/
def mv (ps : List (Nat × Nat)) (o : Nat) : Nat := (ps.lookup o).getD o

/-- The registers a store keeps: R14 its column (ghost `x`), RBP the frame's 112. -/
def sRegs (x : Nat) : List (Reg64 × Sym) := [(.r14, .var x), (.rbp, .ptr 0 112)]

/-- Before a `malloc` with no block being filled. -/
def sD (i x ret : Nat) : Cut2 := cutG i (sRegs x) fW1 (ret := ret)

/-- After `malloc` for a key's buffer, its result RAX (ghost 48). -/
def sM (i x ret : Nat) : Cut2 := cutG i (sRegs x ++ [(.rax, .var 48)]) fW1 (ret := ret)

/-- The key's buffer of `n` columns (region 10). -/
def sB (i x n ret : Nat) : Cut2 := cutG i (sRegs x ++ [(.rax, .ptr 10 0)]) fW1 [(48, 8 * n)] (ret := ret)

/-- After `malloc(544)` for the leaf, its result RAX (ghost 49), the key `ks` in its buffer (`rk`). -/
def sMk (i x : Nat) (rk : Reg64) (ks : List Sym) (ret : Nat) : Cut2 :=
  cutG i (sRegs x ++ [(rk, .ptr 10 0), (.rax, .var 49)]) (fW1 ++ keyW 10 ks) [(48, 8 * ks.length)] (ret := ret)

/-- The leaf (region 11). -/
def sBk (i x : Nat) (rk : Reg64) (ks : List Sym) (ret : Nat := 0) : Cut2 :=
  cutG i (sRegs x ++ [(rk, .ptr 10 0), (.rax, .ptr 11 0)]) (fW1 ++ keyW 10 ks) [(48, 8 * ks.length), (49, 544)]
    (ret := ret)

/-- `prod(f_fp, v, 0)`'s `Form` at the frame's 472, its root the ghost 52. -/
def rootW : List Write := [⟨0, 472, 8, .var 52⟩, ⟨0, 480, 8, .lit 0⟩, ⟨0, 488, 8, .lit 1⟩]

/-- After the first or the second `add`: R15 `prod(f_fp, v, 0)`'s root. -/
def sA (i ret : Nat) : Cut2 := cutG i [(.rbp, .ptr 0 112), (.r15, .var 52)] (fW1 ++ rootW) (ret := ret)

/-- After the third `add`. -/
def sE (i ret : Nat) : Cut2 := cutG i [(.rbp, .ptr 0 112)] fW1 (ret := ret)

/-! ## `store[1]` -/

def s1M1 : Cut2 := sM 2247 36 3940
def s1B1 : Cut2 := sB 2249 36 1 2253
def s1M2 : Cut2 := sMk 2253 36 .rbx [.var 36] 3945
def s1B2 : Cut2 := sBk 2255 36 .rbx [.var 36]
def s1D1 : Cut2 := sD 2266 36 2268
def s1M3 : Cut2 := sM 2268 36 3950
def s1B3 : Cut2 := sB 2270 36 2 2280
def s1M4 : Cut2 := sMk 2280 36 .r15 [.var 50, .var 51] 3955
def s1B4 : Cut2 := sBk 2282 36 .r15 [.var 50, .var 51]
def s1D2 : Cut2 := sD 2293 36 2295
def s1M5 : Cut2 := sM 2295 36 3960
def s1B5 : Cut2 := sB 2297 36 2 2307
def s1M6 : Cut2 := sMk 2307 36 .r12 [.var 50, .var 51] 3965
def s1B6 : Cut2 := sBk 2309 36 .r12 [.var 50, .var 51] 2355
def s1A1 : Cut2 := sA 2355 2370
def s1A2 : Cut2 := sA 2370 2381
def s1A3 : Cut2 := sE 2381 2388

/-! ## `store[2]` -/

def s2M1 : Cut2 := sM 2388 37 3970
def s2B1 : Cut2 := sB 2390 37 1 2394
def s2M2 : Cut2 := sMk 2394 37 .rbx [.var 37] 3975
def s2B2 : Cut2 := sBk 2396 37 .rbx [.var 37]
def s2D1 : Cut2 := sD 2407 37 2409
def s2M3 : Cut2 := sM 2409 37 3980
def s2B3 : Cut2 := sB 2411 37 2 2421
def s2M4 : Cut2 := sMk 2421 37 .r15 [.var 50, .var 51] 3985
def s2B4 : Cut2 := sBk 2423 37 .r15 [.var 50, .var 51]
def s2D2 : Cut2 := sD 2434 37 2436
def s2M5 : Cut2 := sM 2436 37 3990
def s2B5 : Cut2 := sB 2438 37 2 2448
def s2M6 : Cut2 := sMk 2448 37 .r12 [.var 50, .var 51] 3995
def s2B6 : Cut2 := sBk 2450 37 .r12 [.var 50, .var 51] 2495
def s2A1 : Cut2 := sA 2495 2510
def s2A2 : Cut2 := sA 2510 2521

/-- After `store[2]`'s third `add`; `col(0, 1)` returns to 2543. -/
def s2A3 : Cut2 := sE 2521 2543

end

end ProverAsm.Bus.X64.LayoutTables.Tables
