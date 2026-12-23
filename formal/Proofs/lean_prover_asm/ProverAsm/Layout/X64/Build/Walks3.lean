module

public import ProverAsm.Layout.X64.Build.S3Cut
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S3Cut
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Heavy

/-!
# The build fragment's third segment (S3): its walks

- `wk3` from `c3`: `IN_TASK` cleared, the output and input words' windows (literal `N_COLUMNS`), `q_keccak`'s window
  taken, then the spare slots' loop (`c3L`) or straight on to `block_lanes_into` (to `c3B`) or past it (to `cD3`);
- `wk3L` from `c3L` (`Walks3L`): the loop again (`c3L`), or past it as `w3`;
- `wk3B` from `c3B` (`Walks3B`): `block_lanes_into`'s result read, to `cD3`.

Each walk is its own module and its check is the kernel's on the walk's literal leaves (`rw` by the walk, then
`decide +kernel`); the states are shared (`sym_walk_shared`).

Each leaf's edge gives its target's ghosts from the leaf (`σ3L`, `σ3D`): the registers and frame words the target
names, as the leaf holds them.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- A register of a leaf (`0` if unknown, which no check accepts). -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The 8-byte word at `o` of region `r` of a leaf, if one write holds it whole. -/
def wordOf8 (S : SState) (r o : Nat) : Sym :=
  match findWrite r o (S.mem ++ S.known) with
  | some (v, 0) => v
  | _ => .lit 0

/-- The ghosts of an edge to `c3L` from the leaf `S`. -/
def σ3L (S : SState) : List (Nat × Sym) :=
  [(200, regOf S .rdi), (201, regOf S .r8), (202, regOf S .rax), (203, regOf S .rcx), (204, wordOf8 S 0 1688)]

/-- The ghosts of an edge to `c3B` from a call leaf: `1704(%rsp)`, the result (`resM`). -/
def σ3B (S : SState) : List (Nat × Sym) :=
  [(204, wordOf8 S 0 1688), (205, wordOf8 S 0 1712), (212, regOf S .rbp), (213, regOf S .rbx), (214, regOf S .r13),
    (215, regOf S .r14)]

/-- `block_lanes_into`'s result words, ghosts 208 to 210. -/
def resBL : List (Nat × Nat × Nat) := [(0, 2200, 208), (0, 2208, 209), (0, 2216, 210)]

/-- The ghosts of an edge to `cD3` from the leaf `S`. -/
def σ3D (S : SState) : List (Nat × Sym) :=
  [(204, wordOf8 S 0 1688), (205, wordOf8 S 0 1712), (206, wordOf8 S 0 168), (207, wordOf8 S 0 856),
    (208, wordOf8 S 0 864), (211, regOf S .r13), (212, regOf S .rbp), (213, regOf S .rbx), (214, wordOf8 S 0 304)]

/-- What S3's walks write: the frame's dirty ranges, `IN_TASK` and the windows. -/
def lim3 : List (Nat × Nat × Nat) := dirtyB ++ [(4, 0, 1), (rWin, 0, 16 * nCols)]

/-- The windows' index at a leaf into `c3L` is below `N_COLUMNS`: a literal, or a condition of the leaf. -/
def bound3L (lf : Leaf) : Bool :=
  match regOf lf.S .rdi with
  | .lit n => decide (n < nCols)
  | x => lf.conds.contains ((SBool.cmp .ult .W64 x (.lit nCols)).not, false)

/-- D3's padding `Vec` at a leaf into `cD3`: none (`160(%rsp)` `-1`) from `c3` and `c3L`; from `c3B`
`block_lanes_into`'s, its capacity (ghost 208), its buffer (209, as the capacity is not `-1`) and its length
(210), its writes the frame's. -/
def pad3 (A : Cut2) (S : SState) : Bool :=
  if A.i == 1829 then
    wordOf8 S 0 168 == .var 208 &&
      wordOf8 S 0 856 == .ite (.not (.cmp .eq .W64 (.var 208) (.lit 18446744073709551615))) (.var 209) (.lit 0) &&
      wordOf8 S 0 864 == .var 210 && regOf S .r13 == .var 209 && writesWithin S dirtyB
  else wordOf8 S 0 168 == .lit 18446744073709551615

/-- `block_lanes_into`'s slot at a call leaf, `1344(%rsp)`, is `None` (zero). -/
def slot3 (S : SState) : Bool := (List.range 8).all fun i => findWrite 0 (1352 + i) S.mem == some (.lit 0, i)

/-- A leaf of a walk of S3 from `A`: a stop call (RSP 8 into the frame), the loop's cut (its index bounded),
`block_lanes_into`'s call returning to `c3B` (its slot `None`, not from `c3B`), or D3's start (its padding `Vec`,
`pad3`); its writes in `lim3`. -/
def leaf3Ok (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    if stopSites.contains j then lf.S.reg .rsp == some (.ptr 0 8)
    else if j == 1781 then edgeOk2 (σ3L lf.S) A c3L rs3.length lf.S lim3 && bound3L lf
    else if j == 1856 then edgeOk2 (σ3D lf.S) A cD3 rs3.length lf.S lim3 && pad3 A lf.S
    else false
  | .call l r =>
    A.i != 1829 && l == "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness16block_lanes_into" && r == 1829 &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 2200) &&
      lf.S.reg .rsi == some (.lit 12) && lf.S.reg .rdx == some (.ptr 0 1352) && slot3 lf.S &&
      callOk2 (σ3B lf.S) [] resBL A c3B rs3.length lf.S lim3 [(0, 2200, 2224)] []
  | _ => false

sym_walk_shared wk3 := run code jt cuts3 c3.i c3.S

/-- Every leaf of a walk meets `f`. -/
def leavesOk (o : Option (List Leaf)) (f : Leaf → Bool) : Bool :=
  match o with
  | some lv => lv.all f
  | none => false

/-! ## The edge checks, each in the module of its walk -/

theorem wk3_ok : leavesOk (run code jt cuts3 c3.i c3.S) (leaf3Ok c3) = true := by
  rw [wk3]; decide +kernel

end

end ProverAsm.Layout.X64.Build
