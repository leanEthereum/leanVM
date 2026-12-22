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
- `wk3L` from `c3L`: the loop again (`c3L`), or past it as `w3`;
- `wk3B` from `c3B`: `block_lanes_into`'s result read, to `cD3`.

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

/-- A leaf of a walk of S3 from `A`: a stop call (RSP 8 into the frame), the loop's cut, `block_lanes_into`'s call
returning to `c3B`, or D3's start; its writes in `c3`'s dirty ranges. -/
def leaf3Ok (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    if stopSites.contains j then lf.S.reg .rsp == some (.ptr 0 8)
    else if j == 1781 then edgeOk2 (σ3L lf.S) A c3L rs3.length lf.S c3.dirty
    else if j == 1856 then edgeOk2 (σ3D lf.S) A cD3 rs3.length lf.S c3.dirty
    else false
  | .call l r =>
    l == "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness16block_lanes_into" && r == 1829 &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 2200) &&
      lf.S.reg .rsi == some (.lit 12) && lf.S.reg .rdx == some (.ptr 0 1352) &&
      callOk2 (σ3B lf.S) [] resBL A c3B rs3.length lf.S c3.dirty [(0, 2200, 2224)] []
  | _ => false

sym_walk wk3 := run code jt cuts3 c3.i c3.S
sym_walk wk3L := run code jt cuts3 c3L.i c3L.S
sym_walk wk3B := run code jt cuts3 c3B.i c3B.S

/-- Every leaf of a walk meets `f`. -/
def leavesOk (o : Option (List Leaf)) (f : Leaf → Bool) : Bool :=
  match o with
  | some lv => lv.all f
  | none => false

/-! ## The edge checks, each in the module of its walk -/

theorem wk3_ok : leavesOk (run code jt cuts3 c3.i c3.S) (leaf3Ok c3) = true := by
  rw [wk3]; decide +kernel

theorem wk3L_ok : leavesOk (run code jt cuts3 c3L.i c3L.S) (leaf3Ok c3L) = true := by
  rw [wk3L]; decide +kernel

theorem wk3B_ok : leavesOk (run code jt cuts3 c3B.i c3B.S) (leaf3Ok c3B) = true := by
  rw [wk3B]; decide +kernel

end

end ProverAsm.Layout.X64.Build
