module

public import ProverAsm.Bus.X64.Products.BIN.Cuts
public import ProverAsm.Bus.X64.Products.RET.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Products.Ghosts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import ProverAsm.Bus.X64.Products.BIN.Cuts
public meta import ProverAsm.Bus.X64.Products.RET.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `R`'s and `LH`'s walks and their edges

A walk from each cut of `R` and `LH` (`R.stops`), and each leaf at a cut checked: the edges
(`edgeOk2`) under the ghosts the leaf gives the next cut, the calls of `duplex` and of
`do_reserve_and_handle` (`callOk2`, the callee's ranges `R.duplexLim` and `R.reserveLim`). A leaf
at a panic's call of a stop entry reaches it by `panic_site` (`Products/Stops`).

The leaves write only the local area, its return slot, the `ProverState` (own region 0) and the
24 bytes after the proof's bytes (own region 1, at a push): `R.lims`.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

namespace R

@[expose] public section

/-- The ranges the leaves of `R` and `LH` write. -/
def lims : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8), (own 0, 0, 288), (own 1, 0, 24)]

/-- The ranges the roots' leaves write: the local area and its return slot. -/
def stk : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8)]

/-- `duplex(out, fs)`'s ranges: the challenge at `672(%rsp)`, the `FiatShamirState` (`ps`'s first
240 bytes). -/
def duplexLim : List (Nat × Nat × Nat) := [(8, 672, 696), (own 0, 0, 240)]

/-- `do_reserve_and_handle`'s range in the frame: the proof's bytes' `RawVecInner` (`240(ps)`). -/
def reserveLim : List (Nat × Nat × Nat) := [(own 0, 240, 256)]

/-- A word of `ps` (own region 0). -/
def ldp (o : Nat) : Sym := .load (own 0) o 8

/-- The roots' lanes: `135 + 3 t + j`, lane `j` of tree `t`'s root. -/
def rootsσ : List (Nat × Sym) := (List.range 9).map fun k => (135 + k, .load (own (3 + k / 3)) (8 * (k % 3)) 8)

/-- The edges into a push's head: the proof's length (ghost 145) and its end (ghost `g`). -/
def pushσ (g : Nat) : List (Nat × Sym) := [(145, ldp 256), (g, .bin .add .W64 (ldp 248) (ldp 256))]

end

sym_walk wkRt := run code jumpTargets stops rt.i rt.S
sym_walk wkHd := run code jumpTargets stops hd.i hd.S
sym_walk wkHd2 := run code jumpTargets stops hd2.i hd2.S
sym_walk wkCp := run code jumpTargets stops cp.i cp.S
sym_walk wkDx0 := run code jumpTargets stops dx0.i dx0.S
sym_walk wkLn0 := run code jumpTargets stops ln0.i ln0.S
sym_walk wkPush0 := run code jumpTargets stops push0.i push0.S
sym_walk wkRv0 := run code jumpTargets stops rv0.i rv0.S
sym_walk wkDx2 := run code jumpTargets stops dx2.i dx2.S
sym_walk wkLn2 := run code jumpTargets stops ln2.i ln2.S
sym_walk wkPush2 := run code jumpTargets stops push2.i push2.S
sym_walk wkRv2 := run code jumpTargets stops rv2.i rv2.S

public section

/-! ## The roots -/

/-- `rt → hd`: the root layers' `Vec`s at `ptr_t + 24 D`. -/
theorem okRtHd : edgeOk2 [(129, hdr 0), (130, hdr 1), (131, hdr 2)] rt hd 25 wkRt.S1 stk = true := by
  heavy_decide

/-- `hd → hd2`: the roots at the `Vec`s' pointers. -/
theorem okHdHd2 :
    edgeOk2 [(132, .load (own 0) 8 8), (133, .load (own 1) 8 8), (134, .load (own 2) 8 8)] hd hd2 27
      wkHd.S1 stk = true := by
  heavy_decide

/-- `hd2 → cp`: the roots copied. -/
theorem okHd2Cp : edgeOk2 rootsσ hd2 cp 25 wkHd2.S4 stk = true := by heavy_decide

/-! ## The first push: the root of tree 0 -/

theorem okCpLn0 : edgeOk2 [(144, ldp 232)] cp ln0 26 wkCp.S4 lims = true := by heavy_decide

/-- `duplex` from `cp`, back at `dx0`. -/
theorem callCp : callOk2 [] [] [] cp dx0 26 wkCp.S5 lims duplexLim [] = true := by heavy_decide

/-- From `cp` to `ln0` and to the call of `duplex`, and from `dx0` to `ln0`, the leaves write only
the stack. -/
theorem stkCp : writesWithin wkCp.S4 stk = true ∧ writesWithin wkCp.S5 stk = true ∧
    writesWithin wkDx0.S0 stk = true := by
  heavy_decide

/-- The call of `duplex` from `cp`: RSP 8 below the local area, RDI `672(%rsp)`, RSI `ps`. -/
theorem cpRegs : wkCp.S5.reg .rsp = some (.ptr 8 (-8)) ∧ wkCp.S5.reg .rdi = some (.ptr 8 672) ∧
    wkCp.S5.reg .rsi = some (.var 3) := by
  heavy_decide

theorem okDx0Ln0 : edgeOk2 [(144, ldp 232)] dx0 ln0 26 wkDx0.S0 lims = true := by heavy_decide

theorem okLn0Push0 : edgeOk2 (pushσ 146) ln0 push0 26 wkLn0.S2 lims = true := by heavy_decide

/-- `do_reserve_and_handle` from `ln0`, back at `rv0`. -/
theorem callLn0 : callOk2 [] [] [] ln0 rv0 26 wkLn0.S1 lims reserveLim [] = true := by heavy_decide

theorem okRv0Push0 : edgeOk2 (pushσ 146) rv0 push0 26 wkRv0.S0 lims = true := by heavy_decide

/-! ## The second push: the root of tree 2 -/

theorem okPush0Ln2 : edgeOk2 [(144, ldp 232)] push0 ln2 26 wkPush0.S1 lims = true := by heavy_decide

/-- `duplex` from `push0`, back at `dx2`. -/
theorem callPush0 : callOk2 [] [] [] push0 dx2 26 wkPush0.S2 lims duplexLim [] = true := by heavy_decide

theorem okDx2Ln2 : edgeOk2 [(144, ldp 232)] dx2 ln2 26 wkDx2.S0 lims = true := by heavy_decide

theorem okLn2Push2 : edgeOk2 (pushσ 147) ln2 push2 26 wkLn2.S2 lims = true := by heavy_decide

/-- `do_reserve_and_handle` from `ln2`, back at `rv2`. -/
theorem callLn2 : callOk2 [] [] [] ln2 rv2 26 wkLn2.S1 lims reserveLim [] = true := by heavy_decide

theorem okRv2Push2 : edgeOk2 (pushσ 147) rv2 push2 26 wkRv2.S0 lims = true := by heavy_decide

/-! ## `LH`'s exits: the binary layer, or the result with one layer -/

theorem okPush2Bin : edgeOk2 [] push2 bin 26 wkPush2.S0 lims = true := by heavy_decide

/-- The result with the empty point: its cap `0`, its pointer dangling (`8`). -/
theorem okPush2Res : edgeOk2 [(150, .lit 0), (151, .lit 8)] push2 res 25 wkPush2.S1 lims = true := by
  heavy_decide

end

end R

end ProverAsm.Bus.X64.Products
