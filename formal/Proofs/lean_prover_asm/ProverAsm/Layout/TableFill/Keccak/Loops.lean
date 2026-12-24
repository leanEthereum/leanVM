module

public import ProverAsm.Layout.TableFill.Keccak.Cuts
public import ProverAsm.Layout.TableFill.WinWalk
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4

/-!
# `KeccakTable::fill`: the loops' turns' checks

A turn of the windows' checks from `cK i` (`kLeafOk`): the window's `assert_failed` (283) under its tests (window `i`
neither empty nor of the height, which `Entry.winsH` refutes), or the next turn's cut, window `i`'s entry of the array
written (its tag, and for a nonempty window its address), nothing else of the array. A turn of the padding block from
`cP i` (`pLeafOk`): the padding row's `panic_bounds_check` (399) under its test (the row's length, ghost `62`, is `i`,
which its length `137` refutes), or the next turn's cut, column `i` written with the padding row's word `i`, nothing
else of the block. `Keccak.TurnsK*` and `Keccak.TurnsP*` check every turn but the last, whose walk goes on to `memcpy`.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutTables (wrote)
open ProverX64V3Clmul.Witness.TableFill4 (code)

@[expose] public section

/-- Whether window `i`'s length is the height. -/
def cmpE (i : Nat) : SBool := .cmp .eq .W64 (.load 2 (16 * i + 8) 8) (.var 60)

/-- The ranges a turn of the windows' checks writes: the counter's slot, the length's, entry `i` of the array. -/
def limK (i : Nat) : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 80, 88), (0, 2272 + 16 * i, 2288 + 16 * i)]

/-- **A leaf of turn `i` of the windows' checks.** -/
def kLeafOk (i : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at d =>
    if d == 283 then WinSite.condOk lf.conds (cmpE i) false && WinSite.condOk lf.conds (cmpZ i) false else
      d == 43 && edgeOk2 [] (cK i) (cK (i + 1)) 11 lf.S [(0, 0, O.fsz)] &&
        ((cK i).dirty ++ [(0, 0, O.fsz)]).all (covered [] [] (cK i) (cK (i + 1))) && writesWithin lf.S (limK i) &&
        ((WinSite.condOk lf.conds (cmpZ i) true && wrote lf.S 0 (2272 + 16 * i) (.lit 0)) ||
          (WinSite.condOk lf.conds (cmpZ i) false && WinSite.condOk lf.conds (cmpE i) true &&
            wrote lf.S 0 (2272 + 16 * i) (.lit 1) && wrote lf.S 0 (2280 + 16 * i) (.load 2 (16 * i) 8)))
  | _ => false

/-- Whether the padding row's length is `i`. -/
def padE (i : Nat) : SBool := .cmp .eq .W64 (.var 62) (.lit i)

/-- The ranges a turn of the padding block writes: column `i`. -/
def limP (i : Nat) : List (Nat × Nat × Nat) := [(0, 2272 + 256 * i, 2528 + 256 * i)]

/-- **A leaf of turn `i` of the padding block.** -/
def pLeafOk (i : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at d =>
    if d == 399 then WinSite.condOk lf.conds (padE i) true else
      d == 65 && edgeOk2 [] (cP i) (cP (i + 1)) 11 lf.S [(0, 0, O.fsz)] &&
        ((cP i).dirty ++ [(0, 0, O.fsz)]).all (covered [] [] (cP i) (cP (i + 1))) && writesWithin lf.S (limP i) &&
        (List.range 32).all (fun t => wrote lf.S 0 (2272 + 256 * i + 8 * t) (.load 9 (8 * i) 8))
  | _ => false

/-- Turn `i` of the windows' checks: its walk's leaves pass `kLeafOk`. -/
def kOk (i : Nat) : Bool :=
  match run code jt cuts (cK i).i (cK i).S with
  | some lv => lv.all (kLeafOk i)
  | none => false

/-- Turn `i` of the padding block: its walk's leaves pass `pLeafOk`. -/
def pOk (i : Nat) : Bool :=
  match run code jt cuts (cP i).i (cP i).S with
  | some lv => lv.all (pLeafOk i)
  | none => false

end

end ProverAsm.Layout.TableFill.Keccak
