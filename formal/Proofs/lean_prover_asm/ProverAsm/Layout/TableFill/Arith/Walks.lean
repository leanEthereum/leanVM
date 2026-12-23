module

public import ProverAsm.Layout.TableFill.Arith.Cuts
public meta import ProverAsm.Layout.TableFill.Arith.Cuts
public import ProverAsm.Layout.TableFill.WinWalk
public import ProverAsm.Layout.TableFill.Deref.Walks
public meta import ProverAsm.Layout.TableFill.Deref.Walks
public import ProverAsm.Layout.TableFill.Memcpy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: the walks' checks

The windows' checks (`W x`, `DEREF`'s), the leaves of the walk from their end (`jLeafOk`), the stop calls' sites
(`stops_ok`). The walks and their checks for `is_xor` `x` are in `WalksT*` (`true`) and `WalksF*` (`false`), each
module small enough for one build worker.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.TableFill.Deref (offBlock)
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

/-- The entry to the head: the new regions' bases (`σ1`), the address slots' words (`DEREF`'s `σx`). -/
def σE (x : Bool) : List (Nat × Sym) := σ1 (O x) ++ Deref.σx

/-- **`Arith`'s windows' checks** (`WinSite`), `DEREF`'s with the closure's word at `440` the trace's rows of the
table (ghost `62`). -/
def W (x : Bool) : WinSite where
  O := O x
  n := 15
  G := ⟨100, 120, 140, 60⟩
  cw := cW x
  cJ := cJ x
  σE j := match j with
    | 10 => [(130, .var 13)]
    | 11 => [(131, .var 151)]
    | 12 => [(132, .reg .r9)]
    | 13 => [(133, .var 153)]
    | 14 => [(134, .ptr 2 0)]
    | _ => []
  stops := stops
  panics := [553, 560, 565]
  head := head x
  xH := [(61, .load 8 0 8), (62, if x then .load 1 24 8 else .bin .add .W64 (.load 1 24 8) (.lit 32))]

/-- Window `j`'s walk (`1 ≤ j < 15`) passes `WinSite.leafOk` (`WinSite.Walks`' clause). -/
def wOk (x : Bool) (j : Nat) (ne : Bool) : Prop :=
  (match run code jt cuts ((W x).cw j ne).i ((W x).cw j ne).S with
    | some lv => lv.all ((W x).leafOk j ne)
    | none => false) = true

/-- **A leaf of the walk from `cJ x`**: the padding row's `panic_bounds_check`, the padding row shorter than its
columns (`padShort`, no run gets there); or `memcpy`'s call from `S` (the walk's call state: `wJT_call`,
`wJT_regs`). -/
def jLeafOk (S : SState) (lf : Leaf) : Bool :=
  (lf.stop == .at 669 && padShort 15 lf.conds) || (lf.stop == .call "memcpy" 358 && lf.S == S)

/-- The stop calls' sites each call a stop entry. -/
theorem stops_ok : stops.all (stopOk code jt) = true := by
  decide +kernel

theorem cM'_words (x : Bool) : (cM x).words.filter offBlock ++ copyW 4288 448 3840 (cM x).words = (cM' x).words := by
  cases x <;> decide +kernel

end

end ProverAsm.Layout.TableFill.Arith
