module

public import X86.Pilot.EqSumsIns
public import X86.Pilot.EqTabModel
public import X86.Pilot.EqTableSerialLanes

/-!
# `primitives::multilinear::eq_sums`: the model

`eq_sums(point, columns)` (`crates/stable_prover/primitives/src/multilinear.rs`) as a total function of its arguments'
values: the point (`V`, low limb first) and the columns' words. `SplitEq::new(point)` gives `lo = eq_table(point[..L])`,
`hi = eq_table(point[L..])`, `L = min(n, 10)` (`EqTab.eqTab`, the x86 model of `eq_table`); column `t`'s sum is the
XOR over the rows `h < 2^(n - L)` of `mul(hi[h], reduce(Σ_j lo[j]·c[h 2^L + j]))`, a row skipped where the column has
ended (`Ins.term`, the computation the pool task runs, over `insOf`).

The binary splits the rows into `fold_reduce`'s blocks; `MultilinearBlocks.slotV_blocks` gives the blocks' XOR as this
model. Total: the binary's value precondition (at most 58 coordinates) is the pin's hypothesis (`Pin.EqSumsOk`) and
the caller's obligation.
-/

namespace X86.Model.Primitives.Multilinear

open X86 X86.Model X86.Pilot.EqSums
open X86.Pilot.EqTableSerial (El toV gSpill)

@[expose] public section

/-- Coordinate `k` of the point as two words, zero past its end. -/
def rOf (z : List V) (k : Nat) : El := ((z.getD k 0).extractLsb' 0 64, (z.getD k 0).extractLsb' 64 64)

/-- `lo_bits` and the high table's variables. -/
def lb (n : Nat) : Nat := min n 10
def nh (n : Nat) : Nat := n - lb n

/-- `rows`, `n_tasks`, `blocks`. -/
def rowsN (n : Nat) : Nat := if 2 ^ nh n * 2 ^ lb n < 8192 then 2 ^ nh n else 1
def ntN (n : Nat) : Nat := 2 ^ nh n / rowsN n
def bkN (n : Nat) : Nat := min (ntN n) 128

/-- `lo` and `hi`. -/
def loT (z : List V) : Nat → El := X86.Pilot.EqTab.eqTab (rOf z) (lb z.length)
def hiT (z : List V) : Nat → El := X86.Pilot.EqTab.eqTab (fun k => rOf z (k + lb z.length)) (nh z.length)

/-- **What the rows read**: the numbers, the columns' lengths and words (zero past an end), `lo`, `hi`, `G_SPILL`. -/
def insOf (z : List V) (cols : List (List (BitVec 64))) : Ins where
  nt := BitVec.ofNat 64 (ntN z.length)
  bk := BitVec.ofNat 64 (bkN z.length)
  rows := BitVec.ofNat 64 (rowsN z.length)
  hiL := BitVec.ofNat 64 (2 ^ nh z.length)
  lbS := lb z.length
  colL := cols.length
  nA := cols.length
  clt t := (cols.getD t []).length
  cwd t j := (cols.getD t []).getD j 0
  loL := 2 ^ lb z.length
  loW j e := if e = 0 then (loT z j).1 else (loT z j).2
  hiV h := toV (hiT z h)
  tb := gSpill

/-- **`eq_sums(point, columns)`**: one sum per column, the XOR of its rows' terms. -/
def eqSums (z : List V) (cols : List (List (BitVec 64))) : List V :=
  (List.range cols.length).map fun t => X86.Pilot.NC39Model.xv (2 ^ nh z.length) fun h => (insOf z cols).term h t

end

end X86.Model.Primitives.Multilinear
