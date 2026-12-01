module

public import X86.Pilot.WitPModel
public import X86.Pilot.OSWModel
public import X86.Pilot.EqSumsModel
public import X86.Pilot.FieldDot

/-!
# `Witness::prove`'s head: the first claim, the word weights, the output words, the tables

The head's phases of `Callees` fixed (`headC`), each as the contract of the function that runs it states its result:

- `first_claim(instance, segment, r_lane)` (`firstM`): the point `instance[4..] ++ segment`, the 1600 weights
  `mul(lanes[j / 64], F128::new(1 << (j % 64), 0))` over `lanes = eq_table(r_lane)`, `mu = eq_table(instance[..4])`;
  `eq_table` as `EqTab.eqTab`, `mul` as `field::mul` (by `G_SPILL`).
- `word_weights(shape, claim)` (`wordWeightsM`): every 64th entry of `slot_weights(shape, claim, 1, segments - 1)`
  (`OSW.val`).
- `output_words(shape, committed, instance, weights)` (`outputWordsM`): `eq_sums` of the instance point over the
  committed block's chunks of `2 ^ n_log` words (`EqSums.sumV`), and `dot` of those words with the weights
  (`FieldDot.rv`).
- `Tables::new(shape)` (`tablesM`): two zero vectors of `(3200 n / 512) << seg_log` and half as many entries.

The claim and the tables are Lean values (`Claim`, `Tables`); the layers and the openings stay abstract.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Pilot.WitPModel X86.Pilot.StackOpenModel
open X86.Pilot.EqTableSerial (El toV)
open X86.Pilot.VecLanes (G0 G1)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.NC39Model (xv)

@[expose] public section

/-! ## Field elements -/

/-- An element's two words, the low first. -/
def elOf (v : V) : El := (v.extractLsb' 0 64, v.extractLsb' 64 64)

/-- `G_SPILL`, the reduction table `field::mul` reads. -/
def gT : V := BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0

/-- `field::mul(a, b)`. -/
def mulV (a b : V) : V := mulF128 gT a b

/-- `eq_table(r)`: its `2 ^ r.len()` entries. -/
def eqL (r : List V) : List V :=
  (List.range (2 ^ r.length)).map fun j => toV (EqTab.eqTab (fun k => elOf (r.getD k 0)) r.length j)

/-! ## The first claim -/

/-- `protocol::Claim`: the point, the position weights, `mu`. -/
structure Claim where
  point : List V
  weights : List V
  mu : List V

/-- `F128::new(1 << (j % 64), 0)`. -/
def unit (j : Nat) : V := pair 0 (BitVec.ofNat 64 (2 ^ (j % 64)))

/-- **`first_claim(instance, segment, r_lane)`.** -/
def firstM (inst seg rl : List V) : Claim where
  point := inst.drop 4 ++ seg
  weights := (List.range 1600).map fun j => mulV ((eqL rl).getD (j / 64) 0) (unit j)
  mu := eqL (inst.take 4)

/-! ## The word weights -/

/-- **`slot_weights(shape, claim, first, count)`'s entry `i`**: `segments[i / 1600 - first] * weights[i % 1600]` for
the counted segments (`segments = eq_table(point[n_log - 4..])`), else zero. -/
def swE (sh : Shape) (c : Claim) (f cnt i : Nat) : El :=
  if f ≤ i / 1600 ∧ i / 1600 < f + cnt then
    OSW.mulW (EqTab.eqTab (fun k => elOf (c.point.getD (sh.nLog - 4 + k) 0)) (c.point.length - (sh.nLog - 4))
      (i / 1600 - f)) (elOf (c.weights.getD (i % 1600) 0))
  else (0, 0)

/-- **`word_weights(shape, claim)`**: every 64th of the `64 << slot_log` entries. -/
def wordWeightsM (sh : Shape) (c : Claim) : List V :=
  (List.range (2 ^ sh.slotLog)).map fun i => toV (swE sh c 1 (sh.segments - 1) (64 * i))

/-! ## The output words -/

/-- `eq_sums`' split of `n` variables (`EqSums.lb`, `nh`, `rows`, `nT`, `bk`). -/
def lbF (n : Nat) : Nat := min n 10
def nhF (n : Nat) : Nat := n - lbF n
def rowsF (n : Nat) : Nat := if 2 ^ nhF n * 2 ^ lbF n < 8192 then 2 ^ nhF n else 1
def nTF (n : Nat) : Nat := 2 ^ nhF n / rowsF n
def bkF (n : Nat) : Nat := min (nTF n) 128

/-- `eq_sums`' task inputs (`EqSums.insE`) for `n` variables `rv`, `cn` columns of lengths `clt` and words `cwd`. -/
def insF (n : Nat) (rv : Nat → El) (cn : Nat) (clt : Nat → Nat) (cwd : Nat → Nat → BitVec 64) : EqSums.Ins where
  nt := BitVec.ofNat 64 (nTF n)
  bk := BitVec.ofNat 64 (bkF n)
  rows := BitVec.ofNat 64 (rowsF n)
  hiL := BitVec.ofNat 64 (2 ^ nhF n)
  lbS := lbF n
  colL := cn
  nA := cn
  clt := clt
  cwd := cwd
  loL := 2 ^ lbF n
  loW j e := if e = 0 then (EqTab.eqTab rv (lbF n) j).1 else (EqTab.eqTab rv (lbF n) j).2
  hiV h := toV (EqTab.eqTab (fun k => rv (k + lbF n)) (nhF n) h)
  tb := gT

theorem insE_eq (m : MachineData) :
    EqSums.insE m = insF (EqSums.nOf m) (EqSums.rV m) (EqSums.cN m) (EqSums.colL m) (EqSums.colW m) := rfl

theorem sumV_eq (m : MachineData) (t : Nat) :
    EqSums.sumV m t = xv (bkF (EqSums.nOf m)) fun b =>
      (insF (EqSums.nOf m) (EqSums.rV m) (EqSums.cN m) (EqSums.colL m) (EqSums.colW m)).slotV b t := rfl

/-- **`eq_sums(instance, committed.chunks_exact(2 ^ n_log))`.** -/
def eqSumsM (sh : Shape) (cm : List (BitVec 64)) (inst : List V) : List V :=
  (List.range (cm.length / 2 ^ sh.nLog)).map fun t =>
    xv (bkF inst.length) fun b => (insF inst.length (fun k => elOf (inst.getD k 0)) (cm.length / 2 ^ sh.nLog)
      (fun _ => 2 ^ sh.nLog) (fun t j => cm.getD (t * 2 ^ sh.nLog + j) 0)).slotV b t

/-- Word `h` of element `i` of a list. -/
def eWF (xs : List V) (i h : Nat) : BitVec 64 := (xs.getD i 0).extractLsb' (64 * h) 64

/-- `dot`'s parts (`FieldDot.pw`, `vsum`, `tprod`, `rv`) over elements given by their words. -/
def pwF (ea eb : Nat → Nat → BitVec 64) (i c q : Nat) : BitVec 64 :=
  (kar c (ea i 0) (ea i 1) (eb i 0) (eb i 1)).extractLsb' (64 * q) 64
def vsumF (ea eb : Nat → Nat → BitVec 64) (nb c q : Nat) : BitVec 64 :=
  FieldDot.xs nb fun t => FieldDot.xs 8 fun e => pwF ea eb (8 * t + e) c q
def tprodF (g : V) (ea eb : Nat → Nat → BitVec 64) (i : Nat) : V :=
  mulF128 g (pair (ea i 1) (ea i 0)) (pair (eb i 1) (eb i 0))
def dotF (g : V) (n mlen : Nat) (ea eb : Nat → Nat → BitVec 64) (c : Nat) : BitVec 64 :=
  if n = 0 ∨ mlen = 0 then 0 else
    red64 (vsumF ea eb (n / 8) c 0) (vsumF ea eb (n / 8) c 1) ^^^
      FieldDot.xs (n % 8) fun i => (tprodF g ea eb (8 * (n / 8) + i)).extractLsb' (64 * c) 64

theorem rv_eq [XHostV] (m : MachineData) (c : Nat) :
    FieldDot.rv m c = dotF (FieldDot.gOf m) (FieldDot.nOf m) (FieldDot.mOf m) (FieldDot.eW m.dmem (FieldDot.aP m))
      (FieldDot.eW m.dmem (FieldDot.bP m)) c := rfl

/-- **`dot(a, b)`.** -/
def dotM (a b : List V) : V :=
  pair (dotF gT a.length b.length (eWF a) (eWF b) 1) (dotF gT a.length b.length (eWF a) (eWF b) 0)

/-- **`output_words(shape, committed, instance, weights)`**: the words and their `dot` with the weights. -/
def outputWordsM (sh : Shape) (cm : List (BitVec 64)) (inst ws : List V) : List V × V :=
  (eqSumsM sh cm inst, dotM (eqSumsM sh cm inst) ws)

/-! ## The tables -/

/-- `table::Tables`: its two vectors. -/
structure Tables where
  t0 : List V
  t1 : List V

/-- The first table's length, `(2 BITS n_blocks) << seg_log`. -/
def tabLen (sh : Shape) : Nat := 3200 * (2 ^ sh.nLog / 512) * 2 ^ sh.segLog

/-- **`Tables::new(shape)`.** -/
def tablesM (sh : Shape) : Tables := ⟨List.replicate (tabLen sh) 0, List.replicate (tabLen sh / 2) 0⟩

/-! ## The callees -/

/-- **The callees with the head fixed**: the witness's type, the layer and the openings left as given. -/
def headC (Wt : Type) (layer : Wt → Shape → Nat → Claim → Tables → Mv (Claim × Tables))
    (oo : List V → List V → List V → Mv (List V)) (oi : Shape → List (BitVec 64) → Claim → Mv (List V)) :
    WitPModel.Callees where
  Wt := Wt
  Cl := Claim
  Tb := Tables
  first := firstM
  wordWeights := wordWeightsM
  outputWords := outputWordsM
  tables := tablesM
  layer := layer
  openOutputs := oo
  openInputs := oi

end

end X86.Pilot.WitPHead
