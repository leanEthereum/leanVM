module

public import Zkvm.Cost.Price.Extractor.Transforms
public import Pcs.Whir.Fast.LocatorWht

/-!
# Price models: the locator's values by the Walsh-Hadamard transforms

The models (`Price/Kit.lean`) of `locWht` (`Pcs/Whir/Fast/LocatorWht.lean`) on `2^N`
columns and `z` points:

* `indList`: `N` halvings, each two filters of the points (a bit test each) and the halves'
  append, `2^(N+1) − 1` calls in all (`indListM`, a bound in `N`, `z` and `2^N`);
* the counting transform (`cntStage`, `cntWht`) and the multiplicative one (`mulStage`,
  `mulWht`): `N` stages of `2^N` butterflies, two sums or two products each;
* the first transform's input (`rootRow`: `N` powers by squaring; `spanArr`; `domPairs`), the
  indicator's pairs (`cntIn`), the powers (`powPair`, two powers of at most `N + 1` bits each,
  `powIn`), the quotients (`quotients`, an inverse each);
* `locWht`.

The bound (`locWhtM_le`): `O(N·2^N + N·z)`.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## The indicator -/

/-- A point's test in one of `indList`'s filters: its bit, the negation. -/
def indE : ℕ := testBit + call 2 + case + body

/-- A halving's constants: the tests of `N`, the filters' closures and ends, the append's end,
the calls. -/
def indK : ℕ := 2 * word + 2 * Cost.Ram.Price.closure 1 + 6 * call 2 + 3 * stop + letIn + case + body

/-- A leaf: the match on the points, the singleton. -/
def indLeaf : ℕ := word + 2 * case + ctor 2 + Cost.Ram.Price.fields 2 + body

/-- `indList`'s price a point: two tests at each of the `N` levels. -/
def indA (N : ℕ) : ℕ := 2 * N * (indE + step)

/-- `indList`'s price a position: `2^N` appended cells a level, a leaf or a halving's constants per
call. -/
def indB (N : ℕ) : ℕ := (indLeaf + indK + N * step) * 2 ^ N

/-- `indList N T` on `z` points. -/
def indListM (N z : ℕ) : ℕ := indA N * z + indB N

/-! ## The transforms -/

/-- An entry of `cntStage`: its bit, the dearer branch (two reads, two sums of counts). -/
def cntE : ℕ := testBit + call 2 + 4 * word + 3 * ctor 2 + 2 * arrGet + 4 * Cost.Ram.Price.field + 2 * letIn +
  case + body

/-- `cntStage m s`: `2^m` entries. -/
def cntStageM (m : ℕ) : ℕ := word + Cost.Ram.Price.closure 3 + ofFn (2 ^ m) cntE + call 3 + body

/-- A transform of stages within `stageM m`: the stages `0, …, m − 1` by `foldl` over
`List.range m`. -/
def whtM (stageM : ℕ → ℕ) (m : ℕ) : ℕ :=
  Cost.Ram.Price.closure 1 + range m + call 2 + loop m (call 3 + stageM m + body) + call 3 + body

/-- `cntWht m`. -/
def cntWhtM (m : ℕ) : ℕ := whtM cntStageM m

/-- An entry of `mulStage`: its bit, the dearer branch (two reads, two products). -/
def mulE : ℕ := testBit + call 2 + 4 * word + 3 * ctor 2 + 2 * arrGet + 4 * Cost.Ram.Price.field + 2 * kmul +
  2 * letIn + case + body

/-- `mulStage m s`: `2^m` entries. -/
def mulStageM (m : ℕ) : ℕ := word + Cost.Ram.Price.closure 3 + ofFn (2 ^ m) mulE + call 3 + body

/-- `mulWht m`. -/
def mulWhtM (m : ℕ) : ℕ := whtM mulStageM m

/-! ## The inputs and the outputs -/

/-- `a ^ n` by squaring, `n < 2^k`: `k` rounds. -/
def powSqM (k : ℕ) : ℕ := 656 * k + 76

/-- An entry of `rootRow N`: `x_{2^b}`, its power `2^(64−N)` by squaring. -/
def rootE : ℕ := 4 * word + powSqM 64 + call 2 + body

/-- `rootRow N`: `N` roots. -/
def rootRowM (N : ℕ) : ℕ := Cost.Ram.Price.closure 1 + ofFn N rootE + call 3 + body

/-- An entry of `domPairs`: the test, the root's pair. -/
def domE : ℕ := word + arrGet + ctor 2 + case + body

/-- `domPairs N`: the roots, their span, the `2^N` pairs. -/
def domPairsM (N : ℕ) : ℕ :=
  rootRowM N + call 1 + spanArrM N + call 3 + word + Cost.Ram.Price.closure 2 + ofFn (2 ^ N) domE + call 3 +
    letIn + body

/-- An entry of `cntIn`: the indicator's entry, the pair. -/
def cntInE : ℕ := arrGet + ctor 2 + case + body

/-- `cntIn N ind`: `2^N` pairs. -/
def cntInM (N : ℕ) : ℕ := word + Cost.Ram.Price.closure 2 + ofFn (2 ^ N) cntInE + call 3 + body

/-- `powPair a e o`, `e, o ≤ 2^N`: the comparison, two powers of at most `N + 1` bits. -/
def powPairM (N : ℕ) : ℕ :=
  word + case + 2 * (Cost.Ram.Price.field + word + powSqM (N + 1) + call 2) + ctor 2 + case + body

/-- An entry of `powIn`: the counts, the pair, its power. -/
def powInE (N : ℕ) : ℕ := 2 * ctor 2 + 2 * arrGet + 2 * Cost.Ram.Price.field + powPairM N + call 3 + letIn + body

/-- `powIn N H c`: `2^N` powers. -/
def powInM (N : ℕ) : ℕ := word + Cost.Ram.Price.closure 3 + ofFn (2 ^ N) (powInE N) + call 3 + body

/-- An entry of `quotients`: the pair, an inverse and a product. -/
def quotE : ℕ := ctor 2 + arrGet + 2 * Cost.Ram.Price.field + kInv + call 1 + kmul + letIn + body

/-- `quotients N Q`: `2^N` quotients. -/
def quotientsM (N : ℕ) : ℕ := word + Cost.Ram.Price.closure 2 + ofFn (2 ^ N) quotE + call 3 + body

/-- `locWht N T` on `z` points: the indicator, the counts, the two multiplicative transforms,
the powers between them, the quotients. -/
def locWhtM (N z : ℕ) : ℕ :=
  indListM N z + call 2 + arrOfList (2 ^ N) + cntInM N + call 2 + cntWhtM N + call 2 +
    domPairsM N + call 1 + mulWhtM N + call 2 + powInM N + call 3 + mulWhtM N + call 2 +
    quotientsM N + call 2 + ctor 2 + 3 * letIn + body

/-! ## Bounds -/

/-- **The locator's values** on `2^N` columns through `z` points. -/
theorem locWhtM_le (N z : ℕ) :
    locWhtM N z ≤ (5835 * N + 54288) * 2 ^ N + 1348 * N * z + 47450 * N + 4941 := by
  have := spanArrM_le N
  unfold locWhtM indListM indA indB indE indK indLeaf cntInM cntInE cntWhtM mulWhtM whtM cntStageM
    cntE domPairsM domE rootRowM rootE mulStageM mulE powInM powInE powPairM quotientsM quotE powSqM
  price_norm
  ring_nf at *
  omega

/-! ## The models under the functions' names, for the link `f.price ≤ f.priceModel` -/

abbrev _root_.LeanVM.Protocol.Whir.Fast.indList.priceModel := @indListM
abbrev _root_.LeanVM.Protocol.Whir.Fast.cntStage.priceModel := @cntStageM
abbrev _root_.LeanVM.Protocol.Whir.Fast.cntWht.priceModel := @cntWhtM
abbrev _root_.LeanVM.Protocol.Whir.Fast.mulStage.priceModel := @mulStageM
abbrev _root_.LeanVM.Protocol.Whir.Fast.mulWht.priceModel := @mulWhtM
abbrev _root_.LeanVM.Protocol.Whir.Fast.rootRow.priceModel := @rootRowM
abbrev _root_.LeanVM.Protocol.Whir.Fast.domPairs.priceModel := @domPairsM
abbrev _root_.LeanVM.Protocol.Whir.Fast.cntIn.priceModel := @cntInM
abbrev _root_.LeanVM.Protocol.Whir.Fast.powPair.priceModel := @powPairM
abbrev _root_.LeanVM.Protocol.Whir.Fast.powIn.priceModel := @powInM
abbrev _root_.LeanVM.Protocol.Whir.Fast.quotients.priceModel := @quotientsM
abbrev _root_.LeanVM.Protocol.Whir.Fast.locWht.priceModel := @locWhtM

end

end LeanVM.Ram.Price.Ext
