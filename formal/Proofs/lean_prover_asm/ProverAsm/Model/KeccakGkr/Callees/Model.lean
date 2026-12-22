module

public import ProverAsm.Model.KeccakGkr.Callees.Basic
public import ProverAsm.Model.KeccakGkr.Layer.Model

/-!
# `prove_layer` on words

The layer model (`Layer.Model`) keeps the table's rows in `E`. `prove_layer` keeps them in the power
basis of the layer point `s`: a row is `3·BITS` words, word `k` of entry `j` at `k·BITS + j`
(`WRow`), written by `RowMaps::rows` (`mapRow`) and `fold_row` (`foldRowPortable`), and read by
`Round::add`'s `quad_sums` (`termsW`) and, for the last row, `to_field` (`entryAt`). A pass's sums
are words too (`SumsW`, nine words each): `Round::add` adds each quad's terms times `to_poly(eq)`
(`add_mul`), and `PolyEval::new(s, 72)` evaluates them once the pass is done (`evalSums`). This
module is that model: the layer model with its table and sums on words, from `PowerField::new(s)`
and its basis (`basisAt`), the mixed points' sums from `skip_sums`' loop (`mixedTotals`).
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Model.KeccakGkr.Layer (RoundData PassValues Quad Sums Row skipVars
  LayerWitness)

@[expose] public section

/-- A table row on words: entry `j`'s word `k` at `k·BITS + j`. -/
abbrev WRow := ℕ → ℕ

/-- A row of zero words. -/
def zeroRow : WRow := fun _ ↦ 0

/-- `PowerBasis::new(s)`'s tables, when it succeeds (`prove_layer`'s `expect`). -/
def basisAt (s : E) : ℕ → ℕ → Limbs := (PowerBasis.new (toF s)).getD fun _ _ _ ↦ 0#64

/-- The layer's blocks as `u64` words. -/
def blocksOf (W : LayerWitness) : ℕ → ℕ → ℕ → BitVec 64 := fun r g k ↦ BitVec.ofNat 64 (W.layer r g k)

/-! ## A round on words -/

/-- `Round::add`'s `quad_sums`, at `Round::new`'s split weights and constants: eight terms of six
words. -/
def termsW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (t : Fin 4 → WRow) : Fin 8 → ℕ → ℕ :=
  (fieldOf tb s).quadSumsPortable
    ((fieldOf tb s).splitRow (rowWords tb fun j ↦ rd.weights.getD j 0) keccakBits)
    (rowWords tb rd.constant) t keccakBits 64 roundSources

/-- `Sums`: the eight sums a pass accumulates, nine words each. -/
abbrev SumsW := Fin 8 → ℕ → ℕ

/-- `Sums::default`. -/
def zeroSums : SumsW := fun _ _ ↦ 0

/-- `Round::add`: a quad's terms times the weight `to_poly(eq)`, added into the sums. -/
def addQuadW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (sums : SumsW) (t : Fin 4 → WRow)
    (eq : E) : SumsW :=
  fun m ↦ addMul 6 3 (termsW tb s rd t m) (toPolyWords tb eq) (sums m)

/-- `Round`'s `eval`, `PolyEval::new(s, 72)`, on a sum's nine words. -/
def evalSums (s : E) (w : ℕ → ℕ) : E :=
  PolyEval.eval (PolyEval.new s (8 * 9)) (8 * 9) fun k ↦ BitVec.ofNat 64 (w k)

/-- `Rows::row` on words. -/
def rowW (rows : Layer.Rows) (table pads : Array WRow) (segment r : ℕ) : WRow :=
  if r < rows.live then table.getD (rows.live * segment + r) zeroRow else pads.getD segment zeroRow

/-- `Round::pass`'s sums on words. -/
def passSumsW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (dst : Layer.Rows) (pads : Array WRow)
    (point : List E) (write : ℕ → ℕ → WRow) : SumsW :=
  let group := min dst.m 4
  let eq := eqTable (if group = 4 then point.drop 1 else point)
  let tasks := (dst.live + group - 1) / group
  let groups := dst.m / group
  let sums : SumsW := (List.range (dst.segments * tasks)).foldl (fun sums task ↦
      let segment := task / tasks
      let t := task % tasks
      let n := min (dst.live - group * t) group
      let row (k : Fin 4) : WRow :=
        if k.val % group < n then write segment (group * t + k.val % group)
        else pads.getD segment zeroRow
      addQuadW tb s rd sums row (eq.getD (groups * segment + t) 0))
    zeroSums
  if tasks < groups then
    (List.range dst.segments).foldl (fun sums segment ↦
      addQuadW tb s rd sums (fun _ ↦ pads.getD segment zeroRow)
        (sumRange (groups - tasks) fun k ↦ eq.getD (groups * segment + tasks + k) 0))
      sums
  else sums

/-- `Round::pass` on words. -/
def passW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (dst : Layer.Rows) (pads : Array WRow)
    (point : List E) (write : ℕ → ℕ → WRow) : Array WRow × PassValues :=
  let table : Array WRow := Array.ofFn (n := dst.len) fun idx ↦
    write (idx.val / dst.live) (idx.val % dst.live)
  let sums : Sums := fun m ↦ evalSums s (passSumsW tb s rd dst pads point write m)
  if min dst.m 4 < 4 then (table, ((sums 0, sums 1), none))
  else (table, ((Layer.interp (sums 0) (sums 2) (point.headD 0),
      Layer.interp (sums 1) (sums 3) (point.headD 0)),
    some ⟨sums 0, sums 4, sums 1, sums 5, sums 6, sums 7⟩))

/-- `Round::fold`'s rows: `fold_row` of the rows a row folds from, at `eq(challenges)` in the
power basis. -/
def foldWriteW (tb : ℕ → ℕ → Limbs) (s : E) (src : Array WRow) (from_ : Layer.Rows) (pads : Array WRow)
    (challenges : List E) (segment r : ℕ) : WRow :=
  let dst := challenges.foldl (fun layout _ ↦ layout.next) from_
  let eq := eqTable challenges
  let v := dst.m * segment + r
  let row (b : ℕ) : WRow :=
    let u := eq.size * v + b
    rowW from_ src pads (u / from_.m) (u % from_.m)
  (fieldOf tb s).foldRowPortable zeroRow (row 0) (eq.size - 1)
    (fun b ↦ (row (b + 1), toPolyWords tb (eq.getD (b + 1) 0))) keccakBits

/-- `Round::fold` on words. -/
def foldPassW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (src : Array WRow) (from_ : Layer.Rows)
    (pads : Array WRow) (challenges point : List E) : Array WRow × PassValues × Layer.Rows :=
  let dst := challenges.foldl (fun layout _ ↦ layout.next) from_
  let r := passW tb s rd dst pads point (foldWriteW tb s src from_ pads challenges)
  (r.1, r.2, dst)

/-- `Round::value_at_one` on words. -/
def valueAtOneW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (table : Array WRow) (rows : Layer.Rows)
    (pads : Array WRow) (point : List E) : E :=
  let eq := eqTable point
  let sums := (List.range eq.size).foldl (fun sums k ↦
    let high := rowW rows table pads (k / (rows.m / 2)) (2 * (k % (rows.m / 2)) + 1)
    addQuadW tb s rd sums (fun _ ↦ high) (eq.getD k 0)) zeroSums
  evalSums s (sums 0)

/-- `Layer::table`'s rows written: `RowMaps::rows` of a block's group. -/
def tableWriteW (tb : ℕ → ℕ → Limbs) (s : E) (W : LayerWitness) (rounds : List ℕ)
    (challenges : List E) (segment r : ℕ) : WRow :=
  mapRow (fieldOf tb s) (foldWords tb challenges) (W.layer (rounds.getD segment 0) (r / 2)) (r % 2)

/-- `Layer::table`'s padding rows: the padding block's group, or the scratch's rows `padsIn`. -/
def tablePadsW (tb : ℕ → ℕ → Limbs) (s : E) (W : LayerWitness) (rounds : List ℕ)
    (challenges : List E) (padsIn : Array WRow) : Array WRow :=
  Array.ofFn (n := 2 ^ W.shape.segLog) fun m ↦
    if m.val < rounds.length then
      if W.written < W.shape.nBlocks then
        mapRow (fieldOf tb s) (foldWords tb challenges) (W.layer (rounds.getD m.val 0) W.written) 0
      else padsIn.getD m.val zeroRow
    else zeroRow

/-- `Layer::table` on words. -/
def tablePassW (tb : ℕ → ℕ → Limbs) (s : E) (W : LayerWitness) (rounds : List ℕ)
    (rd : RoundData) (challenges point : List E) (layout : Layer.Rows) (padsIn : Array WRow) :
    Array WRow × Array WRow × PassValues :=
  let pads := tablePadsW tb s W rounds challenges padsIn
  let dst : Layer.Rows := { layout with segments := rounds.length }
  let r := passW tb s rd dst pads point (tableWriteW tb s W rounds challenges)
  (r.1, pads, r.2)

/-- The tail's state on words. -/
structure TailStateW where
  values : E × E
  quad : Option Quad
  value : E
  point : List E
  bound : List E
  layout : Layer.Rows
  src : Array WRow

/-- `prove_layer`'s tail loop on words. -/
def tailRoundsW (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (pads : Array WRow) :
    List E → TailStateW → Script TailStateW
  | [], st => .ret st
  | r :: rest, st =>
    let c := Layer.roundCoefficients st.values.1 st.values.2 st.value r
    let coeffs := if r = 0 then
        [c.getD 0 0, st.values.1 + st.values.2 + valueAtOneW tb s rd st.src st.layout pads rest,
          c.getD 2 0]
      else c
    (Layer.bindRound coeffs).bind fun (ch, value) ↦
    let bound := st.bound ++ [ch]
    match st.quad with
    | some q =>
      if rest.headD 0 = 0 then
        let f := foldPassW tb s rd st.src st.layout pads bound (rest.drop 1)
        tailRoundsW tb s rd pads rest ⟨f.2.1.1, f.2.1.2, value, st.point ++ [ch], [], f.2.2, f.1⟩
      else
        tailRoundsW tb s rd pads rest ⟨q.at ch, none, value, st.point ++ [ch], bound, st.layout, st.src⟩
    | none =>
      let f := foldPassW tb s rd st.src st.layout pads bound (rest.drop 1)
      tailRoundsW tb s rd pads rest ⟨f.2.1.1, f.2.1.2, value, st.point ++ [ch], [], f.2.2, f.1⟩

/-! ## The mixed points -/

/-- `skip_sums`' mixed points: `PolyEval::new(s, 56)` on `skip_sums`' loop's totals. -/
def mixedW (tb : ℕ → ℕ → Limbs) (W : LayerWitness) (step : ℕ) (claim : KeccakClaim) (s : E) :
    Array E :=
  Array.ofFn (n := Layer.mixedCount) fun i ↦
    PolyEval.eval (PolyEval.new s (8 * 7)) (8 * 7)
      (mixedTotals W step (blocksOf W) (weightPolys tb claim) (groupPolys tb claim) i.val)

/-- `Layer::skip_sums` from `skip_sums`' mixed points. -/
def skipSumsW (mixed binary : Array E) : Array E :=
  let fromMixed := (List.range Layer.mixedCount).foldl
    (fun (acc : Array E) i ↦ acc.setIfInBounds (Layer.mixedPoints.getD i 0) (mixed.getD i 0))
    (Array.replicate Layer.ternaryPoints 0)
  (List.range Layer.groupPacks).foldl
    (fun (acc : Array E) q ↦ acc.setIfInBounds (Layer.ternary q) (binary.getD q 0)) fromMixed

/-! ## `prove_layer` -/

/-- `prove_layer`'s rounds over the packs and segments on words, from `PowerField::new(s)`: the
bit-level rounds on `skip_sums`' sums, the table on words, and the last row's entries `to_field`. -/
def packPhaseW (W : LayerWitness) (padsIn : Array WRow) (step : ℕ) (claim : KeccakClaim)
    (perPack : Array (Array E)) (s value : E) : Script (List E × Row) :=
  let tb := basisAt s
  let rounds := W.rounds step
  let sums := skipSumsW (mixedW tb W step claim s) (Layer.binarySums claim perPack s)
  (Layer.skipRounds claim.point (List.range skipVars) (sums, value, [])).bind fun (_, value, point) ↦
  let rd : RoundData := ⟨claim.weights.toArray, sumE (Layer.muAt s)⟩
  let layout : Layer.Rows := ⟨2 * W.shape.nBlocks, 2 * W.written, 2 ^ W.shape.segLog⟩
  let tbl := tablePassW tb s W rounds rd point (claim.point.drop (skipVars + 1)) layout padsIn
  (tailRoundsW tb s rd tbl.2.1 (claim.point.drop skipVars)
      ⟨tbl.2.2.1, tbl.2.2.2, value, point, [], layout, tbl.1⟩).bind fun st ↦
  Script.ret (st.point, Array.ofFn (n := keccakBits) fun j ↦
    entryAt (st.src.getD 0 zeroRow) keccakBits j.val s)

/-- **`prove_layer` on words**: `Layer.proveLayer` with its table in the power basis of `s`,
`padsIn` the scratch's padding rows from the layer before. -/
def proveLayerW (W : LayerWitness) (padsIn : Array WRow) (step : ℕ) (claim : KeccakClaim) :
    Script KeccakClaim :=
  let perPack := Layer.packProducts W step claim
  let product := Layer.productCoeffs claim perPack
  (Script.sendList product).bind fun _ ↦
  Script.sampleE.bind fun t ↦
  let s := keccakLayerPoint t
  (packPhaseW W padsIn step claim perPack s (polyEval product s)).bind fun (point, row) ↦
  Layer.finishLayer claim s point row

end

end ProverAsm.Model.KeccakGkr.Callees
