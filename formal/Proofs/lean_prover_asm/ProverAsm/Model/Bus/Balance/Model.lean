module

public import Spec.Prover.Bus
public import ProverAsm.Model.Layout.Verifier.Form

/-!
# The bus balance, as the Rust proves it

`leaf::prove_balance` (`crates/prover/lean_vm_core/src/leaf.rs`): sample the fingerprint (sixteen
slot weights `w` and `β`), build the three trees' leaves (`build_leaves`, taken here as a callee
whose meaning is the padded leaf vectors), run the batched GKR (`gkr::prove_products`, whose
meaning is the specification's `gkrA` on the vectors' product trees), then decompose each side at
the GKR point `ζ` (`decompose_prove`: a table's block accumulates into its owner's `BusForm`, a
framework block's fresh column values are sent and recorded as claims) and prove the bytecode's
share (`prove_bytecode_share`).

The blocks are the Rust's `Block`s: a tuple of `Coord`s per row. `layout_of`
(`cpu/layout.rs`) builds the framework's (`frameworkPush`, `frameworkPull`) ahead of the tables'.
`mle_eval_par`'s meaning is the specification's `mleK`, and `F192::mul_base(k)` is the product by
`ofK k`.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Balance

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

/-! ## Blocks -/

/-- `Coord`: one tuple coordinate as a function of the block's row. -/
inductive Coord where
  /-- `Const(v)`: a public constant. -/
  | const (v : K)
  /-- `Col(i)`: committed column `i`. -/
  | col (i : Nat)
  /-- `Scaled(i, k)`: `k · col_i`. -/
  | scaled (i : Nat) (k : K)
  /-- `Prod(i, j, k)`: `k · col_i · col_j`. -/
  | prod (i j : Nat) (k : K)
  /-- `Index`: the index column `g^z`. -/
  | index
  /-- `Public(s)`: column `s` of the stacked bytecode. -/
  | publicCol (s : Nat)
  /-- `Sum(cs)`: the sum of the coordinates `cs`. -/
  | sum (cs : List Coord)
  deriving Inhabited

/-- `Block`: `2^kappa` rows, the first `rows` flushing the tuple `coords`. -/
structure Block where
  kappa : Nat
  rows : Nat
  coords : List Coord
  deriving Inhabited

/-- `Block::full`: a block every row of which flushes. -/
def Block.full (kappa : Nat) (coords : List Coord) : Block := ⟨kappa, 2 ^ kappa, coords⟩

/-- `leaf::Layout`: the stacked leaf vector's log-size and each block's offset. -/
structure LeafLayout where
  mu : Nat
  offsets : List Nat

/-- `leaf::layout`: the blocks stacked by `verifier::stack_offsets` (`stackOffsets`). -/
def layout (blocks : List Block) : LeafLayout :=
  let s := stackOffsets (blocks.map (·.kappa))
  ⟨s.2, s.1⟩

/-! ## The framework's blocks (`layout_of`) -/

/-- `SEP_STATE`, `SEP_MEM`, `SEP_BYTECODE` as base-field constants. -/
def sepStateK : K := K.ofBits 1
def sepMemK : K := K.ofBits 2
def sepBytecodeK : K := K.ofBits 4

/-- The bytecode's block of `layout_of`: separator, index, `count`, then every later slot the
stacked bytecode's column of that slot. -/
def bytecodeBlock (logBc : Nat) (count : Coord) : Block :=
  Block.full logBc ([.const sepBytecodeK, .index, count] ++
    (List.range' 3 (2 ^ busBits - 3)).map .publicCol)

/-- The push side's framework blocks: the initial state, the memory's seed, the bytecode's seed. -/
def frameworkPush (logMem logBc : Nat) : List Block :=
  [Block.full 0 [.const sepStateK, .const 1, .const 1],
    Block.full logMem [.const sepMemK, .index, .const 1, .col memory0, .col memory1, .col memory2],
    bytecodeBlock logBc (.const 1)]

/-- The pull side's framework blocks: the final state (pc `g^(2^logBc - 1)`), the memory's and the
bytecode's final counts. -/
def frameworkPull (logMem logBc : Nat) : List Block :=
  [Block.full 0 [.const sepStateK, .const (g ^ (2 ^ logBc - 1)), .const 1],
    Block.full logMem [.const sepMemK, .index, .col memoryFinalCounters, .col memory0, .col memory1,
      .col memory2],
    bytecodeBlock logBc (.col bytecodeFinalCounters)]

/-! ## The tables' blocks (`layout_of`) -/

/-- `tables::coord`: a flush coordinate's form as a `Coord`, its nonzero terms' coefficients
read in `K` (the Rust asserts they lie there). -/
def coordOfForm (form : Form) : Coord :=
  let terms := (form.terms.filter fun t ↦ t.2 != 0).map fun t ↦
    let c := t.2.c0
    match t.1 with
    | [] => Coord.const c
    | [i] => if c == 1 then .col i else .scaled i c
    | [i, j] => .prod i j c
    | _ => .const 0
  match terms with
  | [t] => t
  | _ => .sum terms

/-- `offset_coord` on a coordinate other than a `Sum`. -/
def offsetAtom (base : Nat) : Coord → Coord
  | .col i => .col (base + i)
  | .scaled i k => .scaled (base + i) k
  | .prod i j k => .prod (base + i) (base + j) k
  | c => c

/-- `offset_coord`: a table's local coordinate in global columns. -/
def offsetCoord (base : Nat) : Coord → Coord
  | .sum cs => .sum (cs.map (offsetAtom base))
  | c => offsetAtom base c

/-- `layout_of`'s `table_block`: the block of a flush or a count column of table `b.owner`, each
form's terms in key order, as the verifier's `Form` (a `BTreeMap`) holds them
(`Layout.Verifier.FormRs.ofForm`). -/
def tableBlock (b : BusBlock) : Block :=
  ⟨b.logRows, b.rows, b.coordinates.map fun f ↦
    offsetCoord (globalColumnBases.getD b.owner 0)
      (coordOfForm ⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩)⟩

/-- `block_owners`: a side's framework blocks own nothing, a table's block is its table's, with
the table's first column. -/
def ownersOf (framework : Nat) (blocks : List BusBlock) : List (Option (Nat × Nat)) :=
  List.replicate framework none ++ blocks.map fun b ↦ some (b.owner, globalColumnBases.getD b.owner 0)

/-- `table_spans`: each table's first column and width. -/
def tableSpans : List (Nat × Nat) := globalColumnBases.zip tableWidths

/-! ## Forms -/

/-- `BusForm`: `constant + Σ_c coeffs[c]·col_c + Σ (a, b, c) c·col_a·col_b` over a table's local
columns. -/
structure BusForm where
  coeffs : Array E
  prods : List (Nat × Nat × E)
  constant : E

/-- `BusForm::new`: the zero form over `n` columns. -/
def BusForm.new (n : Nat) : BusForm := ⟨Array.replicate n 0, [], 0⟩

/-- `accumulate_form` on a coordinate other than a `Sum`, of a block of the table whose first
column is `base`, added to `form` at coefficient `w`. `Index` and `Public` are unreachable on a
table's block, and a `Sum` inside a `Sum` is never built (`tables::coord`). -/
def accumulateAtom (base : Nat) : Coord → E → BusForm → BusForm
  | .const v, w, f => { f with constant := f.constant + w * ofK v }
  | .col i, w, f => { f with coeffs := f.coeffs.modify (i - base) (· + w) }
  | .scaled i k, w, f => { f with coeffs := f.coeffs.modify (i - base) (· + w * ofK k) }
  | .prod i j k, w, f => { f with prods := f.prods ++ [(i - base, j - base, w * ofK k)] }
  | _, _, f => f

/-- `accumulate_form`: a `Sum`'s children, in order, share `w`. -/
def accumulateForm (base : Nat) : Coord → E → BusForm → BusForm
  | .sum cs, w, f => cs.foldl (fun f c ↦ accumulateAtom base c w f) f
  | c, w, f => accumulateAtom base c w f

/-! ## The decomposition (`decompose_prove`) -/

/-- `known_claim`: a claim on column `col` at `point` is already recorded. -/
def knownClaim (claims : List ColumnClaim) (col : Nat) (point : List E) : Bool :=
  claims.any fun c ↦ c.column == col && c.point == point

/-- A framework block's coordinate `c` at log-height `kappa`: a `Col` or `Scaled` column not
already claimed at `point` nor already a job becomes the next job. -/
def coordJob (claims : List ColumnClaim) (point : List E) (kappa : Nat)
    (jobs : List (Nat × Nat)) : Coord → List (Nat × Nat)
  | .col i | .scaled i _ =>
    if !knownClaim claims i point && !jobs.contains (i, kappa) then jobs ++ [(i, kappa)] else jobs
  | _ => jobs

/-- The bits `0..n` of the selector `sel`, as `E`. -/
def selBits (sel n : Nat) : List E := (List.range n).map fun k ↦ ofK (K.ofBits ((sel >>> k) &&& 1))

/-- A table's block `b` added to its owner's form: `eq_hi = eq(sel_bits, ζ[κ..])` for the block's
selector, the constant `eq_hi·β`, every coordinate `i` at `eq_hi·w[i]`. -/
def tableBlockForm (lay : LeafLayout) (zeta w : List E) (beta : E) (base : Nat) (blk : Block)
    (b : Nat) (form : BusForm) : BusForm :=
  let eqHi := eqEval (selBits (lay.offsets.getD b 0 >>> blk.kappa) (lay.mu - blk.kappa))
    (zeta.drop blk.kappa)
  blk.coords.zipIdx.foldl (fun f ci ↦ accumulateForm base ci.1 (eqHi * w.getD ci.2 0) f)
    { form with constant := form.constant + eqHi * beta }

/-- One block of `decompose_prove`'s walk: an owned block `(t, base)` into `forms[t]`, a framework
block's coordinates into the jobs. -/
def decomposeStep (lay : LeafLayout) (zeta w : List E) (beta : E)
    (owners : List (Option (Nat × Nat))) (claims : List ColumnClaim)
    (acc : Array BusForm × List (Nat × Nat)) (bb : Block × Nat) :
    Array BusForm × List (Nat × Nat) :=
  match owners.getD bb.2 none with
  | some (t, base) => (acc.1.modify t (tableBlockForm lay zeta w beta base bb.1 bb.2), acc.2)
  | none => (acc.1, bb.1.coords.foldl (coordJob claims (zeta.take bb.1.kappa) bb.1.kappa) acc.2)

/-- `decompose_prove`'s jobs loop: each job's column evaluated at `ζ[..κ]` (`mle_eval_par`), sent
(`add_scalar`) and recorded. -/
def evalJobs (cols : Array (Array K)) (zeta : List E) :
    List (Nat × Nat) → List ColumnClaim → Script (List ColumnClaim)
  | [], claims => .ret claims
  | (col, kappa) :: jobs, claims =>
    let point := zeta.take kappa
    let value := mleK (cols.getD col #[]) point
    (Script.sendE value).bind fun _ ↦ evalJobs cols zeta jobs (claims ++ [⟨col, point, value⟩])

/-- `decompose_prove`: one side's blocks walked (`decomposeStep`), then the jobs evaluated; the
side's forms and the claims so far. -/
def decomposeProve (blocks : List Block) (lay : LeafLayout) (cols : Array (Array K))
    (zeta w : List E) (beta : E) (owners : List (Option (Nat × Nat))) (forms : Array BusForm)
    (claims : List ColumnClaim) : Script (Array BusForm × List ColumnClaim) :=
  let r := blocks.zipIdx.foldl (decomposeStep lay zeta w beta owners claims) (forms, [])
  (evalJobs cols zeta r.2 claims).bind fun claims ↦ .ret (r.1, claims)

/-! ## The bytecode's share (`prove_bytecode_share`) -/

/-- `interp(lo, hi, t) = lo + t·(lo + hi)`. -/
def interp (lo hi t : E) : E := lo + t * (lo + hi)

/-- A table with its low coordinate fixed at `r`: each pair interpolated. -/
def foldHalves (r : E) (v : Array E) : Array E :=
  Array.ofFn (n := v.size / 2) fun i ↦ interp (v[2 * i.1]'(by omega)) (v[2 * i.1 + 1]'(by omega)) r

/-- `Σ_{u < n} f u`, from zero. -/
def sumTo (n : Nat) (f : Nat → E) : E := (List.range n).foldl (fun acc u ↦ acc + f u) 0

/-- One round's `[c0, c1, c2]` over the pairs of `weights` and `slots`. -/
def shareCoeffs (weights slots : Array E) : List E :=
  let n := min (weights.size / 2) (slots.size / 2)
  let a := fun i ↦ weights.getD i 0
  let p := fun i ↦ slots.getD i 0
  [sumTo n fun u ↦ a (2 * u) * p (2 * u),
    sumTo n fun u ↦ a (2 * u) * (p (2 * u) + p (2 * u + 1)) + (a (2 * u) + a (2 * u + 1)) * p (2 * u),
    sumTo n fun u ↦ (a (2 * u) + a (2 * u + 1)) * (p (2 * u) + p (2 * u + 1))]

/-- The share's rounds: the coefficients sent but `c1` (`add_round_poly(_, false)`), the
challenge, both tables folded. -/
def shareRounds : Nat → Array E → Array E → Script (Array E × Array E)
  | 0, weights, slots => .ret (weights, slots)
  | n + 1, weights, slots =>
    (Script.sendList ((shareCoeffs weights slots).eraseIdx 1)).bind fun _ ↦
    Script.sampleE.bind fun r ↦ shareRounds n (foldHalves r weights) (foldHalves r slots)

/-- The `Public` coordinate test. -/
def isPublic : Coord → Bool
  | .publicCol _ => true
  | _ => false

/-- The slots of the bytecode block at `ζ_lo`: a `Public(s)` slot the column's extension, any other
slot zero. -/
def shareSlots (blk : Block) (pubCols : Nat → Array K) (zetaLo : List E) : Array E :=
  Array.ofFn (n := 2 ^ busBits) fun x ↦
    match blk.coords[x.1]? with
    | some (.publicCol s) => mleK (pubCols s) zetaLo
    | _ => 0

/-- `Σ a·p` over the pairs of `weights` and `slots`. -/
def sumZip (weights slots : Array E) : E :=
  (weights.toList.zip slots.toList).foldl (fun acc ap ↦ acc + ap.1 * ap.2) 0

/-- `prove_bytecode_share`: the push block that carries a `Public` coordinate (the Rust panics
without one), its slots at `ζ[..κ]`, the share, the rounds, the last slot value. -/
def proveBytecodeShare (push : List Block) (zeta w : List E) (pubCols : Nat → Array K) :
    Script Unit :=
  match push.find? (fun blk ↦ blk.coords.any isPublic) with
  | none => .ret ()
  | some blk =>
    let slots := shareSlots blk pubCols (zeta.take blk.kappa)
    let weights := w.toArray
    (Script.sendE (sumZip weights slots)).bind fun _ ↦
    (shareRounds busBits weights slots).bind fun st ↦ Script.sendE (st.2.getD 0 0)

/-! ## The phase -/

/-- The stacked bytecode's column `s`: `chunks_exact(len >> busBits)`'s chunk `s`. -/
def publicCols (bc : Array K) (s : Nat) : Array K :=
  let n := bc.size >>> busBits
  bc.extract (s * n) (s * n + n)

/-- `count_weights`: the count alone, in slot `0`. -/
def countWeights : List E := 1 :: List.replicate (2 ^ busBits - 1) 0

/-- `build_leaves`' meaning on the layout's blocks: the specification's push, pull and count leaf
vectors (`busFast`'s), padded with ones to the push side's depth. -/
def specLeaves (layout : Layout) (cols : Array (Array K)) (w : List E) (beta : E) :
    Array E × Array E × Array E :=
  let fw := [0, layout.logMemory, layout.logBytecode]
  let D := (busLayout fw layout.push).depth
  let pows := powsA gen (2 ^ max layout.logMemory layout.logBytecode)
  (stackA (sideLogs fw layout.push) (pushTabA cols layout pows beta w) D,
    stackA (sideLogs fw layout.pull) (pullTabA cols layout pows beta w) D,
    stackA (sideLogs [] layout.count) (countTabA cols layout) D)

/-- `BusProof`: the framework's claims, the GKR point, and per side the tables' forms. -/
structure BusProof where
  claims : List ColumnClaim
  point : List E
  forms : List (Array BusForm)

/-- The `Bus decompose` stage at the GKR point `ζ`: each side's decomposition from fresh forms, the
claims carried across the sides, then the bytecode's share. -/
def busDecompose (push pull count : List Block) (pushLay pullLay countLay : LeafLayout)
    (cols : Array (Array K)) (stackedBytecode : Array K) (owners : List (List (Option (Nat × Nat))))
    (tables : List (Nat × Nat)) (zeta w : List E) (beta : E) : Script BusProof :=
  let forms0 : Array BusForm := (tables.map fun t ↦ BusForm.new t.2).toArray
  (decomposeProve push pushLay cols zeta w beta (owners.getD 0 []) forms0 []).bind fun r0 ↦
  (decomposeProve pull pullLay cols zeta w beta (owners.getD 1 []) forms0 r0.2).bind fun r1 ↦
  (decomposeProve count countLay cols zeta countWeights 0 (owners.getD 2 []) forms0 r1.2).bind
    fun r2 ↦
  (proveBytecodeShare push zeta w (publicCols stackedBytecode)).bind fun _ ↦
  .ret ⟨r2.2, zeta, [r0.1, r1.1, r2.1]⟩

/-- **`prove_balance`.** `buildLeaves w β` is `build_leaves`' meaning: the push, pull and count
leaves, each padded with ones to `2^μ`; the GKR's meaning is `gkrA` on their product trees.
`owners[s][b]` is side `s`'s block `b`'s owning table and its first column, `none` for a
framework block; `tables` each table's first column and width. The Rust's shape assertions
(`check_bus_shape`, `decompose_prove`'s `ζ.len() = μ`) are not modeled. -/
def proveBalance (push pull count : List Block) (cols : Array (Array K)) (stackedBytecode : Array K)
    (owners : List (List (Option (Nat × Nat)))) (tables : List (Nat × Nat))
    (buildLeaves : List E → E → Array E × Array E × Array E) : Script BusProof :=
  let pushLay := layout push
  let pullLay := layout pull
  let countLay : LeafLayout := { layout count with mu := pushLay.mu }
  let D := pushLay.mu
  (Script.sampleN (2 ^ busBits)).bind fun w ↦ Script.sampleE.bind fun beta ↦
  let leaves := buildLeaves w beta
  (gkrA D (treeLayers D leaves.1) (treeLayers D leaves.2.1) (treeLayers D leaves.2.2)).bind
    fun g ↦
  busDecompose push pull count pushLay pullLay countLay cols stackedBytecode owners tables g.2.1 w
    beta

end ProverAsm.Model.Bus.Balance

end
