module

public import ProverAsm.Model.Hints.Index
public import ProverAsm.Model.Hints.ByG

/-!
# `cpu::hints`'s `GPow` and `bounded_dlog`

The model of `GPow` and `bounded_dlog` in `crates/prover/lean_vm_core/src/cpu/hints.rs`: the
powers `g^k` the executor writes as addresses, and the discrete logarithms it reads back.

- The forward table holds `g^(64·j)` for every stride `j` covered (`strides`) and `g^0` to `g^63`
  (`first`), so `pow k` is one product.
- `index` holds the exponents announced (`note`), `coarse` every multiple of `64` covered. A lookup
  that misses (`logMiss`) divides by `g` at most `64` times to meet `coarse` (`resolve`), then
  falls back to a bounded discrete logarithm (`boundedDlog`), and announces what it finds.
- `boundedDlog` is baby-step giant-step over a table of `g^j` for `j < 2^17` (`babyTable`, Rust's
  `GPow::dense(2^17 - 1)` built once per process) and the giant step `g^(-2^17)` (`giantStep`).
  Both come from an `opaque` constant (`bsgsTables`), as the Rust's `OnceLock` static is opaque
  to its callers: a proof that unfolds a definition calling `boundedDlog` must not make the kernel
  build the table.

The model's branches on a lookup are `Option.filter` and `Option.elim`, not `match`: the
kernel's check of a `match` on `resolve` would unroll its `64` divisions. The Rust's integer types
are `Nat` here; their casts are written where they can change a value
(`bounded_dlog`'s `u128` result to `usize` in `find`, the `u64` shift of `max_giant`). The Rust
panics where `extend` is asked past `MAX_INDEX` and where `pow` reads past the strides covered;
the model computes on (`Array`'s default), and its lemmas take the conditions that rule both out.
-/

namespace ProverAsm.Model.Hints

open LeanVM.Parameters

@[expose] public section

/-! ## Constants -/

/-- `STRIDE`: the spacing of the coarse index and the forward strides. -/
def stride : Nat := 64

/-- `MAX_INDEX`: the exponents the table can cover, `2^MAX_LOG_BYTECODE`. -/
def maxIndex : Nat := 2 ^ 30

/-- `MAX_CELLS`: the cells a provable run addresses, `2^(MAX_STACKED_LOG - 2)`. -/
def maxCells : Nat := 2 ^ 28

/-- `log2_ceil_usize`. -/
def log2CeilUsize (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-! ## `GPow` -/

/-- `GPow`: the strides `g^(64·j)`, the powers `g^0` to `g^63`, the announced exponents and the
multiples of `64` covered, each by its power. -/
structure GPow where
  strides : Array K
  first : Array K
  index : Index
  coarse : Index

/-- `GPow::pow`: `g^k`, one product. -/
def GPow.pow (t : GPow) (k : Nat) : K := t.strides[k / stride]! * t.first[k % stride]!

/-- `GPow::covers`: whether `g^k` is covered. -/
def GPow.covers (t : GPow) (k : Nat) : Bool := k / stride < t.strides.size

/-- `GPow::extend`'s loop, `n` more strides: push `g^(64·j)` and index it in `coarse`. -/
def GPow.extendLoop (step : K) : Nat → GPow → GPow
  | 0, t => t
  | n + 1, t =>
    let j := t.strides.size
    let p := t.strides[j - 1]! * step
    GPow.extendLoop step n
      { t with strides := t.strides.push p, coarse := t.coarse.insert p (j * stride) }

/-- `GPow::extend`: the strides up to `upto / 64`, by the step `g^64` (`g_pow(STRIDE)`). -/
def GPow.extend (t : GPow) (upto : Nat) : GPow :=
  GPow.extendLoop (g ^ stride) (upto / stride + 1 - t.strides.size) t

/-- `GPow::grow_to`: cover index `upto`. -/
def GPow.growTo (t : GPow) (upto : Nat) : GPow :=
  if t.strides.size ≤ upto / stride then t.extend upto else t

/-- `GPow::new`: seeded with `g^0 = 1` in `coarse`, grown to cover `upto`, nothing announced. -/
def GPow.new (upto : Nat) : GPow :=
  GPow.growTo ⟨#[1], Array.ofFn (fun i : Fin stride ↦ g ^ i.val), Index.new,
    Index.new.insert 1 0⟩ upto

/-- `GPow::note`: announce `k`, covering it first. -/
def GPow.note (t : GPow) (k : Nat) : GPow :=
  let t := t.growTo k
  let x := t.pow k
  if (t.index.find x).isNone then { t with index := t.index.insert x k } else t

/-- `GPow::dense`: every exponent up to `upto` announced. -/
def GPow.dense (upto : Nat) : GPow := (List.range (upto + 1)).foldl GPow.note (GPow.new upto)

/-- `GPow::lookup`: the exponent of `x`, if announced. -/
def GPow.lookup (t : GPow) (x : K) : Option Nat := t.index.find x

/-- `GPow::resolve`'s loop from `y = x / g^j`, at most `n` more divisions by `g`, `find` the
coarse index's lookup (a parameter, so that the loop's equations do not unfold the table). -/
def resolveLoop (find : K → Option Nat) : Nat → Nat → K → Option Nat
  | 0, _, _ => none
  | n + 1, j, y =>
    match find y with
    | some k => some (k + j)
    | none => resolveLoop find n (j + 1) (divByG y)

/-- `GPow::resolve`: the exponent of `x` from the coarse index, within `64` above a multiple of
`64` covered. -/
def GPow.resolve (t : GPow) (x : K) : Option Nat := resolveLoop t.coarse.find stride 0 x

/-! ## `bounded_dlog` -/

/-- `bounded_dlog`'s static: the baby table `GPow::dense(2^17 - 1)` and the giant step, the inverse
of `g^(2^17)`, one past the table. Opaque, so that no check evaluates the table's `2^17` entries:
read it through `bsgsTables_def`. -/
opaque bsgsTables : { p : GPow × K // p = (GPow.dense (2 ^ 17 - 1),
    (mulByG ((GPow.dense (2 ^ 17 - 1)).pow (2 ^ 17 - 1)))⁻¹) } := ⟨_, rfl⟩

/-- `bounded_dlog`'s baby table. -/
def babyTable : GPow := bsgsTables.1.1

/-- `bounded_dlog`'s giant step. -/
def giantStep : K := bsgsTables.1.2

theorem babyTable_def : babyTable = GPow.dense (2 ^ 17 - 1) := by
  rw [babyTable, bsgsTables.2]

theorem giantStep_def : giantStep = (mulByG (babyTable.pow (2 ^ 17 - 1)))⁻¹ := by
  rw [giantStep, babyTable_def, bsgsTables.2]

/-- `bounded_dlog`'s count of giant steps, `1u64 << (nbits - 17)` past `17` bits: the shift
amount is taken modulo `64`, as a release build does. -/
def maxGiant (nbits : Nat) : Nat :=
  if 17 < nbits then ((1 : UInt64) <<< (nbits - 17).toUInt64).toNat else 1

/-- `bounded_dlog`'s loop, giant step `a` from `y = x · g^(-2^17·a)`, `n` steps left, `lookup`
the baby table's. -/
def bsgsLoop (lookup : K → Option Nat) (giant : K) : Nat → Nat → K → Option Nat
  | 0, _, _ => none
  | n + 1, a, y =>
    match lookup y with
    | some j => some ((a <<< 17) ||| j)
    | none => bsgsLoop lookup giant n (a + 1) (y * giant)

/-- `bounded_dlog`: an `n < 2^nbits` (for `nbits ≤ 17`, `n < 2^17`) with `g^n = x`. -/
def boundedDlog (x : K) (nbits : Nat) : Option Nat :=
  bsgsLoop babyTable.lookup giantStep (maxGiant nbits) 0 x

/-! ## The logarithms -/

/-- `GPow::find`: the exponent of `x` below `bound`, from the coarse index or a bounded discrete
logarithm, announcing nothing. The `u128` result of `bounded_dlog` is cast to `usize`. -/
def GPow.findBelow (t : GPow) (x : K) (bound : Nat) : Option Nat :=
  ((t.resolve x).orElse fun _ ↦ (boundedDlog x (log2CeilUsize bound)).map (· % 2 ^ 64)).filter
    (· < bound)

/-- `GPow::log_miss`: `findBelow`, announcing what it finds. -/
def GPow.logMiss (t : GPow) (x : K) (bound : Nat) : Option Nat × GPow :=
  let r := t.findBelow x bound
  (r, r.elim t t.note)

/-- `GPow::log_below`: the exponent of `x` below `bound` (at most `MAX_INDEX`), covering it. -/
def GPow.logBelow (t : GPow) (x : K) (bound : Nat) : Option Nat × GPow :=
  (t.lookup x).elim (t.logMiss x bound) fun k ↦ ((some k).filter (· < bound), t)

/-- `GPow::log`: the exponent of `x` below `MAX_CELLS`. -/
def GPow.log (t : GPow) (x : K) : Option Nat × GPow := t.logBelow x maxCells

end

end ProverAsm.Model.Hints
