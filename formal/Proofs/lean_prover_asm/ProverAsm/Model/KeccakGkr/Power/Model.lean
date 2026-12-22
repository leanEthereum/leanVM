module

public import ProverAsm.Model.KeccakGkr.Power.Words

/-!
# A model of `power.rs`

A model of `crates/prover/keccak_gkr/src/power.rs`, the field in the power basis of the layer
point `s`: an element (`Element`) is its three words, coefficients on `1, s, …, s^191`, and a
product is a carry-less one reduced by Barrett's method modulo the minimal polynomial of `s`. A
row is laid out by word, word `k` of entry `j` at `k·width + j` (`get`).

The kernels are the portable ones (`*_portable`); a slice is a function from its indices to its
words. A loop writing each entry of a row once (`set` for `j < width`) is `setRow`.

`PowerField`'s constants are fields here; `PowerField.Valid` states what the kernels need of them,
and `Barrett` models `PowerField::new` and proves that it gives them.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (mulWide)

@[expose] public section

/-! ## Elements and rows -/

/-- Three or four words. -/
def words4 (a b c d : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0

/-- `power::add`: the sum of two elements, word by word. -/
def add (a b : Nat → Nat) : Nat → Nat := fun k ↦ a k ^^^ b k

/-- `power::get`: entry `j` of a row, word `k` at `k·width + j`. -/
def get (row : Nat → Nat) (width j : Nat) : Nat → Nat := fun k ↦ row (k * width + j)

/-- `set(dst, width, j, f j)` for every `j < width`: the row of the entries `f j`, the rest of
`dst` unchanged. -/
def setRow (dst : Nat → Nat) (width : Nat) (f : Nat → Nat → Nat) : Nat → Nat := fun n ↦
  if n < 3 * width then f (n % width) (n / width) else dst n

/-! ## The field -/

/-- `PowerField`'s constants: `s^192` in the power basis without its leading term
(`modulus`), and `⌊x^384 / (x^192 + modulus)⌋` without its leading term (`barrett`). -/
structure PowerField where
  modulus : Nat → Nat
  barrett : Nat → Nat

namespace PowerField

variable (F : PowerField)

/-- `reduce4`'s quotient of a word `h` at `x^192`: `h` plus the top of `h·barrett`. -/
def quot (h : Nat) : Nat := h ^^^ (mulWide h (F.barrett 2) >>> 64)

/-- `reduce4`'s remainder term: the quotient times the modulus, four words. -/
def rem (h : Nat) : Nat → Nat := addMul 1 3 (fun _ ↦ F.quot h) F.modulus fun _ ↦ 0

/-- `PowerField::reduce4`: a polynomial of four words, reduced to three. -/
def reduce4 (p : Nat → Nat) : Nat → Nat := fun k ↦
  if k < 3 then p k ^^^ F.rem (p 3) k else 0

/-- `PowerField::split`: entry `k < 3` is `c·x^(64k)`, reduced. -/
def split (c : Nat → Nat) : Nat → Nat → Nat :=
  let c1 := F.reduce4 (words4 0 (c 0) (c 1) (c 2))
  fun k ↦ match k with
    | 0 => c
    | 1 => c1
    | _ => F.reduce4 (words4 0 (c1 0) (c1 1) (c1 2))

/-- `PowerField::split_row`: the split constants of a row's entries, `k`-th of entry `j` at row
`k` of three, each laid out by word. -/
def splitRow (row : Nat → Nat) (width : Nat) : Nat → Nat := fun n ↦
  if n < 9 * width then
    F.split (get row width (n % (3 * width) % width)) (n / (3 * width)) (n % (3 * width) / width)
  else 0

/-- `power::add_split`: `product += a·c` unreduced, `c` by its split constants: word `k` of `a`
times `c·x^(64k)`. -/
def addSplit (product a : Nat → Nat) (sp : Nat → Nat → Nat) : Nat → Nat :=
  (List.range 3).foldl (fun acc k ↦ addMul 1 3 (fun _ ↦ a k) (sp k) acc) product

/-- `PowerField::mul_split`: `a` times the element whose split constants are `sp`, reduced. -/
def mulSplit (a : Nat → Nat) (sp : Nat → Nat → Nat) : Nat → Nat :=
  F.reduce4 (addSplit (fun _ ↦ 0) a sp)

/-- `power::quad_terms`: the factors `quad_sums` sums, from `b = a·T1`, `y = T2` and `c`. -/
def quadTerms (b y : Fin 4 → Nat → Nat) (c : Nat → Nat) : Fin 8 → (Nat → Nat) × (Nat → Nat) :=
  let b02 := add (b 0) (b 2)
  let b13 := add (b 1) (b 3)
  let y02 := add (y 0) (y 2)
  let y13 := add (y 1) (y 3)
  fun m ↦ match m with
    | 0 => (add (b 0) c, y 0)
    | 1 => (add (b 0) (b 1), add (y 0) (y 1))
    | 2 => (add (b 2) c, y 2)
    | 3 => (add (b 2) (b 3), add (y 2) (y 3))
    | 4 => (add (b 1) c, y 1)
    | 5 => (b02, y02)
    | 6 => (b13, y13)
    | 7 => (add b02 b13, add y02 y13)

/-- `PowerField::quad_sums_portable`: the eight sums, six words each, over the entries `r + o`
of `width / run` runs, run `idx` reading `T1` and `T2` from the sources `src idx`. -/
def quadSumsPortable (a c : Nat → Nat) (t : Fin 4 → Nat → Nat) (width run : Nat)
    (src : Nat → Nat × Nat) : Fin 8 → Nat → Nat :=
  (List.range (width / run)).foldl (fun sums idx ↦
    (List.range run).foldl (fun sums o ↦
      let r := run * idx
      let w : Nat → Nat → Nat := fun k ↦ get (fun n ↦ a (3 * k * width + n)) width (r + o)
      let b : Fin 4 → Nat → Nat := fun i ↦ F.mulSplit (get (t i) width ((src idx).1 + o)) w
      let y : Fin 4 → Nat → Nat := fun i ↦ get (t i) width ((src idx).2 + o)
      let terms := quadTerms b y (get c width (r + o))
      fun m ↦ addMul 3 3 (terms m).1 (terms m).2 (sums m)) sums)
    fun _ _ ↦ 0

/-- `PowerField::fold_row_portable`: entry `j` is `lo[j] + Σ_b weight_b·(lo[j] + row_b[j])`, the
products summed unreduced and reduced once, over the `N` rows and weights `others b`. -/
def foldRowPortable (dst lo : Nat → Nat) (N : Nat) (others : Nat → (Nat → Nat) × (Nat → Nat))
    (width : Nat) : Nat → Nat :=
  setRow dst width fun j ↦
    let l := get lo width j
    let product := (List.range N).foldl (fun acc b ↦
      addSplit acc (add l (get (others b).1 width j)) (F.split (others b).2)) fun _ ↦ 0
    add l (F.reduce4 product)

/-- `PowerField::reduce_row_portable`: each entry of a row of four-word polynomials, reduced. -/
def reduceRowPortable (dst wide : Nat → Nat) (width : Nat) : Nat → Nat :=
  setRow dst width fun j ↦ F.reduce4 (get wide width j)

/-- What `PowerField::new` gives at `s` that the kernels need: the constants are words, the
modulus is `s^192` (`PowerBasis::to_poly`'s contract), and Barrett's quotient of a word at
`x^192` is exact: the remainder term's top word cancels it. -/
structure Valid (s : E) : Prop where
  modulus_words : Words 3 F.modulus
  barrett_words : Words 3 F.barrett
  modulus_at : wordsAt 3 F.modulus s = s ^ 192
  exact : ∀ h < 2 ^ 64, F.rem h 3 = F.quot h ^^^ h

end PowerField

end

end ProverAsm.Model.KeccakGkr.Power
