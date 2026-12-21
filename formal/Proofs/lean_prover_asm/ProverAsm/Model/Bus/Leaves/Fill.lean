module

public import ProverAsm.Model.Bus.Leaves.Block

/-!
# Filling a block's leaves, and the products of four

`LeafBlock::fill(z0, out, cols)` writes the leaves of rows `z0 ..` into `out`: the identity on
the padding rows (from `rows` on), the real rows four at a time by `fill_lanes` (the `x4` kernels
of the `avx2` tier: per lane, `Σ c·source` then the constant part, the index column stepped by
`g^4`), the remaining real rows one at a time (`leaf`, the index stepped by `mul_by_g`). An `onto`
block adds its leaves onto those `out` holds. `gkr::products_into` writes the product
`(a·b)·(c·d)` of each four-tuple; `padded_products` also writes an incomplete last tuple's
product, `iter().product()`.

Buffers are arrays of `Option E`: `none` is a `MaybeUninit` slot not yet written, and a sum or
product that reads one is `none`, so a model output that is all `some` read only written slots.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters

/-- The slots `fr ..< stop` of `a` set to `some 1` (`fill(MaybeUninit::new(F192::ONE))`). -/
def fillOnes (a : Array (Option E)) (fr stop : Nat) : Array (Option E) :=
  Array.ofFn (n := a.size) fun p ↦ if fr ≤ p.1 ∧ p.1 < stop then some 1 else a[p]

/-- `src` copied into `dst` from slot `pos` (`stream.copy(dst.slice(at, len), src)`, and the
writes into a `&mut dst[at..]`). -/
def writeAt (dst : Array (Option E)) (pos : Nat) (src : Array (Option E)) : Array (Option E) :=
  Array.ofFn (n := dst.size) fun p ↦ if pos ≤ p.1 ∧ p.1 < pos + src.size then src[p.1 - pos]! else dst[p]

/-- `lanes::N`: the `x4` kernels' lane count on the `avx2` tier. -/
abbrev lanesN : Nat := 4

namespace LeafBlock

/-- One `fill_lanes` step's leaves, rows `z .. z + 4`, `index` their index column: per lane the
terms' sum, then the constant part. -/
def laneLeaves (lb : LeafBlock) (cols : Array (Array K)) (z : Nat) (index : Array K) : Array E :=
  Array.ofFn (n := lanesN) fun i ↦ termsSum lb.terms cols (z + i.1) index[i.1]! + lb.constPart

/-- A slot's write in `fill_lanes`: the leaf, or with `onto` the leaf plus the slot's content. -/
def laneSlot (lb : LeafBlock) (leaf : E) (x : Option E) : Option E :=
  if lb.onto then x.map (leaf + ·) else some leaf

/-- One step `k` of `fill_lanes`: rows `z0 + 4k ..` of the four lanes, then the index column
stepped by `g^4`. -/
def laneStep (lb : LeafBlock) (cols : Array (Array K)) (z0 : Nat)
    (st : Array (Option E) × Array K) (k : Nat) : Array (Option E) × Array K :=
  let leaves := lb.laneLeaves cols (z0 + lanesN * k) st.2
  ((List.range lanesN).foldl
      (fun out i ↦ out.set! (lanesN * k + i) (lb.laneSlot leaves[i]! out[lanesN * k + i]!)) st.1,
    st.2.map (· * g ^ lanesN))

/-- `fill_lanes(z0, out, cols)` on the `real` first slots: `real / 4` steps of four rows. -/
def fillLanes (lb : LeafBlock) (z0 : Nat) (cols : Array (Array K)) (out : Array (Option E))
    (real : Nat) : Array (Option E) :=
  ((List.range (real / lanesN)).foldl (lb.laneStep cols z0)
    (out, Array.ofFn (n := lanesN) fun i ↦ g ^ (z0 + i.1))).1

/-- A slot's write in `fill`'s scalar loop: the leaf, or with `onto` the slot's content plus the
leaf. -/
def rowSlot (lb : LeafBlock) (leaf : E) (x : Option E) : Option E :=
  if lb.onto then x.map (· + leaf) else some leaf

/-- One step `j` of `fill`'s scalar loop, at slot `done + j`: its leaf, then the index column
times `g` (`mul_by_g`). -/
def rowStep (lb : LeafBlock) (cols : Array (Array K)) (z0 done : Nat) (st : Array (Option E) × K)
    (j : Nat) : Array (Option E) × K :=
  (st.1.set! (done + j) (lb.rowSlot (lb.leaf (z0 + (done + j)) cols st.2) st.1[done + j]!), st.2 * g)

/-- `fill(z0, out, cols)`: padding rows the identity, then `fill_lanes`, then the scalar rows. -/
def fill (lb : LeafBlock) (z0 : Nat) (out : Array (Option E)) (cols : Array (Array K)) :
    Array (Option E) :=
  let real := min (lb.rows - z0) out.size
  let out := fillOnes out real out.size
  let out := lb.fillLanes z0 cols out real
  let done := lanesN * (real / lanesN)
  ((List.range (real - done)).foldl (lb.rowStep cols z0 done) (out, g ^ (z0 + done))).1

end LeafBlock

/-- The product `(a·b)·(c·d)` of a four-tuple (`mul2` then the product of the halves). -/
def prod4 (a b c d : Option E) : Option E := do
  pure ((← a) * (← b) * ((← c) * (← d)))

/-- `gkr::products_into(current, out)`: `out[r]` the product of `current[4r .. 4r + 4]`, for
`r < current.len() / 4`. -/
def productsInto (cur out : Array (Option E)) : Array (Option E) :=
  (List.range (cur.size / 4)).foldl
    (fun o r ↦ o.set! r (prod4 cur[4 * r]! cur[4 * r + 1]! cur[4 * r + 2]! cur[4 * r + 3]!)) out

/-- `iter().product()`: the product from `1`, left to right. -/
def prodOpt (xs : List (Option E)) : Option E :=
  xs.foldl (fun a x ↦ do pure ((← a) * (← x))) (some 1)

/-- `padded_products(src, dst)`: the products of the whole four-tuples, then, when `dst` has one
more slot, the product of the incomplete last tuple. -/
def paddedProducts (src dst : Array (Option E)) : Array (Option E) :=
  let full := src.size / 4
  let dst := productsInto (src.extract 0 (4 * full)) dst
  if full < dst.size then dst.set! full (prodOpt (src.extract (4 * full) src.size).toList) else dst

end ProverAsm.Model.Bus.Leaves

end
