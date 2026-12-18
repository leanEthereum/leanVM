/-
  LeanVM.Dsl.Mem

  Memory in the embedded guest language beyond loads and stores: `addr` pointers to frame runs,
  shifted pointers materialized as the zkDSL's lowering makes them, heap buffers with a static size whose
  slices are bounds-checked by a proof, runtime-start heap slices, `StackBuf` slices, dynamic
  `HeapBuf`s and constant arrays.
-/

module

public import LeanVM.Dsl.Hints

/-!
# Memory

A pointer is a runtime value; what the zkDSL keeps symbolic, a pointer shifted by a constant
power of `g`, is a Lean pair here, made a value only where one is needed, as the zkDSL's lowering
makes it (`B.shifted`): the base itself (a `use`), or a product with the constant from the nearest
pointer of the same base already made in this scope. A heap access folds its constant offset into the
instruction up to `foldMax`, else materializes the pointer (`B.ptrAt`).

An `addr` pointer names its frame run and no value (`B.addr`, `Kind.unnamed`): a `DEREF` through it at a
constant offset is the run's cell (`B.deref`), and it is made a value, shifted or not, as the `addr` of the run
from that cell on, once per scope (`B.matAddr`).

A `HeapBuf n` carries its size in its type: a slice or an element at a compile-time offset takes a
proof that it lies inside, the whole span of a slice at once, as the zkDSL's lowering checks it
at compile time (main's b18e7d3c). A runtime-start slice `buf[i:i + k]` is the product `buf · i`
with the constant offset folded (`B.sliceRt`), unchecked at compile time as in the zkDSL.
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core LeanVM.Compiler

@[expose] public section

/-- The largest offset a `DEREF` folds. -/
def foldMax : Nat := 2 ^ 16

/-- A heap buffer of `n` words. -/
structure HeapBuf (n : Nat) where
  p : Word
  deriving Inhabited

/-- Frame cells `lo ..< lo + len` of a `StackBuf`, as a hint's destination. -/
def stackSlice (run : List V) (lo len : Nat) (_h : lo + len ≤ run.length := by decide) : Dest :=
  .stack ((run.drop lo).take len)

/-- Element `i` of a constant array, as a field word: its three limbs. -/
def arrWord (a : List (Nat × Nat × Nat)) (i : Nat) : E :=
  let c := a.getD i (0, 0, 0)
  word c.1 c.2.1 c.2.2

/-- Element `i` of a constant array, as an integer (one whose top limb is zero). -/
def arrInt (a : List (Nat × Nat × Nat)) (i : Nat) : Nat :=
  let c := a.getD i (0, 0, 0)
  c.1 + c.2.1 * 2 ^ 64

namespace B

/-- An `addr` atom, which is no instruction: a pending hint stays pending. -/
def frameAddr (p : V) (run : List V) : B Unit := modify fun st =>
  { st with out := st.out.push (.atom (.frameAddr p run)), trace := st.trace.push .emit }

/-- `addr(run)`: a pointer to a frame run, which names it and no value until it is made one (`matAddr`). -/
def addr (run : List V) : B Word := do
  let p ← fresh .unnamed
  modify fun st => { st with addrRuns := (p, run) :: st.addrRuns }
  return ⟨p⟩

/-- The materializations of `p` in this scope. -/
def matsOf (p : V) : B (List Mat) := return (((← get).mats.find? (·.1 == p)).map (·.2)).getD []

/-- The `addr` pointer `p` of the run `cells`, shifted by `k`, as a value: the `addr` of the run from cell `k`
on, made once per scope (the compiler's own cell, `Scope::mat_cells`). -/
def matAddr (p : V) (cells : List V) (k : Nat) : B Word := do
  let mats ← matsOf p
  if let some m := mats.find? (·.exp == k) then return ⟨m.out⟩
  let o ← fresh .addr
  frameAddr o (cells.drop k)
  modify fun st => { st with mats := (p, mats ++ [⟨k, o, o, 0⟩]) :: st.mats.filter (·.1 != p) }
  return ⟨o⟩

/-- The pointer `p · g^k` as a value. -/
def shifted {τ : Ty} (p : Var τ) (k : Nat) : B Word := do
  if let some cells ← addrRun? p.v then return ← matAddr p.v cells k
  if k = 0 then return (← use p).word
  let st ← get
  let mats := ((st.mats.find? (·.1 == p.v)).map (·.2)).getD []
  if let some m := mats.find? (·.exp == k) then
    let c ← const (gpowE m.dist)
    return ← mul (⟨m.src⟩ : Word) c
  let best : Option Mat := if st.consts.contains (gpowE k) then none else
    mats.foldl (fun b m =>
      if m.exp < k && st.consts.contains (gpowE (k - m.exp)) && b.all (·.exp < m.exp) then some m
      else b) none
  let (src, dist) := match best with
    | some m => (m.out, k - m.exp)
    | none => (p.v, k)
  let c ← const (gpowE dist)
  let o ← mul (⟨src⟩ : Word) c
  modify fun st => { st with
    mats := (p.v, mats ++ [⟨k, o.v, src, dist⟩]) :: st.mats.filter (·.1 != p.v) }
  return o

/-- A pointer and a folded offset addressing `p · g^off`: the offset itself up
to `foldMax`, else the pointer times `g^off` at offset `0`. -/
def ptrAt {τ : Ty} (p : Var τ) (off : Nat) : B (Word × Nat) :=
  if off ≤ foldMax then pure (p.word, off)
  else const (gpowE off) >>= fun c => mul p c >>= fun q => pure (q, 0)

/-- A heap buffer of `n` words (`HeapBuf(n)`). -/
def heap (n : Nat) : B (HeapBuf n) := do
  return ⟨← heapBuf n⟩

/-- `HeapBuf(e)` with the size in the exponent of the runtime value `size`. -/
def heapBufDyn {τ : Ty} (size : Var τ) : B Word := do
  let p ← fresh
  hint (.allocDyn p size.v)
  return ⟨p⟩

/-- A runtime-start heap slice `buf[i:i + len]`: the pointer `p · i`, `off` the constant exponent
folded with it. -/
def sliceRt {σ τ : Ty} (p : Var σ) (i : Var τ) (off len : Nat) : B Dest := do
  let q ← mul p i
  return .heap q.v off len

end B

namespace HeapBuf

variable {n : Nat}

/-- Words `lo ..< lo + len` of the buffer, the whole span inside it, as a hint's destination. -/
def slice (b : HeapBuf n) (lo len : Nat) (_h : lo + len ≤ n := by decide) : B Dest := do
  let (q, o) ← B.ptrAt b.p lo
  return .heap q.v o len

/-- Word `k` of the buffer. -/
def get (b : HeapBuf n) (k : Nat) (_h : k < n := by decide) : B Word := do
  let (q, o) ← B.ptrAt b.p k
  B.load q o

/-- Store `v` at word `k` of the buffer. -/
def put {τ : Ty} (b : HeapBuf n) (k : Nat) (v : Var τ) (_h : k < n := by decide) : B Unit := do
  let (q, o) ← B.ptrAt b.p k
  B.store q o v

end HeapBuf

end
end LeanVM.Dsl
