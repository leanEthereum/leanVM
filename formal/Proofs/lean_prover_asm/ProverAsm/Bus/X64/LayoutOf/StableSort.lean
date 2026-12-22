module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Whir.Layout
public import Bridge.Elf.X64.Spec.Got

/-!
# Rust's stable sort, by contract

`core::slice::sort::stable::driftsort_main` is monomorphized for each element type and comparison,
so each instance has its own machine code and proof; their contracts share one shape here. A slice
of `n` elements of `w` words each (`ElemsAt`), compared by a Boolean order `le` on elements, ends as
`xs.mergeSort le`: Lean's `mergeSort` is stable, and for a total preorder (`SortOrder le`) a stable
sort's result is unique, so the contract fixes the slice even when `le` is not antisymmetric
(`sort_by` on a key with ties). The return takes a proof of `SortOrder le`: an instance proves it
for its order.

- `StableSortPre`: the slice at RDI, its length in RSI, the closure at RDX as `Env` says, the slice and
  the caller's `areas` apart, off the stack, none the runtime's; the GOT slots of `got`, none the
  runtime's; the direction flag clear.
- `StableSortPost`: memory changes only in the slice (`RtPost`), which the runtime does not take; the
  live blocks as they were; the slice holds `xs.mergeSort le`, `le` a total preorder.

Instances: `BTreeMap<usize, u64>::from_iter`'s `driftsort_main` (`PairDriftsortSpec`: pairs, by their
first word). `stack_offsets`' (`StackOffsets.DriftsortSpec`) is `w = 1`, by `KeyLe sizes`, a total
order on indices whose sorted permutation is unique.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

/-- `xs`, elements of `w` words each, at `a`, end to end. -/
def ElemsAt (d : DataMem) (a : BitVec 64) (w : Nat) (xs : List (List Nat)) : Prop :=
  (∀ x ∈ xs, x.length = w) ∧ UsizesAt d a xs.flatten

/-- The GOT slots of `syms` hold their functions' addresses, apart from the stack and the areas, none
of them the runtime's. -/
def SlotsOwn [Kraken.Labels] (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat))
    (syms : List Label) (m : MachineData) : Prop :=
  GotAt m S areas syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬ σ.own (off (gotAddr l) i)

/-- A stable sort's entry, with the runtime at `σ` and `S` bytes of stack: `xs` (`w` words each) at
RDI, its length in RSI, the closure at RDX as `Env` says; the slice and `areas` apart, off the stack,
none the runtime's; the GOT slots of `got`; the direction flag clear. -/
def StableSortPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (w : Nat)
    (Env : DataMem → BitVec 64 → Prop) (areas : List (BitVec 64 × Nat)) (got : List Label)
    (xs : List (List Nat)) (m : MachineData) : Prop :=
  let v := reg m .rdi
  RtPre rt S σ m ∧ ElemsAt m.dmem v w xs ∧ (reg m .rsi).toNat = xs.length ∧ Env m.dmem (reg m .rdx) ∧
    Regions σ m S ((v, 8 * w * xs.length) :: areas) ∧
    SlotsOwn σ S ((v, 8 * w * xs.length) :: areas) got m ∧ m.df = false

/-- `le` is a total preorder: of two elements one is before the other, and it is transitive. -/
structure SortOrder (le : List Nat → List Nat → Bool) : Prop where
  total : ∀ a b, le a b || le b a
  trans : ∀ a b c, le a b → le b c → le a c

/-- A stable sort's return, `le` a total preorder: memory changes only in the slice, which the runtime does not take and
which holds `xs.mergeSort le`; the live blocks as they were; the direction flag clear. -/
def StableSortPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (w : Nat)
    (le : List Nat → List Nat → Bool) (_ : SortOrder le) (xs : List (List Nat)) (m m' : MachineData) : Prop :=
  let v := reg m .rdi; let n := 8 * w * xs.length
  ∃ σ' : RtState, RtPost rt S σ σ' (InRange v n) m m' ∧ (∀ x, InRange v n x → ¬ σ'.own x) ∧
    σ'.live = σ.live ∧ ElemsAt m'.dmem v w (xs.mergeSort le) ∧ m'.df = false

/-! ## `BTreeMap<usize, u64>::from_iter`'s sort -/

/-- `core::slice::sort::stable::driftsort_main` for `BTreeMap<usize, u64>::from_iter`'s
`sort_by(|a, b| a.0.cmp(&b.0))`. -/
def pairDriftsortLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBZ_7sort_byNCINvXs1o_NtNtNtB1b_11collections5btree3mapINtB1X_8BTreeMapjyEINtNtNtNtB8_4iter6traits7collect12FromIteratorBZ_E9from_iterINtNtNtB2U_8adapters3zip3ZipINtNtNtB1b_3vec9into_iter8IntoIterjEIB4e_yEEE0E0INtB4i_3VecBZ_EECs2L9M1WNSt1a_8verifier"

/-- The C functions the pair sort calls through their GOT slots: its buffer, above `256` elements,
and its runs' copies. -/
def pairDriftsortGot : List Label := ["malloc", "free", "memcpy"]

/-- A `(usize, u64)` pair before another: its first word not above the other's (`a.0 <= b.0`;
`sort_by` with `a.0.cmp(&b.0)` is stable, so equal keys keep their order). -/
def pairLe (a b : List Nat) : Bool := decide (a.headD 0 ≤ b.headD 0)

/-- `pairLe` is a total preorder. -/
theorem pairLe_order : SortOrder pairLe where
  total a b := by simp only [pairLe, Bool.or_eq_true, decide_eq_true_eq]; omega
  trans a b c hab hbc := by simp only [pairLe, decide_eq_true_eq] at hab hbc ⊢; omega

/-- **The pair sort's contract**: `xs`, pairs, sorted stably by their first word. The closure is
zero-sized: RDX is not read. -/
def PairDriftsortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! pairDriftsortLabel)
    (StableSortPre rt S σ 2 (fun _ _ ↦ True) [] pairDriftsortGot xs)
    (StableSortPost rt S σ 2 pairLe pairLe_order xs)

end ProverAsm.Bus.X64.LayoutOf

end
