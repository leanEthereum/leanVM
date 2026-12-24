module

public import ProverAsm.Contract.Sort.Unstable

/-!
# The `pcs` crate's unstable sorts, by contract

Two element types reach `core::slice::sort::unstable` from the `pcs` crate, each with its own monomorphs, in the pinned
`x86v3clmul` tier (`rustc_prover/shim/asm/prover-x86v3clmul.s`, its line numbers below):

| function | element | order | called by |
| --- | --- | --- | --- |
| `ipnsort<usize>` | 8 bytes | `<` | `sort_unstable()` from `21`: `table_sumcheck::prove`'s `used` (asm 124065), `CutTree::groups` (295188), `LigeroWitness::open` (291753), `recursive_prover_with_prepared_basis` (273119), `transpose_forward_ntt_sparse_ext`'s closure's `blocks` (299439) |
| `ipnsort<(usize, F192)>` | 32 bytes, the `usize` at `0` | by the `usize` | `transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key(\|&(p, _)\| p)` from `21`, inlined into `recursive_prover_with_prepared_basis` (273138) |

Each call site tests the length against `21` first (`cmpq $21`, `jae`: asm 123910, 294999, 291504, 272553, 299265 and
272604); below `21` elements `sort_unstable` sorts inline and calls no `ipnsort`. `table_sumcheck::prove` is
`lean_vm_core`'s, and calls `pcs`'s monomorph.

As `Specs`' `ipnsort`s, each scans the presorted run, reverses a strictly descending one and otherwise tail-calls its
`quicksort` with the limit `2 ilog2 (len | 1) ≤ 126` (ECX) and no ancestor pivot (RDX `0`). The quicksorts call, of
the same monomorph (`Unstable`'s shapes):

| function | `usize` | `(usize, F192)` |
| --- | --- | --- |
| `heapsort(v, len)`, the limit spent | tail call (`heapsortUsizeLabel`) | tail call (`heapsortUsizeELabel`) |
| `median3_rec(a, b, c, n)`, from `64` elements | call | call |
| the small sort, below `33` elements | inlined | `small_sort_general` (tail call) |
| `quicksort` on the left part | call | call |

The contracts, in `Unstable`'s shapes, `UsizeAt` and `UsizeEAt` the elements:

- `quicksort<usize>`: `QuicksortSpec quicksortUsizeLabel rt S UsizeAt 8 (· ≤ ·) L`;
- `median3_rec<usize>`: `Median3Spec median3UsizeLabel rt S UsizeAt 8`;
- `quicksort<(usize, F192)>`: `QuicksortSpec quicksortUsizeELabel rt S UsizeEAt 32 (fun x y ↦ x.1 ≤ y.1) L`;
- `median3_rec<(usize, F192)>`: `Median3Spec median3UsizeELabel rt S UsizeEAt 32`;
- `small_sort_general<(usize, F192)>`: `UnstableSpec smallSortUsizeELabel rt S UsizeEAt 32 0 32 (fun x y ↦ x.1 ≤ y.1)`.

The frames, with the return address: `ipnsort` none (it tail-calls); `quicksort<usize>` `384` bytes (six pushes and
`328`), `quicksort<(usize, F192)>` `96` (six pushes and `40`); each `median3_rec` `64` a level (seven pushes);
`small_sort_general` `1664` (six pushes and `1608`, its scratch); `heapsort<usize>` none, `heapsort<(usize, F192)>`
the `40` bytes below RSP (its swap's `vmovups`). `quicksort<usize>` (its inlined small sort) and `small_sort_general`
call `memcpy` through its GOT slot and `panic_on_ord_violation` (a stop entry); `quicksort<(usize, F192)>` calls
neither.

Each writes only its slice and its stack (`SortPost`, `Median3Post`: `RtPost` with the runtime's state the caller's).
-/

@[expose] public section

namespace ProverAsm.Contract.Sort

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-! ## Labels -/

/-- `ipnsort<usize, lt>` in `pcs_x86v3clmul` (`Std.UsizeLt`). -/
def ipnsortUsizeLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable7ipnsortjNvYjNtNtB8_3cmp10PartialOrd2ltECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `quicksort<usize, lt>` in `pcs_x86v3clmul` (`Std.UsizeLt4`). -/
def quicksortUsizeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable9quicksort9quicksortjNvYjNtNtBa_3cmp10PartialOrd2ltECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `median3_rec<usize, lt>` in `pcs_x86v3clmul` (`Std.UsizeLt2`). -/
def median3UsizeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recjNvYjNtNtBa_3cmp10PartialOrd2ltECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `ipnsort<(usize, F192), _>` for `transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key(|&(p, _)| p)`
(`Whir.TransposeForwardNttSparseExtClosure0Closure0`). -/
def ipnsortUsizeELabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable7ipnsortTjNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192ENCINvMB6_SBT_20sort_unstable_by_keyjNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_ext0E0EB2D_"

/-- `quicksort<(usize, F192), _>` (`Whir.TransposeForwardNttSparseExtClosure0Closure05`). -/
def quicksortUsizeELabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable9quicksort9quicksortTjNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192ENCINvMB8_SB17_20sort_unstable_by_keyjNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_ext0E0EB2S_"

/-- `median3_rec<(usize, F192), _>` (`Whir.TransposeForwardNttSparseExtClosure0Closure02`). -/
def median3UsizeELabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192ENCINvMB8_SB14_20sort_unstable_by_keyjNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_ext0E0EB2P_"

/-- `small_sort_general<(usize, F192), _>` (`Whir.TransposeForwardNttSparseExtClosure0Closure03`). Its one caller,
`quicksort<(usize, F192)>`, tail-calls it (asm 241336) only below `33` elements: its entry tests `cmpq $33, %rsi`
and takes `jae` to the partition (asm 241316), so the contract is `UnstableSpec` from `0` to `32` elements. -/
def smallSortUsizeELabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort18small_sort_generalTjNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192ENCINvMB8_SB1f_20sort_unstable_by_keyjNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_ext0E0EB30_"

/-! ## The `ipnsort`s -/

/-- **`ipnsort<usize>`'s contract**: `21` or more `usize`s, sorted by `≤`. -/
def IpnsortUsizeSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! ipnsortUsizeLabel) (SortPre rt S σ UsizeAt 8 21 xs)
    (SortPost rt S σ UsizeAt 8 (List.Pairwise (· ≤ ·)) xs)

/-- **`ipnsort<(usize, F192)>`'s contract**: `21` or more pairs, sorted by the `usize`. -/
def IpnsortUsizeESpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! ipnsortUsizeELabel) (SortPre rt S σ UsizeEAt 32 21 xs)
    (SortPost rt S σ UsizeEAt 32 (List.Pairwise fun x y ↦ x.1 ≤ y.1) xs)

end ProverAsm.Contract.Sort

end
