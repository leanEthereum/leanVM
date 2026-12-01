# Inventory of the faithful image (batch G0)

The image is `guest/`'s, sha256 `8174ecc22341b43a41eceb4add848e61a07815d17e215516ca2192b1783b84e5` (`imageF.sha256`), lifted into `Rv64mc/GenF/` by `scripts/regen.sh`. "Today's" is the legacy image `d58fd6eb...` (`image.sha256`, `Rv64mc/Gen/`), the one the current end theorems are about. Functions are matched by `gen.py`'s key (the demangled name without crate disambiguators), so a match means the same source function. Instructions are 32-bit code words. Back-edges are `campaign/scripts/callgraph.py`'s count: a `Lgoto` or `Lcond` of the template to a label at or before it. Height is 0 for a leaf, else one more than the highest callee.

Regenerate the call graph with `python3 -I campaign/scripts/callgraph.py . OUT.json GenF` (`Gen` for today's) from `formal/rv64mc`, after `scripts/regen.sh`.

**Owed to F1:** the faithful image has no `Layouts.lean` (rustc's type layouts, which `Gen/Layouts.lean` gives today's proofs). `scripts/type-layouts.sh` probes a copy of the crate's source and serves the legacy guest only; F1 adapts it to `guest/` (or replaces it) for the layouts its heap framework needs, and the switch commit drops its legacy form with `guest-legacy/`.

## Summary

| | faithful | today |
| --- | --- | --- |
| functions in the image (lift) | 143 | 230 |
| functions reached from `_start` (templates) | 137 | 230 |
| instructions reached | 45,007 | 20,888 |
| back-edges | 587 | 361 |
| functions over 2,000 / 1,000 to 2,000 / 300 to 1,000 / 100 to 300 / up to 100 instructions | 4 / 10 / 17 / 40 / 66 | 0 / 0 / 11 / 55 / 164 |
| largest function | `verify_bus_balance`, 3,601 | `verify_bus_balance`, 949 |
| greatest height | 16 (`main`) | 17 (`main`) |
| functions without a back-edge | 54 | 126 |
| recursion | none | none |

The six functions of the image that `_start` does not reach are `core::fmt`'s (`Formatter::pad_integral` and its `write_prefix`, `str::count::do_count_chars`, `usize as Display`, `LayoutError as Debug`, `*mut u8 as Debug`), 575 instructions that only panic messages' data reference. They never run and have no template (`gen.py`).

Matched to today:

| | functions | instructions (faithful) |
| --- | --- | --- |
| identical template (modulo the namespace and data names): `_start`, `halt`, `memcmp`, `memcpy`, `memmove`, `slice_index_fail`, `panic_bounds_check`, `assert_failed_inner` | 8 | 36 |
| same source function, template changed | 106 | 43,794 |
| new (no function of today has the key) | 23 | 1,177 |
| today's functions with no faithful counterpart (inlined into their callers, or gone) | 116 | 8,859 (today's) |

The allocator is two new functions: `HoleList::allocate_first_fit` (79 instructions, 4 back-edges, a leaf) and `HoleList::deallocate` (166, 6 back-edges, height 3).

## By height

| height | functions | instructions | back-edges |
| --- | --- | --- | --- |
| 0 | 11 | 1,488 | 38 |
| 1 | 12 | 1,904 | 10 |
| 2 | 17 | 947 | 6 |
| 3 | 18 | 3,257 | 27 |
| 4 | 25 | 6,303 | 77 |
| 5 | 7 | 1,384 | 17 |
| 6 | 11 | 551 | 5 |
| 7 | 14 | 6,268 | 89 |
| 8 | 5 | 2,542 | 20 |
| 9 | 7 | 11,334 | 119 |
| 10 | 3 | 1,766 | 31 |
| 11 | 1 | 173 | 4 |
| 12 | 1 | 883 | 18 |
| 13 | 1 | 2,823 | 37 |
| 14 | 1 | 1,448 | 54 |
| 15 | 1 | 1,345 | 18 |
| 16 | 1 | 581 | 17 |

`_start` (10 instructions) calls `main` and has no height.

## Every reached function

Bottom-up by height, largest first within a height. "today" and "today's back-edges" are those of the function of the same key in the legacy image.

| height | module (`Rv64mc.GenF.`) | instructions | back-edges | callees | vs today | today | today's back-edges | function |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | `Verifier.Multilinear.MultilinearEvalK` | 492 | 0 | 0 | changed | 110 | 1 | `verifier::multilinear::multilinear_eval::<verifier::field::K> @verifier` |
| 0 | `CompilerBuiltins.Mem.Memmove` | 276 | 19 | 0 | changed | 268 | 20 | `compiler_builtins::mem::memmove` |
| 0 | `Verifier.Field.Clmul` | 273 | 0 | 0 | changed | 156 | 0 | `verifier::field::clmul` |
| 0 | `CompilerBuiltins.Mem.Memcpy` | 132 | 9 | 0 | changed | 127 | 10 | `compiler_builtins::mem::memcpy` |
| 0 | `Verifier.RingSwitch.Frobenius8` | 123 | 1 | 0 | changed | 13 | 1 | `verifier::ring_switch::frobenius_8` |
| 0 | `LinkedListAllocator.Hole.HoleList.AllocateFirstFit` | 79 | 4 | 0 | new | - | - | `<linked_list_allocator::hole::HoleList>::allocate_first_fit` |
| 0 | `Memset` | 38 | 3 | 0 | changed | 2 | 0 | `memset` |
| 0 | `Verifier.Keccak.KeccakShape.Segments` | 32 | 0 | 0 | new | - | - | `<verifier::keccak::KeccakShape>::segments` |
| 0 | `Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next` | 27 | 0 | 0 | new | - | - | `<core::iter::adapters::zip::Zip<core::array::iter::IntoIter<usize, 2>, core::array::iter::IntoIter<(u64, u64), 2>> as core::iter::adapters::zip::ZipImpl<core::array::iter::IntoIter<usize, 2>, core::array::iter::IntoIter<(u64, u64), 2>>>::next @verifier` |
| 0 | `Memcmp` | 12 | 1 | 0 | identical | 12 | 1 | `memcmp` |
| 0 | `VerifierRv64.Halt` | 4 | 1 | 0 | identical | 4 | 1 | `verifier_rv64::halt` |
| 1 | `Verifier.Field.K.Inv` | 948 | 3 | 1 | changed | 291 | 0 | `<verifier::field::K>::inv` |
| 1 | `Verifier.Multilinear.Scaler.New` | 293 | 3 | 3 | changed | 9 | 0 | `<verifier::multilinear::Scaler>::new` |
| 1 | `Verifier.Field.E.Pow` | 227 | 2 | 1 | changed | 45 | 2 | `<verifier::field::E>::pow` |
| 1 | `Verifier.Multilinear.IndexMle` | 204 | 1 | 1 | changed | 52 | 1 | `verifier::multilinear::index_mle` |
| 1 | `Verifier.Multilinear.PolyEval` | 101 | 1 | 1 | changed | 39 | 1 | `verifier::multilinear::poly_eval` |
| 1 | `Verifier.Field.E.AsMul.Mul` | 75 | 0 | 1 | changed | 61 | 0 | `<verifier::field::E as core::ops::arith::Mul>::mul` |
| 1 | `Alloc.Boxed.BoxNewUninit` | 24 | 0 | 2 | changed | 11 | 0 | `alloc::boxed::box_new_uninit` |
| 1 | `Rustc.RustAlloc` | 24 | 0 | 2 | new | - | - | `__rustc::__rust_alloc` |
| 1 | `Core.Panicking.PanicNounwindFmt` | 2 | 0 | 1 | changed | 2 | 0 | `core::panicking::panic_nounwind_fmt` |
| 1 | `Core.Panicking.PanicFmt` | 2 | 0 | 1 | changed | 2 | 0 | `core::panicking::panic_fmt` |
| 1 | `Memcpy` | 2 | 0 | 1 | identical | 2 | 0 | `memcpy` |
| 1 | `Memmove` | 2 | 0 | 1 | identical | 2 | 0 | `memmove` |
| 2 | `Verifier.Hash.KeccakF` | 390 | 2 | 2 | changed | 391 | 2 | `verifier::hash::keccak_f` |
| 2 | `Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal` | 200 | 4 | 3 | changed | 188 | 4 | `<verifier::layout::Form as alloc::vec::spec_from_elem::SpecFromElem>::from_elem::<alloc::alloc::Global> @verifier` |
| 2 | `Verifier.Layout.Prod` | 78 | 0 | 3 | changed | 43 | 0 | `verifier::layout::prod` |
| 2 | `Verifier.Layout.Col` | 68 | 0 | 3 | changed | 34 | 0 | `verifier::layout::col` |
| 2 | `Verifier.Bus.VerifyBusBalance.Closure0` | 61 | 0 | 3 | changed | 52 | 0 | `verifier::bus::verify_bus_balance::{closure#0} @verifier` |
| 2 | `Alloc.Vec.VecE.AsClone.Clone` | 43 | 0 | 3 | changed | 49 | 0 | `<alloc::vec::Vec<verifier::field::E> as core::clone::Clone>::clone @verifier` |
| 2 | `Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From` | 41 | 0 | 3 | changed | 28 | 0 | `<alloc::vec::Vec<verifier::bus::ColumnClaim> as core::convert::From<[verifier::bus::ColumnClaim; 2]>>::from @verifier` |
| 2 | `Alloc.Vec.VecAnyAny.Remove.AssertFailed` | 16 | 0 | 1 | changed | 2 | 0 | `<alloc::vec::Vec<_, _>>::remove::assert_failed` |
| 2 | `Alloc.Vec.VecAnyAny.SplitOff.AssertFailed` | 16 | 0 | 1 | changed | 2 | 0 | `<alloc::vec::Vec<_, _>>::split_off::assert_failed` |
| 2 | `Rustc.RdlAllocErrorHandler` | 15 | 0 | 1 | new | - | - | `__rustc::__rdl_alloc_error_handler` |
| 2 | `Alloc.RawVec.CapacityOverflow` | 7 | 0 | 1 | changed | 2 | 0 | `alloc::raw_vec::capacity_overflow` |
| 2 | `Core.Result.UnwrapFailed` | 2 | 0 | 1 | new | - | - | `core::result::unwrap_failed` |
| 2 | `Core.Panicking.Panic` | 2 | 0 | 1 | new | - | - | `core::panicking::panic` |
| 2 | `Core.Slice.Index.SliceIndexFail` | 2 | 0 | 1 | identical | 2 | 0 | `core::slice::index::slice_index_fail` |
| 2 | `Core.Panicking.AssertFailedInner` | 2 | 0 | 1 | identical | 2 | 0 | `core::panicking::assert_failed_inner` |
| 2 | `Core.Panicking.PanicBoundsCheck` | 2 | 0 | 1 | identical | 2 | 0 | `core::panicking::panic_bounds_check` |
| 2 | `Core.Panicking.PanicConst.PanicConstDivByZero` | 2 | 0 | 1 | new | - | - | `core::panicking::panic_const::panic_const_div_by_zero` |
| 3 | `Verifier.Layout.Form.Evaluate` | 834 | 3 | 1 | changed | 16 | 0 | `<verifier::layout::Form>::evaluate` |
| 3 | `Verifier.Hash.KeccakHash` | 665 | 1 | 3 | changed | 136 | 1 | `verifier::hash::keccak_hash` |
| 3 | `Verifier.Field.Scaled.Mul` | 290 | 0 | 1 | changed | 177 | 1 | `<verifier::field::Scaled>::mul` |
| 3 | `Core.Array.TryFromFnNeverShortCircuHc949fc7d` | 228 | 1 | 3 | changed | 110 | 1 | `core::array::try_from_fn::<core::ops::try_trait::NeverShortCircuit<verifier::field::E>, 25, <core::ops::try_trait::NeverShortCircuit<verifier::field::E>>::wrap_mut_1<usize, verifier::keccak::verify_layer::{closure#4}>::{closure#0}> @verifier` |
| 3 | `Verifier.Layout.Table.Constraints` | 186 | 0 | 4 | changed | 11 | 0 | `<verifier::layout::Table>::constraints` |
| 3 | `Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter` | 181 | 2 | 5 | changed | 106 | 1 | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_from_iter_nested::SpecFromIterNested<verifier::field::E, core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::keccak::verify_layer::{closure#5}>>>::from_iter @verifier` |
| 3 | `LinkedListAllocator.Hole.HoleList.Deallocate` | 166 | 6 | 3 | new | - | - | `<linked_list_allocator::hole::HoleList>::deallocate` |
| 3 | `Verifier.Multilinear.StackOffsets` | 137 | 6 | 4 | changed | 122 | 6 | `verifier::multilinear::stack_offsets` |
| 3 | `Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3` | 121 | 0 | 4 | changed | 114 | 4 | `<[usize; 2]>::try_map::<core::ops::try_trait::NeverShortCircuit<verifier::bus::ColumnClaim>, <core::ops::try_trait::NeverShortCircuit<verifier::bus::ColumnClaim>>::wrap_mut_1<usize, verifier::bus::verify_bus_balance::{closure#1}>::{closure#0}> @verifier` |
| 3 | `Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0` | 92 | 2 | 3 | changed | 79 | 1 | `verifier::whir::verify_whir::<verifier::verify_stacked_opening::{closure#1}>::{closure#0} @verifier` |
| 3 | `Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal` | 86 | 3 | 3 | changed | 89 | 2 | `<core::option::Option<verifier::field::E> as alloc::vec::spec_from_elem::SpecFromElem>::from_elem::<alloc::alloc::Global> @verifier` |
| 3 | `Verifier.Transcript.Sponge.Duplex` | 70 | 0 | 4 | changed | 68 | 0 | `<verifier::transcript::Sponge>::duplex` |
| 3 | `Alloc.Vec.SpecFromElem.E.AsSpecFromElem.FromElemGlobal` | 67 | 1 | 4 | changed | 72 | 1 | `<verifier::field::E as alloc::vec::spec_from_elem::SpecFromElem>::from_elem::<alloc::alloc::Global> @verifier` |
| 3 | `Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter` | 67 | 1 | 3 | new | - | - | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_from_iter_nested::SpecFromIterNested<verifier::field::E, core::iter::adapters::map::Map<core::slice::iter::Iter<verifier::field::E>, verifier::bus::verify_bus_balance::{closure#5}>>>::from_iter @verifier` |
| 3 | `Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa` | 32 | 1 | 1 | new | - | - | `<core::slice::iter::Iter<verifier::layout::Table> as core::iter::traits::iterator::Iterator>::fold::<usize, core::iter::adapters::map::map_fold<&verifier::layout::Table, usize, usize, verifier::walk::{closure#2}, <usize as core::iter::traits::accum::Sum>::sum<core::iter::adapters::map::Map<core::slice::iter::Iter<verifier::layout::Table>, verifier::walk::{closure#2}>>::{closure#0}>::{closure#0}> @verifier` |
| 3 | `Core.Iter.Adapters.Zip.ZipChunksEIterE.AsZipImplChunksEIterE.New` | 28 | 0 | 1 | new | - | - | `<core::iter::adapters::zip::Zip<core::slice::iter::Chunks<verifier::field::E>, core::slice::iter::Iter<verifier::field::E>> as core::iter::adapters::zip::ZipImpl<core::slice::iter::Chunks<verifier::field::E>, core::slice::iter::Iter<verifier::field::E>>>::new @verifier` |
| 3 | `Core.Panicking.AssertFailedUsizeUsize` | 5 | 0 | 1 | changed | 3 | 0 | `core::panicking::assert_failed::<usize, usize> @core` |
| 3 | `Rustc.RustAllocErrorHandler` | 2 | 0 | 1 | new | - | - | `__rustc::__rust_alloc_error_handler` |
| 4 | `Verifier.RingSwitch.RingWeight.Evaluate` | 1,057 | 3 | 5 | changed | 10 | 0 | `<verifier::ring_switch::RingWeight>::evaluate` |
| 4 | `Verifier.Multilinear.EqKernel` | 1,012 | 5 | 9 | changed | 102 | 3 | `verifier::multilinear::eq_kernel` |
| 4 | `Verifier.Multilinear.MultilinearEvalE` | 1,009 | 5 | 6 | changed | 146 | 4 | `verifier::multilinear::multilinear_eval::<verifier::field::E> @verifier` |
| 4 | `Verifier.Whir.FoldRow` | 970 | 3 | 3 | changed | 104 | 3 | `verifier::whir::fold_row` |
| 4 | `Verifier.Transcript.Transcript.Merkle` | 376 | 9 | 9 | changed | 148 | 6 | `<verifier::transcript::Transcript>::merkle` |
| 4 | `Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal` | 276 | 12 | 4 | changed | 75 | 1 | `<alloc::vec::Vec<verifier::layout::Form> as alloc::vec::spec_from_elem::SpecFromElem>::from_elem::<alloc::alloc::Global> @verifier` |
| 4 | `Verifier.Keccak.LinearTransposeE` | 203 | 5 | 5 | changed | 196 | 5 | `verifier::keccak::linear_transpose::<verifier::field::E> @verifier` |
| 4 | `Verifier.Bus.BusLayout` | 186 | 6 | 7 | changed | 147 | 3 | `verifier::bus::bus_layout` |
| 4 | `Core.Ptr.DropGlueVecVecForm` | 122 | 6 | 1 | changed | 21 | 1 | `core::ptr::drop_glue::<alloc::vec::Vec<alloc::vec::Vec<verifier::layout::Form>>> @verifier` |
| 4 | `Core.Ptr.DropGlueVecBusBlock` | 122 | 6 | 1 | changed | 21 | 1 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::BusBlock>> @verifier` |
| 4 | `Verifier.Multilinear.Dot` | 114 | 1 | 2 | changed | 44 | 1 | `verifier::multilinear::dot` |
| 4 | `Verifier.Multilinear.EqEval` | 110 | 1 | 2 | changed | 40 | 1 | `verifier::multilinear::eq_eval` |
| 4 | `Core.Ptr.DropGlueVecTStackWeightEE` | 102 | 7 | 1 | changed | 1 | 0 | `core::ptr::drop_glue::<alloc::vec::Vec<(verifier::StackWeight, verifier::field::E)>> @verifier` |
| 4 | `Alloc.RawVec.RawVecInner.FinishGrow` | 97 | 0 | 4 | changed | 66 | 0 | `<alloc::raw_vec::RawVecInner>::finish_grow @verifier` |
| 4 | `Verifier.Transcript.Transcript.GrindCheck` | 88 | 0 | 3 | changed | 42 | 0 | `<verifier::transcript::Transcript>::grind_check` |
| 4 | `Verifier.Field.E.SumChainIntoIterEIntoIterE` | 77 | 2 | 1 | changed | 32 | 4 | `<verifier::field::E>::sum::<core::iter::adapters::chain::Chain<alloc::vec::into_iter::IntoIter<verifier::field::E>, alloc::vec::into_iter::IntoIter<verifier::field::E>>> @verifier` |
| 4 | `Verifier.Transcript.Transcript.NextScalar` | 74 | 0 | 3 | changed | 34 | 0 | `<verifier::transcript::Transcript>::next_scalar` |
| 4 | `Core.Ptr.DropGlueVecTVecEVecEE` | 68 | 2 | 1 | new | - | - | `core::ptr::drop_glue::<alloc::vec::Vec<(alloc::vec::Vec<verifier::field::E>, alloc::vec::Vec<verifier::field::E>)>> @verifier` |
| 4 | `Core.Ptr.DropGlueVecColumnClaim` | 57 | 2 | 1 | new | - | - | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::bus::ColumnClaim>> @verifier` |
| 4 | `Core.Ptr.DropGlueClaim` | 45 | 0 | 1 | new | - | - | `core::ptr::drop_glue::<verifier::keccak::Claim> @verifier` |
| 4 | `Core.Ptr.DropGlueEnumerateIntoIteHf1b15719` | 44 | 2 | 1 | new | - | - | `core::ptr::drop_glue::<core::iter::adapters::enumerate::Enumerate<core::array::iter::IntoIter<(&[verifier::layout::BusBlock], &verifier::bus::BusLayout, alloc::vec::Vec<verifier::field::E>, &[verifier::field::E], verifier::field::E), 3>>> @verifier` |
| 4 | `Core.Ptr.DropGlueBusLayout` | 34 | 0 | 1 | new | - | - | `core::ptr::drop_glue::<verifier::bus::BusLayout> @verifier` |
| 4 | `Core.Ptr.DropGlueRingWeight` | 34 | 0 | 1 | new | - | - | `core::ptr::drop_glue::<verifier::ring_switch::RingWeight> @verifier` |
| 4 | `Verifier.Transcript.Transcript.Sample` | 19 | 0 | 1 | new | - | - | `<verifier::transcript::Transcript>::sample` |
| 4 | `Alloc.Alloc.HandleAllocError` | 7 | 0 | 1 | new | - | - | `alloc::alloc::handle_alloc_error` |
| 5 | `Verifier.Bytecode.Bytecode.Evaluate` | 724 | 7 | 4 | changed | 72 | 0 | `<verifier::bytecode::Bytecode>::evaluate` |
| 5 | `Verifier.Bus.VerifyBusBalance.Closure2` | 167 | 0 | 5 | changed | 145 | 0 | `verifier::bus::verify_bus_balance::{closure#2} @verifier` |
| 5 | `Verifier.ReadOod` | 154 | 5 | 8 | changed | 50 | 0 | `verifier::read_ood` |
| 5 | `Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3` | 136 | 2 | 2 | changed | 79 | 3 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::iter::adapters::zip::Zip<core::slice::iter::Chunks<verifier::field::E>, core::slice::iter::Iter<verifier::field::E>>, verifier::keccak::verify_layer::{closure#3}>> @verifier` |
| 5 | `Verifier.Multilinear.Placement.EqAbove` | 102 | 1 | 6 | changed | 34 | 0 | `<verifier::multilinear::Placement>::eq_above` |
| 5 | `Core.Ptr.DropGlueLayout` | 96 | 2 | 3 | changed | 23 | 0 | `core::ptr::drop_glue::<verifier::layout::Layout> @verifier` |
| 5 | `Alloc.RawVec.HandleError` | 5 | 0 | 2 | changed | 5 | 0 | `alloc::raw_vec::handle_error` |
| 6 | `Verifier.VerifyStackedOpening.Closure1` | 196 | 4 | 9 | changed | 83 | 1 | `verifier::verify_stacked_opening::{closure#1} @verifier` |
| 6 | `Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter` | 69 | 1 | 4 | new | - | - | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_from_iter_nested::SpecFromIterNested<verifier::field::E, core::iter::adapters::map::Map<core::slice::iter::Iter<verifier::multilinear::Placement>, verifier::bus::verify_bus_balance::{closure#3}>>>::from_iter @verifier` |
| 6 | `Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal` | 38 | 0 | 2 | changed | 11 | 0 | `<alloc::raw_vec::RawVecInner<_>>::reserve::do_reserve_and_handle::<alloc::alloc::Global> @verifier` |
| 6 | `Alloc.RawVec.RawVecColumnClaim.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<verifier::bus::ColumnClaim>>::grow_one @verifier` |
| 6 | `Alloc.RawVec.RawVecE.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<verifier::field::E>>::grow_one @verifier` |
| 6 | `Alloc.RawVec.RawVecFoldRound.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<verifier::whir::FoldRound>>::grow_one @verifier` |
| 6 | `Alloc.RawVec.RawVecGluedClaim.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<verifier::whir::GluedClaim>>::grow_one @verifier` |
| 6 | `Alloc.RawVec.RawVecK.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<verifier::field::K>>::grow_one @verifier` |
| 6 | `Alloc.RawVec.RawVecTVecUsizeEE.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<(alloc::vec::Vec<usize>, verifier::field::E)>>::grow_one @verifier` |
| 6 | `Alloc.RawVec.RawVecU16.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<u16>>::grow_one @verifier` |
| 6 | `Alloc.RawVec.RawVecVecForm.GrowOne` | 31 | 0 | 2 | changed | 15 | 0 | `<alloc::raw_vec::RawVec<alloc::vec::Vec<verifier::layout::Form>>>::grow_one @verifier` |
| 7 | `Verifier.RingSwitch.RingSwitch` | 2,481 | 8 | 10 | changed | 77 | 0 | `verifier::ring_switch::ring_switch` |
| 7 | `Verifier.Bytecode.Bytecode.New` | 951 | 25 | 12 | changed | 147 | 2 | `<verifier::bytecode::Bytecode>::new` |
| 7 | `Verifier.Whir.SubspaceRoots` | 541 | 4 | 7 | changed | 165 | 4 | `verifier::whir::subspace_roots` |
| 7 | `Verifier.Whir.NovelEval` | 520 | 5 | 7 | changed | 35 | 0 | `verifier::whir::novel_eval` |
| 7 | `Verifier.Layout.Form.AddScaled` | 325 | 12 | 7 | changed | 177 | 8 | `<verifier::layout::Form>::add_scaled` |
| 7 | `Verifier.Whir.Subspace.At` | 209 | 2 | 4 | changed | 96 | 2 | `<verifier::whir::Subspace>::at` |
| 7 | `Verifier.Whir.DeriveConfig` | 205 | 6 | 4 | changed | 150 | 2 | `verifier::whir::derive_config` |
| 7 | `Verifier.Transcript.Transcript.NextScalars` | 195 | 5 | 7 | changed | 97 | 2 | `<verifier::transcript::Transcript>::next_scalars` |
| 7 | `Verifier.Layout.Flushes.StateDerived` | 168 | 2 | 4 | changed | 82 | 0 | `<verifier::layout::Flushes>::state_derived` |
| 7 | `Verifier.Whir.SampleQueries` | 164 | 5 | 5 | changed | 139 | 5 | `verifier::whir::sample_queries` |
| 7 | `Verifier.Field.Powers` | 154 | 2 | 5 | changed | 87 | 2 | `verifier::field::powers` |
| 7 | `Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend` | 146 | 6 | 4 | changed | 127 | 2 | `<alloc::vec::Vec<verifier::layout::Form> as alloc::vec::spec_extend::SpecExtend<&verifier::layout::Form, core::slice::iter::Iter<verifier::layout::Form>>>::spec_extend @verifier` |
| 7 | `Alloc.Slice.SliceVecE.AsConcatE.Concat` | 112 | 3 | 5 | changed | 66 | 0 | `<[alloc::vec::Vec<verifier::field::E>] as alloc::slice::Concat<verifier::field::E>>::concat @verifier` |
| 7 | `Alloc.Slice.SliceRefSliceE.AsConcatE.Concat` | 97 | 4 | 5 | changed | 70 | 2 | `<[&[verifier::field::E]] as alloc::slice::Concat<verifier::field::E>>::concat @verifier` |
| 8 | `Verifier.Whir.GluedWeight.Evaluate` | 1,496 | 5 | 7 | changed | 31 | 0 | `<verifier::whir::GluedWeight>::evaluate` |
| 8 | `Verifier.Transcript.Sumcheck` | 542 | 6 | 12 | changed | 116 | 2 | `verifier::transcript::sumcheck` |
| 8 | `Verifier.Layout.FlushesKeccak.Closure3` | 322 | 8 | 6 | new | - | - | `verifier::layout::flushes_keccak::{closure#3} @verifier` |
| 8 | `Verifier.Multilinear.Placement.StackPoint` | 95 | 1 | 5 | changed | 32 | 0 | `<verifier::multilinear::Placement>::stack_point` |
| 8 | `Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat` | 87 | 0 | 4 | changed | 80 | 0 | `<[&[verifier::layout::Form]] as alloc::slice::Concat<verifier::layout::Form>>::concat @verifier` |
| 9 | `Verifier.Bus.VerifyBusBalance` | 3,601 | 38 | 43 | changed | 949 | 16 | `verifier::bus::verify_bus_balance` |
| 9 | `Verifier.VerifyStackedOpening` | 2,127 | 29 | 32 | changed | 101 | 1 | `verifier::verify_stacked_opening` |
| 9 | `Verifier.Keccak.Open` | 1,900 | 5 | 9 | changed | 208 | 3 | `verifier::keccak::open` |
| 9 | `Verifier.Keccak.VerifyLayer` | 1,850 | 14 | 20 | changed | 481 | 4 | `verifier::keccak::verify_layer` |
| 9 | `Verifier.Bus.TableSumcheck` | 1,573 | 24 | 14 | changed | 517 | 16 | `verifier::bus::table_sumcheck` |
| 9 | `Verifier.Layout.Flushes.Counted` | 183 | 6 | 4 | changed | 65 | 0 | `<verifier::layout::Flushes>::counted` |
| 9 | `Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45` | 100 | 3 | 4 | changed | 55 | 3 | `<alloc::vec::Vec<(verifier::StackWeight, verifier::field::E)>>::extend_desugared::<core::iter::adapters::filter_map::FilterMap<core::slice::iter::Iter<verifier::bus::ColumnClaim>, verifier::walk::{closure#4}>> @verifier` |
| 10 | `Verifier.Keccak.VerifyKeccak` | 1,245 | 17 | 21 | changed | 626 | 24 | `verifier::keccak::verify_keccak` |
| 10 | `Verifier.Layout.Flushes.Bytecode` | 392 | 12 | 8 | changed | 117 | 0 | `<verifier::layout::Flushes>::bytecode` |
| 10 | `Verifier.Layout.Flushes.Memory` | 129 | 2 | 5 | changed | 41 | 0 | `<verifier::layout::Flushes>::memory` |
| 11 | `Verifier.Layout.Flushes.MemoryCols` | 173 | 4 | 5 | changed | 85 | 0 | `<verifier::layout::Flushes>::memory_cols` |
| 12 | `Verifier.Layout.FlushesArith` | 883 | 18 | 11 | changed | 261 | 0 | `verifier::layout::flushes_arith` |
| 13 | `Verifier.Layout.Tables` | 2,823 | 37 | 16 | changed | 222 | 1 | `verifier::layout::tables` |
| 14 | `Verifier.Layout.BuildLayout` | 1,448 | 54 | 13 | changed | 509 | 11 | `verifier::layout::build_layout` |
| 15 | `Verifier.Walk` | 1,345 | 18 | 37 | changed | 762 | 16 | `verifier::walk` |
| 16 | `Main` | 581 | 17 | 6 | changed | 287 | 7 | `main` |
| - | `Start` | 10 | 0 | 1 | identical | 10 | 0 | `_start` |

## Today's functions with no faithful counterpart

Largest first. Their Model and `Spec/` contracts still describe the Rust function; in the faithful image their code is part of a caller.

| module (`Rv64mc.Gen.`) | instructions | back-edges | height | function |
| --- | --- | --- | --- | --- |
| `Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1` | 928 | 15 | 11 | `verifier::whir::verify_whir::<verifier::verify_stacked_opening::{closure#1}> @verifier` |
| `Verifier.Bus.VerifyGkrGrandProducts` | 462 | 13 | 12 | `verifier::bus::verify_gkr_grand_products` |
| `Verifier.Hash.XorBlock` | 430 | 0 | 0 | `verifier::hash::xor_block` |
| `Verifier.Layout.FlushesKeccak` | 370 | 7 | 11 | `verifier::layout::flushes_keccak` |
| `Verifier.Bytecode.IsValidEncodingOfALeanisaProgram` | 287 | 2 | 4 | `verifier::bytecode::is_valid_encoding_of_a_leanisa_program` |
| `Verifier.Layout.FlushesDeref` | 223 | 0 | 12 | `verifier::layout::flushes_deref` |
| `Verifier.Field.Scaled.New` | 222 | 4 | 8 | `<verifier::field::Scaled>::new` |
| `Verifier.Layout.FlushesJump` | 199 | 0 | 12 | `verifier::layout::flushes_jump` |
| `Verifier.Bytecode.GroupByWord` | 193 | 7 | 6 | `verifier::bytecode::group_by_word` |
| `Verifier.Transcript.Transcript.SumcheckRoundPoly` | 159 | 0 | 9 | `<verifier::transcript::Transcript>::sumcheck_round_poly` |
| `Verifier.Layout.ColumnKappas` | 159 | 2 | 7 | `verifier::layout::column_kappas` |
| `Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2` | 146 | 2 | 8 | `<verifier::layout::Form>::sum::<core::iter::adapters::chain::Chain<core::array::iter::IntoIter<verifier::layout::Form, 3>, core::array::iter::IntoIter<verifier::layout::Form, 2>>> @verifier` |
| `Verifier.Merkle.MerklePath.Root` | 144 | 2 | 8 | `<verifier::merkle::MerklePath>::root` |
| `Alloc.Vec.VecForm.AsClone.Clone` | 142 | 2 | 6 | `<alloc::vec::Vec<verifier::layout::Form> as core::clone::Clone>::clone @verifier` |
| `Verifier.Keccak.InstanceWeights` | 132 | 2 | 7 | `verifier::keccak::instance_weights` |
| `Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0` | 130 | 3 | 5 | `verifier::bytecode::counting_sort::<usize, verifier::bytecode::block_members::{closure#0}> @verifier` |
| `Verifier.Layout.Stack` | 126 | 2 | 8 | `verifier::layout::stack` |
| `Verifier.Bytecode.BlockMembers` | 123 | 2 | 7 | `verifier::bytecode::block_members` |
| `Verifier.Layout.LayoutLimb` | 117 | 0 | 9 | `verifier::layout::layout_limb` |
| `Verifier.RingSwitch.RingCoefficients` | 116 | 4 | 7 | `verifier::ring_switch::ring_coefficients` |
| `Verifier.Whir.InducedWeight` | 115 | 3 | 9 | `verifier::whir::induced_weight` |
| `Verifier.Layout.FlushesSet` | 111 | 0 | 12 | `verifier::layout::flushes_set` |
| `Verifier.Merkle.HashPair` | 111 | 0 | 4 | `verifier::merkle::hash_pair` |
| `Verifier.RingSwitch.RingTarget` | 109 | 2 | 7 | `verifier::ring_switch::ring_target` |
| `Verifier.Whir.NovelBasis` | 108 | 3 | 7 | `verifier::whir::novel_basis` |
| `Verifier.RingSwitch.RingWeight` | 106 | 4 | 5 | `verifier::ring_switch::ring_weight` |
| `Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2` | 105 | 3 | 5 | `verifier::bytecode::counting_sort::<(u64, u16), verifier::bytecode::group_by_word::{closure#2}> @verifier` |
| `VerifierRv64.Input.Digest` | 92 | 0 | 2 | `<verifier_rv64::Input>::digest` |
| `Verifier.Layout.StackedBlocks` | 90 | 5 | 7 | `verifier::layout::stacked_blocks` |
| `Verifier.Transcript.GrindingBits` | 88 | 0 | 0 | `verifier::transcript::grinding_bits` |
| `Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64` | 84 | 1 | 8 | `<verifier::layout::Form>::sum::<core::iter::adapters::map::Map<core::slice::iter::Iter<(usize, usize, u64)>, verifier::layout::flushes_arith::{closure#0}::{closure#0}>> @verifier` |
| `Verifier.StackWeight.Evaluate` | 83 | 1 | 9 | `<verifier::StackWeight>::evaluate` |
| `Verifier.Whir.Subspace.New` | 80 | 1 | 8 | `<verifier::whir::Subspace>::new` |
| `Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next` | 78 | 0 | 4 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<core::iter::adapters::enumerate::Enumerate<core::slice::iter::Iter<usize>>, verifier::layout::build_layout::{closure#5}>, core::result::Result<!, verifier::VerifierError>> as core::iter::traits::iterator::Iterator>::next @verifier` |
| `Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter` | 74 | 1 | 7 | `<alloc::vec::Vec<core::option::Option<verifier::field::E>> as alloc::vec::spec_from_iter_nested::SpecFromIterNested<core::option::Option<verifier::field::E>, core::iter::adapters::map::Map<core::iter::adapters::copied::Copied<core::slice::iter::Iter<verifier::field::E>>, core::option::Option<verifier::field::E>::Some>>>::from_iter @verifier` |
| `Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77` | 73 | 1 | 7 | `<alloc::vec::Vec<verifier::layout::BusBlock>>::extend_trusted::<core::iter::adapters::map::Map<core::slice::iter::Iter<alloc::vec::Vec<verifier::layout::Form>>, verifier::layout::build_layout::{closure#2}>> @verifier` |
| `Verifier.Field.ClmulLow` | 72 | 0 | 0 | `verifier::field::clmul_low` |
| `Verifier.Field.E.SumMapIterTVecUsizeEEEvaluateClosure0` | 72 | 3 | 4 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::slice::iter::Iter<(alloc::vec::Vec<usize>, verifier::field::E)>, <verifier::layout::Form>::evaluate::{closure#0}>> @verifier` |
| `Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3` | 70 | 3 | 8 | `<verifier::layout::Form>::sum::<core::iter::adapters::flatten::Flatten<core::array::iter::IntoIter<core::option::Option<verifier::layout::Form>, 3>>> @verifier` |
| `Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0` | 69 | 1 | 5 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::keccak::verify_layer::{closure#0}>> @verifier` |
| `Verifier.Transcript.Transcript.Samples` | 68 | 1 | 7 | `<verifier::transcript::Transcript>::samples` |
| `Verifier.Multilinear.PaddingWeight` | 68 | 1 | 3 | `verifier::multilinear::padding_weight` |
| `Verifier.Layout.Flushes.MemoryIf` | 68 | 0 | 10 | `<verifier::layout::Flushes>::memory_if` |
| `Verifier.Multilinear.SelectorPoint` | 67 | 1 | 7 | `verifier::multilinear::selector_point` |
| `Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957` | 67 | 1 | 6 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::iter::adapters::zip::Zip<core::slice::iter::Iter<alloc::vec::Vec<(verifier::field::K, alloc::vec::Vec<u16>)>>, core::slice::iter::Iter<verifier::field::E>>, <verifier::bytecode::Bytecode>::evaluate::{closure#1}>> @verifier` |
| `Verifier.Layout.JumpConstraints` | 67 | 0 | 4 | `verifier::layout::jump_constraints` |
| `Verifier.Layout.Form.SumArrFormN3` | 63 | 0 | 8 | `<verifier::layout::Form>::sum::<[verifier::layout::Form; 3]> @verifier` |
| `Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next` | 62 | 1 | 9 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<core::ops::range::Range<usize>, verifier::bus::verify_gkr_grand_products::{closure#0}>, core::result::Result<!, verifier::VerifierError>> as core::iter::traits::iterator::Iterator>::next @verifier` |
| `Verifier.Field.E.SumMapZipIterEIntoIterKNovelEvalClosure0` | 62 | 1 | 3 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::iter::adapters::zip::Zip<core::slice::iter::Iter<verifier::field::E>, alloc::vec::into_iter::IntoIter<verifier::field::K>>, verifier::whir::novel_eval::{closure#0}>> @verifier` |
| `Verifier.Hash.Digest.FromHalves` | 61 | 0 | 0 | `<verifier::hash::Digest>::from_halves` |
| `Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813` | 60 | 1 | 5 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::slice::iter::Iter<(verifier::field::K, alloc::vec::Vec<u16>)>, <verifier::bytecode::Bytecode>::evaluate::{closure#0}::{closure#0}>> @verifier` |
| `Verifier.Layout.KeccakCellLanes` | 59 | 3 | 0 | `verifier::layout::keccak_cell_lanes` |
| `Verifier.Whir.ExtRow` | 57 | 1 | 7 | `verifier::whir::ext_row` |
| `Alloc.RawVec.RawVecInner.TryAllocateInInVerifier` | 56 | 1 | 2 | `<alloc::raw_vec::RawVecInner>::try_allocate_in @verifier` |
| `Verifier.Field.Spread` | 54 | 0 | 0 | `verifier::field::spread` |
| `Verifier.Layout.Flushes.Pair` | 54 | 0 | 6 | `<verifier::layout::Flushes>::pair` |
| `Verifier.Merkle.HashLeaf` | 53 | 0 | 7 | `verifier::merkle::hash_leaf` |
| `Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5` | 51 | 2 | 4 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::iter::adapters::filter::Filter<core::ops::range::Range<usize>, verifier::keccak::verify_layer::{closure#0}::{closure#0}>, verifier::keccak::verify_layer::{closure#0}::{closure#1}>> @verifier` |
| `Alloc.Vec.VecUsize.AsClone.Clone` | 49 | 0 | 5 | `<alloc::vec::Vec<usize> as core::clone::Clone>::clone @verifier` |
| `Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64` | 47 | 1 | 2 | `<alloc::raw_vec::RawVecInner>::try_allocate_in @verifier_rv64` |
| `Verifier.RingSwitch.RingPsi` | 46 | 1 | 3 | `verifier::ring_switch::ring_psi` |
| `Verifier.Bus.ColumnClaim.OnStack` | 45 | 0 | 10 | `<verifier::bus::ColumnClaim>::on_stack` |
| `Verifier.Transcript.Sponge.Absorb` | 43 | 0 | 5 | `<verifier::transcript::Sponge>::absorb` |
| `Alloc.RawVec.RawVecInner.GrowAmortized` | 41 | 0 | 3 | `<alloc::raw_vec::RawVecInner>::grow_amortized @verifier` |
| `Core.Iter.Adapters.GenericShuntMapIterVecEVH6bb279b2.AsIterator.Next` | 39 | 0 | 11 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<core::slice::iter::Iter<alloc::vec::Vec<verifier::field::E>>, verifier::bus::verify_gkr_grand_products::{closure#2}>, core::result::Result<!, verifier::VerifierError>> as core::iter::traits::iterator::Iterator>::next @verifier` |
| `CompilerBuiltins.Mem.Memset` | 38 | 3 | 0 | `compiler_builtins::mem::memset` |
| `Verifier.Transcript.Sponge.New` | 37 | 0 | 3 | `<verifier::transcript::Sponge>::new` |
| `Verifier.Field.E.Square` | 36 | 0 | 1 | `<verifier::field::E>::square` |
| `Verifier.Field.E.SumMapFilterRangeUsizeInHbf23f0ea` | 36 | 2 | 4 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::iter::adapters::filter::Filter<core::ops::range::Range<usize>, verifier::keccak::instance_weights::{closure#0}::{closure#0}>, verifier::keccak::instance_weights::{closure#0}::{closure#1}>> @verifier` |
| `Core.Iter.Adapters.GenericShuntMapRangeUsizHcc804615.AsIterator.Next` | 35 | 0 | 7 | `<core::iter::adapters::GenericShunt<core::iter::adapters::map::Map<core::ops::range::Range<usize>, <verifier::transcript::Transcript>::next_scalars::{closure#0}>, core::result::Result<!, verifier::VerifierError>> as core::iter::traits::iterator::Iterator>::next @verifier` |
| `Verifier.Layout.Form.Term` | 35 | 0 | 3 | `<verifier::layout::Form>::term` |
| `Verifier.Field.E.SumMapFilterRangeUsizeVeHdfe1ff21` | 35 | 2 | 4 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::iter::adapters::filter::Filter<core::ops::range::Range<usize>, verifier::keccak::verify_layer::{closure#1}>, verifier::keccak::verify_layer::{closure#2}>> @verifier` |
| `Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend` | 34 | 0 | 7 | `<alloc::vec::Vec<verifier::field::E> as alloc::vec::spec_extend::SpecExtend<&verifier::field::E, core::slice::iter::Iter<verifier::field::E>>>::spec_extend @verifier` |
| `Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9` | 30 | 1 | 4 | `<verifier::field::E>::sum::<core::iter::adapters::map::Map<core::slice::iter::Iter<u16>, <verifier::bytecode::Bytecode>::evaluate::{closure#0}::{closure#0}::{closure#0}>> @verifier` |
| `Core.Ptr.DropGlueVecTable` | 25 | 1 | 2 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::Table>> @verifier` |
| `Verifier.Layout.Form.AsAdd.Add` | 25 | 0 | 7 | `<verifier::layout::Form as core::ops::arith::Add>::add` |
| `Verifier.Layout.Flushes.StateStep` | 23 | 0 | 8 | `<verifier::layout::Flushes>::state_step` |
| `Verifier.Layout.Layout.Committed` | 21 | 0 | 0 | `<verifier::layout::Layout>::committed` |
| `Verifier.Transcript.Sponge.AbsorbNonce` | 21 | 0 | 6 | `<verifier::transcript::Sponge>::absorb_nonce` |
| `Verifier.Whir.WhirQueries` | 21 | 0 | 0 | `verifier::whir::whir_queries` |
| `Verifier.Transcript.Transcript.New` | 20 | 0 | 4 | `<verifier::transcript::Transcript>::new` |
| `Verifier.Transcript.Transcript.Next` | 19 | 0 | 0 | `<verifier::transcript::Transcript>::next` |
| `Verifier.Transcript.Sponge.Sample` | 19 | 0 | 5 | `<verifier::transcript::Sponge>::sample` |
| `Verifier.Field.E.SumCopiedIterE` | 19 | 1 | 0 | `<verifier::field::E>::sum::<core::iter::adapters::copied::Copied<core::slice::iter::Iter<verifier::field::E>>> @verifier` |
| `Verifier.Hash.Digest.Halves` | 19 | 0 | 3 | `<verifier::hash::Digest>::halves` |
| `VerifierRv64.Bump.AsGlobalAlloc.Alloc` | 17 | 0 | 1 | `<verifier_rv64::Bump as core::alloc::global::GlobalAlloc>::alloc` |
| `Verifier.Multilinear.Scaler.Mul` | 17 | 0 | 5 | `<verifier::multilinear::Scaler>::mul` |
| `Alloc.RawVec.RawVecTKVecU16E.GrowOne` | 15 | 0 | 5 | `<alloc::raw_vec::RawVec<(verifier::field::K, alloc::vec::Vec<u16>)>>::grow_one @verifier` |
| `Alloc.RawVec.RawVecTStackWeightEE.GrowOne` | 15 | 0 | 5 | `<alloc::raw_vec::RawVec<(verifier::StackWeight, verifier::field::E)>>::grow_one @verifier` |
| `Alloc.RawVec.RawVecTVecEVecEE.GrowOne` | 15 | 0 | 5 | `<alloc::raw_vec::RawVec<(alloc::vec::Vec<verifier::field::E>, alloc::vec::Vec<verifier::field::E>)>>::grow_one @verifier` |
| `Alloc.RawVec.RawVecU64.GrowOne` | 15 | 0 | 5 | `<alloc::raw_vec::RawVec<u64>>::grow_one @verifier` |
| `Alloc.RawVec.RawVecUsize.GrowOne` | 15 | 0 | 5 | `<alloc::raw_vec::RawVec<usize>>::grow_one @verifier` |
| `Verifier.Field.Reduce` | 14 | 0 | 0 | `verifier::field::reduce` |
| `Verifier.Layout.Constant` | 14 | 0 | 4 | `verifier::layout::constant` |
| `Verifier.Transcript.Transcript.Finish` | 13 | 0 | 0 | `<verifier::transcript::Transcript>::finish` |
| `Verifier.Layout.QkeccakSlot` | 12 | 0 | 0 | `verifier::layout::qkeccak_slot` |
| `Verifier.Layout.Table.CountColumns` | 12 | 0 | 4 | `<verifier::layout::Table>::count_columns` |
| `VerifierRv64.Input.Word` | 12 | 0 | 1 | `<verifier_rv64::Input>::word` |
| `Verifier.Layout.Table.NConstraints` | 11 | 0 | 4 | `<verifier::layout::Table>::n_constraints` |
| `Alloc.Vec.VecE.Reserve` | 10 | 0 | 6 | `<alloc::vec::Vec<verifier::field::E>>::reserve @verifier` |
| `Alloc.Vec.VecForm.Reserve` | 10 | 0 | 6 | `<alloc::vec::Vec<verifier::layout::Form>>::reserve @verifier` |
| `Alloc.Vec.VecOptionE.Reserve` | 10 | 0 | 6 | `<alloc::vec::Vec<core::option::Option<verifier::field::E>>>::reserve @verifier` |
| `Alloc.Vec.VecBusBlock.Reserve` | 10 | 0 | 6 | `<alloc::vec::Vec<verifier::layout::BusBlock>>::reserve @verifier` |
| `Alloc.Vec.VecK.Reserve` | 10 | 0 | 6 | `<alloc::vec::Vec<verifier::field::K>>::reserve @verifier` |
| `Alloc.Vec.VecU8.Reserve` | 10 | 0 | 6 | `<alloc::vec::Vec<u8>>::reserve @verifier` |
| `Alloc.Vec.VecUsize.Reserve` | 10 | 0 | 6 | `<alloc::vec::Vec<usize>>::reserve @verifier` |
| `Verifier.Bus.BusGrindingBits` | 10 | 0 | 1 | `verifier::bus::bus_grinding_bits` |
| `Verifier.Field.BaseMul` | 8 | 0 | 2 | `verifier::field::base_mul` |
| `Verifier.Layout.KeccakShape` | 7 | 0 | 4 | `verifier::layout::keccak_shape` |
| `Verifier.Layout.IsOutputLane` | 3 | 0 | 0 | `verifier::layout::is_output_lane` |
| `Verifier.Hash.Digest.Words` | 3 | 0 | 2 | `<verifier::hash::Digest>::words` |
| `Rustc.RustBeginUnwind` | 2 | 0 | 1 | `__rustc::rust_begin_unwind` |
| `Verifier.Layout.Gpow` | 2 | 0 | 4 | `verifier::layout::gpow` |
| `Verifier.VerifyExecution` | 2 | 0 | 16 | `verifier::verify_execution` |
| `Core.Ptr.DropGlueVecForm` | 1 | 0 | 0 | `core::ptr::drop_glue::<alloc::vec::Vec<verifier::layout::Form>> @verifier` |
| `Core.Array.Iter.IterInner.SliceMaybeUninitForm.AsPartialDrop.PartialDrop` | 1 | 0 | 0 | `<[core::mem::maybe_uninit::MaybeUninit<verifier::layout::Form>] as core::array::iter::iter_inner::PartialDrop>::partial_drop @verifier` |
