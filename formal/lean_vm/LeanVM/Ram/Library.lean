module

public import LeanVM.Ram.Compiler
public import LeanVM.Ram.Lang.InitLib

/-!
# The RAM compiler's library

Init's functions the compiled chains use, compiled once for all types (their specs quantified over
the types' encodings), the measures their recursions decrease, and Init's merge sort through its
exposed copy (`Ram/Lang/InitLib.lean`).
-/

namespace LeanVM.Ram.Library

open LeanVM.Ram.Lang

-- The product in `K`, one body every product calls (`Rule.kMulCall`).
ram_compile kMulC := @Rule.kMulFn

ram_compile listZipWith measure fun _ _ _ _ as _ ↦ as.length := @List.zipWith.{0, 0, 0}

ram_compile listFoldl measure fun _ _ _ _ l ↦ l.length := @List.foldl.{0, 0}

ram_measure Rewrite.ofFnFrom := fun _ n _ i ↦ n - i

ram_measure Rewrite.finRangeFrom := fun n i ↦ n - i

ram_measure Rewrite.powSq := fun _ _ _ n ↦ n

ram_measure Rewrite.log2Below := fun k _ ↦ k

ram_measure Rewrite.log2Width := fun _ _ fuel ↦ fuel

ram_rewrite InitLib.merge_eq_mergeList

ram_rewrite InitLib.mergeSort_eq_mergeSortList

ram_measure InitLib.mergeList := fun _ xs ys _ ↦ xs.length + ys.length

ram_measure InitLib.mergeSortList := fun _ xs _ ↦ xs.length

end LeanVM.Ram.Library
