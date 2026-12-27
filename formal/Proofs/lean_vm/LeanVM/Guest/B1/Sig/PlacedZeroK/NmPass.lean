/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.NmPass

  `PlacedNamed`'s pass over the chunks of `main_loop3`, `main_loop4` and `sp_layer`: the named bad values after each
  chunk, written out at elaboration (`kernel_val`), which `NmX`, `NmL` check.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs
import LeanVM.Guest.KernelVal

/-!
# The named bad values, chunk by chunk

Written out at elaboration, so that each chunk's check starts from a literal.
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core

@[expose] public section

/-- `main_loop3`'s named bad values from its parameters; each `xN (i + 1)` after chunk `i` from `xN i`. -/
kernel_val xN0 : ℕ := putIn (bmOf (fn_idx% «main_loop3»)) 0 (fn% «main_loop3»).params
kernel_val xN1 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN0 (xCs.getD 0 [])).2.getD 0
kernel_val xN2 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN1 (xCs.getD 1 [])).2.getD 0
kernel_val xN3 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN2 (xCs.getD 2 [])).2.getD 0
kernel_val xN4 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN3 (xCs.getD 3 [])).2.getD 0
kernel_val xN5 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN4 (xCs.getD 4 [])).2.getD 0
kernel_val xN6 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN5 (xCs.getD 5 [])).2.getD 0
kernel_val xN7 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN6 (xCs.getD 6 [])).2.getD 0
kernel_val xN8 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN7 (xCs.getD 7 [])).2.getD 0
kernel_val xN9 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN8 (xCs.getD 8 [])).2.getD 0
kernel_val xN10 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN9 (xCs.getD 9 [])).2.getD 0
kernel_val xN11 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN10 (xCs.getD 10 [])).2.getD 0
kernel_val xN12 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN11 (xCs.getD 11 [])).2.getD 0
kernel_val xN13 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN12 (xCs.getD 12 [])).2.getD 0
kernel_val xN14 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN13 (xCs.getD 13 [])).2.getD 0
kernel_val xN15 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN14 (xCs.getD 14 [])).2.getD 0
kernel_val xN16 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN15 (xCs.getD 15 [])).2.getD 0
kernel_val xN17 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN16 (xCs.getD 16 [])).2.getD 0
kernel_val xN18 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN17 (xCs.getD 17 [])).2.getD 0
kernel_val xN19 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN18 (xCs.getD 18 [])).2.getD 0
kernel_val xN20 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN19 (xCs.getD 19 [])).2.getD 0
kernel_val xN21 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN20 (xCs.getD 20 [])).2.getD 0
kernel_val xN22 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN21 (xCs.getD 21 [])).2.getD 0
kernel_val xN23 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN22 (xCs.getD 22 [])).2.getD 0
kernel_val xN24 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN23 (xCs.getD 23 [])).2.getD 0
kernel_val xN25 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN24 (xCs.getD 24 [])).2.getD 0
kernel_val xN26 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN25 (xCs.getD 25 [])).2.getD 0
kernel_val xN27 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN26 (xCs.getD 26 [])).2.getD 0
kernel_val xN28 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN27 (xCs.getD 27 [])).2.getD 0
kernel_val xN29 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN28 (xCs.getD 28 [])).2.getD 0
kernel_val xN30 : ℕ := (nmL (bmOf (fn_idx% «main_loop3»)) xN29 (xCs.getD 29 [])).2.getD 0

/-- `main_loop4`'s named bad values, chunk by chunk. -/
kernel_val lN0 : ℕ := putIn (bmOf (fn_idx% «main_loop4»)) 0 (fn% «main_loop4»).params
kernel_val lN1 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN0 (lCs.getD 0 [])).2.getD 0
kernel_val lN2 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN1 (lCs.getD 1 [])).2.getD 0
kernel_val lN3 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN2 (lCs.getD 2 [])).2.getD 0
kernel_val lN4 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN3 (lCs.getD 3 [])).2.getD 0
kernel_val lN5 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN4 (lCs.getD 4 [])).2.getD 0
kernel_val lN6 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN5 (lCs.getD 5 [])).2.getD 0
kernel_val lN7 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN6 (lCs.getD 6 [])).2.getD 0
kernel_val lN8 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN7 (lCs.getD 7 [])).2.getD 0
kernel_val lN9 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN8 (lCs.getD 8 [])).2.getD 0
kernel_val lN10 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN9 (lCs.getD 9 [])).2.getD 0
kernel_val lN11 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN10 (lCs.getD 10 [])).2.getD 0
kernel_val lN12 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN11 (lCs.getD 11 [])).2.getD 0
kernel_val lN13 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN12 (lCs.getD 12 [])).2.getD 0
kernel_val lN14 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN13 (lCs.getD 13 [])).2.getD 0
kernel_val lN15 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN14 (lCs.getD 14 [])).2.getD 0
kernel_val lN16 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN15 (lCs.getD 15 [])).2.getD 0
kernel_val lN17 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN16 (lCs.getD 16 [])).2.getD 0
kernel_val lN18 : ℕ := (nmL (bmOf (fn_idx% «main_loop4»)) lN17 (lCs.getD 17 [])).2.getD 0

/-- `sp_layer`'s named bad values, chunk by chunk. -/
kernel_val sN0 : ℕ := putIn (bmOf (fn_idx% «sp_layer»)) 0 (fn% «sp_layer»).params
kernel_val sN1 : ℕ := (nmL (bmOf (fn_idx% «sp_layer»)) sN0 (spCs.getD 0 [])).2.getD 0
kernel_val sN2 : ℕ := (nmL (bmOf (fn_idx% «sp_layer»)) sN1 (spCs.getD 1 [])).2.getD 0
kernel_val sN3 : ℕ := (nmL (bmOf (fn_idx% «sp_layer»)) sN2 (spCs.getD 2 [])).2.getD 0
kernel_val sN4 : ℕ := (nmL (bmOf (fn_idx% «sp_layer»)) sN3 (spCs.getD 3 [])).2.getD 0
kernel_val sN5 : ℕ := (nmL (bmOf (fn_idx% «sp_layer»)) sN4 (spCs.getD 4 [])).2.getD 0
kernel_val sN6 : ℕ := (nmL (bmOf (fn_idx% «sp_layer»)) sN5 (spCs.getD 5 [])).2.getD 0

/-- The named bad values before chunk `i`. -/
noncomputable def xN (i : ℕ) : ℕ := [xN0, xN1, xN2, xN3, xN4, xN5, xN6, xN7, xN8, xN9, xN10, xN11, xN12, xN13, xN14, xN15, xN16, xN17, xN18, xN19, xN20, xN21, xN22, xN23, xN24, xN25, xN26, xN27, xN28, xN29, xN30].getD i 0

noncomputable def lN (i : ℕ) : ℕ := [lN0, lN1, lN2, lN3, lN4, lN5, lN6, lN7, lN8, lN9, lN10, lN11, lN12, lN13, lN14, lN15, lN16, lN17, lN18].getD i 0

noncomputable def sN (i : ℕ) : ℕ := [sN0, sN1, sN2, sN3, sN4, sN5, sN6].getD i 0

end

end LeanVM.Guest.B1.Sig.PlacedZero
