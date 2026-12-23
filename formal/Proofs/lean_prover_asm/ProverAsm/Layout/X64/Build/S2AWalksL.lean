module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2): the output words' loop's walk checks

The `36` turns of the output words' allocation loop (`cL k`, `cR k`), each walk's leaves edges (`leafOkS`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkS_of_F`); the family's check from its members (`all_lt_succ`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wL_0_ok : walkOkS (cL 0) (tgtL 0) (101 + 0) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_1_ok : walkOkS (cL 1) (tgtL 1) (101 + 1) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_2_ok : walkOkS (cL 2) (tgtL 2) (101 + 2) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_3_ok : walkOkS (cL 3) (tgtL 3) (101 + 3) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_4_ok : walkOkS (cL 4) (tgtL 4) (101 + 4) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_5_ok : walkOkS (cL 5) (tgtL 5) (101 + 5) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_6_ok : walkOkS (cL 6) (tgtL 6) (101 + 6) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_7_ok : walkOkS (cL 7) (tgtL 7) (101 + 7) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_8_ok : walkOkS (cL 8) (tgtL 8) (101 + 8) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_9_ok : walkOkS (cL 9) (tgtL 9) (101 + 9) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_10_ok : walkOkS (cL 10) (tgtL 10) (101 + 10) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_11_ok : walkOkS (cL 11) (tgtL 11) (101 + 11) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_12_ok : walkOkS (cL 12) (tgtL 12) (101 + 12) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_13_ok : walkOkS (cL 13) (tgtL 13) (101 + 13) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_14_ok : walkOkS (cL 14) (tgtL 14) (101 + 14) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_15_ok : walkOkS (cL 15) (tgtL 15) (101 + 15) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_16_ok : walkOkS (cL 16) (tgtL 16) (101 + 16) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_17_ok : walkOkS (cL 17) (tgtL 17) (101 + 17) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_18_ok : walkOkS (cL 18) (tgtL 18) (101 + 18) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_19_ok : walkOkS (cL 19) (tgtL 19) (101 + 19) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_20_ok : walkOkS (cL 20) (tgtL 20) (101 + 20) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_21_ok : walkOkS (cL 21) (tgtL 21) (101 + 21) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_22_ok : walkOkS (cL 22) (tgtL 22) (101 + 22) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_23_ok : walkOkS (cL 23) (tgtL 23) (101 + 23) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_24_ok : walkOkS (cL 24) (tgtL 24) (101 + 24) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_25_ok : walkOkS (cL 25) (tgtL 25) (101 + 25) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_26_ok : walkOkS (cL 26) (tgtL 26) (101 + 26) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_27_ok : walkOkS (cL 27) (tgtL 27) (101 + 27) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_28_ok : walkOkS (cL 28) (tgtL 28) (101 + 28) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_29_ok : walkOkS (cL 29) (tgtL 29) (101 + 29) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_30_ok : walkOkS (cL 30) (tgtL 30) (101 + 30) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_31_ok : walkOkS (cL 31) (tgtL 31) (101 + 31) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_32_ok : walkOkS (cL 32) (tgtL 32) (101 + 32) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_33_ok : walkOkS (cL 33) (tgtL 33) (101 + 33) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_34_ok : walkOkS (cL 34) (tgtL 34) (101 + 34) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wL_35_ok : walkOkS (cL 35) (tgtL 35) (101 + 35) = true :=
  walkOkS_of_F (by decide +kernel)

theorem wL_ok : ∀ k : Fin 36, walkOkS (cL k) (tgtL k) (101 + k) = true := by
  have h : ∀ k < 36, walkOkS (cL k) (tgtL k) (101 + k) = true := by
    refine all_lt_succ ?_ wL_35_ok
    refine all_lt_succ ?_ wL_34_ok
    refine all_lt_succ ?_ wL_33_ok
    refine all_lt_succ ?_ wL_32_ok
    refine all_lt_succ ?_ wL_31_ok
    refine all_lt_succ ?_ wL_30_ok
    refine all_lt_succ ?_ wL_29_ok
    refine all_lt_succ ?_ wL_28_ok
    refine all_lt_succ ?_ wL_27_ok
    refine all_lt_succ ?_ wL_26_ok
    refine all_lt_succ ?_ wL_25_ok
    refine all_lt_succ ?_ wL_24_ok
    refine all_lt_succ ?_ wL_23_ok
    refine all_lt_succ ?_ wL_22_ok
    refine all_lt_succ ?_ wL_21_ok
    refine all_lt_succ ?_ wL_20_ok
    refine all_lt_succ ?_ wL_19_ok
    refine all_lt_succ ?_ wL_18_ok
    refine all_lt_succ ?_ wL_17_ok
    refine all_lt_succ ?_ wL_16_ok
    refine all_lt_succ ?_ wL_15_ok
    refine all_lt_succ ?_ wL_14_ok
    refine all_lt_succ ?_ wL_13_ok
    refine all_lt_succ ?_ wL_12_ok
    refine all_lt_succ ?_ wL_11_ok
    refine all_lt_succ ?_ wL_10_ok
    refine all_lt_succ ?_ wL_9_ok
    refine all_lt_succ ?_ wL_8_ok
    refine all_lt_succ ?_ wL_7_ok
    refine all_lt_succ ?_ wL_6_ok
    refine all_lt_succ ?_ wL_5_ok
    refine all_lt_succ ?_ wL_4_ok
    refine all_lt_succ ?_ wL_3_ok
    refine all_lt_succ ?_ wL_2_ok
    refine all_lt_succ ?_ wL_1_ok
    refine all_lt_succ ?_ wL_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

theorem wR_0_ok : walkOkS (cR 0) (tgtR 0) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_1_ok : walkOkS (cR 1) (tgtR 1) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_2_ok : walkOkS (cR 2) (tgtR 2) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_3_ok : walkOkS (cR 3) (tgtR 3) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_4_ok : walkOkS (cR 4) (tgtR 4) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_5_ok : walkOkS (cR 5) (tgtR 5) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_6_ok : walkOkS (cR 6) (tgtR 6) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_7_ok : walkOkS (cR 7) (tgtR 7) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_8_ok : walkOkS (cR 8) (tgtR 8) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_9_ok : walkOkS (cR 9) (tgtR 9) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_10_ok : walkOkS (cR 10) (tgtR 10) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_11_ok : walkOkS (cR 11) (tgtR 11) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_12_ok : walkOkS (cR 12) (tgtR 12) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_13_ok : walkOkS (cR 13) (tgtR 13) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_14_ok : walkOkS (cR 14) (tgtR 14) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_15_ok : walkOkS (cR 15) (tgtR 15) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_16_ok : walkOkS (cR 16) (tgtR 16) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_17_ok : walkOkS (cR 17) (tgtR 17) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_18_ok : walkOkS (cR 18) (tgtR 18) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_19_ok : walkOkS (cR 19) (tgtR 19) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_20_ok : walkOkS (cR 20) (tgtR 20) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_21_ok : walkOkS (cR 21) (tgtR 21) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_22_ok : walkOkS (cR 22) (tgtR 22) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_23_ok : walkOkS (cR 23) (tgtR 23) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_24_ok : walkOkS (cR 24) (tgtR 24) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_25_ok : walkOkS (cR 25) (tgtR 25) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_26_ok : walkOkS (cR 26) (tgtR 26) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_27_ok : walkOkS (cR 27) (tgtR 27) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_28_ok : walkOkS (cR 28) (tgtR 28) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_29_ok : walkOkS (cR 29) (tgtR 29) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_30_ok : walkOkS (cR 30) (tgtR 30) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_31_ok : walkOkS (cR 31) (tgtR 31) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_32_ok : walkOkS (cR 32) (tgtR 32) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_33_ok : walkOkS (cR 33) (tgtR 33) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_34_ok : walkOkS (cR 34) (tgtR 34) 99 = true :=
  walkOkS_of_F (by decide +kernel)
theorem wR_35_ok : walkOkS (cR 35) (tgtR 35) 99 = true :=
  walkOkS_of_F (by decide +kernel)

theorem wR_ok : ∀ k : Fin 36, walkOkS (cR k) (tgtR k) 99 = true := by
  have h : ∀ k < 36, walkOkS (cR k) (tgtR k) 99 = true := by
    refine all_lt_succ ?_ wR_35_ok
    refine all_lt_succ ?_ wR_34_ok
    refine all_lt_succ ?_ wR_33_ok
    refine all_lt_succ ?_ wR_32_ok
    refine all_lt_succ ?_ wR_31_ok
    refine all_lt_succ ?_ wR_30_ok
    refine all_lt_succ ?_ wR_29_ok
    refine all_lt_succ ?_ wR_28_ok
    refine all_lt_succ ?_ wR_27_ok
    refine all_lt_succ ?_ wR_26_ok
    refine all_lt_succ ?_ wR_25_ok
    refine all_lt_succ ?_ wR_24_ok
    refine all_lt_succ ?_ wR_23_ok
    refine all_lt_succ ?_ wR_22_ok
    refine all_lt_succ ?_ wR_21_ok
    refine all_lt_succ ?_ wR_20_ok
    refine all_lt_succ ?_ wR_19_ok
    refine all_lt_succ ?_ wR_18_ok
    refine all_lt_succ ?_ wR_17_ok
    refine all_lt_succ ?_ wR_16_ok
    refine all_lt_succ ?_ wR_15_ok
    refine all_lt_succ ?_ wR_14_ok
    refine all_lt_succ ?_ wR_13_ok
    refine all_lt_succ ?_ wR_12_ok
    refine all_lt_succ ?_ wR_11_ok
    refine all_lt_succ ?_ wR_10_ok
    refine all_lt_succ ?_ wR_9_ok
    refine all_lt_succ ?_ wR_8_ok
    refine all_lt_succ ?_ wR_7_ok
    refine all_lt_succ ?_ wR_6_ok
    refine all_lt_succ ?_ wR_5_ok
    refine all_lt_succ ?_ wR_4_ok
    refine all_lt_succ ?_ wR_3_ok
    refine all_lt_succ ?_ wR_2_ok
    refine all_lt_succ ?_ wR_1_ok
    refine all_lt_succ ?_ wR_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

end

end ProverAsm.Layout.X64.Build
