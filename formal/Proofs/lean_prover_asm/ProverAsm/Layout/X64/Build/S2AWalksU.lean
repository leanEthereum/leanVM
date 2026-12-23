module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2): the input blocks' walk checks

The `27` unrolled input blocks' allocations (`cU j`), each walk's leaves edges (`leafOkS`).

Each walk's check is its own declaration, by the kernel in the fast form
(`walkOkS_of_F`); the family's check from its members (`all_lt_succ`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wU_0_ok : walkOkS (cU 0) (tgtU 0) (138 + 0) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_1_ok : walkOkS (cU 1) (tgtU 1) (138 + 1) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_2_ok : walkOkS (cU 2) (tgtU 2) (138 + 2) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_3_ok : walkOkS (cU 3) (tgtU 3) (138 + 3) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_4_ok : walkOkS (cU 4) (tgtU 4) (138 + 4) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_5_ok : walkOkS (cU 5) (tgtU 5) (138 + 5) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_6_ok : walkOkS (cU 6) (tgtU 6) (138 + 6) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_7_ok : walkOkS (cU 7) (tgtU 7) (138 + 7) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_8_ok : walkOkS (cU 8) (tgtU 8) (138 + 8) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_9_ok : walkOkS (cU 9) (tgtU 9) (138 + 9) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_10_ok : walkOkS (cU 10) (tgtU 10) (138 + 10) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_11_ok : walkOkS (cU 11) (tgtU 11) (138 + 11) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_12_ok : walkOkS (cU 12) (tgtU 12) (138 + 12) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_13_ok : walkOkS (cU 13) (tgtU 13) (138 + 13) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_14_ok : walkOkS (cU 14) (tgtU 14) (138 + 14) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_15_ok : walkOkS (cU 15) (tgtU 15) (138 + 15) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_16_ok : walkOkS (cU 16) (tgtU 16) (138 + 16) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_17_ok : walkOkS (cU 17) (tgtU 17) (138 + 17) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_18_ok : walkOkS (cU 18) (tgtU 18) (138 + 18) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_19_ok : walkOkS (cU 19) (tgtU 19) (138 + 19) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_20_ok : walkOkS (cU 20) (tgtU 20) (138 + 20) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_21_ok : walkOkS (cU 21) (tgtU 21) (138 + 21) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_22_ok : walkOkS (cU 22) (tgtU 22) (138 + 22) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_23_ok : walkOkS (cU 23) (tgtU 23) (138 + 23) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_24_ok : walkOkS (cU 24) (tgtU 24) (138 + 24) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_25_ok : walkOkS (cU 25) (tgtU 25) (138 + 25) = true :=
  walkOkS_of_F (by decide +kernel)
theorem wU_26_ok : walkOkS (cU 26) (tgtU 26) (138 + 26) = true :=
  walkOkS_of_F (by decide +kernel)

theorem wU_ok : ∀ k : Fin 27, walkOkS (cU k) (tgtU k) (138 + k) = true := by
  have h : ∀ k < 27, walkOkS (cU k) (tgtU k) (138 + k) = true := by
    refine all_lt_succ ?_ wU_26_ok
    refine all_lt_succ ?_ wU_25_ok
    refine all_lt_succ ?_ wU_24_ok
    refine all_lt_succ ?_ wU_23_ok
    refine all_lt_succ ?_ wU_22_ok
    refine all_lt_succ ?_ wU_21_ok
    refine all_lt_succ ?_ wU_20_ok
    refine all_lt_succ ?_ wU_19_ok
    refine all_lt_succ ?_ wU_18_ok
    refine all_lt_succ ?_ wU_17_ok
    refine all_lt_succ ?_ wU_16_ok
    refine all_lt_succ ?_ wU_15_ok
    refine all_lt_succ ?_ wU_14_ok
    refine all_lt_succ ?_ wU_13_ok
    refine all_lt_succ ?_ wU_12_ok
    refine all_lt_succ ?_ wU_11_ok
    refine all_lt_succ ?_ wU_10_ok
    refine all_lt_succ ?_ wU_9_ok
    refine all_lt_succ ?_ wU_8_ok
    refine all_lt_succ ?_ wU_7_ok
    refine all_lt_succ ?_ wU_6_ok
    refine all_lt_succ ?_ wU_5_ok
    refine all_lt_succ ?_ wU_4_ok
    refine all_lt_succ ?_ wU_3_ok
    refine all_lt_succ ?_ wU_2_ok
    refine all_lt_succ ?_ wU_1_ok
    refine all_lt_succ ?_ wU_0_ok
    exact all_lt_zero
  exact fun k => h k k.2

end

end ProverAsm.Layout.X64.Build
