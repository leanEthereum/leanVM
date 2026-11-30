module

public import X86.Pilot.NC33Walks
public import X86.Cfg.SpecWKit

/-!
# `Lanes::fold`'s pool task: each walk's writes

Every walk writes only the frame (region 0), the entry's walk only the saves' area, the exit's nothing, and the stores
also the task's output chunk (region 1 or 2), each decided on the walk by `allWithin`.
-/

namespace X86.Pilot.NC33Walks

open X86.Sym X86.Code.F.New_call_e2812849

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [23, 285] 10 SP) [(0, 0, 1280)] = true := by decide +kernel
theorem wH_w : allWithin (run code jumps [31] 23 SH) [(0, 0, 1280)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [36, 158] 32 SD) [(0, 0, 1280)] = true := by decide +kernel
theorem wF4_w : allWithin (run code jumps [] 36 S36) [(0, 0, 1280)] = true := by decide +kernel
theorem wS23_w : allWithin (run code jumps [] 158 S36) [(0, 0, 1280)] = true := by decide +kernel
theorem wXt_nil : allWithin (run code jumps [] 285 SX0) [] = true := by decide +kernel
theorem wR1_w : allWithin (run code jumps [] 47 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wXL_w : allWithin (run code jumps [65] 56 (SX 7)) [(0, 0, 1280)] = true := by decide +kernel
theorem wA1L_w : allWithin (run code jumps [65, 69] 65 (SA1 7)) [(0, 0, 1280)] = true := by decide +kernel
theorem wB1L_w : allWithin (run code jumps [65] 69 (SB1 7)) [(0, 0, 1280)] = true := by decide +kernel
theorem wM1_w : allWithin (run code jumps [] 88 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wM2_w : allWithin (run code jumps [] 95 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wRd_w : allWithin (run code jumps [] 99 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wG0_w : allWithin (run code jumps [130] 127 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wA2L_w : allWithin (run code jumps [130, 134, 23, 285] 130 (SA2 7)) [(0, 0, 1280), (1, 0, 128)] = true :=
  by decide +kernel
theorem wB2L_w : allWithin (run code jumps [130, 23, 285] 134 (SB2 7)) [(0, 0, 1280), (2, 0, 128)] = true :=
  by decide +kernel
theorem wS1_w : allWithin (run code jumps [] 169 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wYL_w : allWithin (run code jumps [182] 177 (SY 7)) [(0, 0, 1280)] = true := by decide +kernel
theorem wA3L_w : allWithin (run code jumps [182, 186] 182 (SA3 7)) [(0, 0, 1280)] = true := by decide +kernel
theorem wB3L_w : allWithin (run code jumps [182] 186 (SB3 7)) [(0, 0, 1280)] = true := by decide +kernel
theorem wN1_w : allWithin (run code jumps [] 201 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wN2_w : allWithin (run code jumps [] 209 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wRd2_w : allWithin (run code jumps [] 214 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wG1_w : allWithin (run code jumps [245] 242 SF) [(0, 0, 1280)] = true := by decide +kernel
theorem wA4L_w : allWithin (run code jumps [245, 249, 23, 285] 245 (SA4 7)) [(0, 0, 1280), (1, 0, 128)] = true :=
  by decide +kernel
theorem wB4L_w : allWithin (run code jumps [245, 23, 285] 249 (SB4 7)) [(0, 0, 1280), (2, 0, 128)] = true :=
  by decide +kernel

/-! ### The families, at each index -/

theorem wX_w : ∀ j < 7, allWithin (wX j) [(0, 0, 1280)] = true := by decide +kernel
theorem wA1_w : ∀ j < 7, allWithin (wA1 j) [(0, 0, 1280)] = true := by decide +kernel
theorem wB1_w : ∀ j < 7, allWithin (wB1 j) [(0, 0, 1280)] = true := by decide +kernel
theorem wA2_w : ∀ j < 7, allWithin (wA2 j) [(0, 0, 1280)] = true := by decide +kernel
theorem wB2_w : ∀ j < 7, allWithin (wB2 j) [(0, 0, 1280)] = true := by decide +kernel
theorem wY_w : ∀ j < 7, allWithin (wY j) [(0, 0, 1280)] = true := by decide +kernel
theorem wA3_w : ∀ j < 7, allWithin (wA3 j) [(0, 0, 1280)] = true := by decide +kernel
theorem wB3_w : ∀ j < 7, allWithin (wB3 j) [(0, 0, 1280)] = true := by decide +kernel
theorem wA4_w : ∀ j < 7, allWithin (wA4 j) [(0, 0, 1280)] = true := by decide +kernel
theorem wB4_w : ∀ j < 7, allWithin (wB4 j) [(0, 0, 1280)] = true := by decide +kernel

end

end X86.Pilot.NC33Walks
