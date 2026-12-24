module

public import ProverAsm.Layout.X64.Build.S2BWalksV_0
public import ProverAsm.Layout.X64.Build.S2BWalksV_1
public import ProverAsm.Layout.X64.Build.S2BWalksV_2
public import ProverAsm.Layout.X64.Build.S2BWalksV_3

/-!
# `split_stack` (S2), the windows' vectorized loop: the walk checks of every turn

`wWinV_ok`: `wWinV0_ok` to `wWinV12_ok` (`S2BWalksV_0` to `S2BWalksV_3`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The windows' loop's walk checks**, every turn. -/
theorem wWinV_ok : ∀ k ≤ 12, walkOkBG (cWinV k) (tgtWinV k) (fWinV k) = true := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
    k = 12 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [wWinV0_ok, wWinV1_ok, wWinV2_ok, wWinV3_ok, wWinV4_ok, wWinV5_ok, wWinV6_ok, wWinV7_ok, wWinV8_ok, wWinV9_ok, wWinV10_ok, wWinV11_ok, wWinV12_ok]

end

end ProverAsm.Layout.X64.Build
