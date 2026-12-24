module

public import ProverAsm.Bus.X64.Balance.Trees.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Trees.Cuts
public meta import ProverAsm.Bus.X64.Balance.LeafChk
public meta import ProverAsm.Bus.X64.Balance.Forms.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s trees: the walks

The walk from each cut of the trees to the cuts it reaches (`cutsB`); a cut inside the sides loop at each side; and
what their leaves are (`walkB`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk w3122_0 := run code jumpTargets cutsB (c3122 0).i (c3122 0).S
sym_walk w3122_1 := run code jumpTargets cutsB (c3122 1).i (c3122 1).S
sym_walk w3122_2 := run code jumpTargets cutsB (c3122 2).i (c3122 2).S
sym_walk w3130_0 := run code jumpTargets cutsB (c3130 0).i (c3130 0).S
sym_walk w3130_1 := run code jumpTargets cutsB (c3130 1).i (c3130 1).S
sym_walk w3130_2 := run code jumpTargets cutsB (c3130 2).i (c3130 2).S
sym_walk w3183_0 := run code jumpTargets cutsB (c3183 0).i (c3183 0).S
sym_walk w3183_1 := run code jumpTargets cutsB (c3183 1).i (c3183 1).S
sym_walk w3183_2 := run code jumpTargets cutsB (c3183 2).i (c3183 2).S
sym_walk w3186_0 := run code jumpTargets cutsB (c3186 0).i (c3186 0).S
sym_walk w3186_1 := run code jumpTargets cutsB (c3186 1).i (c3186 1).S
sym_walk w3186_2 := run code jumpTargets cutsB (c3186 2).i (c3186 2).S
sym_walk w3207_0 := run code jumpTargets cutsB (c3207 0).i (c3207 0).S
sym_walk w3207_1 := run code jumpTargets cutsB (c3207 1).i (c3207 1).S
sym_walk w3207_2 := run code jumpTargets cutsB (c3207 2).i (c3207 2).S
sym_walk w3208_0 := run code jumpTargets cutsB (c3208 0).i (c3208 0).S
sym_walk w3208_1 := run code jumpTargets cutsB (c3208 1).i (c3208 1).S
sym_walk w3208_2 := run code jumpTargets cutsB (c3208 2).i (c3208 2).S
sym_walk w3225_0 := run code jumpTargets cutsB (c3225 0).i (c3225 0).S
sym_walk w3225_1 := run code jumpTargets cutsB (c3225 1).i (c3225 1).S
sym_walk w3225_2 := run code jumpTargets cutsB (c3225 2).i (c3225 2).S
sym_walk w3228_0 := run code jumpTargets cutsB (c3228 0).i (c3228 0).S
sym_walk w3228_1 := run code jumpTargets cutsB (c3228 1).i (c3228 1).S
sym_walk w3228_2 := run code jumpTargets cutsB (c3228 2).i (c3228 2).S
sym_walk w3231_0 := run code jumpTargets cutsB (c3231 0).i (c3231 0).S
sym_walk w3231_1 := run code jumpTargets cutsB (c3231 1).i (c3231 1).S
sym_walk w3231_2 := run code jumpTargets cutsB (c3231 2).i (c3231 2).S
sym_walk w3253_0 := run code jumpTargets cutsB (c3253 0).i (c3253 0).S
sym_walk w3253_1 := run code jumpTargets cutsB (c3253 1).i (c3253 1).S
sym_walk w3253_2 := run code jumpTargets cutsB (c3253 2).i (c3253 2).S
sym_walk w3254_0 := run code jumpTargets cutsB (c3254 0).i (c3254 0).S
sym_walk w3254_1 := run code jumpTargets cutsB (c3254 1).i (c3254 1).S
sym_walk w3254_2 := run code jumpTargets cutsB (c3254 2).i (c3254 2).S
sym_walk w3265_0 := run code jumpTargets cutsB (c3265 0).i (c3265 0).S
sym_walk w3265_1 := run code jumpTargets cutsB (c3265 1).i (c3265 1).S
sym_walk w3265_2 := run code jumpTargets cutsB (c3265 2).i (c3265 2).S
sym_walk w3278_0 := run code jumpTargets cutsB (c3278 0).i (c3278 0).S
sym_walk w3278_1 := run code jumpTargets cutsB (c3278 1).i (c3278 1).S
sym_walk w3278_2 := run code jumpTargets cutsB (c3278 2).i (c3278 2).S
sym_walk w3323_0 := run code jumpTargets cutsB (c3323 0).i (c3323 0).S
sym_walk w3323_1 := run code jumpTargets cutsB (c3323 1).i (c3323 1).S
sym_walk w3323_2 := run code jumpTargets cutsB (c3323 2).i (c3323 2).S
sym_walk w3325_0 := run code jumpTargets cutsB (c3325 0).i (c3325 0).S
sym_walk w3325_1 := run code jumpTargets cutsB (c3325 1).i (c3325 1).S
sym_walk w3325_2 := run code jumpTargets cutsB (c3325 2).i (c3325 2).S
sym_walk w3328_0 := run code jumpTargets cutsB (c3328 0).i (c3328 0).S
sym_walk w3328_1 := run code jumpTargets cutsB (c3328 1).i (c3328 1).S
sym_walk w3328_2 := run code jumpTargets cutsB (c3328 2).i (c3328 2).S
sym_walk w3334_0 := run code jumpTargets cutsB (c3334 0).i (c3334 0).S
sym_walk w3334_1 := run code jumpTargets cutsB (c3334 1).i (c3334 1).S
sym_walk w3334_2 := run code jumpTargets cutsB (c3334 2).i (c3334 2).S
sym_walk w3341_0 := run code jumpTargets cutsB (c3341 0).i (c3341 0).S
sym_walk w3341_1 := run code jumpTargets cutsB (c3341 1).i (c3341 1).S
sym_walk w3341_2 := run code jumpTargets cutsB (c3341 2).i (c3341 2).S
sym_walk w3343_0 := run code jumpTargets cutsB (c3343 0).i (c3343 0).S
sym_walk w3343_1 := run code jumpTargets cutsB (c3343 1).i (c3343 1).S
sym_walk w3343_2 := run code jumpTargets cutsB (c3343 2).i (c3343 2).S
sym_walk w3347_0 := run code jumpTargets cutsB (c3347 0).i (c3347 0).S
sym_walk w3347_1 := run code jumpTargets cutsB (c3347 1).i (c3347 1).S
sym_walk w3347_2 := run code jumpTargets cutsB (c3347 2).i (c3347 2).S
sym_walk w3357_0 := run code jumpTargets cutsB (c3357 0).i (c3357 0).S
sym_walk w3357_1 := run code jumpTargets cutsB (c3357 1).i (c3357 1).S
sym_walk w3357_2 := run code jumpTargets cutsB (c3357 2).i (c3357 2).S
sym_walk w3358_0 := run code jumpTargets cutsB (c3358 0).i (c3358 0).S
sym_walk w3358_1 := run code jumpTargets cutsB (c3358 1).i (c3358 1).S
sym_walk w3358_2 := run code jumpTargets cutsB (c3358 2).i (c3358 2).S
sym_walk w3368 := run code jumpTargets cutsB c3368.i c3368.S
sym_walk w3369 := run code jumpTargets cutsB c3369.i c3369.S
sym_walk w3370 := run code jumpTargets cutsB c3370.i c3370.S
sym_walk w3371 := run code jumpTargets cutsB c3371.i c3371.S
sym_walk w3374 := run code jumpTargets cutsB c3374.i c3374.S
sym_walk w3375 := run code jumpTargets cutsB c3375.i c3375.S
sym_walk w3385 := run code jumpTargets cutsB c3385.i c3385.S
sym_walk w3392 := run code jumpTargets cutsB c3392.i c3392.S
sym_walk w3398 := run code jumpTargets cutsB c3398.i c3398.S
sym_walk w3402 := run code jumpTargets cutsB c3402.i c3402.S
sym_walk w3406 := run code jumpTargets cutsB c3406.i c3406.S
sym_walk w3407 := run code jumpTargets cutsB c3407.i c3407.S
sym_walk w3408 := run code jumpTargets cutsB c3408.i c3408.S
sym_walk w3414 := run code jumpTargets cutsB c3414.i c3414.S
sym_walk w3415 := run code jumpTargets cutsB c3415.i c3415.S
sym_walk w3420 := run code jumpTargets cutsB c3420.i c3420.S
sym_walk w3421 := run code jumpTargets cutsB c3421.i c3421.S
sym_walk w3425 := run code jumpTargets cutsB c3425.i c3425.S
sym_walk w3426 := run code jumpTargets cutsB c3426.i c3426.S
sym_walk w3434 := run code jumpTargets cutsB c3434.i c3434.S
sym_walk w3438 := run code jumpTargets cutsB c3438.i c3438.S
sym_walk w3442 := run code jumpTargets cutsB c3442.i c3442.S
sym_walk w3443 := run code jumpTargets cutsB c3443.i c3443.S
sym_walk w3448 := run code jumpTargets cutsB c3448.i c3448.S
sym_walk w3449 := run code jumpTargets cutsB c3449.i c3449.S
sym_walk w3453 := run code jumpTargets cutsB c3453.i c3453.S
sym_walk w3454 := run code jumpTargets cutsB c3454.i c3454.S
sym_walk w3461 := run code jumpTargets cutsB c3461.i c3461.S
sym_walk w3462 := run code jumpTargets cutsB c3462.i c3462.S
sym_walk w3466 := run code jumpTargets cutsB c3466.i c3466.S
sym_walk w4474 := run code jumpTargets cutsB c4474.i c4474.S
sym_walk w4475 := run code jumpTargets cutsB c4475.i c4475.S
sym_walk w4481 := run code jumpTargets cutsB c4481.i c4481.S

theorem w3122_0_ok : (run code jumpTargets cutsB (c3122 0).i (c3122 0).S).all (walkB (c3122 0)
    [.edge (c3130 0) 11]) = true := by
  rw [w3122_0]; decide +kernel

theorem w3122_1_ok : (run code jumpTargets cutsB (c3122 1).i (c3122 1).S).all (walkB (c3122 1)
    [.edge (c3130 1) 11]) = true := by
  rw [w3122_1]; decide +kernel

theorem w3122_2_ok : (run code jumpTargets cutsB (c3122 2).i (c3122 2).S).all (walkB (c3122 2)
    [.edge (c3130 2) 11]) = true := by
  rw [w3122_2]; decide +kernel

theorem w3130_0_ok : (run code jumpTargets cutsB (c3130 0).i (c3130 0).S).all (walkB (c3130 0)
    [.stop, .edge c4481 7, .stop,
    .edge c4475 7, .edge c4474 7, .edge (c3130 1) 11,
    .edge (c3186 1) 11]) = true := by
  rw [w3130_0]; decide +kernel

theorem w3130_1_ok : (run code jumpTargets cutsB (c3130 1).i (c3130 1).S).all (walkB (c3130 1)
    [.stop, .edge c4481 7, .stop,
    .edge c4475 7, .edge c4474 7, .edge (c3130 2) 11,
    .edge (c3186 2) 11]) = true := by
  rw [w3130_1]; decide +kernel

theorem w3130_2_ok : (run code jumpTargets cutsB (c3130 2).i (c3130 2).S).all (walkB (c3130 2)
    [.edge c3368 7]) = true := by
  rw [w3130_2]; decide +kernel

theorem w3183_0_ok : (run code jumpTargets cutsB (c3183 0).i (c3183 0).S).all (walkB (c3183 0)
    [.edge (c3122 0) 11, .edge (c3186 0) 11]) = true := by
  rw [w3183_0]; decide +kernel

theorem w3183_1_ok : (run code jumpTargets cutsB (c3183 1).i (c3183 1).S).all (walkB (c3183 1)
    [.edge (c3122 1) 11, .edge (c3186 1) 11]) = true := by
  rw [w3183_1]; decide +kernel

theorem w3183_2_ok : (run code jumpTargets cutsB (c3183 2).i (c3183 2).S).all (walkB (c3183 2)
    [.edge (c3122 2) 11, .edge (c3186 2) 11]) = true := by
  rw [w3183_2]; decide +kernel

theorem w3186_0_ok : (run code jumpTargets cutsB (c3186 0).i (c3186 0).S).all (walkB (c3186 0)
    [.edge (c3183 0) 11, .edge (c3183 0) 11, .edge (c3183 0) 11,
    .edge (c3207 0) 11]) = true := by
  rw [w3186_0]; decide +kernel

theorem w3186_1_ok : (run code jumpTargets cutsB (c3186 1).i (c3186 1).S).all (walkB (c3186 1)
    [.edge (c3183 1) 11, .edge (c3183 1) 11, .edge (c3183 1) 11,
    .edge (c3207 1) 11]) = true := by
  rw [w3186_1]; decide +kernel

theorem w3186_2_ok : (run code jumpTargets cutsB (c3186 2).i (c3186 2).S).all (walkB (c3186 2)
    [.edge (c3183 2) 11, .edge (c3183 2) 11, .edge (c3183 2) 11,
    .edge (c3207 2) 11]) = true := by
  rw [w3186_2]; decide +kernel

theorem w3207_0_ok : (run code jumpTargets cutsB (c3207 0).i (c3207 0).S).all (walkB (c3207 0)
    [.callTo { B := (c3208 0), p := 11, res := [(.rax, 150)] }]) = true := by
  rw [w3207_0]; decide +kernel

theorem w3207_1_ok : (run code jumpTargets cutsB (c3207 1).i (c3207 1).S).all (walkB (c3207 1)
    [.callTo { B := (c3208 1), p := 11, res := [(.rax, 150)] }]) = true := by
  rw [w3207_1]; decide +kernel

theorem w3207_2_ok : (run code jumpTargets cutsB (c3207 2).i (c3207 2).S).all (walkB (c3207 2)
    [.callTo { B := (c3208 2), p := 11, res := [(.rax, 150)] }]) = true := by
  rw [w3207_2]; decide +kernel

theorem w3208_0_ok : (run code jumpTargets cutsB (c3208 0).i (c3208 0).S).all (walkB (c3208 0)
    [.stop, .edge (c3130 0) 11, .edge (c3225 0) 11]) = true := by
  rw [w3208_0]; decide +kernel

theorem w3208_1_ok : (run code jumpTargets cutsB (c3208 1).i (c3208 1).S).all (walkB (c3208 1)
    [.stop, .edge (c3130 1) 11, .edge (c3225 1) 11]) = true := by
  rw [w3208_1]; decide +kernel

theorem w3208_2_ok : (run code jumpTargets cutsB (c3208 2).i (c3208 2).S).all (walkB (c3208 2)
    [.stop, .edge (c3130 2) 11, .edge (c3225 2) 11]) = true := by
  rw [w3208_2]; decide +kernel

theorem w3225_0_ok : (run code jumpTargets cutsB (c3225 0).i (c3225 0).S).all (walkB (c3225 0)
    [.edge (c3231 0) 11]) = true := by
  rw [w3225_0]; decide +kernel

theorem w3225_1_ok : (run code jumpTargets cutsB (c3225 1).i (c3225 1).S).all (walkB (c3225 1)
    [.edge (c3231 1) 11]) = true := by
  rw [w3225_1]; decide +kernel

theorem w3225_2_ok : (run code jumpTargets cutsB (c3225 2).i (c3225 2).S).all (walkB (c3225 2)
    [.edge (c3231 2) 11]) = true := by
  rw [w3225_2]; decide +kernel

theorem w3228_0_ok : (run code jumpTargets cutsB (c3228 0).i (c3228 0).S).all (walkB (c3228 0)
    [.edge (c3357 0) 11, .edge (c3334 0) 11, .edge (c3278 0) 11,
    .edge (c3231 0) 11]) = true := by
  rw [w3228_0]; decide +kernel

theorem w3228_1_ok : (run code jumpTargets cutsB (c3228 1).i (c3228 1).S).all (walkB (c3228 1)
    [.edge (c3357 1) 11, .edge (c3334 1) 11, .edge (c3278 1) 11,
    .edge (c3231 1) 11]) = true := by
  rw [w3228_1]; decide +kernel

theorem w3228_2_ok : (run code jumpTargets cutsB (c3228 2).i (c3228 2).S).all (walkB (c3228 2)
    [.edge (c3357 2) 11, .edge (c3334 2) 11, .edge (c3278 2) 11,
    .edge (c3231 2) 11]) = true := by
  rw [w3228_2]; decide +kernel

theorem w3231_0_ok : (run code jumpTargets cutsB (c3231 0).i (c3231 0).S).all (walkB (c3231 0)
    [.edge (c3228 0) 11, .edge (c3228 0) 11, .edge (c3228 0) 11,
    .edge (c3265 0) 11, .edge (c3253 0) 11]) = true := by
  rw [w3231_0]; decide +kernel

theorem w3231_1_ok : (run code jumpTargets cutsB (c3231 1).i (c3231 1).S).all (walkB (c3231 1)
    [.edge (c3228 1) 11, .edge (c3228 1) 11, .edge (c3228 1) 11,
    .edge (c3265 1) 11, .edge (c3253 1) 11]) = true := by
  rw [w3231_1]; decide +kernel

theorem w3231_2_ok : (run code jumpTargets cutsB (c3231 2).i (c3231 2).S).all (walkB (c3231 2)
    [.edge (c3228 2) 11, .edge (c3228 2) 11, .edge (c3228 2) 11,
    .edge (c3265 2) 11, .edge (c3253 2) 11]) = true := by
  rw [w3231_2]; decide +kernel

theorem w3253_0_ok : (run code jumpTargets cutsB (c3253 0).i (c3253 0).S).all (walkB (c3253 0)
    [.callTo { B := (c3254 0), p := 11, res := [] }]) = true := by
  rw [w3253_0]; decide +kernel

theorem w3253_1_ok : (run code jumpTargets cutsB (c3253 1).i (c3253 1).S).all (walkB (c3253 1)
    [.callTo { B := (c3254 1), p := 11, res := [] }]) = true := by
  rw [w3253_1]; decide +kernel

theorem w3253_2_ok : (run code jumpTargets cutsB (c3253 2).i (c3253 2).S).all (walkB (c3253 2)
    [.callTo { B := (c3254 2), p := 11, res := [] }]) = true := by
  rw [w3253_2]; decide +kernel

theorem w3254_0_ok : (run code jumpTargets cutsB (c3254 0).i (c3254 0).S).all (walkB (c3254 0)
    [.edge (c3265 0) 11]) = true := by
  rw [w3254_0]; decide +kernel

theorem w3254_1_ok : (run code jumpTargets cutsB (c3254 1).i (c3254 1).S).all (walkB (c3254 1)
    [.edge (c3265 1) 11]) = true := by
  rw [w3254_1]; decide +kernel

theorem w3254_2_ok : (run code jumpTargets cutsB (c3254 2).i (c3254 2).S).all (walkB (c3254 2)
    [.edge (c3265 2) 11]) = true := by
  rw [w3254_2]; decide +kernel

theorem w3265_0_ok : (run code jumpTargets cutsB (c3265 0).i (c3265 0).S).all (walkB (c3265 0)
    [.edge (c3225 0) 11, .edge (c3357 0) 11, .edge (c3334 0) 11,
    .edge (c3278 0) 11]) = true := by
  rw [w3265_0]; decide +kernel

theorem w3265_1_ok : (run code jumpTargets cutsB (c3265 1).i (c3265 1).S).all (walkB (c3265 1)
    [.edge (c3225 1) 11, .edge (c3357 1) 11, .edge (c3334 1) 11,
    .edge (c3278 1) 11]) = true := by
  rw [w3265_1]; decide +kernel

theorem w3265_2_ok : (run code jumpTargets cutsB (c3265 2).i (c3265 2).S).all (walkB (c3265 2)
    [.edge (c3225 2) 11, .edge (c3357 2) 11, .edge (c3334 2) 11,
    .edge (c3278 2) 11]) = true := by
  rw [w3265_2]; decide +kernel

theorem w3278_0_ok : (run code jumpTargets cutsB (c3278 0).i (c3278 0).S).all (walkB (c3278 0)
    [.edge (c3130 0) 11]) = true := by
  rw [w3278_0]; decide +kernel

theorem w3278_1_ok : (run code jumpTargets cutsB (c3278 1).i (c3278 1).S).all (walkB (c3278 1)
    [.edge (c3130 1) 11]) = true := by
  rw [w3278_1]; decide +kernel

theorem w3278_2_ok : (run code jumpTargets cutsB (c3278 2).i (c3278 2).S).all (walkB (c3278 2)
    [.edge (c3130 2) 11]) = true := by
  rw [w3278_2]; decide +kernel

theorem w3323_0_ok : (run code jumpTargets cutsB (c3323 0).i (c3323 0).S).all (walkB (c3323 0)
    [.edge (c3325 0) 11]) = true := by
  rw [w3323_0]; decide +kernel

theorem w3323_1_ok : (run code jumpTargets cutsB (c3323 1).i (c3323 1).S).all (walkB (c3323 1)
    [.edge (c3325 1) 11]) = true := by
  rw [w3323_1]; decide +kernel

theorem w3323_2_ok : (run code jumpTargets cutsB (c3323 2).i (c3323 2).S).all (walkB (c3323 2)
    [.edge (c3325 2) 11]) = true := by
  rw [w3323_2]; decide +kernel

theorem w3325_0_ok : (run code jumpTargets cutsB (c3325 0).i (c3325 0).S).all (walkB (c3325 0)
    [.edge (c3328 0) 11]) = true := by
  rw [w3325_0]; decide +kernel

theorem w3325_1_ok : (run code jumpTargets cutsB (c3325 1).i (c3325 1).S).all (walkB (c3325 1)
    [.edge (c3328 1) 11]) = true := by
  rw [w3325_1]; decide +kernel

theorem w3325_2_ok : (run code jumpTargets cutsB (c3325 2).i (c3325 2).S).all (walkB (c3325 2)
    [.edge (c3328 2) 11]) = true := by
  rw [w3325_2]; decide +kernel

theorem w3328_0_ok : (run code jumpTargets cutsB (c3328 0).i (c3328 0).S).all (walkB (c3328 0)
    [.edge (c3278 0) 11, .edge (c3334 0) 11]) = true := by
  rw [w3328_0]; decide +kernel

theorem w3328_1_ok : (run code jumpTargets cutsB (c3328 1).i (c3328 1).S).all (walkB (c3328 1)
    [.edge (c3278 1) 11, .edge (c3334 1) 11]) = true := by
  rw [w3328_1]; decide +kernel

theorem w3328_2_ok : (run code jumpTargets cutsB (c3328 2).i (c3328 2).S).all (walkB (c3328 2)
    [.edge (c3278 2) 11, .edge (c3334 2) 11]) = true := by
  rw [w3328_2]; decide +kernel

theorem w3334_0_ok : (run code jumpTargets cutsB (c3334 0).i (c3334 0).S).all (walkB (c3334 0)
    [.edge (c3328 0) 11, .edge (c3341 0) 11]) = true := by
  rw [w3334_0]; decide +kernel

theorem w3334_1_ok : (run code jumpTargets cutsB (c3334 1).i (c3334 1).S).all (walkB (c3334 1)
    [.edge (c3328 1) 11, .edge (c3341 1) 11]) = true := by
  rw [w3334_1]; decide +kernel

theorem w3334_2_ok : (run code jumpTargets cutsB (c3334 2).i (c3334 2).S).all (walkB (c3334 2)
    [.edge (c3328 2) 11, .edge (c3341 2) 11]) = true := by
  rw [w3334_2]; decide +kernel

theorem w3341_0_ok : (run code jumpTargets cutsB (c3341 0).i (c3341 0).S).all (walkB (c3341 0)
    [.edge (c3343 0) 11]) = true := by
  rw [w3341_0]; decide +kernel

theorem w3341_1_ok : (run code jumpTargets cutsB (c3341 1).i (c3341 1).S).all (walkB (c3341 1)
    [.edge (c3343 1) 11]) = true := by
  rw [w3341_1]; decide +kernel

theorem w3341_2_ok : (run code jumpTargets cutsB (c3341 2).i (c3341 2).S).all (walkB (c3341 2)
    [.edge (c3343 2) 11]) = true := by
  rw [w3341_2]; decide +kernel

theorem w3343_0_ok : (run code jumpTargets cutsB (c3343 0).i (c3343 0).S).all (walkB (c3343 0)
    [.edge (c3323 0) 11, .edge (c3347 0) 11]) = true := by
  rw [w3343_0]; decide +kernel

theorem w3343_1_ok : (run code jumpTargets cutsB (c3343 1).i (c3343 1).S).all (walkB (c3343 1)
    [.edge (c3323 1) 11, .edge (c3347 1) 11]) = true := by
  rw [w3343_1]; decide +kernel

theorem w3343_2_ok : (run code jumpTargets cutsB (c3343 2).i (c3343 2).S).all (walkB (c3343 2)
    [.edge (c3323 2) 11, .edge (c3347 2) 11]) = true := by
  rw [w3343_2]; decide +kernel

theorem w3347_0_ok : (run code jumpTargets cutsB (c3347 0).i (c3347 0).S).all (walkB (c3347 0)
    [.edge (c3341 0) 11, .edge (c3325 0) 11]) = true := by
  rw [w3347_0]; decide +kernel

theorem w3347_1_ok : (run code jumpTargets cutsB (c3347 1).i (c3347 1).S).all (walkB (c3347 1)
    [.edge (c3341 1) 11, .edge (c3325 1) 11]) = true := by
  rw [w3347_1]; decide +kernel

theorem w3347_2_ok : (run code jumpTargets cutsB (c3347 2).i (c3347 2).S).all (walkB (c3347 2)
    [.edge (c3341 2) 11, .edge (c3325 2) 11]) = true := by
  rw [w3347_2]; decide +kernel

theorem w3357_0_ok : (run code jumpTargets cutsB (c3357 0).i (c3357 0).S).all (walkB (c3357 0)
    [.callTo { B := (c3358 0), p := 11, res := [] }]) = true := by
  rw [w3357_0]; decide +kernel

theorem w3357_1_ok : (run code jumpTargets cutsB (c3357 1).i (c3357 1).S).all (walkB (c3357 1)
    [.callTo { B := (c3358 1), p := 11, res := [] }]) = true := by
  rw [w3357_1]; decide +kernel

theorem w3357_2_ok : (run code jumpTargets cutsB (c3357 2).i (c3357 2).S).all (walkB (c3357 2)
    [.callTo { B := (c3358 2), p := 11, res := [] }]) = true := by
  rw [w3357_2]; decide +kernel

theorem w3358_0_ok : (run code jumpTargets cutsB (c3358 0).i (c3358 0).S).all (walkB (c3358 0)
    [.edge (c3278 0) 11]) = true := by
  rw [w3358_0]; decide +kernel

theorem w3358_1_ok : (run code jumpTargets cutsB (c3358 1).i (c3358 1).S).all (walkB (c3358 1)
    [.edge (c3278 1) 11]) = true := by
  rw [w3358_1]; decide +kernel

theorem w3358_2_ok : (run code jumpTargets cutsB (c3358 2).i (c3358 2).S).all (walkB (c3358 2)
    [.edge (c3278 2) 11]) = true := by
  rw [w3358_2]; decide +kernel

theorem w3368_ok : (run code jumpTargets cutsB c3368.i c3368.S).all (walkB c3368
    [.callTo { B := c3369, p := 7, res := [] }]) = true := by
  rw [w3368]; decide +kernel

theorem w3369_ok : (run code jumpTargets cutsB c3369.i c3369.S).all (walkB c3369
    [.edge c3370 7]) = true := by
  rw [w3369]; decide +kernel

theorem w3370_ok : (run code jumpTargets cutsB c3370.i c3370.S).all (walkB c3370
    [.callTo { B := c3371, p := 7, res := [] }]) = true := by
  rw [w3370]; decide +kernel

theorem w3371_ok : (run code jumpTargets cutsB c3371.i c3371.S).all (walkB c3371
    [.edge c3375 7, .edge c3374 7]) = true := by
  rw [w3371]; decide +kernel

theorem w3374_ok : (run code jumpTargets cutsB c3374.i c3374.S).all (walkB c3374
    [.callTo { B := c3375, p := 7, res := [] }]) = true := by
  rw [w3374]; decide +kernel

theorem w3375_ok : (run code jumpTargets cutsB c3375.i c3375.S).all (walkB c3375
    [.edge c3421 7, .edge c3420 7, .edge c3392 7]) = true := by
  rw [w3375]; decide +kernel

theorem w3385_ok : (run code jumpTargets cutsB c3385.i c3385.S).all (walkB c3385
    [.edge c3421 7, .edge c3420 7, .edge c3392 7]) = true := by
  rw [w3385]; decide +kernel

theorem w3392_ok : (run code jumpTargets cutsB c3392.i c3392.S).all (walkB c3392
    [.edge c3408 8, .edge c3402 7]) = true := by
  rw [w3392]; decide +kernel

theorem w3398_ok : (run code jumpTargets cutsB c3398.i c3398.S).all (walkB c3398
    [.edge c3408 7, .edge c3402 7]) = true := by
  rw [w3398]; decide +kernel

theorem w3402_ok : (run code jumpTargets cutsB c3402.i c3402.S).all (walkB c3402
    [.edge c3398 7, .edge c3406 7]) = true := by
  rw [w3402]; decide +kernel

theorem w3406_ok : (run code jumpTargets cutsB c3406.i c3406.S).all (walkB c3406
    [.callTo { B := c3407, p := 7, res := [] }]) = true := by
  rw [w3406]; decide +kernel

theorem w3407_ok : (run code jumpTargets cutsB c3407.i c3407.S).all (walkB c3407
    [.edge c3398 7]) = true := by
  rw [w3407]; decide +kernel

theorem w3408_ok : (run code jumpTargets cutsB c3408.i c3408.S).all (walkB c3408
    [.edge c3385 7, .edge c3414 7]) = true := by
  rw [w3408]; decide +kernel

theorem w3414_ok : (run code jumpTargets cutsB c3414.i c3414.S).all (walkB c3414
    [.callTo { B := c3415, p := 7, res := [] }]) = true := by
  rw [w3414]; decide +kernel

theorem w3415_ok : (run code jumpTargets cutsB c3415.i c3415.S).all (walkB c3415
    [.edge c3385 7]) = true := by
  rw [w3415]; decide +kernel

theorem w3420_ok : (run code jumpTargets cutsB c3420.i c3420.S).all (walkB c3420
    [.callTo { B := c3421, p := 7, res := [] }]) = true := by
  rw [w3420]; decide +kernel

theorem w3421_ok : (run code jumpTargets cutsB c3421.i c3421.S).all (walkB c3421
    [.edge c3426 7, .edge c3425 7]) = true := by
  rw [w3421]; decide +kernel

theorem w3425_ok : (run code jumpTargets cutsB c3425.i c3425.S).all (walkB c3425
    [.callTo { B := c3426, p := 7, res := [] }]) = true := by
  rw [w3425]; decide +kernel

theorem w3426_ok : (run code jumpTargets cutsB c3426.i c3426.S).all (walkB c3426
    [.edge c3449 7, .edge c3448 7, .edge c3438 7]) = true := by
  rw [w3426]; decide +kernel

theorem w3434_ok : (run code jumpTargets cutsB c3434.i c3434.S).all (walkB c3434
    [.edge c3449 7, .edge c3448 7, .edge c3438 7]) = true := by
  rw [w3434]; decide +kernel

theorem w3438_ok : (run code jumpTargets cutsB c3438.i c3438.S).all (walkB c3438
    [.edge c3434 7, .edge c3442 7]) = true := by
  rw [w3438]; decide +kernel

theorem w3442_ok : (run code jumpTargets cutsB c3442.i c3442.S).all (walkB c3442
    [.callTo { B := c3443, p := 7, res := [] }]) = true := by
  rw [w3442]; decide +kernel

theorem w3443_ok : (run code jumpTargets cutsB c3443.i c3443.S).all (walkB c3443
    [.edge c3434 7]) = true := by
  rw [w3443]; decide +kernel

theorem w3448_ok : (run code jumpTargets cutsB c3448.i c3448.S).all (walkB c3448
    [.callTo { B := c3449, p := 7, res := [] }]) = true := by
  rw [w3448]; decide +kernel

theorem w3449_ok : (run code jumpTargets cutsB c3449.i c3449.S).all (walkB c3449
    [.edge c3454 7, .edge c3453 7]) = true := by
  rw [w3449]; decide +kernel

theorem w3453_ok : (run code jumpTargets cutsB c3453.i c3453.S).all (walkB c3453
    [.callTo { B := c3454, p := 7, res := [] }]) = true := by
  rw [w3453]; decide +kernel

theorem w3454_ok : (run code jumpTargets cutsB c3454.i c3454.S).all (walkB c3454
    [.edge c3461 7]) = true := by
  rw [w3454]; decide +kernel

theorem w3461_ok : (run code jumpTargets cutsB c3461.i c3461.S).all (walkB c3461
    [.callTo { B := c3462, p := 7, res := [] }]) = true := by
  rw [w3461]; decide +kernel

theorem w3462_ok : (run code jumpTargets cutsB c3462.i c3462.S).all (walkB c3462
    [.edge c3466 7]) = true := by
  rw [w3462]; decide +kernel

theorem w3466_ok : (run code jumpTargets cutsB c3466.i c3466.S).all (walkB c3466
    [.callTo
      { B := Forms.cS, p := 7, res := [], resM := [(0, 1400, 54), (0, 1408, 55), (0, 1416, 56)],
        clim := [(0, 1400, 1496), (0, 280, 568)] }]) = true := by
  rw [w3466]; decide +kernel

theorem w4474_ok : (run code jumpTargets cutsB c4474.i c4474.S).all (walkB c4474
    [.callTo { B := c4475, p := 7, res := [] }]) = true := by
  rw [w4474]; decide +kernel

theorem w4475_ok : (run code jumpTargets cutsB c4475.i c4475.S).all (walkB c4475
    [.stop, .edge c4481 7]) = true := by
  rw [w4475]; decide +kernel

theorem w4481_ok : (run code jumpTargets cutsB c4481.i c4481.S).all (walkB c4481
    [.call]) = true := by
  rw [w4481]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
