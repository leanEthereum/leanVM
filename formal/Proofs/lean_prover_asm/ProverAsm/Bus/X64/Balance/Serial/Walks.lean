module

public import ProverAsm.Bus.X64.Balance.Serial.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChk
public import ProverAsm.Bus.X64.Balance.Trees.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Serial.Cuts
public meta import ProverAsm.Bus.X64.Balance.LeafChk
public meta import ProverAsm.Bus.X64.Balance.Trees.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s serial pass: the walks

The walk from each cut of the serial pass to the cuts it reaches (`cutsB`), from 2586 on; a cut inside the sides
loop at each side; and what their leaves are (`walkB`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk w2586 := run code jumpTargets cutsB c2586.i c2586.S
sym_walk w2608_0 := run code jumpTargets cutsB (c2608 0).i (c2608 0).S
sym_walk w2608_1 := run code jumpTargets cutsB (c2608 1).i (c2608 1).S
sym_walk w2608_2 := run code jumpTargets cutsB (c2608 2).i (c2608 2).S
sym_walk w2611_0 := run code jumpTargets cutsB (c2611 0).i (c2611 0).S
sym_walk w2611_1 := run code jumpTargets cutsB (c2611 1).i (c2611 1).S
sym_walk w2611_2 := run code jumpTargets cutsB (c2611 2).i (c2611 2).S
sym_walk w2615_0 := run code jumpTargets cutsB (c2615 0).i (c2615 0).S
sym_walk w2615_1 := run code jumpTargets cutsB (c2615 1).i (c2615 1).S
sym_walk w2615_2 := run code jumpTargets cutsB (c2615 2).i (c2615 2).S
sym_walk w2618_0 := run code jumpTargets cutsB (c2618 0).i (c2618 0).S
sym_walk w2618_1 := run code jumpTargets cutsB (c2618 1).i (c2618 1).S
sym_walk w2618_2 := run code jumpTargets cutsB (c2618 2).i (c2618 2).S
sym_walk w2629_0 := run code jumpTargets cutsB (c2629 0).i (c2629 0).S
sym_walk w2629_1 := run code jumpTargets cutsB (c2629 1).i (c2629 1).S
sym_walk w2629_2 := run code jumpTargets cutsB (c2629 2).i (c2629 2).S
sym_walk w2632_0 := run code jumpTargets cutsB (c2632 0).i (c2632 0).S
sym_walk w2632_1 := run code jumpTargets cutsB (c2632 1).i (c2632 1).S
sym_walk w2632_2 := run code jumpTargets cutsB (c2632 2).i (c2632 2).S
sym_walk w2636_0 := run code jumpTargets cutsB (c2636 0).i (c2636 0).S
sym_walk w2636_1 := run code jumpTargets cutsB (c2636 1).i (c2636 1).S
sym_walk w2636_2 := run code jumpTargets cutsB (c2636 2).i (c2636 2).S
sym_walk w2662_0 := run code jumpTargets cutsB (c2662 0).i (c2662 0).S
sym_walk w2662_1 := run code jumpTargets cutsB (c2662 1).i (c2662 1).S
sym_walk w2662_2 := run code jumpTargets cutsB (c2662 2).i (c2662 2).S
sym_walk w2663_0 := run code jumpTargets cutsB (c2663 0).i (c2663 0).S
sym_walk w2663_1 := run code jumpTargets cutsB (c2663 1).i (c2663 1).S
sym_walk w2663_2 := run code jumpTargets cutsB (c2663 2).i (c2663 2).S
sym_walk w2679_0 := run code jumpTargets cutsB (c2679 0).i (c2679 0).S
sym_walk w2679_1 := run code jumpTargets cutsB (c2679 1).i (c2679 1).S
sym_walk w2679_2 := run code jumpTargets cutsB (c2679 2).i (c2679 2).S
sym_walk w2701_0 := run code jumpTargets cutsB (c2701 0).i (c2701 0).S
sym_walk w2701_1 := run code jumpTargets cutsB (c2701 1).i (c2701 1).S
sym_walk w2701_2 := run code jumpTargets cutsB (c2701 2).i (c2701 2).S
sym_walk w2727_0 := run code jumpTargets cutsB (c2727 0).i (c2727 0).S
sym_walk w2727_1 := run code jumpTargets cutsB (c2727 1).i (c2727 1).S
sym_walk w2727_2 := run code jumpTargets cutsB (c2727 2).i (c2727 2).S
sym_walk w2728_0 := run code jumpTargets cutsB (c2728 0).i (c2728 0).S
sym_walk w2728_1 := run code jumpTargets cutsB (c2728 1).i (c2728 1).S
sym_walk w2728_2 := run code jumpTargets cutsB (c2728 2).i (c2728 2).S
sym_walk w2735_0 := run code jumpTargets cutsB (c2735 0).i (c2735 0).S
sym_walk w2735_1 := run code jumpTargets cutsB (c2735 1).i (c2735 1).S
sym_walk w2735_2 := run code jumpTargets cutsB (c2735 2).i (c2735 2).S
sym_walk w2782_0 := run code jumpTargets cutsB (c2782 0).i (c2782 0).S
sym_walk w2782_1 := run code jumpTargets cutsB (c2782 1).i (c2782 1).S
sym_walk w2782_2 := run code jumpTargets cutsB (c2782 2).i (c2782 2).S
sym_walk w2833_0 := run code jumpTargets cutsB (c2833 0).i (c2833 0).S
sym_walk w2833_1 := run code jumpTargets cutsB (c2833 1).i (c2833 1).S
sym_walk w2833_2 := run code jumpTargets cutsB (c2833 2).i (c2833 2).S
sym_walk w2890_0 := run code jumpTargets cutsB (c2890 0).i (c2890 0).S
sym_walk w2890_1 := run code jumpTargets cutsB (c2890 1).i (c2890 1).S
sym_walk w2890_2 := run code jumpTargets cutsB (c2890 2).i (c2890 2).S
sym_walk w2911_0 := run code jumpTargets cutsB (c2911 0).i (c2911 0).S
sym_walk w2911_1 := run code jumpTargets cutsB (c2911 1).i (c2911 1).S
sym_walk w2911_2 := run code jumpTargets cutsB (c2911 2).i (c2911 2).S
sym_walk w2923_0 := run code jumpTargets cutsB (c2923 0).i (c2923 0).S
sym_walk w2923_1 := run code jumpTargets cutsB (c2923 1).i (c2923 1).S
sym_walk w2923_2 := run code jumpTargets cutsB (c2923 2).i (c2923 2).S
sym_walk w2924_0 := run code jumpTargets cutsB (c2924 0).i (c2924 0).S
sym_walk w2924_1 := run code jumpTargets cutsB (c2924 1).i (c2924 1).S
sym_walk w2924_2 := run code jumpTargets cutsB (c2924 2).i (c2924 2).S
sym_walk w2932_0 := run code jumpTargets cutsB (c2932 0).i (c2932 0).S
sym_walk w2932_1 := run code jumpTargets cutsB (c2932 1).i (c2932 1).S
sym_walk w2932_2 := run code jumpTargets cutsB (c2932 2).i (c2932 2).S
sym_walk w2979_0 := run code jumpTargets cutsB (c2979 0).i (c2979 0).S
sym_walk w2979_1 := run code jumpTargets cutsB (c2979 1).i (c2979 1).S
sym_walk w2979_2 := run code jumpTargets cutsB (c2979 2).i (c2979 2).S
sym_walk w3031_0 := run code jumpTargets cutsB (c3031 0).i (c3031 0).S
sym_walk w3031_1 := run code jumpTargets cutsB (c3031 1).i (c3031 1).S
sym_walk w3031_2 := run code jumpTargets cutsB (c3031 2).i (c3031 2).S

theorem w2586_ok : (run code jumpTargets cutsB c2586.i c2586.S).all (walkB c2586
    [.stop, .stop, .edge (c2701 0) 11,
    .edge (c2701 0) 11, .stop, .edge (c2679 0) 11,
    .edge (c2629 0) 11]) = true := by
  rw [w2586]; decide +kernel

theorem w2608_0_ok : (run code jumpTargets cutsB (c2608 0).i (c2608 0).S).all (walkB (c2608 0)
    [.edge (c2611 0) 11]) = true := by
  rw [w2608_0]; decide +kernel

theorem w2608_1_ok : (run code jumpTargets cutsB (c2608 1).i (c2608 1).S).all (walkB (c2608 1)
    [.edge (c2611 1) 11]) = true := by
  rw [w2608_1]; decide +kernel

theorem w2608_2_ok : (run code jumpTargets cutsB (c2608 2).i (c2608 2).S).all (walkB (c2608 2)
    [.edge (c2611 2) 11]) = true := by
  rw [w2608_2]; decide +kernel

theorem w2611_0_ok : (run code jumpTargets cutsB (c2611 0).i (c2611 0).S).all (walkB (c2611 0)
    [.edge (c2615 0) 11]) = true := by
  rw [w2611_0]; decide +kernel

theorem w2611_1_ok : (run code jumpTargets cutsB (c2611 1).i (c2611 1).S).all (walkB (c2611 1)
    [.edge (c2615 1) 11]) = true := by
  rw [w2611_1]; decide +kernel

theorem w2611_2_ok : (run code jumpTargets cutsB (c2611 2).i (c2611 2).S).all (walkB (c2611 2)
    [.edge (c2615 2) 11]) = true := by
  rw [w2611_2]; decide +kernel

theorem w2615_0_ok : (run code jumpTargets cutsB (c2615 0).i (c2615 0).S).all (walkB (c2615 0)
    [.edge (c2618 0) 11]) = true := by
  rw [w2615_0]; decide +kernel

theorem w2615_1_ok : (run code jumpTargets cutsB (c2615 1).i (c2615 1).S).all (walkB (c2615 1)
    [.edge (c2618 1) 11]) = true := by
  rw [w2615_1]; decide +kernel

theorem w2615_2_ok : (run code jumpTargets cutsB (c2615 2).i (c2615 2).S).all (walkB (c2615 2)
    [.edge (c2618 2) 11]) = true := by
  rw [w2615_2]; decide +kernel

theorem w2618_0_ok : (run code jumpTargets cutsB (c2618 0).i (c2618 0).S).all (walkB (c2618 0)
    [.stop, .stop, .edge (c2701 1) 11,
    .edge (c2701 1) 11, .stop, .edge (c2679 1) 11,
    .edge (c2629 1) 11]) = true := by
  rw [w2618_0]; decide +kernel

theorem w2618_1_ok : (run code jumpTargets cutsB (c2618 1).i (c2618 1).S).all (walkB (c2618 1)
    [.stop, .stop, .edge (c2701 2) 11,
    .edge (c2701 2) 11, .stop, .edge (c2679 2) 11,
    .edge (c2629 2) 11]) = true := by
  rw [w2618_1]; decide +kernel

theorem w2618_2_ok : (run code jumpTargets cutsB (c2618 2).i (c2618 2).S).all (walkB (c2618 2)
    [.stop, .edge c4481 7, .stop,
    .edge c4475 7, .edge c4474 7, .edge (c3130 0) 11,
    .edge (c3186 0) 11]) = true := by
  rw [w2618_2]; decide +kernel

theorem w2629_0_ok : (run code jumpTargets cutsB (c2629 0).i (c2629 0).S).all (walkB (c2629 0)
    [.edge (c2636 0) 11]) = true := by
  rw [w2629_0]; decide +kernel

theorem w2629_1_ok : (run code jumpTargets cutsB (c2629 1).i (c2629 1).S).all (walkB (c2629 1)
    [.edge (c2636 1) 11]) = true := by
  rw [w2629_1]; decide +kernel

theorem w2629_2_ok : (run code jumpTargets cutsB (c2629 2).i (c2629 2).S).all (walkB (c2629 2)
    [.edge (c2636 2) 11]) = true := by
  rw [w2629_2]; decide +kernel

theorem w2632_0_ok : (run code jumpTargets cutsB (c2632 0).i (c2632 0).S).all (walkB (c2632 0)
    [.stop, .stop, .edge (c2701 0) 11,
    .edge (c2701 0) 11, .stop, .edge (c2679 0) 11,
    .edge (c2636 0) 11]) = true := by
  rw [w2632_0]; decide +kernel

theorem w2632_1_ok : (run code jumpTargets cutsB (c2632 1).i (c2632 1).S).all (walkB (c2632 1)
    [.stop, .stop, .edge (c2701 1) 11,
    .edge (c2701 1) 11, .stop, .edge (c2679 1) 11,
    .edge (c2636 1) 11]) = true := by
  rw [w2632_1]; decide +kernel

theorem w2632_2_ok : (run code jumpTargets cutsB (c2632 2).i (c2632 2).S).all (walkB (c2632 2)
    [.stop, .stop, .edge (c2701 2) 11,
    .edge (c2701 2) 11, .stop, .edge (c2679 2) 11,
    .edge (c2636 2) 11]) = true := by
  rw [w2632_2]; decide +kernel

theorem w2636_0_ok : (run code jumpTargets cutsB (c2636 0).i (c2636 0).S).all (walkB (c2636 0)
    [.edge (c2632 0) 11, .edge (c2632 0) 11, .stop,
    .stop, .edge (c2662 0) 12]) = true := by
  rw [w2636_0]; decide +kernel

theorem w2636_1_ok : (run code jumpTargets cutsB (c2636 1).i (c2636 1).S).all (walkB (c2636 1)
    [.edge (c2632 1) 11, .edge (c2632 1) 11, .stop,
    .stop, .edge (c2662 1) 12]) = true := by
  rw [w2636_1]; decide +kernel

theorem w2636_2_ok : (run code jumpTargets cutsB (c2636 2).i (c2636 2).S).all (walkB (c2636 2)
    [.edge (c2632 2) 11, .edge (c2632 2) 11, .stop,
    .stop, .edge (c2662 2) 12]) = true := by
  rw [w2636_2]; decide +kernel

theorem w2662_0_ok : (run code jumpTargets cutsB (c2662 0).i (c2662 0).S).all (walkB (c2662 0)
    [.callTo { B := (c2663 0), p := 12, res := [] }]) = true := by
  rw [w2662_0]; decide +kernel

theorem w2662_1_ok : (run code jumpTargets cutsB (c2662 1).i (c2662 1).S).all (walkB (c2662 1)
    [.callTo { B := (c2663 1), p := 12, res := [] }]) = true := by
  rw [w2662_1]; decide +kernel

theorem w2662_2_ok : (run code jumpTargets cutsB (c2662 2).i (c2662 2).S).all (walkB (c2662 2)
    [.callTo { B := (c2663 2), p := 12, res := [] }]) = true := by
  rw [w2662_2]; decide +kernel

theorem w2663_0_ok : (run code jumpTargets cutsB (c2663 0).i (c2663 0).S).all (walkB (c2663 0)
    [.edge (c2629 0) 11, .stop, .stop,
    .edge (c2701 0) 11, .edge (c2701 0) 11, .stop,
    .edge (c2679 0) 11]) = true := by
  rw [w2663_0]; decide +kernel

theorem w2663_1_ok : (run code jumpTargets cutsB (c2663 1).i (c2663 1).S).all (walkB (c2663 1)
    [.edge (c2629 1) 11, .stop, .stop,
    .edge (c2701 1) 11, .edge (c2701 1) 11, .stop,
    .edge (c2679 1) 11]) = true := by
  rw [w2663_1]; decide +kernel

theorem w2663_2_ok : (run code jumpTargets cutsB (c2663 2).i (c2663 2).S).all (walkB (c2663 2)
    [.edge (c2629 2) 11, .stop, .stop,
    .edge (c2701 2) 11, .edge (c2701 2) 11, .stop,
    .edge (c2679 2) 11]) = true := by
  rw [w2663_2]; decide +kernel

theorem w2679_0_ok : (run code jumpTargets cutsB (c2679 0).i (c2679 0).S).all (walkB (c2679 0)
    [.stop, .stop, .edge (c2701 0) 11,
    .edge (c2701 0) 11]) = true := by
  rw [w2679_0]; decide +kernel

theorem w2679_1_ok : (run code jumpTargets cutsB (c2679 1).i (c2679 1).S).all (walkB (c2679 1)
    [.stop, .stop, .edge (c2701 1) 11,
    .edge (c2701 1) 11]) = true := by
  rw [w2679_1]; decide +kernel

theorem w2679_2_ok : (run code jumpTargets cutsB (c2679 2).i (c2679 2).S).all (walkB (c2679 2)
    [.stop, .stop, .edge (c2701 2) 11,
    .edge (c2701 2) 11]) = true := by
  rw [w2679_2]; decide +kernel

theorem w2701_0_ok : (run code jumpTargets cutsB (c2701 0).i (c2701 0).S).all (walkB (c2701 0)
    [.stop, .edge (c2727 0) 11]) = true := by
  rw [w2701_0]; decide +kernel

theorem w2701_1_ok : (run code jumpTargets cutsB (c2701 1).i (c2701 1).S).all (walkB (c2701 1)
    [.stop, .edge (c2727 1) 11]) = true := by
  rw [w2701_1]; decide +kernel

theorem w2701_2_ok : (run code jumpTargets cutsB (c2701 2).i (c2701 2).S).all (walkB (c2701 2)
    [.stop, .edge (c2727 2) 11]) = true := by
  rw [w2701_2]; decide +kernel

theorem w2727_0_ok : (run code jumpTargets cutsB (c2727 0).i (c2727 0).S).all (walkB (c2727 0)
    [.callTo { B := (c2728 0), p := 11, res := [] }]) = true := by
  rw [w2727_0]; decide +kernel

theorem w2727_1_ok : (run code jumpTargets cutsB (c2727 1).i (c2727 1).S).all (walkB (c2727 1)
    [.callTo { B := (c2728 1), p := 11, res := [] }]) = true := by
  rw [w2727_1]; decide +kernel

theorem w2727_2_ok : (run code jumpTargets cutsB (c2727 2).i (c2727 2).S).all (walkB (c2727 2)
    [.callTo { B := (c2728 2), p := 11, res := [] }]) = true := by
  rw [w2727_2]; decide +kernel

theorem w2728_0_ok : (run code jumpTargets cutsB (c2728 0).i (c2728 0).S).all (walkB (c2728 0)
    [.stop, .stop, .stop,
    .edge (c2911 0) 11, .edge (c2890 0) 11, .edge (c2735 0) 11]) = true := by
  rw [w2728_0]; decide +kernel

theorem w2728_1_ok : (run code jumpTargets cutsB (c2728 1).i (c2728 1).S).all (walkB (c2728 1)
    [.stop, .stop, .stop,
    .edge (c2911 1) 11, .edge (c2890 1) 11, .edge (c2735 1) 11]) = true := by
  rw [w2728_1]; decide +kernel

theorem w2728_2_ok : (run code jumpTargets cutsB (c2728 2).i (c2728 2).S).all (walkB (c2728 2)
    [.stop, .stop, .stop,
    .edge (c2911 2) 11, .edge (c2890 2) 11, .edge (c2735 2) 11]) = true := by
  rw [w2728_2]; decide +kernel

theorem w2735_0_ok : (run code jumpTargets cutsB (c2735 0).i (c2735 0).S).all (walkB (c2735 0)
    [.edge (c2890 0) 11, .edge (c2782 0) 11]) = true := by
  rw [w2735_0]; decide +kernel

theorem w2735_1_ok : (run code jumpTargets cutsB (c2735 1).i (c2735 1).S).all (walkB (c2735 1)
    [.edge (c2890 1) 11, .edge (c2782 1) 11]) = true := by
  rw [w2735_1]; decide +kernel

theorem w2735_2_ok : (run code jumpTargets cutsB (c2735 2).i (c2735 2).S).all (walkB (c2735 2)
    [.edge (c2890 2) 11, .edge (c2782 2) 11]) = true := by
  rw [w2735_2]; decide +kernel

theorem w2782_0_ok : (run code jumpTargets cutsB (c2782 0).i (c2782 0).S).all (walkB (c2782 0)
    [.edge (c2890 0) 11, .edge (c2833 0) 11]) = true := by
  rw [w2782_0]; decide +kernel

theorem w2782_1_ok : (run code jumpTargets cutsB (c2782 1).i (c2782 1).S).all (walkB (c2782 1)
    [.edge (c2890 1) 11, .edge (c2833 1) 11]) = true := by
  rw [w2782_1]; decide +kernel

theorem w2782_2_ok : (run code jumpTargets cutsB (c2782 2).i (c2782 2).S).all (walkB (c2782 2)
    [.edge (c2890 2) 11, .edge (c2833 2) 11]) = true := by
  rw [w2782_2]; decide +kernel

theorem w2833_0_ok : (run code jumpTargets cutsB (c2833 0).i (c2833 0).S).all (walkB (c2833 0)
    [.edge (c2890 0) 11]) = true := by
  rw [w2833_0]; decide +kernel

theorem w2833_1_ok : (run code jumpTargets cutsB (c2833 1).i (c2833 1).S).all (walkB (c2833 1)
    [.edge (c2890 1) 11]) = true := by
  rw [w2833_1]; decide +kernel

theorem w2833_2_ok : (run code jumpTargets cutsB (c2833 2).i (c2833 2).S).all (walkB (c2833 2)
    [.edge (c2890 2) 11]) = true := by
  rw [w2833_2]; decide +kernel

theorem w2890_0_ok : (run code jumpTargets cutsB (c2890 0).i (c2890 0).S).all (walkB (c2890 0)
    [.stop, .stop, .stop,
    .edge (c2911 0) 11]) = true := by
  rw [w2890_0]; decide +kernel

theorem w2890_1_ok : (run code jumpTargets cutsB (c2890 1).i (c2890 1).S).all (walkB (c2890 1)
    [.stop, .stop, .stop,
    .edge (c2911 1) 11]) = true := by
  rw [w2890_1]; decide +kernel

theorem w2890_2_ok : (run code jumpTargets cutsB (c2890 2).i (c2890 2).S).all (walkB (c2890 2)
    [.stop, .stop, .stop,
    .edge (c2911 2) 11]) = true := by
  rw [w2890_2]; decide +kernel

theorem w2911_0_ok : (run code jumpTargets cutsB (c2911 0).i (c2911 0).S).all (walkB (c2911 0)
    [.edge (c2923 0) 11]) = true := by
  rw [w2911_0]; decide +kernel

theorem w2911_1_ok : (run code jumpTargets cutsB (c2911 1).i (c2911 1).S).all (walkB (c2911 1)
    [.edge (c2923 1) 11]) = true := by
  rw [w2911_1]; decide +kernel

theorem w2911_2_ok : (run code jumpTargets cutsB (c2911 2).i (c2911 2).S).all (walkB (c2911 2)
    [.edge (c2923 2) 11]) = true := by
  rw [w2911_2]; decide +kernel

theorem w2923_0_ok : (run code jumpTargets cutsB (c2923 0).i (c2923 0).S).all (walkB (c2923 0)
    [.callTo { B := (c2924 0), p := 11, res := [] }]) = true := by
  rw [w2923_0]; decide +kernel

theorem w2923_1_ok : (run code jumpTargets cutsB (c2923 1).i (c2923 1).S).all (walkB (c2923 1)
    [.callTo { B := (c2924 1), p := 11, res := [] }]) = true := by
  rw [w2923_1]; decide +kernel

theorem w2923_2_ok : (run code jumpTargets cutsB (c2923 2).i (c2923 2).S).all (walkB (c2923 2)
    [.callTo { B := (c2924 2), p := 11, res := [] }]) = true := by
  rw [w2923_2]; decide +kernel

theorem w2924_0_ok : (run code jumpTargets cutsB (c2924 0).i (c2924 0).S).all (walkB (c2924 0)
    [.edge (c2618 0) 11, .edge (c2608 0) 11, .edge (c2932 0) 11]) = true := by
  rw [w2924_0]; decide +kernel

theorem w2924_1_ok : (run code jumpTargets cutsB (c2924 1).i (c2924 1).S).all (walkB (c2924 1)
    [.edge (c2618 1) 11, .edge (c2608 1) 11, .edge (c2932 1) 11]) = true := by
  rw [w2924_1]; decide +kernel

theorem w2924_2_ok : (run code jumpTargets cutsB (c2924 2).i (c2924 2).S).all (walkB (c2924 2)
    [.edge (c2618 2) 11, .edge (c2608 2) 11, .edge (c2932 2) 11]) = true := by
  rw [w2924_2]; decide +kernel

theorem w2932_0_ok : (run code jumpTargets cutsB (c2932 0).i (c2932 0).S).all (walkB (c2932 0)
    [.edge (c2611 0) 11, .edge (c2979 0) 11]) = true := by
  rw [w2932_0]; decide +kernel

theorem w2932_1_ok : (run code jumpTargets cutsB (c2932 1).i (c2932 1).S).all (walkB (c2932 1)
    [.edge (c2611 1) 11, .edge (c2979 1) 11]) = true := by
  rw [w2932_1]; decide +kernel

theorem w2932_2_ok : (run code jumpTargets cutsB (c2932 2).i (c2932 2).S).all (walkB (c2932 2)
    [.edge (c2611 2) 11, .edge (c2979 2) 11]) = true := by
  rw [w2932_2]; decide +kernel

theorem w2979_0_ok : (run code jumpTargets cutsB (c2979 0).i (c2979 0).S).all (walkB (c2979 0)
    [.edge (c2611 0) 11, .edge (c3031 0) 11]) = true := by
  rw [w2979_0]; decide +kernel

theorem w2979_1_ok : (run code jumpTargets cutsB (c2979 1).i (c2979 1).S).all (walkB (c2979 1)
    [.edge (c2611 1) 11, .edge (c3031 1) 11]) = true := by
  rw [w2979_1]; decide +kernel

theorem w2979_2_ok : (run code jumpTargets cutsB (c2979 2).i (c2979 2).S).all (walkB (c2979 2)
    [.edge (c2611 2) 11, .edge (c3031 2) 11]) = true := by
  rw [w2979_2]; decide +kernel

theorem w3031_0_ok : (run code jumpTargets cutsB (c3031 0).i (c3031 0).S).all (walkB (c3031 0)
    [.edge (c2611 0) 11]) = true := by
  rw [w3031_0]; decide +kernel

theorem w3031_1_ok : (run code jumpTargets cutsB (c3031 1).i (c3031 1).S).all (walkB (c3031 1)
    [.edge (c2611 1) 11]) = true := by
  rw [w3031_1]; decide +kernel

theorem w3031_2_ok : (run code jumpTargets cutsB (c3031 2).i (c3031 2).S).all (walkB (c3031 2)
    [.edge (c2611 2) 11]) = true := by
  rw [w3031_2]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
