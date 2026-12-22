module

public import ProverAsm.Bus.X64.Balance.Serial.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Serial.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s serial pass: the walks

The walk from each cut of the serial pass to the cuts it reaches (`cutsB`), from 2586 on; a cut inside the sides
loop at each side.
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

end

end ProverAsm.Bus.X64.Balance
