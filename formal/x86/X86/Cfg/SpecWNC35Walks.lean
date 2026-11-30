module

public import X86.Cfg.SpecWKit
public import X86.Pilot.NC35Walks
public import X86.Pilot.NC35BodyWalks
public import X86.Pilot.NC35TurnWalks
public import X86.Pilot.NC35TurnBlkWalks
public import X86.Pilot.NC35FinWalks
public import X86.Pilot.NC35FinRingWalks
public import X86.Pilot.NC35TurnPatTW
public import X86.Pilot.NC35TurnRingTW
public import X86.Pilot.NC35TurnRingTWF
public import X86.Pilot.NC35TurnRingTW4
public import X86.Pilot.NC35TurnRingTWT
public import X86.Pilot.NC35TurnRingTW6

/-!
# `Terms::project`'s pool task: each walk's writes

Every walk the task's steps run writes the frame (region 0) and at most one other range: an output slot, a slot of the
runs' block, of the row or of a claim's block.
-/

@[expose] public section

namespace X86.Pilot.NC35Walks

open X86.Sym X86.Code.F.New_call_35

theorem wE_w : allWithin (run code jumps cuts 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps cuts 9 SP) [(0, 16, 1832)] = true := by decide +kernel
theorem wS_w : allWithin (run code jumps cuts 852 SS) [(1, 0, 24)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps cuts 865 SX) [] = true := by decide +kernel

end X86.Pilot.NC35Walks

namespace X86.Pilot.NC35BodyWalks

open X86.Sym X86.Code.F.New_call_35

theorem w32_w : allWithin (run code jumps cuts 32 S32) [(0, 368, 376)] = true := by decide +kernel
theorem w40_w : allWithin (run code jumps cuts 40 S40) [(0, 24, 408)] = true := by decide +kernel
theorem w61_w : allWithin (run code jumps cuts 61 S61) [(0, 24, 1752)] = true := by decide +kernel
theorem w73_w : allWithin (run code jumps cuts 73 SF) [(0, 1728, 1752)] = true := by decide +kernel
theorem w91_w : allWithin (run code jumps cuts 91 S91) [(0, 0, 5920), (1, 0, 1)] = true := by decide +kernel
theorem w97_w : allWithin (run code jumps cuts 97 SF) [] = true := by decide +kernel
theorem w104_w : allWithin (run code jumps cuts 104 SF) [(0, 24, 1752)] = true := by decide +kernel
theorem w121_w : allWithin (run code jumps cuts 121 SF) [(0, 56, 352)] = true := by decide +kernel
theorem w32_s1 : writesWithin (leafState r32 1 S32) [(0, 368, 376)] = true := by decide +kernel

end X86.Pilot.NC35BodyWalks

namespace X86.Pilot.NC35TurnWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35Body

theorem w592_w : allWithin (run code jumps tcuts 592 SF) [(0, 624, 632)] = true := by decide +kernel
theorem w234_w : allWithin (run code jumps tcuts 234 SF) [] = true := by decide +kernel
theorem w238_w : allWithin (run code jumps tcuts 238 S238) [(0, 76, 80)] = true := by decide +kernel
theorem w251_w : allWithin (run code jumps tcuts 251 SF) [(0, 24, 32)] = true := by decide +kernel
theorem w255_w : allWithin (run code jumps tcuts 255 SF) [(0, 24, 32)] = true := by decide +kernel
theorem w259_w : allWithin (run code jumps tcuts 259 SF) [(0, 76, 208)] = true := by decide +kernel
theorem w262_w : allWithin (run code jumps tcuts 262 S262) [(0, 208, 432)] = true := by decide +kernel
theorem w457_w : allWithin (run code jumps tcuts 457 S457) [(0, 128, 168)] = true := by decide +kernel

end X86.Pilot.NC35TurnWalks

namespace X86.Pilot.NC35TurnBlkWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks

theorem w134_w : allWithin (run code jumps bcuts 134 S134) [] = true := by decide +kernel
theorem w142_w : allWithin (run code jumps bcuts 142 S142) [(0, 24, 296)] = true := by decide +kernel
theorem w150_w : allWithin (run code jumps bcuts 150 S150) [(0, 24, 136)] = true := by decide +kernel
theorem w197_w : allWithin (run code jumps bcuts 197 S197) [(0, 24, 32)] = true := by decide +kernel
theorem w161_w : allWithin (run code jumps bcuts 161 SF) [(0, 160, 264)] = true := by decide +kernel
theorem w165_w : allWithin (run code jumps bcuts 165 SF) [(0, 24, 32)] = true := by decide +kernel
theorem w172_w : allWithin (run code jumps bcuts 172 S172) [(0, 0, 8)] = true := by decide +kernel
theorem w187_w : allWithin (run code jumps bcuts 187 SF) [(0, 24, 32)] = true := by decide +kernel
theorem w192_w : allWithin (run code jumps bcuts 192 SF) [(0, 24, 32)] = true := by decide +kernel
theorem w196_w : allWithin (run code jumps bcuts 196 SF) [] = true := by decide +kernel
theorem w207_w : allWithin (run code jumps bcuts 207 SF) [(0, 160, 264)] = true := by decide +kernel
theorem w212_w : allWithin (run code jumps bcuts 212 SF) [(0, 24, 32)] = true := by decide +kernel
theorem w217_w : allWithin (run code jumps bcuts 217 S217) [(0, 1728, 1744)] = true := by decide +kernel
theorem w223_w : allWithin (run code jumps bcuts 223 S223) [(0, 0, 8)] = true := by decide +kernel
theorem w224_w : allWithin (run code jumps bcuts 224 SF) [] = true := by decide +kernel

end X86.Pilot.NC35TurnBlkWalks

namespace X86.Pilot.NC35FinWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35FinDiv

theorem w600_w : allWithin (run code jumps fcuts 600 SF) [(0, 24, 520)] = true := by decide +kernel
theorem w607_w : allWithin (run code jumps fcuts 607 SR) [(0, 24, 32)] = true := by decide +kernel
theorem w612_w : allWithin (run code jumps fcuts 612 SR) [(0, 448, 456)] = true := by decide +kernel
theorem w622_w : allWithin (run code jumps fcuts 622 S622) [(0, 160, 552)] = true := by decide +kernel
theorem w633_w : allWithin (run code jumps fcuts 633 S633) [(0, 128, 296)] = true := by decide +kernel
theorem w649_w : allWithin (run code jumps ccuts 649 S649) [] = true := by decide +kernel
theorem w659_w : allWithin (run code jumps ccuts 659 S659) [] = true := by decide +kernel
theorem w664_w : allWithin (run code jumps ccuts 664 S659) [(0, 24, 32)] = true := by decide +kernel
theorem w684_w : allWithin (run code jumps fcuts 684 S684) [(1, 0, 16)] = true := by decide +kernel
theorem w702_w : allWithin (run code jumps fcuts 702 S702) [(0, 64, 456)] = true := by decide +kernel
theorem w835_w : allWithin (run code jumps ecuts 835 SF) [(0, 24, 1752)] = true := by decide +kernel
theorem w845_w : allWithin (run code jumps ecuts 845 SF) [] = true := by decide +kernel
theorem w846_w : allWithin (run code jumps ecuts 846 SF) [(0, 24, 32)] = true := by decide +kernel

end X86.Pilot.NC35FinWalks

namespace X86.Pilot.NC35FinRingWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks

theorem w724_w : allWithin (run code jumps fc 724 SF) [(0, 24, 136)] = true := by decide +kernel
theorem w733_w : allWithin (run code jumps fc 733 SF) [] = true := by decide +kernel
theorem w735_w : allWithin (run code jumps fc 735 SF) [(0, 24, 32)] = true := by decide +kernel
theorem w760_w : allWithin (run code jumps fc 760 W760) [(0, 24, 136)] = true := by decide +kernel
theorem w771_w : allWithin (run code jumps fc 771 SF) [] = true := by decide +kernel
theorem w775_w : allWithin (run code jumps fc 775 W775) [(0, 24, 32)] = true := by decide +kernel
theorem w809_w : allWithin (run code jumps fc 809 SF) [(0, 2784, 2800)] = true := by decide +kernel
theorem w818_w : allWithin (run code jumps fc 818 W818) [(1, 0, 16)] = true := by decide +kernel
theorem w782_w : allWithin (run code jumps fc 782 SF) [] = true := by decide +kernel
theorem w790_w : allWithin (run code jumps fc 790 W790) [(0, 0, 5920), (4, 0, 16)] = true := by decide +kernel

end X86.Pilot.NC35FinRingWalks

namespace X86.Pilot.NC35TurnPatTW

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Body X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks
open X86.Pilot.ReduceMap (vS)

theorem w284_w : allWithin (run code jumps pcuts 284 S284) [(0, 440, 448)] = true := by decide +kernel
theorem w297_w : allWithin (run code jumps pcuts 297 SF) [] = true := by decide +kernel
theorem w300_w : allWithin (run code jumps pcuts 300 S300) [(0, 216, 440)] = true := by decide +kernel
theorem w315_w : allWithin (run code jumps pcuts 315 SF) [(0, 432, 440)] = true := by decide +kernel
theorem w318_w : allWithin (run code jumps pcuts 318 S318) [(4, 0, 16)] = true := by decide +kernel
theorem w349_w : allWithin (run code jumps pcuts 349 S349) [(0, 24, 3904)] = true := by decide +kernel
theorem w371_w : allWithin (run code jumps pcuts 371 S371) [(5, 0, 16)] = true := by decide +kernel

end X86.Pilot.NC35TurnPatTW

namespace X86.Pilot.NC35TurnRingTW

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35Body X86.Pilot.NC35TurnWalks
open X86.Pilot.VecBytes X86.Pilot.NC35TurnRingTNF

theorem w471_w : allWithin (run code jumps rcuts 471 S471) [] = true := by decide +kernel
theorem w588_w : allWithin (run code jumps rcuts 588 S588) [] = true := by decide +kernel

end X86.Pilot.NC35TurnRingTW

namespace X86.Pilot.NC35TurnRingTWF

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTW

theorem w537_w : allWithin (run code jumps fcuts 537 S537) [] = true := by decide +kernel
theorem w562_w : allWithin (run code jumps fcuts 562 S562) [(0, 24, 32)] = true := by decide +kernel

end X86.Pilot.NC35TurnRingTWF

namespace X86.Pilot.NC35TurnRingTW4

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTW

theorem w484_w : allWithin (run code jumps rcuts 484 S484) [(1, 3104, 3120)] = true := by decide +kernel

end X86.Pilot.NC35TurnRingTW4

namespace X86.Pilot.NC35TurnRingTWT

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnRingTW

theorem w490_w : allWithin (run code jumps rcuts 490 S490) [(0, 24, 5312)] = true := by decide +kernel

end X86.Pilot.NC35TurnRingTWT

namespace X86.Pilot.NC35TurnRingTW6

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Body X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks
open X86.Pilot.NC35TurnRingTW

theorem w568_w : allWithin (run code jumps tcuts6 568 S568) [(0, 24, 32)] = true := by decide +kernel
theorem w572_w : allWithin (run code jumps tcuts6 572 S572) [(0, 0, 5920), (1, 0, 1)] = true := by decide +kernel
theorem w578_w : allWithin (run code jumps tcuts6 578 S578) [] = true := by decide +kernel

end X86.Pilot.NC35TurnRingTW6

end
