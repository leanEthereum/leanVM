module

public import X86.Cfg.SpecWKit
public import X86.Pilot.NC7Walks
public import X86.Pilot.NC7Facts1
public import X86.Pilot.NC7Facts2
public import X86.Pilot.NC7Facts3
public import X86.Pilot.NC7Facts4
public import X86.Pilot.NC7Leaves
public import X86.Pilot.NC7Steps1
public import X86.Pilot.NC7Walks2
public import X86.Pilot.NC7Steps5
public import X86.Pilot.NC7Turns

/-!
# The Keccak permutation's pool task: each walk's writes

Every walk the task's steps run writes the frame (region 0) and at most one other range: a slot, a lane of the state
or `u` block.
-/

@[expose] public section

namespace X86.Pilot.NC7Walks

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_7

theorem wE_w : allWithin (run code jumps [58, 593] 0 SE) [(0, 48, 41712)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [306, 544, 548, 589] 533 SF) [] = true := by decide +kernel

end X86.Pilot.NC7Walks

namespace X86.Pilot.NC7Facts1

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

theorem yA1_w : allWithin (run code jumps [] 74 SF) [(0, 0, 8)] = true := by decide +kernel
theorem yA2_w : allWithin (run code jumps [111, 178] 80 SF) [(0, 40, 696)] = true := by decide +kernel
theorem yK8_w : allWithin (run code jumps [121] 111 SF) [(0, 64, 104)] = true := by decide +kernel
theorem yK85_w : allWithin (run code jumps [137] 121 SF) [] = true := by decide +kernel
theorem yK86_w : allWithin (run code jumps [137, 142, 145] 137 SK) [(0, 0, 8)] = true := by decide +kernel
theorem yK42_w : allWithin (run code jumps [137, 145] 142 SK2) [(0, 0, 8)] = true := by decide +kernel
theorem yK91_w : allWithin (run code jumps [] 145 SF) [(0, 0, 40)] = true := by decide +kernel

end X86.Pilot.NC7Facts1

namespace X86.Pilot.NC7Facts2

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

theorem yR30_w : allWithin (run code jumps [183] 178 SF) [] = true := by decide +kernel
theorem yR10_w : allWithin (run code jumps [190] 183 SF) [(0, 24, 40)] = true := by decide +kernel
theorem yR11_w : allWithin (run code jumps [205] 190 SF) [] = true := by decide +kernel
theorem yR12_w : allWithin (run code jumps [196, 205, 211] 205 SK) [(0, 0, 8)] = true := by decide +kernel
theorem yR17_w : allWithin (run code jumps [205, 211] 196 SR2) [(0, 0, 8)] = true := by decide +kernel
theorem yR19_w : allWithin (run code jumps [] 211 SF) [(0, 0, 8)] = true := by decide +kernel

end X86.Pilot.NC7Facts2

namespace X86.Pilot.NC7Facts3

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

theorem yO_w : allWithin (run code jumps [274, 314] 238 SF) [(0, 0, 184)] = true := by decide +kernel
theorem yO2_w : allWithin (run code jumps [314] 285 SF) [(0, 24, 184)] = true := by decide +kernel
theorem yH_w : allWithin (run code jumps [306, 533] 314 SF) [(0, 0, 104)] = true := by decide +kernel
theorem yC0_w : allWithin (run code jumps [327] 324 SS) [] = true := by decide +kernel
theorem yD0_w : allWithin (run code jumps [366] 361 SD0) [] = true := by decide +kernel
theorem yN_w : allWithin (run code jumps [314] 306 SF) [(0, 0, 8)] = true := by decide +kernel
theorem yF2_w : allWithin (run code jumps [] 42 SF) [(0, 0, 8)] = true := by decide +kernel
theorem yG_w : allWithin (run code jumps [58, 593] 44 SO) [(0, 0, 41712), (1, 0, 24)] = true := by decide +kernel
theorem yU0_w : allWithin (run code jumps [551] 548 SF) [] = true := by decide +kernel
theorem yU1_w : allWithin (run code jumps [556] 551 SF) [] = true := by decide +kernel
theorem yU2_w : allWithin (run code jumps [] 556 (SCol .rbx)) [(0, 0, 696)] = true := by decide +kernel
theorem yU4_w : allWithin (run code jumps [306, 551, 556] 578 SF) [] = true := by decide +kernel

end X86.Pilot.NC7Facts3

namespace X86.Pilot.NC7Facts4

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

theorem zK92_w : allWithin (run code jumps [111, 121, 238] 150 (SCol .r13)) [(1, 0, 4040)] = true := by decide +kernel
theorem zR14_w : allWithin (run code jumps [183, 190, 238] 216 (SCol .rbx)) [(1, 0, 4040)] = true := by decide +kernel

end X86.Pilot.NC7Facts4

namespace X86.Pilot.NC7Leaves

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

theorem xQ_w : allWithin (run code jumps [] 446 SF) [(0, 0, 8)] = true := by decide +kernel
theorem xQ2_w : allWithin (run code jumps [] 453 SF) [(0, 0, 8)] = true := by decide +kernel
theorem xQ3_w : allWithin (run code jumps [469] 457 SF) [] = true := by decide +kernel
theorem xQt_w : allWithin (run code jumps [469, 477] 469 SQ) [(3, 0, 8)] = true := by decide +kernel
theorem xQe_w : allWithin (run code jumps [446, 484] 477 SF) [] = true := by decide +kernel
theorem xL_w : allWithin (run code jumps [533] 518 SF) [(0, 0, 8)] = true := by decide +kernel
theorem xU3_w : allWithin (run code jumps [] 567 SF) [(0, 0, 8)] = true := by decide +kernel

end X86.Pilot.NC7Leaves

namespace X86.Pilot.NC7Steps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1

theorem zX_w : allWithin (run code jumps [] 593 SF) [] = true := by decide +kernel

end X86.Pilot.NC7Steps1

namespace X86.Pilot.NC7Walks2

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

theorem wV_w : allWithin (run code jumps [314] 275 SV) [(0, 0, 72)] = true := by decide +kernel
theorem wMl_w : allWithin (run code jumps [306, 548] 590 SMl) [] = true := by decide +kernel

end X86.Pilot.NC7Walks2

namespace X86.Pilot.NC7Steps5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4

theorem yT_w : allWithin (run code jumps [] 58 ST) [(0, 0, 120)] = true := by decide +kernel

end X86.Pilot.NC7Steps5

namespace X86.Pilot.NC7Turns

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks

theorem wCx_w : allWithin (run code jumps [333] 327 SF) [] = true := by decide +kernel
theorem wCt_w : allWithin (run code jumps [333, 352] 333 SCt) [(0, 0, 64)] = true := by decide +kernel
theorem wCe_w : allWithin (run code jumps [327] 352 SF) [(0, 0, 8)] = true := by decide +kernel
theorem wDt_w : allWithin (run code jumps [383, 397] 383 SDt) [(2, 0, 64)] = true := by decide +kernel
theorem wDe_w : allWithin (run code jumps [366, 406] 397 SF) [] = true := by decide +kernel
theorem wPt_w : allWithin (run code jumps [424, 438] 424 SPt) [(2, 0, 64)] = true := by decide +kernel
theorem wPe_w : allWithin (run code jumps [406, 446] 438 SF) [] = true := by decide +kernel

end X86.Pilot.NC7Turns

end
