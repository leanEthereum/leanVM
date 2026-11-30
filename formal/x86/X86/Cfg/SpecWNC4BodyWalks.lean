module

public import X86.Pilot.NC4BodyWalks1
public import X86.Pilot.NC4BodyWalks2P
public import X86.Pilot.NC4BodyWalks5
public import X86.Cfg.SpecWKit

/-!
# `skip::sums`' fold body: each walk's writes

Each decided on the walk by `allWithin`: the frame (region 0), a zeroed row (region 2), nothing.
-/

namespace X86.Pilot.NC4BodyWalks1

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks

@[expose] public section

theorem wZ0_w : allWithin (run code jumps [61] 48 SZ0) [(0, 0, 92032)] = true := by decide +kernel
theorem wZ_w : allWithin (run code jumps [61, 81] 61 SZ) [(2, 0, 256)] = true := by decide +kernel
theorem wV_nil : allWithin (run code jumps [94, 101] 81 SV) [] = true := by decide +kernel
theorem wV64_w : allWithin (run code jumps [] 95
    ((divState .W64 .rcx (leafState (run code jumps [94, 101] 81 SV) 2 SV)).getD SV)) [(0, 0, 92032)] = true := by
  decide +kernel
theorem wV32_w : allWithin (run code jumps [] 102
    ((divState .W32 .rcx (leafState (run code jumps [94, 101] 81 SV) 1 SV)).getD SV)) [(0, 0, 92032)] = true := by
  decide +kernel
theorem wL_w : allWithin (run code jumps [] 110 SL) [(0, 0, 92032)] = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks1

namespace X86.Pilot.NC4BodyWalks2

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks

@[expose] public section

theorem w117_w : allWithin (run code jumps [120] 117 (fr [])) [(0, 0, 92032)] = true := by decide +kernel
theorem w120_w : allWithin (run code jumps [126] 120 (fr [])) [(0, 0, 92032)] = true := by decide +kernel
theorem w126_w : allWithin (run code jumps [144] 126 (fr [])) [(0, 0, 92032)] = true := by decide +kernel
theorem wQ_w : ∀ q < 5, allWithin (wQ q) [(0, 0, 92032)] = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks2

namespace X86.Pilot.NC4BodyWalks2P

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel2

@[expose] public section

theorem wP_w0 : allWithin (wP 0) [(0, 0, 92032)] = true := by decide +kernel
theorem wP_w1 : allWithin (wP 1) [(0, 0, 92032)] = true := by decide +kernel
theorem wP_w2 : allWithin (wP 2) [(0, 0, 92032)] = true := by decide +kernel
theorem wP_w3 : allWithin (wP 3) [(0, 0, 92032)] = true := by decide +kernel
theorem wP_w4 : allWithin (wP 4) [(0, 0, 92032)] = true := by decide +kernel

theorem wP_w {q : Nat} (hq : q < 5) : allWithin (wP q) [(0, 0, 92032)] = true := by
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact wP_w0
  · exact wP_w1
  · exact wP_w2
  · exact wP_w3
  · exact wP_w4

end

end X86.Pilot.NC4BodyWalks2P

namespace X86.Pilot.NC4BodyWalks5

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyWalks4
open X86.Pilot.EmbedRunModel (knownOf)

@[expose] public section

theorem w367_w : allWithin (run code jumps [381] 367 S367) [(0, 0, 92032)] = true := by decide +kernel
theorem wB_w : ∀ b < 24, allWithin (wB b) [(0, 0, 92032)] = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks5
