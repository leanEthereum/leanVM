module

public import X86.Pilot.LayoutBuildQZero
public import X86.Pilot.AllocZeroed

/-!
# `cpu::layout::build`: `QAllocOk` proved

A nonzero length: `wQ` to `__rust_alloc(8 len, 8)` (libc's nonnull contract), then `wR` to block 13, the null trap
refuted (`allocPath`). `qAllocOk`: `wQ` from block 7, the capacity trap refuted by `Checks.qSz`, a zero length
(`zeroPath`) or the allocation.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildQWalks
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

section
variable [AllocModel] [XHostV]

/-- The frame's words from the call on: the caller's, block 7's, `g_powers`' length at 384, the fill value at 432. -/
def L13 (m : MachineData) (G : BitVec 64) : List (Nat × BitVec 64) :=
  ws m ++ L7 m G ++ [(384, BitVec.ofNat 64 (gpn m)), (432, 0#64)]

omit [AllocModel] [XHostV] in
theorem l13_off {m : MachineData} {G : BitVec 64} : ∀ p ∈ L13 m G, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [L13, ws, L7, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl) <;> simp

end

end

end X86.Pilot.LayoutBuild
