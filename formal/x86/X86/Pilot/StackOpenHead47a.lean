module

public import X86.Pilot.StackOpenHead47Kit2
public import X86.Pilot.StackOpenWalksI

/-!
# `stack_open::open`'s head: the claims' block opened (`h47a`)

Walk `StackOpenWalksI.wA`: the null block refuted; the `Vec`'s header at frame 1264 (capacity `n + 1`, the block, length
0); RDI zero; with point claims to the collect's head (`At56 0`), without to cut 62.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open_f2283302

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem headWs_le (m : MachineData) : ∀ p ∈ headWs m, p.1 + 8 ≤ 1088 := by
  intro p hp
  simp only [headWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The point claims' count is below 512. -/
theorem clN_lt {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : clN m + 1 ≤ 512 := by
  have := hpre.ck.max
  simp only [claimsOf, List.length_append, List.length_map, List.length_range, List.length_singleton] at this
  omega

omit [XHostV] [AllocModel] in
theorem r8_eq (m : MachineData) : reg m .r8 = BitVec.ofNat 64 (clN m) := by
  simp only [clN, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

end X86.Pilot.StackOpenHead
