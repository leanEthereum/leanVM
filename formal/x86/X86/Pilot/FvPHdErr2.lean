module

public import X86.Pilot.FvPHdErr

/-!
# `leanvm_fv_prove`'s guest: the error's steps

From 1062: `s1062` (the slot at 11792 set, the buffers' words to RDI, RBX, R14, R15), `s1068` (the instructions'
buffer's `free`), `s1071` (`Drop_4`), `s1075` (the hints' buffer's `free`), `s1100` (the index): `errG`.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHostV] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- The error's frame words: the instructions' vector's capacity and buffer, the hints' header. -/
def wsG (oc op hc hp hn : BitVec 64) : List (Nat × BitVec 64) :=
  [(480, oc), (488, op), (6384, hc), (6392, hp), (6400, hn)]

omit [XHostV] [AllocModel] in
theorem wsG_ok (oc op hc hp hn : BitVec 64) : WsOk (wsG oc op hc hp hn) := by
  intro w hw
  simp only [wsG, List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold frame
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega

theorem d4_n {a n : BitVec 64} : (d4P a n).n = 0 := rfl

end

end

end X86.Pilot.FvPHd
