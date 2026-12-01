module

public import X86.Pilot.FvPPgKit

/-!
# `leanvm_fv_prove`: the program's drop, its blocks and precondition

The program at 6152 holding the instructions' vector (capacity `oc`, pointer `op`), the hints' (`hc`, `hp`, `hn`), two
empty vectors at 48 and 72, the stacked words' block `sp` at 104 and the tag 3, its drop's blocks are those of the
pending drops `pgL` (the instructions' `free`, `Drop4`, the hints' `free`, the stacked words' `free`) (`pg_blks`);
from those drops' facts (`Own`), the drop's precondition (`pgPre`).
-/

namespace X86.Pilot.FvPPg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- The pending drops the program's drop makes. -/
def pgL (oc op hc hp hn sp : BitVec 64) : List Pd := optF oc op ++ (d4P hp hn :: (optF hc hp ++ [frP sp]))

/-- The program's words at 6152. -/
structure PgW (d : DataMem) (s oc op hc hp hn sp : BitVec 64) : Prop where
  c0 : capOf d s = oc
  p0 : ptrOf d s = op
  c24 : capOf d (DropPgm.fa s 24) = hc
  p24 : ptrOf d (DropPgm.fa s 24) = hp
  n24 : word d (DropPgm.fa s 24 + BitVec.ofNat 64 16) = hn
  c48 : capOf d (DropPgm.fa s 48) = 0
  n48 : lenOf d (DropPgm.fa s 48) = 0
  c72 : capOf d (DropPgm.fa s 72) = 0
  c104 : capOf d (DropPgm.fa s 104) ≠ 0
  p104 : ptrOf d (DropPgm.fa s 104) = sp
  tag : DropPgm.tagOf d s = 3

omit [XHostV] in
theorem optF_blk {d : MachineData} (c a : BitVec 64) :
    (optF c a).flatMap (fun p => p.C.blk (vm m d p)) = if c = 0 then [] else [(a, szOf d.dmem a)] := by
  unfold optF
  by_cases h : c = 0
  · simp [h]
  · simp only [h, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact FvPNode.free_blk a

theorem d4_foot {d : MachineData} (a n : BitVec 64) :
    (d4P a n).C.foot (vm m d (d4P a n)) = (a, 32 * n.toNat) :: (Drop4.jtT, 128) :: Drop4.blks d.dmem a n.toNat := by
  show Drop4.foot (vm m d (d4P a n)) = _
  unfold Drop4.foot Drop4.N Drop4.blkM DropSeq.pM DropSeq.nM
  rw [vm_rdi, vm_rsi, vm_dmem]
  rfl

/-- **The program's drop's blocks** are the pending drops'. -/
theorem pg_blks {d : MachineData} {s oc op hc hp hn sp : BitVec 64} (hw : PgW d.dmem s oc op hc hp hn sp) :
    DropPgm.blks d.dmem s = blksOf m d (pgL oc op hc hp hn sp) := by
  unfold DropPgm.blks DropPgm.headB DropPgm.tailB DropPgm.d4B DropPgm.strs blksOf pgL
  rw [hw.tag, hw.n48]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, optF_blk]
  rw [FvPHd.d4_blk, FvPNode.free_blk]
  unfold bufB
  rw [hw.c0, hw.p0, hw.c24, hw.p24, hw.c48, hw.c72, hw.p104]
  unfold lenOf
  rw [hw.n24]
  simp [DropPgm.cat]
  exact hw.c104

end

end

end X86.Pilot.FvPPg
