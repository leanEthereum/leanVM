module

public import X86.Auto.FRTask2

/-!
# `fold_reduce` for `find_first`: the grind task's contract at every range's entry

`GrindTask.Pre` at every range's entry (`pre2`), its `Post` the range's return in the family with each slot's item
(`out2`), so `Tasks (FF m) d` from the task's program theorem (`tasks2`).
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m0 m d m1 : MachineData} {G : BitVec 64} {s e : Nat}

theorem outR2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    GrindTask.outR m1 = G + BitVec.ofNat 64 (16 * s) := by
  have hS := same2 a hi hs he
  unfold GrindTask.outR GrindTask.outAt
  rw [hS.out, hS.s]

theorem capsOf2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    GrindTask.capsOf m1 = (GrindTask.G m1, 2936) :: (G + BitVec.ofNat 64 (16 * s), 16 * (e - s)) ::
      (B0 m0 + BitVec.ofNat 64 24, 8) :: capsE m0 := by
  have hS := same2 a hi hs he
  unfold GrindTask.capsOf GrindTask.capsT
  rw [outR2 a hi hs he, hS.s, hS.e, hS.r1, hS.p1, hS.bc, hS.wP, hS.lP, hS.fP, hS.bP']
  rfl

omit [AllocModel] in
theorem capsE_mem {x : BitVec 64 × Nat} (hx : x ∈ capsE m0) : x ∈ frS m0 ++ insE m0 ∨ x ∈ insE m0 :=
  .inr (mem_caps hx)

theorem caps_pw2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    (GrindTask.capsOf m1).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  rw [capsOf2 a hi hs he]
  have i24 : (B0 m0 + BitVec.ofNat 64 24, 8) ∈ frS m0 ++ insE m0 :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have mi : ∀ y ∈ capsE m0, y ∈ frS m0 ++ insE m0 := fun y hy => List.mem_append_right _ (mem_caps hy)
  refine List.pairwise_cons.2 ⟨fun y hy ↦ ?_, List.pairwise_cons.2 ⟨fun y hy ↦ ?_,
    List.pairwise_cons.2 ⟨fun y hy ↦ r1Ap a.h hy, a.h.caps⟩⟩⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact kO a hi hs he
    rcases List.mem_cons.1 hy with rfl | hy
    · exact kAI a hi i24
    · exact kAI a hi (mi y hy)
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact oAI a hi hs he i24
    · exact oAI a hi hs he (mi y hy)

theorem caps_map2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    AllOf (fun x : BitVec 64 × Nat ↦ Mapped m1.dmem x.1 x.2 ∧ NoWrap x.1 x.2) (GrindTask.capsOf m1) := by
  rw [capsOf2 a hi hs he]
  have hk : StackOk m1 2928 := hi.stack
  obtain ⟨k1, k2, k3⟩ := hk
  have kn : NoWrap (GrindTask.G m1) 2936 := by
    unfold NoWrap GrindTask.G
    rw [toNat_below k1]
    omega
  have i24 : (B0 m0 + BitVec.ofNat 64 24, 8) ∈ frS m0 ++ insE m0 :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine allOfL fun y hy ↦ ?_
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨k3, kn⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact oMap a hi hs he
  rcases List.mem_cons.1 hy with rfl | hy
  · obtain ⟨-, x1, x2, -⟩ := inM a hi _ i24
    exact ⟨x1, x2⟩
  · obtain ⟨-, x1, x2, -⟩ := inM a hi _ (List.mem_append_right _ (mem_caps hy))
    exact ⟨x1, x2⟩

end

end

end X86.Auto.FR
