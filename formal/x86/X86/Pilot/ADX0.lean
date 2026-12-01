module

public import X86.Pilot.ADRows15
public import X86.Pilot.ADRw
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the vectors' kit

`heap_mv`: a vector's block moved to the extra blocks; `heap_drop`: a vector dropped; `endBelow`: the low `eq`
table's block ends below `2^64` when no live block ends at the top (`ADRows.EndBelow` from `Sd.TopOk`'s statement).
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- A vector's block, live. -/
theorem blk_live {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) (h0 : (blkR d v 16).2 ≠ 0) :
    live d (blkR d v 16).1 = some (blkR d v 16).2 := by
  have hc : capAt d v ≠ 0 := fun e => h0 (by show blkAt d v 16 = 0; unfold blkAt; rw [ite_eq_left e])
  have e : (blkR d v 16).2 = capAt d v * 16 := by show blkAt d v 16 = _; unfold blkAt; rw [ite_eq_right hc]
  rw [e]
  exact (h.own hc).2.1

omit [XHostV] in
/-- **A vector's block moved to the extra blocks.** -/
theorem heap_mv {d : DataMem} {a b : List (BitVec 64)} {v : BitVec 64} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d (a ++ v :: b) ex) : Heap K m d (a ++ b) (blkR d v 16 :: ex) := by
  have hv : VecAt d v 16 := hH.vec v (List.mem_append_right _ List.mem_cons_self)
  have hP : List.Perm ((a ++ v :: b).map (blkR d · 16) ++ ex)
      ((a ++ b).map (blkR d · 16) ++ (blkR d v 16 :: ex)) := by
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact List.Perm.append_left _ List.perm_middle.symm
  refine ⟨fun u hu => hH.vec u ?_, ?_, fun r hr => hH.new r (hP.mem_iff.mpr hr), fun r hr h0 => ?_⟩
  · rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · have hs := hH.sep
    unfold ADCallees.Sep at hs ⊢
    exact ((hP.append_right _).pairwise_iff (fun {_ _} h => sep_symm h)).mp hs
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact blk_live hv h0
    · exact hH.exLive r hr h0

omit [XHostV] in
/-- **A vector dropped from the headers.** -/
theorem heap_drop {d : DataMem} {v : BitVec 64} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d (v :: hs) ex) : Heap K m d hs ex := by
  refine ⟨fun u hu => hH.vec u (List.mem_cons_of_mem _ hu), ?_,
    fun r hr => hH.new r (by
      rcases List.mem_append.mp hr with h | h
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
      · exact List.mem_append_right _ h), hH.exLive⟩
  have hs := hH.sep
  unfold ADCallees.Sep at hs ⊢
  simp only [List.map_cons, List.cons_append] at hs
  exact hs.of_cons

/-- **The low `eq` table's block ends below `2^64`**, no live block ending at the top of the address space. -/
theorem endBelow {k : Nat}
    (htop : ∀ (d : DataMem) (p : BitVec 64) (n : Nat), live d p = some n → p.toNat + n < 2 ^ 64) :
    ADRows.EndBelow k K Kc := fun m n st _ hA => by
  have hv := hA.tv
  have hl := hA.tl
  have hle := hv.le
  have hc : capAt st.data.dmem (fa m 256) ≠ 0 := by omega
  have e : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc]
  have hlv := hA.hp.exLive _ (List.mem_singleton_self _) (by rw [e]; dsimp only; omega)
  rw [e] at hlv
  have := htop _ _ _ hlv
  dsimp only at this
  omega

end

end

end X86.Pilot.ADX
