module

public import X86.Pilot.NodeAggPlan9

/-!
# `Node::__aggregate_with`: what the coverage's check reads

`ok_publish`: the Rust's success has something to publish (a declared claim or a DA root). `tag_none`: a frame tag
byte with its low bit clear means no root (`daFr` pins the tag to 0 or 1). `hdr_of`: a region's twelve header words
copied give its four headers.
-/

namespace X86.Pilot.NodeAggModel

@[expose] public section

variable {F : Fns} {G : Guest} {I : In}

theorem ok_publish (h : (run F G I).isSome) :
    ¬(((F.plan I.xmss (I.children.map (·.xmss))).getD ⟨[], [], [], []⟩).signers.isEmpty = true ∧
      ((F.plan I.sphincs (I.children.map (·.sphincs))).getD ⟨[], [], [], []⟩).signers.isEmpty = true ∧
      ((I.children.getD ((I.children.findIdx? (·.da.isSome)).getD I.children.length)
        ⟨[], [], none, []⟩).da).isNone = true) := by
  unfold run at h
  obtain ⟨rx, hx, h5⟩ := bind_some (guard_bind (guard_bind (guard_bind (guard_bind h).2).2).2).2
  obtain ⟨rs, hs, h6⟩ := bind_some h5
  have h7 := (guard_bind h6).1
  rw [hx, hs]
  exact h7

end

end X86.Pilot.NodeAggModel

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem daRoot_len {r : Root} (h : daRoot m = some r) : r.length = 32 := by
  unfold daRoot at h
  rw [List.getD_eq_getElem?_getD] at h
  cases e : (inOf m).children[daPick m]? with
  | none => rw [e] at h; simp at h
  | some c =>
    rw [e] at h
    simp only [Option.getD_some] at h
    have hc : c ∈ (inOf m).children := List.mem_of_getElem? e
    simp only [inOf, List.mem_map, List.mem_range] at hc
    obtain ⟨i, -, rfl⟩ := hc
    simp only [childOf, daAt] at h
    split at h
    · injection h with h; rw [← h]; simp [bytesAt]
    · simp at h

omit [XHostV] [AllocModel] in
/-- **No root** when the frame's tag byte is even. -/
theorem tag_none {d : DataMem} (h : daFr m d = daRoot m) (h2 : ((d.get? (fa m 176)).getD 0).toNat % 2 = 0) :
    daRoot m = none := by
  cases e : daRoot m with
  | none => rfl
  | some r =>
    exfalso
    have hl := daRoot_len e
    rw [e] at h
    unfold daFr at h
    by_cases b0 : (d.get? (fa m 176)).getD 0 = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true b0)] at h; exact absurd h (by simp)
    · rw [ite_eq_right b0] at h
      by_cases b1 : (d.get? (fa m 176)).getD 0 = 1
      · rw [b1] at h2; exact absurd h2 (by decide)
      · rw [ite_eq_right b1] at h
        injection h with h
        rw [← h] at hl
        exact absurd hl (by decide)

omit [XHostV] [AllocModel] in
/-- A byte's low bit tested. -/
theorem and1 : ∀ t < 256, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = decide (t % 2 = 0) := by
  decide +kernel

omit [XHostV] [AllocModel] in
theorem claimsV_len (d : DataMem) (v : BitVec 64) : (claimsV d v).length = lenAt d v := by
  simp [claimsV, claimsB]

omit [XHostV] [AllocModel] in
/-- **A region's headers from its twelve words** copied from `fa o` in `d` to `fa o'` in `d'`. -/
theorem hdr_of {d d' : DataMem} {o o' : Nat}
    (h : ∀ j < 12, word d' (fa m (o' + 8 * j)) = word d (fa m (o + 8 * j))) :
    ∀ s ∈ regVs, HdrEq d (fa m o + BitVec.ofNat 64 s.1) d' (fa m o' + BitVec.ofNat 64 s.1) := by
  have h' : ∀ j < 12, ∀ a, a = 8 * j → word d' (fa m o' + BitVec.ofNat 64 a) = word d (fa m o + BitVec.ofNat 64 a) :=
    fun j hj a ha => by rw [fa_add, fa_add, ha]; exact h j hj
  have e : ∀ (b : Nat) (a c : Nat), fa m b + BitVec.ofNat 64 a + BitVec.ofNat 64 c = fa m b + BitVec.ofNat 64 (a + c) :=
    fun b a c => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro s hs
  simp only [regVs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [PushKit.ptrAt, PushKit.lenAt, e]
  · exact h' 0 (by decide) _ rfl
  · exact h' 1 (by decide) _ rfl
  · rw [h' 2 (by decide) _ rfl]
  · exact h' 3 (by decide) _ rfl
  · exact h' 4 (by decide) _ rfl
  · rw [h' 5 (by decide) _ rfl]
  · exact h' 6 (by decide) _ rfl
  · exact h' 7 (by decide) _ rfl
  · rw [h' 8 (by decide) _ rfl]
  · exact h' 9 (by decide) _ rfl
  · exact h' 10 (by decide) _ rfl
  · rw [h' 11 (by decide) _ rfl]

end

end X86.Pilot.NodeAggPlan
