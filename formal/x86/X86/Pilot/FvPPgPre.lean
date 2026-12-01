module

public import X86.Pilot.FvPPgOwn

/-!
# `leanvm_fv_prove`: the program's drop's precondition

**`pgPre`**: the program at 6152 (`PgW`) with its drops pending (`Own` of `pgL`: each block's size nonzero, the
instructions' block above 8, the hints' pointer 8 where they own none), `DropPgm.Pre` at the drop's call: its blocks
the pending drops', owned (`pg_own`), distinct and apart (`own_dist`), fresh so apart from the stack and the frame;
`Drop4`'s precondition moved 64 bytes deeper (`d4_move`); the elements and the jump table apart from the stack
(`safe_apart`) and the instructions' block (`PSep`).
-/

namespace X86.Pilot.FvPPg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB)

@[expose] public section

theorem apart0 {a b : BitVec 64} {n : Nat} (h : ¬InRange b n a) : Apart a 0 b n := by
  unfold InRange at h
  unfold Apart
  by_cases hab : b.toNat ≤ a.toNat
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)] at h; omega
  · omega

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] in
theorem optF_eq {c a : BitVec 64} {p : Pd} (h : p ∈ optF c a) : p = frP a ∧ c ≠ 0 := by
  unfold optF at h
  by_cases hc : c = 0
  · simp [hc] at h
  · simp only [hc, ↓reduceIte, List.mem_singleton] at h
    exact ⟨h, hc⟩

omit [XHostV] in
/-- A pending `free`'s block: nonnull, live, data memory, not wrapping, apart from the registry. -/
theorem free_own {d : MachineData} {a : BitVec 64} (h : PdOk K m d (frP a)) :
    a ≠ 0 ∧ live d.dmem a = some (szOf d.dmem a) ∧ Mapped d.dmem a (szOf d.dmem a) ∧
      NoWrap a (szOf d.dmem a) ∧ Apart a (szOf d.dmem a) base size := by
  have hq : freeQ (vm m d (frP a)) := h.q
  obtain ⟨-, h0, hl, hm, hn, hg, -⟩ := hq
  rw [vm_rdi] at h0 hl hm hn hg
  exact ⟨h0, hl, hm, hn, hg⟩

/-- A pending `Drop4`'s block: nonnull, live, data memory, not wrapping, apart from the registry. -/
theorem d4_own {d : MachineData} {a n : BitVec 64} (h : PdOk K m d (d4P a n)) {b : BitVec 64 × Nat}
    (hb : b ∈ Drop4.blks d.dmem a n.toNat) :
    b.1 ≠ 0 ∧ live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size := by
  have hq : Drop4.Pre (vm m d (d4P a n)) := h.q
  have hb' : b ∈ Drop4.blkM (vm m d (d4P a n)) := by
    rw [show Drop4.blkM (vm m d (d4P a n)) = _ from FvPHd.d4_blk a n]; exact hb
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hq.core.own b hb'
  exact ⟨h1, h2, h3, h4, h5⟩

variable {d : MachineData} {oc op hc hp hn sp : BitVec 64}

theorem pgL_mem {p : Pd} (h : p ∈ pgL oc op hc hp hn sp) : (∃ a, p = frP a) ∨ p = d4P hp hn := by
  simp only [pgL, List.mem_append, List.mem_cons] at h
  rcases h with h | h | h | h | h
  · exact .inl ⟨_, (optF_eq h).1⟩
  · exact .inr h
  · exact .inl ⟨_, (optF_eq h).1⟩
  · exact .inl ⟨_, h⟩
  · cases h

/-- **A block of the pending drops**: owned, not data memory at the entry. -/
theorem pg_own (hown : Own K m d (pgL oc op hc hp hn sp)) {b : BitVec 64 × Nat}
    (hb : b ∈ blksOf m d (pgL oc op hc hp hn sp)) :
    (b.1 ≠ 0 ∧ live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size) ∧
      ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none := by
  obtain ⟨p, hp', hb⟩ := List.mem_flatMap.mp hb
  have hok := hown.ok p hp'
  refine ⟨?_, hok.blk b hb⟩
  rcases pgL_mem hp' with ⟨a, rfl⟩ | rfl
  · rw [FvPNode.free_blk, List.mem_singleton] at hb
    subst hb
    exact free_own hok
  · rw [FvPHd.d4_blk] at hb
    exact d4_own hok hb

/-- The pending drops' blocks, distinct and apart. -/
theorem pg_dist (hown : Own K m d (pgL oc op hc hp hn sp))
    (hpos : ∀ p ∈ pgL oc op hc hp hn sp, ∀ b ∈ p.C.blk (vm m d p), b.2 ≠ 0) :
    (blksOf m d (pgL oc op hc hp hn sp)).Pairwise DistR := by
  refine own_dist hown.sep (fun p hp' b hb => ?_) (fun p hp' => ?_) (fun p hp' b hb => ⟨?_, hpos p hp' b hb⟩)
  · rcases pgL_mem hp' with ⟨a, rfl⟩ | rfl
    · rw [FvPHd.free_foot]; rw [FvPNode.free_blk] at hb; exact hb
    · rw [d4_foot]; rw [FvPHd.d4_blk] at hb
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  · rcases pgL_mem hp' with ⟨a, rfl⟩ | rfl
    · rw [FvPNode.free_blk]; exact List.pairwise_singleton _ _
    · have hq : Drop4.Pre (vm m d (d4P hp hn)) := (hown.ok _ hp').q
      exact hq.core.dist
  · exact (pg_own hown (List.mem_flatMap.mpr ⟨p, hp', hb⟩)).1.2.2.2.1

end

end

end X86.Pilot.FvPPg
