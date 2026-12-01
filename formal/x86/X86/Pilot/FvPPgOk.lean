module

public import X86.Pilot.FvPPgPre2

/-!
# `leanvm_fv_prove`: the program's drop pending

**`pgOwnX`**: from `PgIn` (the program's words, its drops pending), the program's drop pending (`OwnX` of `pgP`):
its precondition (`pgPre`), its footprint (the program's 232 bytes in its frame part, `Drop4`'s and the blocks, safe as
the pending drops' are), its blocks fresh and data memory.
-/

namespace X86.Pilot.FvPPg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- A block of the pending drops is in its drop's footprint, which is safe. -/
theorem pg_foot {d : MachineData} {oc op hc hp hn sp : BitVec 64} (hown : Own K m d (pgL oc op hc hp hn sp))
    {b : BitVec 64 × Nat} (hb : b ∈ blksOf m d (pgL oc op hc hp hn sp)) :
    ∀ i < b.2, Safe K m 0 0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨p, hp', hb⟩ := List.mem_flatMap.mp hb
  have hok := hown.ok p hp'
  rcases pgL_mem hp' with ⟨a, rfl⟩ | rfl
  · exact hok.foot b (by rw [FvPHd.free_foot]; rw [FvPNode.free_blk] at hb; exact hb)
  · rw [FvPHd.d4_blk] at hb
    exact hok.foot b (by rw [d4_foot]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))

/-- **The program's drop pending.** -/
theorem pgOwnX (hpre : Pre K Kn M m) {d : MachineData} {oc op hc hp hn sp : BitVec 64}
    (hI : PgIn K m d oc op hc hp hn sp) : OwnX K m d [pgP m] := by
  have hq := pgPre hpre hI
  obtain ⟨hw, hown, hpos, -, -, -, hk⟩ := hI
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have vp : DropSeq2.pM (vm m d (pgP m)) = fa m 6152 := vm_rdi _ _ _
  have vd : (vm m d (pgP m)).dmem = d.dmem := vm_dmem _ _ _
  have hB : DropPgm.blkM (vm m d (pgP m)) = blksOf m d (pgL oc op hc hp hn sp) := by
    unfold DropPgm.blkM; rw [vp, vd]; exact pg_blks hw
  have e4 : Drop4.foot (DropPgm.d4m (vm m d (pgP m))) =
      (hp, 32 * hn.toNat) :: (Drop4.jtT, 128) :: Drop4.blks d.dmem hp hn.toNat := by
    unfold Drop4.foot Drop4.N Drop4.blkM DropSeq.pM DropSeq.nM
    rw [DropPgm.d4m_rdi, DropPgm.d4m_rsi, DropPgm.d4m_dmem, vp, vd, hw.p24, hw.n24]
  have hF : FvPPgm.foot (vm m d (pgP m)) = (fa m 6152, 232) :: ((hp, 32 * hn.toNat) :: (Drop4.jtT, 128) ::
      Drop4.blks d.dmem hp hn.toNat ++ blksOf m d (pgL oc op hc hp hn sp)) := by
    unfold FvPPgm.foot; rw [e4, hB, vp]
  have m4 : d4P hp hn ∈ pgL oc op hc hp hn sp := by simp [pgL]
  have ok4 := hown.ok _ m4
  have hq4 : Drop4.Pre (vm m d (d4P hp hn)) := ok4.q
  have hz : ∀ b ∈ blksOf m d (pgL oc op hc hp hn sp), b.2 ≠ 0 := fun b hb => by
    obtain ⟨p, hp', hb⟩ := List.mem_flatMap.mp hb
    exact hpos p hp' b hb
  have m4b : ∀ b ∈ Drop4.blks d.dmem hp hn.toNat, b ∈ blksOf m d (pgL oc op hc hp hn sp) := fun b hb =>
    List.mem_flatMap.mpr ⟨_, m4, by rw [FvPHd.d4_blk]; exact hb⟩
  have fr := FvPNode.frm hpre hk (o := 6152) (n := 232) (by omega) (by omega)
  have hg := FvPNode.frg hpre (o := 6152) (n := 232) (by omega) (by omega)
  have hfa := FvPNode.fa_nat hpre (o := 6152) (by omega)
  have hpk : PdOk K m d (pgP m) := by
    refine ⟨hq, fun r hr => ?_, ?_, .inr (show 40 ≤ 6152 by omega), show 6152 + 232 ≤ frame by unfold frame; omega,
      ?_, ?_⟩
    · have : r ∈ [Reg64.rdi] := hr
      simp only [List.mem_singleton] at this
      exact .inl this
    · show DropSeq2.K + frame + 16 ≤ stack + K
      unfold DropSeq2.K frame; omega
    · show ∀ x ∈ FvPPgm.foot (vm m d (pgP m)), ∀ i < x.2, Safe K m 6152 232 (x.1 + BitVec.ofNat 64 i)
      rw [hF]
      intro x hx i hi
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨.inl (PSumImg.inRange_off _ hi), fun h => ?_⟩
        obtain ⟨-, -, n3, -, -, -, -, n8, -⟩ := nums hpre
        rw [inRange_iff base_nw, toNat_add_ofNat _ _ (by rw [hfa]; omega), hfa] at h
        unfold Apart at hg
        rw [hfa] at hg
        omega
      · rcases List.mem_append.mp hx with hx | hx
        · exact safe_lift (ok4.foot x (by rw [d4_foot]; exact hx) i hi)
        · exact safe_lift (pg_foot hown hx i hi)
    · show ∀ b ∈ DropPgm.blkM (vm m d (pgP m)), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none
      rw [hB]
      exact fun b hb => (pg_own hown hb).2
  refine ⟨⟨fun p hp' => by rw [List.mem_singleton.mp hp']; exact hpk, List.pairwise_singleton _ _⟩, ?_, ?_⟩
  · intro p hp' x hx i hi
    obtain rfl := List.mem_singleton.mp hp'
    change x ∈ FvPPgm.foot (vm m d (pgP m)) at hx
    rw [hF] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fr.1 i hi
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · have := hq4.core.tMap
          unfold DropSeq.pM Drop4.N DropSeq.nM at this
          rw [vm_rdi, vm_rsi] at this
          exact this i hi
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hq4.jMap i hi
          · exact (pg_own hown (m4b x hx)).1.2.2.1 i hi
      · exact (pg_own hown hx).1.2.2.1 i hi
  · intro p hp' b hb
    obtain rfl := List.mem_singleton.mp hp'
    change b ∈ DropPgm.blkM (vm m d (pgP m)) at hb
    rw [hB] at hb
    refine ⟨b, ?_, 0, Nat.pos_of_ne_zero (hz b hb), BitVec.add_zero _⟩
    change b ∈ FvPPgm.foot (vm m d (pgP m))
    rw [hF]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hb)

end

end

end X86.Pilot.FvPPg
