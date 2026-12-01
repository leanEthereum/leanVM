module

public import X86.Pilot.FvPPgPre

/-!
# `leanvm_fv_prove`: the program's drop's precondition, assembled

**`pgPre`**: `DropPgm.Pre` at the program's drop's call (`vm m d (pgP m)`).
-/

namespace X86.Pilot.FvPPg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- A range of the stack window: data memory, not wrapping, apart from the registry. -/
theorem sub_win (hpre : Pre K Kn M m) {d : DataMem} (hk : Kept m.dmem d) {w : BitVec 64} {k : Nat}
    (h1 : (W K m).toNat ≤ w.toNat) (h2 : w.toNat + k ≤ (rspOf m).toNat + 8) :
    Mapped d w k ∧ NoWrap w k ∧ Apart w k base size := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  obtain ⟨hm, hn⟩ := part_ok (b := w) (n := k) hpre.stk.wMap hpre.stk.wNw hk h1 (by rw [n4]; omega)
  refine ⟨hm, hn, ?_⟩
  unfold Apart
  rw [n4] at n9
  omega

/-- The facts `pgPre` takes. -/
structure PgIn (K : Nat) (m d : MachineData) (oc op hc hp hn sp : BitVec 64) : Prop where
  w : PgW d.dmem (fa m 6152) oc op hc hp hn sp
  own : Own K m d (pgL oc op hc hp hn sp)
  pos : ∀ p ∈ pgL oc op hc hp hn sp, ∀ b ∈ p.C.blk (vm m d p), b.2 ≠ 0
  al : oc ≠ 0 → 8 ≤ op.toNat
  h8 : hc = 0 → hp = 8#64
  df : d.df = false
  kept : Kept m.dmem d.dmem

/-- **The program's drop's precondition.** -/
theorem pgPre (hpre : Pre K Kn M m) {d : MachineData} {oc op hc hp hn sp : BitVec 64}
    (hI : PgIn K m d oc op hc hp hn sp) : DropPgm.Pre (vm m d (pgP m)) := by
  obtain ⟨hw, hown, hpos, hal, h8, hdf, hk⟩ := hI
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  have hwl := hpre.wLo
  unfold frame at hkl
  have g8 := FvPNode.g8_nat hpre
  have vr : rspOf (vm m d (pgP m)) = G m - 8#64 := vm_rsp _ _ _
  have vp : DropSeq2.pM (vm m d (pgP m)) = fa m 6152 := vm_rdi _ _ _
  have vd : (vm m d (pgP m)).dmem = d.dmem := vm_dmem _ _ _
  have vdf : (vm m d (pgP m)).df = d.df := vm_df _ _ _
  generalize vm m d (pgP m) = v at vr vp vd vdf ⊢
  -- The stacks: the drop's, `Drop4`'s 64 bytes deeper.
  have hW2 : (DropSeq2.W v).toNat = (rspOf m).toNat - 19664 - (stack + 128) := by
    unfold DropSeq2.W DropSeq2.K; rw [vr, toNat_below (by rw [g8]; omega), g8]
  have hF : (rspOf (DropPgm.d4m v)).toNat = (rspOf m).toNat - 19728 := by
    rw [DropPgm.d4m_rsp]; unfold DropSeq.F; rw [vr, toNat_below (by rw [g8]; omega), g8]; omega
  have hW4 : (DropSeq.W (DropPgm.d4m v)).toNat = (rspOf m).toNat - 19728 - (stack + 64) := by
    unfold DropSeq.W DropSeq.K; rw [toNat_below (by rw [hF]; omega), hF]
  have s2 := sub_win hpre hk (w := DropSeq2.W v) (k := DropSeq2.K + 8) (by rw [hW2, n4]; omega)
    (by rw [hW2]; unfold DropSeq2.K; omega)
  have s2e := sub_win hpre (Kept.refl _) (w := DropSeq2.W v) (k := DropSeq2.K + 8) (by rw [hW2, n4]; omega)
    (by rw [hW2]; unfold DropSeq2.K; omega)
  have s4 := sub_win hpre hk (w := DropSeq.W (DropPgm.d4m v)) (k := DropSeq.K + 8) (by rw [hW4, n4]; omega)
    (by rw [hW4]; unfold DropSeq.K; omega)
  have s4e := sub_win hpre (Kept.refl _) (w := DropSeq.W (DropPgm.d4m v)) (k := DropSeq.K + 8)
    (by rw [hW4, n4]; omega) (by rw [hW4]; unfold DropSeq.K; omega)
  have fr := FvPNode.frm hpre hk (o := 6152) (n := 232) (by omega) (by omega)
  have fre := FvPNode.frm hpre (Kept.refl _) (o := 6152) (n := 232) (by omega) (by omega)
  -- The pending drops.
  have m4 : d4P hp hn ∈ pgL oc op hc hp hn sp := by simp [pgL]
  have ok4 := hown.ok _ m4
  have hq4 : Drop4.Pre (vm m d (d4P hp hn)) := ok4.q
  have hf4 : ∀ x ∈ (hp, 32 * hn.toNat) :: (Drop4.jtT, 128) :: Drop4.blks d.dmem hp hn.toNat, ∀ i < x.2,
      Safe K m 0 0 (x.1 + BitVec.ofNat 64 i) := fun x hx => by rw [← d4_foot] at hx; exact ok4.foot x hx
  have eNw : NoWrap hp (32 * hn.toNat) := by
    have := hq4.core.tNw
    unfold DropSeq.pM Drop4.N DropSeq.nM at this
    rwa [vm_rdi, vm_rsi] at this
  have hsep := (List.pairwise_append.mp hown.sep).2.2
  have hsep4 := (List.pairwise_cons.mp (List.pairwise_append.mp hown.sep).2.1).1
  -- The elements and the jump table apart from a range of the stack.
  have hel : ∀ w k, (W K m).toNat ≤ w.toNat → w.toNat + k ≤ (rspOf m).toNat + 8 → 0 < k →
      Apart hp (32 * hn.toNat) w k := fun w k h1 h2 hk0 =>
    safe_apart hpre eNw (fun i hi => hf4 _ List.mem_cons_self i hi) (fun _ _ => notIn_zero) h1 h2 hk0 fun _ => by
      by_cases hc0 : hc = 0
      · rw [h8 hc0]
        intro hin
        rw [inRange_iff (by omega)] at hin
        simp only [BitVec.toNat_ofNat] at hin
        omega
      · have mh : frP hp ∈ pgL oc op hc hp hn sp := by
          simp only [pgL, List.mem_append, List.mem_cons]
          exact .inr (.inr (.inl (FvPNode.optF_mem hc0)))
        have okh := hown.ok _ mh
        have hz := hpos _ mh (hp, szOf d.dmem hp) (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _)
        have := safe_out hpre (okh.foot (hp, szOf d.dmem hp) (by rw [FvPHd.free_foot]; exact List.mem_singleton_self _)
          0 (by dsimp only at hz ⊢; omega)) notIn_zero h1 h2
        rwa [BitVec.add_zero] at this
  have jNw := hq4.jNw
  have hjt : ∀ w k, (W K m).toNat ≤ w.toNat → w.toNat + k ≤ (rspOf m).toNat + 8 → 0 < k →
      Apart Drop4.jtT 128 w k := fun w k h1 h2 hk0 =>
    safe_apart hpre jNw (fun i hi => hf4 _ (List.mem_cons_of_mem _ List.mem_cons_self) i hi)
      (fun _ _ => notIn_zero) h1 h2 hk0 fun h => absurd h (by decide)
  -- The instructions' block.
  have hbuf : bufB d.dmem (fa m 6152) = if oc = 0 then [] else [(op, szOf d.dmem op)] := by
    unfold bufB; rw [hw.c0, hw.p0]
  have hops : ∀ b ∈ bufB d.dmem (fa m 6152), b = (op, szOf d.dmem op) ∧ frP op ∈ pgL oc op hc hp hn sp ∧
      frP op ∈ optF oc op ∧ oc ≠ 0 := fun b hb => by
    rw [hbuf] at hb
    by_cases hc0 : oc = 0
    · simp [hc0] at hb
    · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb
      refine ⟨hb, by simp only [pgL, List.mem_append]; exact .inl (FvPNode.optF_mem hc0),
        FvPNode.optF_mem hc0, hc0⟩
  -- The drop's blocks.
  have hB : DropPgm.blkM v = blksOf m d (pgL oc op hc hp hn sp) := by
    unfold DropPgm.blkM; rw [vp, vd]; exact pg_blks hw
  have hz : ∀ b ∈ blksOf m d (pgL oc op hc hp hn sp), b.2 ≠ 0 := fun b hb => by
    obtain ⟨p, hp', hb⟩ := List.mem_flatMap.mp hb
    exact hpos p hp' b hb
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [vdf]; exact hdf, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vr, g8]; unfold DropSeq2.K; omega
  · rw [vd]; exact s2.1
  · exact s2.2.1
  · exact s2.2.2
  · rw [vd, vp]; exact fr.1
  · rw [vp]; exact fr.2
  · rw [vp]; unfold Apart DropPgm.N; rw [hW2, FvPNode.fa_nat hpre (by omega)]; unfold DropSeq2.K; omega
  · rw [vp]; unfold DropPgm.N; exact FvPNode.frg hpre (o := 6152) (n := 232) (by omega) (by omega)
  · -- The blocks owned.
    rw [hB]
    intro b hb
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hfr⟩ := pg_own hown hb
    have hb0 := hz b hb
    refine ⟨h1, by rw [vd]; exact h2, by rw [vd]; exact h3, h4, h5,
      ByteVecKit.fresh_apart hfr h4 s2e.1 (by omega) (by unfold DropSeq2.K; omega), ?_⟩
    rw [vp]
    exact ByteVecKit.fresh_apart hfr h4 fre.1 (by omega) (by unfold DropPgm.N; omega)
  · rw [hB]; exact pg_dist hown hpos
  · -- The tag.
    show DropPgm.tagOf v.dmem (DropSeq2.pM v) = 0 ∨ _ = 2 ∨ _ = 3
    rw [vd, vp, hw.tag]; exact .inr (.inr rfl)
  · -- `Drop4`'s precondition 64 bytes deeper.
    have hd' : (DropPgm.d4m v).dmem = d.dmem := by rw [DropPgm.d4m_dmem, vd]
    refine (d4_move hq4 (by rw [hd', vm_dmem]) (by rw [DropPgm.d4m_df, vm_df, vdf])
      (by rw [DropPgm.d4m_rdi, vm_rdi, vp, vd]; exact hw.p24)
      (by rw [DropPgm.d4m_rsi, vm_rsi, vp, vd]; exact hw.n24)
      (by rw [hF]; unfold DropSeq.K; omega) (by rw [hd']; exact s4.1) s4.2.1 s4.2.2 ?_ ?_ ?_).1
    · show Apart (reg (vm m d (d4P hp hn)) .rdi) (32 * (reg (vm m d (d4P hp hn)) .rsi).toNat) _ _
      rw [vm_rdi, vm_rsi]
      exact hel _ _ (by rw [hW4, n4]; omega) (by rw [hW4]; unfold DropSeq.K; omega) (by omega)
    · intro b hb
      rw [show Drop4.blkM (vm m d (d4P hp hn)) = _ from FvPHd.d4_blk hp hn] at hb
      have hb' : b ∈ blksOf m d (pgL oc op hc hp hn sp) :=
        List.mem_flatMap.mpr ⟨_, m4, by rw [FvPHd.d4_blk]; exact hb⟩
      obtain ⟨⟨-, -, -, h4, -⟩, hfr⟩ := pg_own hown hb'
      exact ByteVecKit.fresh_apart hfr h4 s4e.1 (by have := hz b hb'; omega) (by unfold DropSeq.K; omega)
    · exact hjt _ _ (by rw [hW4, n4]; omega) (by rw [hW4]; unfold DropSeq.K; omega) (by omega)
  · -- The elements apart from the stack.
    rw [vp, vd, hw.p24]
    unfold lenOf
    rw [hw.n24]
    exact hel _ _ (by rw [hW2, n4]; omega) (by rw [hW2]; unfold DropSeq2.K; omega) (by omega)
  · -- The elements apart from the instructions' block.
    rw [vp, vd, hw.p24]
    unfold lenOf
    rw [hw.n24]
    intro b hb
    obtain ⟨rfl, mo, mo', hc0⟩ := hops b hb
    have oko := hown.ok _ mo
    have hzo := hpos _ mo (op, szOf d.dmem op) (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _)
    have hnwo := (free_own oko).2.2.2.1
    have hs := hsep _ mo' (d4P hp hn) List.mem_cons_self
    by_cases hn0 : 32 * hn.toNat = 0
    · rw [hn0]
      by_cases hc0' : hc = 0
      · rw [h8 hc0']
        have := hal hc0
        unfold Apart
        simp only [BitVec.toNat_ofNat]
        omega
      · refine apart0 ?_
        have mh : frP hp ∈ d4P hp hn :: (optF hc hp ++ [frP sp]) :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (FvPNode.optF_mem hc0'))
        have hs' := hsep _ mo' _ mh
        have hzh := hpos (frP hp) (by simp only [pgL, List.mem_append]; exact .inr mh) (hp, szOf d.dmem hp)
          (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _)
        have := hs'.1 _ (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _) (hp, szOf d.dmem hp)
          (by rw [FvPHd.free_foot]; exact List.mem_singleton_self _) 0 (by dsimp only at hzh ⊢; omega)
        rwa [BitVec.add_zero] at this
    · exact (apart_of_out (n' := 32 * hn.toNat) hnwo (by dsimp only at hzo; omega) (by omega) fun i hi =>
        hs.1 _ (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _) _
          (by rw [d4_foot]; exact List.mem_cons_self) i hi).symm
  · exact hjt _ _ (by rw [hW2, n4]; omega) (by rw [hW2]; unfold DropSeq2.K; omega) (by omega)
  · -- The jump table apart from the instructions' block.
    rw [vp, vd]
    intro b hb
    obtain ⟨rfl, mo, mo', -⟩ := hops b hb
    have oko := hown.ok _ mo
    have hzo := hpos _ mo (op, szOf d.dmem op) (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _)
    have hs := hsep _ mo' (d4P hp hn) List.mem_cons_self
    exact (apart_of_out (n' := 128) (free_own oko).2.2.2.1 (by dsimp only at hzo; omega) (by omega) fun i hi =>
      hs.1 _ (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _) _
        (by rw [d4_foot]; exact List.mem_cons_of_mem _ List.mem_cons_self) i hi).symm
  · rw [vp, vd]; exact ⟨fun _ => hw.n48, fun h => absurd hw.c48 h⟩
  · rw [vp, vd, hw.tag]; intro h; cases h

end

end

end X86.Pilot.FvPPg
