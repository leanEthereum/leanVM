module

public import X86.Pilot.PutGrowStep

/-!
# `Mem::put`: the work list's `free`

`memFree`: freeing the work list's block (its bytes no longer data memory, its registry entry gone, every other byte
but the registry and the call's stack kept) keeps the `Mem`'s invariant, blocks and decoded value, and the effect from
the entry.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel]

/-- **The `Mem` through the work list's `free`.** -/
theorem memFree {m : MachineData} (hpre : Pre m) {d d' : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) {Z : BitVec 64 → Prop} (hZ : ∀ q, Z q → Win m q)
    (hf : SameOutside d d' fun q => InRange P (cap * 4) q ∨ InRange base size q ∨ Z q)
    (hlv : ∀ q, q ≠ P → live d' q = live d q) (hk : KeptOut d d' (InRange P (cap * 4))) :
    MemInv d' (MOf m) ∧ HdrApart d' (MOf m) ∧ Eff m.dmem d' (MOf m) (X0 m) ∧
      memOf d' (MOf m) = memOf d (MOf m) := by
  have hc1 := hM.c1
  have hold : ∀ q, InRange P (cap * 4) q → (InMem m.dmem (MOf m) q ∨ m.dmem.get? q = none) ∧
      ¬Near d (MOf m) q := fun q h => by
    obtain ⟨hk', he⟩ := inRange_eq h
    rw [← he]
    exact ⟨hM.pold _ hk', buf_notNear hpre hM hk'⟩
  have hbm : ∀ b ∈ memBlocks d (MOf m), ∀ i < b.2, (d.get? (b.1 + BitVec.ofNat 64 i)).isSome :=
    fun b hb i hi => (hM.inv.own b hb (by omega)).1 i hi
  have hYd : ∀ q, (InRange P (cap * 4) q ∨ InRange base size q ∨ Z q) →
      ¬InRange (MOf m) 144 q ∧ ¬InMem d (MOf m) q := fun q h => by
    have fromN : ¬Near d (MOf m) q → ¬InRange (MOf m) 144 q ∧ ¬InMem d (MOf m) q := fun hN =>
      ⟨fun h' => hN (.inl h'), fun h' => hN (.inr (.inl h'))⟩
    rcases h with h | h | h
    · exact fromN (hold q h).2
    · refine ⟨fun h' => not_inRange_of_apart hpre.call.hG hpre.call.hNw base_nw (inRange_eq h').1
        (by rw [(inRange_eq h').2]; exact h), fun ⟨b, hb, hin⟩ => ?_⟩
      have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
      obtain ⟨hk', he⟩ := inRange_eq hin
      exact not_inRange_of_apart (hM.inv.gh b hb h0) (hM.inv.own b hb h0).2 base_nw hk' (by rw [he]; exact h)
    · exact fromN (win_near hpre hM.eff (hZ q h))
  have hblk : ∀ b ∈ memBlocks d (MOf m), b.2 ≠ 0 → b.1 ≠ P := fun b hb h0 he => by
    have hin : InMem d (MOf m) b.1 := by
      have := inMem_of hM.inv hb (i := 0) (by omega); rwa [BitVec.add_zero] at this
    exact hM.paway 0 (by omega) (by rw [BitVec.add_zero, ← he]; exact hin)
  obtain ⟨hi', eB, eD⟩ := inv_reg hM.inv hpre.call.hNw hf hYd (fun b hb h0 => hlv _ (hblk b hb h0))
    (fun b hb h0 i hi => hk _ (fun h => (hold _ h).2 (.inr (.inl (inMem_of hM.inv hb hi)))) (hbm b hb i hi))
  refine ⟨hi', fun b hb => by rw [eB] at hb; exact hM.hdr b hb, ⟨fun q hq => ?_, fun b hb i hi => by
    rw [eB] at hb; exact hM.eff.new b hb i hi, fun q n' hn hl hmq hq => ?_, fun q hq hs => ?_⟩, eD⟩
  · rw [hf q fun h => ?_]
    · exact hM.eff.same q hq
    · rcases h with h | h | h
      · rcases (hold q h).1 with h' | h'
        · exact hq (.inr (.inl h'))
        · exact hq (.inr (.inr (.inr (.inl h'))))
      · exact hq (.inr (.inr (.inr (.inr h))))
      · exact hq (.inr (.inr (.inl (.inl (hZ q h)))))
  · have hP : q ≠ P := fun he => by
      have h0 := hmq 0 hn
      have h0' := hq 0 hn
      rw [BitVec.add_zero] at h0 h0'
      have := hM.pold 0 (by omega)
      rw [BitVec.add_zero, ← he] at this
      rcases this with h | h
      · exact h0' h
      · rw [h] at h0; exact absurd h0 (by decide)
    rw [hlv q hP]
    exact hM.eff.live q n' hn hl hmq hq
  · have hs1 := hM.eff.kept q hq hs
    refine hk q (fun h => ?_) hs1
    rcases (hold q h).1 with h' | h'
    · exact hq h'
    · rw [h'] at hs; exact absurd hs (by decide)

/-- **`free`'s precondition** for the work list's block, RSP at the frame. -/
theorem freePre {m : MachineData} (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m) {P : BitVec 64} {cap : Nat}
    (hdi : reg s .rdi = P) (hk : KeptOut m.dmem s.dmem (InMem m.dmem (MOf m))) (hdf : s.df = m.df) (hc1 : 1 ≤ cap)
    (hl : live s.dmem P = some (cap * 4)) (hmp : Mapped s.dmem P (cap * 4)) (hnw : NoWrap P (cap * 4))
    (hg : Apart P (cap * 4) base size)
    (hold : ∀ i < cap * 4, InMem m.dmem (MOf m) (P + BitVec.ofNat 64 i) ∨
      m.dmem.get? (P + BitVec.ofNat 64 i) = none) : FreePre s := by
  have hB := baseAt hpre hsp hk hdf
  refine ⟨hB, .inr ⟨cap * 4, by rw [hdi]; exact hl, by rw [hdi]; exact hmp, by rw [hdi]; exact hnw,
    by rw [hdi]; exact hg, ?_⟩⟩
  rw [hdi]
  have hwm : Mapped m.dmem (win s) (stack + 8) := fun i hi => by
    have hq := allocWin hpre hsp (inRange_self hB.wNw hi)
    obtain ⟨hk', he⟩ := inRange_eq hq
    rw [← he]
    exact hpre.call.stk.wMap _ (by unfold cStk at hk' ⊢; omega)
  exact frold_apart hold hnw (by omega) (by omega) hwm hB.wNw fun q hq hin =>
    win_notMemQ hpre (allocWin hpre hsp hin) hq

/-- **`free`'s result** for the work list's block. -/
theorem freePost {s d' : MachineData} {P : BitVec 64} {cap : Nat} (hdi : reg s .rdi = P) (hP0 : P ≠ 0)
    (hl : live s.dmem P = some (cap * 4)) (hq : FreePost s d') :
    (∀ q, q ≠ P → live d'.dmem q = live s.dmem q) ∧
      SameOutside s.dmem d'.dmem (fun q => InRange P (cap * 4) q ∨ InRange base size q ∨
        InRange (win s) stack q) ∧
      SavedOut s d' (InRange P (cap * 4)) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hq.2 (cap * 4) (by rw [hdi]; exact hl) (by rw [hdi]; exact hP0)
  rw [hdi] at h2 h3 h4
  exact ⟨h2, h3, h4⟩

end

end X86.Pilot.Put
