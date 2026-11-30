module

public import X86.Pilot.PutG

/-!
# `Mem::put`: the work list through `grow_one`

`mm_grow`: the work list's block moved (`GrowKit.Moved`, its first `cap * 4` bytes copied), the frame's header words,
the registry and the window changed: the `Mem` keeps its invariant and effect, the new block is the work list's.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel]

/-- **The work list through `grow_one`**: see the module doc. -/
theorem mm_grow {m : MachineData} (hpre : Pre m) {d d' : DataMem} {P P' : BitVec 64} {cap cap' n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) (hc' : cap ≤ cap') (hcB : cap' ≤ 2 ^ 34) {al : Nat}
    (hmv : GrowKit.Moved d d' P (cap * 4) P' (cap' * 4) al) {Z : BitVec 64 → Prop} (hZ : ∀ q, Z q → Win m q)
    (hf : SameOutside d d' fun q => Z q ∨ InRange P (cap * 4) q ∨ InRange P' (cap' * 4) q ∨ InRange base size q)
    (hk : KeptOut d d' (InRange P (cap * 4))) :
    Mm m d' P' cap' n mw ∧ ∀ j < cap, u32 d' (at' P' (4 * j)) = u32 d (at' P (4 * j)) := by
  obtain ⟨hp0, hnw, hmap, hpg, -, hcp, hfr, -, hlv, -, hoth⟩ := hmv
  have hc1 := hM.c1
  have hold : ∀ q, InRange P (cap * 4) q → (InMem m.dmem (MOf m) q ∨ m.dmem.get? q = none) ∧
      ¬Near d (MOf m) q := fun q h => by
    obtain ⟨hk', he⟩ := inRange_eq h
    rw [← he]
    exact ⟨hM.pold _ hk', buf_notNear hpre hM hk'⟩
  -- a byte of the new block: old or fresh
  have hnew : ∀ q, InRange P' (cap' * 4) q → InRange P (cap * 4) q ∨ d.get? q = none := fun q h => by
    obtain ⟨hk', he⟩ := inRange_eq h
    by_cases ho : InRange P (cap * 4) q
    · exact .inl ho
    · right; rw [← he]; exact hfr _ hk' (by rw [he]; exact ho)
  have hfresh : ∀ q, d.get? q = none → InMem m.dmem (MOf m) q ∨ m.dmem.get? q = none := fun q h => by
    by_cases hi : InMem m.dmem (MOf m) q
    · exact .inl hi
    · right
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · have := hM.eff.kept q hi (by rw [hm]; rfl)
        rw [h] at this; exact absurd this (by decide)
  have hYm : ∀ q, (Z q ∨ InRange P (cap * 4) q ∨ InRange P' (cap' * 4) q ∨ InRange base size q) →
      InMem m.dmem (MOf m) q ∨ X0 m q ∨ m.dmem.get? q = none ∨ InRange base size q := fun q h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl (hZ q h)))
    · rcases (hold q h).1 with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inl h'))
    · rcases hnew q h with h' | h'
      · rcases (hold q h').1 with h'' | h''
        · exact .inl h''
        · exact .inr (.inr (.inl h''))
      · rcases hfresh q h' with h'' | h''
        · exact .inl h''
        · exact .inr (.inr (.inl h''))
    · exact .inr (.inr (.inr h))
  have hbm : ∀ b ∈ memBlocks d (MOf m), ∀ i < b.2, (d.get? (b.1 + BitVec.ofNat 64 i)).isSome :=
    fun b hb i hi => (hM.inv.own b hb (by omega)).1 i hi
  have hMd := hdr_kept hpre fun q hq hs => hM.eff.kept q hq hs
  have hYd : ∀ q, (Z q ∨ InRange P (cap * 4) q ∨ InRange P' (cap' * 4) q ∨ InRange base size q) →
      ¬InRange (MOf m) 144 q ∧ ¬InMem d (MOf m) q := fun q h => by
    have fromN : ¬Near d (MOf m) q → ¬InRange (MOf m) 144 q ∧ ¬InMem d (MOf m) q := fun hN =>
      ⟨fun h' => hN (.inl h'), fun h' => hN (.inr (.inl h'))⟩
    rcases h with h | h | h | h
    · exact fromN (win_near hpre hM.eff (hZ q h))
    · exact fromN (hold q h).2
    · rcases hnew q h with h' | h'
      · exact fromN (hold q h').2
      · refine ⟨fun h'' => ?_, fun ⟨b, hb, hin⟩ => ?_⟩
        · obtain ⟨hk', he⟩ := inRange_eq h''
          have := hMd _ hk'
          rw [he, h'] at this; exact absurd this (by decide)
        · obtain ⟨hk', he⟩ := inRange_eq hin
          have := hbm b hb _ hk'
          rw [he, h'] at this; exact absurd this (by decide)
    · refine ⟨fun h' => not_inRange_of_apart hpre.call.hG hpre.call.hNw base_nw (inRange_eq h').1
        (by rw [(inRange_eq h').2]; exact h), fun ⟨b, hb, hin⟩ => ?_⟩
      have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
      obtain ⟨hk', he⟩ := inRange_eq hin
      exact not_inRange_of_apart (hM.inv.gh b hb h0) (hM.inv.own b hb h0).2 base_nw hk' (by rw [he]; exact h)
  -- block pointers are neither block
  have hP0 : ∀ q n', 0 < n' → Mapped m.dmem q n' →
      (∀ i < n', ¬InMem m.dmem (MOf m) (q + BitVec.ofNat 64 i)) → q ≠ P ∧ q ≠ P' := fun q n' hn hmq hq => by
    have h0 := hmq 0 hn
    have h0' := hq 0 hn
    rw [BitVec.add_zero] at h0 h0'
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have := hM.pold 0 (by omega)
      rw [BitVec.add_zero, ← he] at this
      rcases this with h | h
      · exact h0' h
      · rw [h] at h0; exact absurd h0 (by decide)
    · have hin : InRange P' (cap' * 4) q := by
        rw [he]; have := inRange_self hnw (i := 0) (by omega); rwa [BitVec.add_zero] at this
      rcases hnew q hin with h | h
      · rcases (hold q h).1 with h' | h'
        · exact h0' h'
        · rw [h'] at h0; exact absurd h0 (by decide)
      · have := hM.eff.kept q h0' h0
        rw [h] at this; exact absurd this (by decide)
  have hblk : ∀ b ∈ memBlocks d (MOf m), b.2 ≠ 0 → b.1 ≠ P ∧ b.1 ≠ P' := fun b hb h0 => by
    have hb0 := hbm b hb 0 (by omega)
    rw [BitVec.add_zero] at hb0
    have hin : InMem d (MOf m) b.1 := by
      have := inMem_of hM.inv hb (i := 0) (by omega); rwa [BitVec.add_zero] at this
    refine ⟨fun he => hM.paway 0 (by omega) (by rw [BitVec.add_zero, ← he]; exact hin), fun he => ?_⟩
    have hin' : InRange P' (cap' * 4) b.1 := by
      rw [he]; have := inRange_self hnw (i := 0) (by omega); rwa [BitVec.add_zero] at this
    rcases hnew _ hin' with h | h
    · exact (hold _ h).2 (.inr (.inl hin))
    · rw [h] at hb0; exact absurd hb0 (by decide)
  obtain ⟨hi', eB, eD⟩ := inv_reg hM.inv hpre.call.hNw hf hYd
    (fun b hb h0 => hoth _ (fun _ => (hblk b hb h0).1) (hblk b hb h0).2)
    (fun b hb h0 i hi => hk _ (fun h => (hold _ h).2 (.inr (.inl (inMem_of hM.inv hb hi)))) (hbm b hb i hi))
  have hIM : ∀ q, InMem d' (MOf m) q ↔ InMem d (MOf m) q := fun q => by unfold InMem; rw [eB]
  refine ⟨⟨hi', fun b hb => by rw [eB] at hb; exact hM.hdr b hb, ⟨fun q hq => ?_, fun b hb i hi => by
      rw [eB] at hb; exact hM.eff.new b hb i hi, fun q n' hn hl hmq hq => ?_, fun q hq hs => ?_⟩,
    by rw [eD]; exact hM.dec, hM.ned, hp0, hlv, hmap, hnw, hpg, fun i hi => ?_, fun i hi h => ?_,
    Nat.le_trans hM.le hc', by omega, hcB, hM.nlc⟩, fun j hj => ?_⟩
  · rw [hf q fun h => ?_]
    · exact hM.eff.same q hq
    · rcases hYm q h with h' | h' | h' | h'
      · exact hq (.inr (.inl h'))
      · exact hq (.inr (.inr (.inl h')))
      · exact hq (.inr (.inr (.inr (.inl h'))))
      · exact hq (.inr (.inr (.inr (.inr h'))))
  · obtain ⟨h1, h2⟩ := hP0 q n' hn hmq hq
    rw [hoth q (fun _ => h1) h2]
    exact hM.eff.live q n' hn hl hmq hq
  · have hs1 := hM.eff.kept q hq hs
    refine hk q (fun h => ?_) hs1
    rcases (hold q h).1 with h' | h'
    · exact hq h'
    · rw [h'] at hs; exact absurd hs (by decide)
  · have hin : InRange P' (cap' * 4) (P' + BitVec.ofNat 64 i) := inRange_self hnw hi
    rcases hnew _ hin with h | h
    · obtain ⟨hk', he⟩ := inRange_eq h
      rw [← he]; exact hM.pold _ hk'
    · exact hfresh _ h
  · have hin : InRange P' (cap' * 4) (P' + BitVec.ofNat 64 i) := inRange_self hnw hi
    rw [hIM] at h
    rcases hnew _ hin with h' | h'
    · exact (hold _ h').2 (.inr (.inl h))
    · obtain ⟨b, hb, hb'⟩ := h
      obtain ⟨hk', he⟩ := inRange_eq hb'
      have := hbm b hb _ hk'
      rw [he, h'] at this; exact absurd this (by decide)
  · unfold u32 at'
    exact congrArg BitVec.toNat (Store.wordN_move (N := cap * 4) (fun i hi => hcp i (by omega)) (by omega))

end

end X86.Pilot.Put
