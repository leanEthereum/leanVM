module

public import X86.Pilot.LeafBalancePassDefs

/-!
# `prove_balance`: the setup's words, `eq` and the spare buffers' headers through a write to the buffers

`keepQ2`: `keepQ` when the spare buffers' blocks may be written (the pass's `dispatch` writes its groups there): their
headers kept, the registry and the data memory too.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **`P952`'s words, `eq` and the spare buffers' headers** through writes keeping `QAg`, `eq`'s blocks, the registry
and the data memory. -/
theorem keepQ2 {point : List V} {j : Nat} {d d' : DataMem} (hA : QAg m d d')
    (hagE : ∀ r ∈ eqBlks d m (eqOf point j), Ag d d' r.1 r.2 ∧ (r.2 ≠ 0 → live d' r.1 = live d r.1))
    (hlv : ∀ q, live d' q = live d q) (hk : Kept d d')
    (hws : WordsAt d (B m) (spWs d m point j)) (heq : EqAt d m (eqOf point j))
    (hsp : ∀ t' < 3, VecAt d (fa m (544 + 24 * t')) 16) :
    WordsAt d' (B m) (spWs d' m point j) ∧ EqAt d' m (eqOf point j) ∧
      eqBlks d' m (eqOf point j) = eqBlks d m (eqOf point j) ∧
      ∀ t' < 3, VecAt d' (fa m (544 + 24 * t')) 16 ∧
        lenAt d' (fa m (544 + 24 * t')) = lenAt d (fa m (544 + 24 * t')) ∧
        blkR d' (fa m (544 + 24 * t')) 16 = blkR d (fa m (544 + 24 * t')) 16 := by
  obtain ⟨a16, a56, a376, a544, a632, a1816⟩ := hA
  have kw : ∀ {o n : Nat}, Ag d d' (fa m o) n → ∀ i, i + 8 ≤ n →
      word d' (fa m (o + i)) = word d (fa m (o + i)) :=
    fun ha i hi => by have := ha.word (o := i) hi; rwa [at_fa] at this
  have h384 : ptrAt d' (fa m 376) = ptrAt d (fa m 376) := by
    unfold ptrAt; rw [fa_add]; exact kw a376 8 (by decide)
  have hE : EqAt d' m (eqOf point j) ∧ eqBlks d' m (eqOf point j) = eqBlks d m (eqOf point j) := by
    revert heq hagE
    cases eqOf point j with
    | none =>
      intro _ heq
      exact ⟨show word _ _ = _ from (kw a1816 0 (by decide)).trans heq, rfl⟩
    | some e =>
      intro hagE heq
      obtain ⟨l1, l2, h1, h2, w⟩ := heq
      have m1 : blkR d (fa m 1816) 16 ∈ eqBlks d m (some e) := by simp [eqBlks]
      have m2 : blkR d (fa m 1840) 16 ∈ eqBlks d m (some e) := by simp [eqBlks]
      have s1 : Ag d d' (fa m 1816) 24 := by have := a1816.sub (o := 0) (w := 24) (by decide); rwa [at_zero] at this
      have s2 : Ag d d' (fa m 1840) 24 := by have := a1816.sub (o := 24) (w := 24) (by decide); rwa [at_fa] at this
      have v1 := vec16_keep l1 s1 (hagE _ m1).1 (hagE _ m1).2
      have v2 := vec16_keep h1 s2 (hagE _ m2).1 (hagE _ m2).2
      exact ⟨⟨v1.1, v1.2.1.trans l2, v2.1, v2.2.1.trans h2, (kw a1816 48 (by decide)).trans w⟩,
        by simp only [eqBlks, v1.2.2.1, v2.2.2.1]⟩
  refine ⟨fun p hp => ?_, hE.1, hE.2, fun t' ht' => ?_⟩
  · simp only [spWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (kw a16 0 (by decide)).trans (hws (16, _) (by simp [spWs]))
    · rw [h384]; exact (kw a56 0 (by decide)).trans (hws (56, _) (by simp [spWs]))
    · exact (kw a632 0 (by decide)).trans (hws (632, _) (by simp [spWs]))
    · exact (kw a632 8 (by decide)).trans (hws (640, _) (by simp [spWs]))
  have hh : Ag d d' (fa m (544 + 24 * t')) 24 := by
    have := a544.sub (o := 24 * t') (w := 24) (by omega); rwa [at_fa] at this
  have w0 : word d' (fa m (544 + 24 * t')) = word d (fa m (544 + 24 * t')) := by
    have := hh.word (o := 0) (by decide); rwa [at_zero] at this
  have w8 : ptrAt d' (fa m (544 + 24 * t')) = ptrAt d (fa m (544 + 24 * t')) := hh.word (o := 8) (by decide)
  have w16 : lenAt d' (fa m (544 + 24 * t')) = lenAt d (fa m (544 + 24 * t')) := by
    unfold lenAt
    rw [show fa m (544 + 24 * t') + BitVec.ofNat 64 16 = at' (fa m (544 + 24 * t')) 16 from rfl,
      hh.word (o := 16) (by decide)]
  have hc : capAt d' (fa m (544 + 24 * t')) = capAt d (fa m (544 + 24 * t')) := by unfold capAt; rw [w0]
  refine ⟨VecAt.keep (hsp t' ht') w0 w8 w16 hlv hk, w16, ?_⟩
  simp only [blkR, blkAt_eq, w8, hc]

end

end

end X86.Pilot.LeafBalanceRound
