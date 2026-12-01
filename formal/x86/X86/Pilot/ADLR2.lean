module

public import X86.Pilot.ADLR1

/-!
# `aggregate_deferred_claims`'s low rounds: the vectors after `round` (`heap_rdL`)

`round` takes the four vectors of the low rounds (`hdL`); each gets a block whose bytes were in an old block or not
data memory. `Heap` separates the old blocks from the fixed ranges, hence the new ones too.
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

theorem perm4 {α : Type} [DecidableEq α] (a b c e g : α) : List.Perm [a, b, c, e, g] [c, a, b, e, g] := by
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_cons, List.count_nil]
  omega

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The low rounds' vectors after `round`.** -/
theorem heap_rdL (hpre : Pre K Kc m) {d d' : DataMem} (hH : Heap K m d (hs3 m) [])
    (hko : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hnv : ∀ v ∈ hdL m, VecAt d' v 16 ∧ ∀ i < (blkR d' v 16).2,
      InAny ((hdL m).map (blkR d · 16)) ((blkR d' v 16).1 + BitVec.ofNat 64 i) ∨
        d.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) = none)
    (hsN : ADCallees.Sep ((hdL m).map (blkR d' · 16) ++ [(base, size)])) : Heap K m d' (hs3 m) [] := by
  have hsep0 := hH.sep
  simp only [hs3, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil] at hsep0
  unfold ADCallees.Sep at hsep0
  obtain ⟨-, hO, hX⟩ := (List.pairwise_append (l₁ := (hs3 m).map (blkR d · 16))
    (l₂ := [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)])).mp hsep0
  have hBn : ∀ b ∈ (hdL m).map (blkR d · 16), NoWrap b.1 b.2 := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact blk_nw (hH.vec v (hdL_sub hv))
  have hXL : ∀ b ∈ (hdL m).map (blkR d · 16), ∀ y ∈ [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16),
      (sv m, 24), (base, size)], b.2 ≠ 0 → y.2 ≠ 0 → Apart b.1 b.2 y.1 y.2 := fun b hb y hy => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact hX _ (List.mem_map_of_mem (hdL_sub hv)) y hy
  refine ⟨fun v hv => (hnv v (hs3_sub hv)).1, ?_, fun r hr => ?_, fun r hr => by simp at hr⟩
  · simp only [List.append_nil]
    unfold ADCallees.Sep
    refine List.pairwise_append.mpr ⟨?_, hO, ?_⟩
    · simp only [hs3, List.map_cons, List.map_nil]
      have hp := perm4 (blkR d' (fa m 232) 16) (blkR d' (fa m 56) 16) (blkR d' (sv m) 16)
        (blkR d' (fa m 104) 16) (base, size)
      have hs5 : List.Pairwise (fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
          [blkR d' (fa m 232) 16, blkR d' (fa m 56) 16, blkR d' (sv m) 16, blkR d' (fa m 104) 16, (base, size)] := by
        simp only [hdL, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hsN
        exact hsN
      exact List.Pairwise.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons _ .slnil))))) ((hp.pairwise_iff fun {_ _} h => sep_symm h).mp hs5)
    · obtain ⟨-, -, hNB⟩ := List.pairwise_append.mp hsN
      intro x hx y hy hx0 hy0
      have hx' : x ∈ (hdL m).map (blkR d' · 16) := by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map_of_mem (hs3_sub hv)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx'
      by_cases hyb : y = (base, size)
      · subst hyb; exact hNB _ hx' _ (List.mem_singleton_self _) hx0 hy0
      have hyn : NoWrap y.1 y.2 ∧ Mapped d y.1 y.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hpre.oNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.stk.wNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.aNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.sNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact absurd rfl hyb
      exact apart_newb (hnv v hv).2 (blk_nw (hnv v hv).1) hyn.1 hyn.2 (fun b hb => hXL b hb y hy) hBn hx0 hy0
  · simp only [List.append_nil] at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    intro i hi hn
    rcases (hnv v (hs3_sub hv)).2 i hi with ⟨b, hb, hin⟩ | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
      have hnew := hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (hdL_sub hu)))
      have e := off_eq ((blkR d' v 16).1 + BitVec.ofNat 64 i) (blkR d u 16).1
      have := hnew _ hin (by rw [e]; exact hn)
      rwa [e] at this
    · cases hm : m.dmem.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) with
      | none => rfl
      | some b => have := hko _ hn (by rw [hm]; rfl); rw [h] at this; cases this

end

end

end X86.Pilot.ADLR
