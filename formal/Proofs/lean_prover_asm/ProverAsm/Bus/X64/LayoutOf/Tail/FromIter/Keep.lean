module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Rules
import ProverAsm.Heavy

/-!
# Blocks that a function only reads

`eff_keep`: a function that may give up the blocks `T`, but hands them back with the same bytes, gives nothing up.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff live_apart inRegions_append)

public section

/-- **The blocks `T` go and come back**, with their bytes. -/
theorem eff_keep [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ2 : RtState} {W : BitVec 64 → Prop} {T came : List Blk}
    {m m' : MachineData} (E : Eff rt S σ σ2 W T (came ++ T) m m')
    (hT : ∀ y, InRegions T y → m'.dmem.get? y = m.dmem.get? y) : Eff rt S σ σ2 W [] came m m' := by
  obtain ⟨r, hl, hl2⟩ := E.live
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := E.frame
  have hlt : ∀ {b}, b ∈ T → b ∈ σ2.live := fun hb ↦
    hl2.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hb))
  have hmp : ∀ {y}, InRegions T y → (m'.dmem.get? y).isSome ∧ ¬ σ2.own y := fun {y} ⟨b, hb, h⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset h
    exact ⟨(f3.2.2 b (hlt hb)).1 i hi, f3.1 b (hlt hb) i hi⟩
  refine ⟨⟨fun y hy ↦ ?_, f2, f3, fun y hy ↦ ?_, fun y hy ↦ ?_, f6, f7⟩, E.saved, E.df, E.hole,
    ⟨T ++ r, hl, by rw [← List.append_assoc]; exact hl2⟩, fun b hb a ha ↦ ?_⟩
  · by_cases h : InRegions T y
    · intro _
      exact (hmp h).1
    · exact f1 y fun h' ↦ h'.elim (fun h' ↦ hy (.inl h')) h
  · by_cases h : InRegions T y
    · exact hT y h
    · refine f4 y fun h' ↦ hy ?_
      rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact absurd h' h
      · exact .inr (.inr (.inr h'))
  · rcases f5 y hy with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hy (hmp h).2
  · rcases E.new b (List.mem_append_left _ hb) a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h (live_apart (d := m') f3 hl2 ⟨b, hb, ha⟩)

end

#guard_axioms eff_keep

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
