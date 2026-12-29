module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Facts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.HoleGuard

/-!
# `drift::sort` leaves the hole alone

`DriftSortSpec` does not say that the call leaves the hole alone (`HoleKept`), which `driftsort_main`'s contract
needs. The sort's contract holds for every runtime, so it does: `driftSortHole_of` takes it at the runtime that also
guards the hole's unmapped bytes (`Runtime.guard`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

@[expose] public section

/-- `drift::sort`'s contract (`DriftSortSpec`) with the hole left alone. -/
def DriftSortHoleSpec [Host] (rt : Runtime) (S : Nat) (eager : Bool) : Prop :=
  ∀ σ sizes xs c sp, SpecOrStop (Kraken.label! driftLabel) (DriftSortPre rt S σ eager sizes xs c sp)
    fun m m' ↦ DriftSortPost rt S σ sizes xs m m' ∧ HoleKept m m'

/-- **`drift::sort` leaves the hole alone**, from its contract for every runtime. -/
theorem driftSortHole_of [Host] {S : Nat} {eager : Bool} (h : ∀ rt, DriftSortSpec rt S eager)
    (rt : Runtime) : DriftSortHoleSpec rt S eager := by
  intro σ sizes xs c sp m hpre
  obtain ⟨hrt, hv, hn, hx, hnd, hscr, hhalf, h48, heag, hclo, hreg, hrest⟩ := hpre
  let H : BitVec 64 → Prop := fun p => InHole p ∧ (m.dmem.get? p).isNone
  have hH : ∀ p, H p → (m.dmem.get? p).isNone := fun _ h => h.2
  obtain ⟨he, hcs, hcl, hsz⟩ := id hclo
  have hmap : ∀ r ∈ [(reg m .rdi, 8 * xs.length), (reg m .rdx, 8 * (reg m .rcx).toNat),
      (sp, 8 * sizes.length), (reg m .r9, 8), (c, 16)], Mapped m.dmem r.1 r.2 := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact usizes_mapped hv
    · exact hscr
    · exact usizes_mapped hsz
    · exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt he j hj]; rfl
    · intro j hj
      rcases Nat.lt_or_ge j 8 with h8 | h8
      · rw [ProverAsm.Bus.X64.bytes_of_usizeAt hcs j h8]; rfl
      · have := ProverAsm.Bus.X64.bytes_of_usizeAt hcl (j - 8) (by simp only at hj; omega)
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
        rw [this]; rfl
  refine (h (rt.guard σ H) (σ.guard H) sizes xs c sp m ⟨RtPre.guard hrt hH, hv, hn, hx, hnd, hscr, hhalf, h48,
    heag, hclo, Regions.guard hreg hH hmap, hrest⟩).mono fun st hst => hst.imp (fun ⟨hpc, hsp, hq⟩ => ?_) id
  obtain ⟨hpost, hsorted, hdf⟩ := hq
  obtain ⟨hpost, hhole⟩ := RtPost.of_guard hH hpost
  exact ⟨hpc, hsp, ⟨hpost, hsorted, hdf⟩, fun p hp hu => hhole p ⟨hp, hu⟩⟩

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
