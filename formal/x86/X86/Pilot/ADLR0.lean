module

public import X86.Pilot.ADHigh9

/-!
# `aggregate_deferred_claims`'s low rounds: `round`'s ranges

At the call of a low round (RSP region 0's base): the transcript at 488, the messages at 232, the challenges at 56,
`sums` at its own header `sv m` (`u`, outside the window), the low weights at 104 (`m`). `hdL`: the four headers in
`round`'s order. `sep_lo`: the ranges `round` separates, from the window (the state, three headers, the callee's
stack) and `Heap` (the blocks, `sums`' header, the registry).
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

/-- The low round's headers. -/
def hdL (m : MachineData) : List (BitVec 64) := [fa m 232, fa m 56, sv m, fa m 104]

theorem hdL_sub {m : MachineData} {v : BitVec 64} (hv : v ∈ hdL m) : v ∈ hs3 m := by
  simp only [hdL, List.mem_cons, List.not_mem_nil, or_false] at hv
  simp only [hs3, List.mem_cons, List.not_mem_nil, or_false]
  rcases hv with rfl | rfl | rfl | rfl <;> simp

theorem hs3_sub {m : MachineData} {v : BitVec 64} (hv : v ∈ hs3 m) : v ∈ hdL m := by
  simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
  simp only [hdL, List.mem_cons, List.not_mem_nil, or_false]
  rcases hv with rfl | rfl | rfl | rfl <;> simp

theorem permL {α : Type} [DecidableEq α] (a h1 h2 hs h4 b1 b2 bs b4 w g : α) :
    List.Perm [a, h1, h2, hs, h4, b1, b2, bs, b4, w, g] ([a, h1, h2, h4, w] ++ [bs, b1, b2, b4, hs, g]) := by
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]
  omega

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The low round's ranges are separated.** -/
theorem sep_lo (hpre : Pre K Kc m) {d : MachineData} (hH : Heap K m d.dmem (hs3 m) []) (hsp : rspOf d = R0 m) :
    ADCallees.Sep ((fa m 488, 232) :: (hdL m).map (fun v => (v, 24)) ++ (hdL m).map (fun v => blkR d.dmem v 16) ++
      [(MallocKit.W Kc d, stack + Kc + 8), (base, size)]) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega)]
  have f488 := (fa_win hpre (o := 488) (n := 232) (by decide)).1
  have f232 := (fa_win hpre (o := 232) (n := 24) (by decide)).1
  have f56 := (fa_win hpre (o := 56) (n := 24) (by decide)).1
  have f104 := (fa_win hpre (o := 104) (n := 24) (by decide)).1
  have hperm := permL (fa m 488, 232) (fa m 232, 24) (fa m 56, 24) (sv m, 24) (fa m 104, 24)
    (blkR d.dmem (fa m 232) 16) (blkR d.dmem (fa m 56) 16) (blkR d.dmem (sv m) 16) (blkR d.dmem (fa m 104) 16)
    (MallocKit.W Kc d, stack + Kc + 8) (base, size)
  simp only [hdL, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  unfold ADCallees.Sep
  refine (hperm.pairwise_iff fun {_ _} h => sep_symm h).mpr (sep_split (w := W K m) (N := stack + K + 8) ?_ ?_ ?_ ?_)
  · simp only [ADCallees.Sep, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro _ _ <;> unfold Apart <;>
      dsimp -failIfUnchanged only <;> omega_only [f488, f232, f56, f104, hW, hr0, h4, hw4, h1, h2]
  · have hsep := hH.sep
    simp only [hs3, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil] at hsep
    unfold ADCallees.Sep at hsep
    refine List.Pairwise.sublist ?_ hsep
    open List.Sublist in
    exact cons_cons _ (cons_cons _ (cons_cons _ (cons_cons _ (cons _ (cons _ (cons _ (cons_cons _
      (cons_cons _ .slnil))))))))
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      omega_only [f488, f232, f56, f104, hW, hr0, h4, hw4, h1, h2, hw]
  · intro b hb hb0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    have hwk : stack + K + 8 ≠ 0 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact heap_fix hH (by simp [hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0 hwk
    · exact heap_fix hH (by simp [hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0 hwk
    · exact heap_fix hH (by simp [hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0 hwk
    · exact heap_fix hH (by simp [hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0 hwk
    · exact (Sep.ap hpre.wSep (i := 1) (j := 3) (by decide) (by simp [wrL]) hwk (by simp [wrL])).symm
    · exact hpre.stk.wG.symm

end

end

end X86.Pilot.ADLR
