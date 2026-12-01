module

public import X86.Pilot.ADHigh0

/-!
# `aggregate_deferred_claims`'s high rounds: `round`'s precondition

At the call of a high round (RSP region 0's base): the transcript at 488, the messages at 232, the challenges at 56,
the rows at 128 (`u`), the weights at 80 (`m`). The ranges `round` separates are the frame's (the state, the four
headers, the callee's stack) and the vectors' blocks with the registry; `Heap` separates the second from each other
and from the window, which holds the first.
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
/-- An image byte is data memory where the image is loaded. -/
theorem img_mapped {d : MachineData} (h : X86.Code.ImageLoaded d) {q : BitVec 64} (hq : ImgByte q) :
    (d.dmem.get? q).isSome := by
  obtain ⟨l, ds, a, hf, hin⟩ := hq
  have hd := DataTree.All.find h hf
  have e : q = (Labels.label l).toBitVec + BitVec.ofNat 64 (q - (Labels.label l).toBitVec).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact SOCImg.DirsAt.mapped hd _ hin

/-- **No image byte in a block new since the entry.** -/
theorem img_new (hpre : Pre K Kc m) {r : BitVec 64 × Nat} (hr : NewBlk m.dmem (sBlk m).1 (sBlk m).2 r) {q : BitVec 64}
    (hq : ImgByte q) (hin : InRange r.1 r.2 q) : False := by
  have e : q = r.1 + BitVec.ofNat 64 (q - r.1).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm r.1, BitVec.sub_add_cancel]
  by_cases hs : InRange (sBlk m).1 (sBlk m).2 q
  · exact hpre.imgSep q hq ⟨sBlk m, by simp [wrL], hs⟩
  · have h0 := hr _ hin (by rw [← e]; exact hs)
    rw [← e] at h0
    have := img_mapped hpre.img hq
    rw [h0] at this
    exact absurd this (by decide)

/-- **No image byte in a range of the window.** -/
theorem img_win (hpre : Pre K Kc m) {b : BitVec 64} {n : Nat} (h1 : (W K m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) {q : BitVec 64} (hq : ImgByte q) (hin : InRange b n q) : False := by
  obtain ⟨h1', -, h3, hw, -⟩ := geo hpre
  have := hpre.stk.sp
  rw [inRange_iff (by omega)] at hin
  exact hpre.imgSep q hq (win_in hpre (by omega) (by omega))

omit [XHostV] [AllocModel] in
theorem sep_symm {a b : BitVec 64 × Nat} (h : a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2) :
    b.2 ≠ 0 → a.2 ≠ 0 → Apart b.1 b.2 a.1 a.2 := fun hb ha => (h ha hb).symm

omit [XHostV] [AllocModel] in
/-- **A separated list from a part inside a range and a part apart from it.** -/
theorem sep_split {A B : List (BitVec 64 × Nat)} (hA : ADCallees.Sep A) (hB : ADCallees.Sep B) {w : BitVec 64}
    {N : Nat} (hin : ∀ a ∈ A, w.toNat ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ w.toNat + N)
    (hout : ∀ b ∈ B, b.2 ≠ 0 → Apart b.1 b.2 w N) : ADCallees.Sep (A ++ B) := by
  unfold ADCallees.Sep at *
  refine List.pairwise_append.mpr ⟨hA, hB, fun a ha b hb ha0 hb0 => ?_⟩
  have h1 := hin a ha
  have h2 := hout b hb hb0
  unfold Apart at h2 ⊢
  omega

/-- The high round's headers. -/
def hdH (m : MachineData) : List (BitVec 64) := [fa m 232, fa m 56, fa m 128, fa m 80]

omit [XHostV] [AllocModel] in
theorem hdH_sub {v : BitVec 64} (hv : v ∈ hdH m) : v ∈ hs5 m := by
  simp only [hdH, List.mem_cons, List.not_mem_nil, or_false] at hv
  simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hv with rfl | rfl | rfl | rfl <;> simp

/-- **The high round's ranges are separated.** -/
theorem sep_hi (hpre : Pre K Kc m) {d : MachineData} (hH : Heap K m d.dmem (hs5 m) []) (hsp : rspOf d = R0 m) :
    ADCallees.Sep ((fa m 488, 232) :: (hdH m).map (fun v => (v, 24)) ++ (hdH m).map (fun v => blkR d.dmem v 16) ++
      [(MallocKit.W Kc d, stack + Kc + 8), (base, size)]) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega)]
  have f488 := (fa_win hpre (o := 488) (n := 232) (by decide)).1
  have f232 := (fa_win hpre (o := 232) (n := 24) (by decide)).1
  have f56 := (fa_win hpre (o := 56) (n := 24) (by decide)).1
  have f128 := (fa_win hpre (o := 128) (n := 24) (by decide)).1
  have f80 := (fa_win hpre (o := 80) (n := 24) (by decide)).1
  have hperm : List.Perm ((fa m 488, 232) :: (hdH m).map (fun v => (v, 24)) ++
      (hdH m).map (fun v => blkR d.dmem v 16) ++ [(MallocKit.W Kc d, stack + Kc + 8), (base, size)])
      ([(fa m 488, 232), (fa m 232, 24), (fa m 56, 24), (fa m 128, 24), (fa m 80, 24),
        (MallocKit.W Kc d, stack + Kc + 8)] ++
      [blkR d.dmem (fa m 232) 16, blkR d.dmem (fa m 56) 16, blkR d.dmem (fa m 128) 16, blkR d.dmem (fa m 80) 16,
        (base, size)]) := by
    simp only [hdH, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (List.perm_middle (a := (MallocKit.W Kc d, stack + Kc + 8))
      (l₁ := [blkR d.dmem (fa m 232) 16, blkR d.dmem (fa m 56) 16, blkR d.dmem (fa m 128) 16,
        blkR d.dmem (fa m 80) 16]) (l₂ := [(base, size)]))))))
  unfold ADCallees.Sep
  refine (hperm.pairwise_iff fun {_ _} h => sep_symm h).mpr (sep_split (w := W K m) (N := stack + K + 8) ?_ ?_ ?_ ?_)
  · simp only [ADCallees.Sep, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro _ _ <;> unfold Apart <;>
      dsimp -failIfUnchanged only <;> omega_only [f488, f232, f56, f128, f80, hW, hr0, h4, hw4, h1, h2]
  · have hsep := hH.sep
    simp only [hs5, hs3, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
      at hsep
    unfold ADCallees.Sep at hsep
    refine List.Pairwise.sublist ?_ hsep
    open List.Sublist in
    exact cons _ (cons_cons _ (cons_cons _ (cons _ (cons_cons _ (cons _ (cons_cons _
      (cons _ (cons _ (cons _ (cons _ (cons_cons _ .slnil)))))))))))
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      omega_only [f488, f232, f56, f128, f80, hW, hr0, h4, hw4, h1, h2, hw]
  · intro b hb hb0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact heap_fix hH (by simp [hs5, hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact heap_fix hH (by simp [hs5, hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact heap_fix hH (by simp [hs5, hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact heap_fix hH (by simp [hs5, hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
        (by show stack + K + 8 ≠ 0; omega)
    · exact hpre.stk.wG.symm

end

end

end X86.Pilot.ADHigh
