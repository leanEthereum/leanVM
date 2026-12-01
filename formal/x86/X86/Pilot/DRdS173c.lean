module

public import X86.Pilot.DRdS173b

/-!
# `round`: back from `fold(u)` (at 191), what 173 kept

`post`: through the walk from 173 and `fold(u)`, the messages, the state, the frame's challenge word and the entry
ranges kept, the challenge pushed (`challenges`' length one more, its slot the challenge).
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- A block's size from its capacity. -/
theorem blk_snd (d : DataMem) (v : BitVec 64) : capAt d v ≠ 0 → (blkR d v 16).2 = capAt d v * 16 := by
  intro h
  unfold blkR blkAt
  rw [ite_eq_right h]

/-- The entry's ranges through the walk and `fold`, given the bytes it keeps. -/
theorem post_ranges (hpre : Pre K m) {k : Nat} {st : MachineState} (hA : A173 k K m st) {d2 : DataMem}
    (kqc : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
      ¬InRange (csOf m) 24 q → ¬InRange (ptrAt st.data.dmem (csOf m)) (capAt st.data.dmem (csOf m) * 16) q →
      d2.get? q = st.data.dmem.get? q) :
    (∀ i < 232, d2.get? (selfOf m + BitVec.ofNat 64 i) = st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < 24, d2.get? (msOf m + BitVec.ofNat 64 i) = st.data.dmem.get? (msOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < (blkR st.data.dmem (msOf m) 16).2, d2.get? ((blkR st.data.dmem (msOf m) 16).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((blkR st.data.dmem (msOf m) 16).1 + BitVec.ofNat 64 i)) ∧
    UT m d2 [(uOf m, 24), (mOf m, 24), blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16] := by
  obtain ⟨hr, hcn, hcb, hcm, -, -, -, -⟩ := nums hA
  have hL := hA.h2.lay
  have k4 : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Mapped st.data.dmem a n →
      SepR (a, n) (W K m, stack + K + 8) → SepR (a, n) (base, size) → SepR (a, n) (csOf m, 24) →
      SepR (a, n) (blkR st.data.dmem (csOf m) 16) →
      ∀ i < n, d2.get? (a + BitVec.ofNat 64 i) = st.data.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun hn hm h5 h6 h2 h10 => kr hpre hcn kqc hn hm h5 h6 h2 (by rw [hcb] at h10; exact h10)
  have fx : ∀ r ∈ Fx K m, Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := hL.fx
  have hU := hL.map (blkR m.dmem (uOf m) 16) (by simp)
  have hM := hL.map (blkR m.dmem (mOf m) 16) (by simp)
  have hMS := hL.map (blkR st.data.dmem (msOf m) 16) (by simp)
  have hu := fx (uOf m, 24) (by simp [Fx])
  have hmm := fx (mOf m, 24) (by simp [Fx])
  refine ⟨k4 (fx (selfOf m, 232) (by simp [Fx])).2 (fx (selfOf m, 232) (by simp [Fx])).1
      (lap hL 0 5 (by decide) (by simp) rfl rfl) (lap hL 0 6 (by decide) (by simp) rfl rfl)
      (lap hL 0 2 (by decide) (by simp) rfl rfl) (lap hL 0 10 (by decide) (by simp) rfl rfl),
    k4 (fx (msOf m, 24) (by simp [Fx])).2 (fx (msOf m, 24) (by simp [Fx])).1
      (lap hL 1 5 (by decide) (by simp) rfl rfl) (lap hL 1 6 (by decide) (by simp) rfl rfl)
      (lap hL 1 2 (by decide) (by simp) rfl rfl) (lap hL 1 10 (by decide) (by simp) rfl rfl),
    k4 hMS.2 hMS.1 (sepR_symm (lap hL 5 9 (by decide) (by simp) rfl rfl))
      (sepR_symm (lap hL 6 9 (by decide) (by simp) rfl rfl)) (sepR_symm (lap hL 2 9 (by decide) (by simp) rfl rfl))
      (lap hL 9 10 (by decide) (by simp) rfl rfl), fun r hr' i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · refine (k4 hu.2 hu.1 (lap hL 3 5 (by decide) (by simp) rfl rfl) (lap hL 3 6 (by decide) (by simp) rfl rfl)
      (sepR_symm (lap hL 2 3 (by decide) (by simp) rfl rfl)) (lap hL 3 10 (by decide) (by simp) rfl rfl) i hi).trans
      (hA.ut _ (by simp) i hi)
  · refine (k4 hmm.2 hmm.1 (lap hL 4 5 (by decide) (by simp) rfl rfl) (lap hL 4 6 (by decide) (by simp) rfl rfl)
      (sepR_symm (lap hL 2 4 (by decide) (by simp) rfl rfl)) (lap hL 4 10 (by decide) (by simp) rfl rfl) i hi).trans
      (hA.ut _ (by simp) i hi)
  · refine (k4 hU.2 hU.1 (sepR_symm (lap hL 5 7 (by decide) (by simp) rfl rfl))
      (sepR_symm (lap hL 6 7 (by decide) (by simp) rfl rfl)) (sepR_symm (lap hL 2 7 (by decide) (by simp) rfl rfl))
      (lap hL 7 10 (by decide) (by simp) rfl rfl) i hi).trans (hA.ut _ (by simp) i hi)
  · refine (k4 hM.2 hM.1 (sepR_symm (lap hL 5 8 (by decide) (by simp) rfl rfl))
      (sepR_symm (lap hL 6 8 (by decide) (by simp) rfl rfl)) (sepR_symm (lap hL 2 8 (by decide) (by simp) rfl rfl))
      (lap hL 8 10 (by decide) (by simp) rfl rfl) i hi).trans (hA.ut _ (by simp) i hi)

end

end

end X86.Pilot.DRd.F2
