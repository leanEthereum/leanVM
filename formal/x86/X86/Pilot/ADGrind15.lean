module

public import X86.Pilot.ADGrind14

/-!
# `aggregate_deferred_claims`'s grind: memory through the exit's frame writes (`m252_keep`)
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **What `A252` holds of memory, through writes of the frame's words at 0 to 32, 48 and 176.** -/
theorem m252_keep (hpre : Pre K Kc m) {k n : Nat} {st : MachineState} (hA : A252 k K m n st) {d' : MachineData}
    {pc : Int64} {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X)
    (hX : ∀ q, X q → ((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40) ∨
      ((R0 m).toNat + 56 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 64) ∨
      ((R0 m).toNat + 184 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 192))
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    Body K m ⟨d', pc⟩ ∧ Heap K m d'.dmem (hs3 m) [(word st.data.dmem (fa m 264), 16 * nc m)] ∧
      SumsAt m d'.dmem ∧ FsAt m d'.dmem (gl (inOf m) n).1 ∧ vecV d'.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)] ∧
      vecV d'.dmem (fa m 56) = [] ∧ vecV d'.dmem (fa m 104) = List.replicate (1024 * nc m) 0 ∧
      lenAt d'.dmem (fa m 104) = 1024 * nc m ∧
      (∀ t < nc m, word128 d'.dmem (word st.data.dmem (fa m 264) + BitVec.ofNat 64 (16 * t)) =
        FieldPowers.powF gS (gl (inOf m) n).2 t) ∧
      WordsAt d'.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hX' : ∀ q, X q → (R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 192 := fun q h => by
    rcases hX q h with h | h | h <;> omega
  have hLo : ∀ q, X q → Lo K m q := fun q h =>
    lo_nat hpre (by have := hX' q h; omega) (by have := hX' q h; omega)
  have hW3 : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h =>
    ⟨(hLo q h).1, by have := (hLo q h).2; omega⟩
  have hhd : ∀ v ∈ hs3 m, ∀ i < 24, ¬X (v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    have := hX _ hx
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact sv_win hpre (hW3 _ hx) i hi rfl
    · rw [faI_nat hpre (by omega)] at this; omega
    · rw [faI_nat hpre (by omega)] at this; omega
    · rw [faI_nat hpre (by omega)] at this; omega
  have hvk : ∀ v ∈ hs3 m, vecV d'.dmem v = vecV st.data.dmem v := fun v hv =>
    vecV_keep hf (hhd v hv) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp hv hi
      have := hX' _ hx; omega
  have hex : ∀ i < 16 * nc m, ¬X (word st.data.dmem (fa m 264) + BitVec.ofNat 64 i) := fun i hi hx => by
    have hsep := (List.pairwise_append.mp hA.hp.sep).2.2 (word st.data.dmem (fa m 264), 16 * nc m)
      (List.mem_append_right _ (List.mem_singleton_self _)) (W K m, stack + K + 8) (by simp)
    have ha := hsep (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
    dsimp only at ha
    unfold Apart at ha
    have hn := hA.pnw
    unfold NoWrap at hn
    have := hX' _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hws : WordsAt d'.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m) := by
    refine hA.ws.keep hf fun p hp i hi hx => ?_
    have hp1 : 32 ≤ p.1 ∧ p.1 ≤ 168 ∧ (p.1 ≤ 40 ∨ 152 ≤ p.1) := by
      simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have := hX _ hx
    rw [e] at this
    omega
  refine ⟨body_lo hpre hA.bd hf hLo hk hdf hsp, heap_lo hpre hA.hp hf hW3 hhd hk, sums_lo hpre hA.sm hf hLo,
    fsAt_keep hA.fs hf fun i hi hx => by have := hX' _ hx; rw [fs_nat hpre hi] at this; omega,
    by rw [hvk _ (by simp [hs3])]; exact hA.ms, by rw [hvk _ (by simp [hs3])]; exact hA.cs,
    by rw [hvk _ (by simp [hs3])]; exact hA.lw, ?_, fun t ht => ?_, hws⟩
  · unfold lenAt
    rw [hf.word fun i hi hx => hhd (fa m 104) (by simp [hs3]) (16 + i) (by omega) (by
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)]
    exact hA.lwl
  · rw [← hA.pw t ht]
    unfold word128
    have hw8 : ∀ o, o + 8 ≤ 16 → word d'.dmem (word st.data.dmem (fa m 264) + BitVec.ofNat 64 (16 * t) +
        BitVec.ofNat 64 o) = word st.data.dmem (word st.data.dmem (fa m 264) + BitVec.ofNat 64 (16 * t) +
        BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi hx => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hx
      exact hex _ (by omega) hx
    have h0 := hw8 0 (by decide)
    rw [BitVec.add_zero] at h0
    rw [hw8 8 (by decide), h0]

end

end

end X86.Pilot.ADGrind
