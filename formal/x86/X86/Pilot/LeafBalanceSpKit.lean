module

public import X86.Pilot.LeafBalanceSpDefs
public import X86.Pilot.LeafBalanceFree

/-!
# `prove_balance`: the spare buffers' loop, frame steps

`frameStep`: `RC` and the owned blocks through a walk writing frame bytes outside `RC`'s. `fw1_word`, `fw1_ag`: a
frame range missed by a walk's single write range. `skipF`: a turn whose buffer is long enough (the length written
or already right).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHostV] in
/-- Tree `t`'s rows: their length the header's, below `2^59`. -/
theorem rows_len {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st)
    {t : Nat} (ht : t < 3) : (L.rows.getD t []).length = lenAt st.data.dmem (fa m (400 + 48 * t)) ∧
      lenAt st.data.dmem (fa m (400 + 48 * t)) < 2 ^ 59 := by
  obtain ⟨hv, he, -⟩ := hrc.rows t ht
  have h1 := hv.le
  have h2 := hv.capOk
  have he' : vecE st.data.dmem (fa m (400 + 48 * t)) = L.rows.getD t [] := he
  refine ⟨by rw [← he']; simp [vecE, esAt], by omega⟩

omit [XHostV] in
/-- The length a pass needs, at most `2^58 + 127`. -/
theorem spLen_lt {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st)
    {t : Nat} (ht : t < 3) : spLen L t < 2 ^ 58 + 128 := by
  have := spLen_le L t
  have := rows_len hrc ht
  omega

omit [XHostV] [AllocModel] in
theorem t3_cases {t : Nat} (ht : t < 3) : t = 0 ∨ t = 1 ∨ t = 2 := by omega

/-- The frame ranges a turn's steps keep: all but the value cell (160), the closure (672) and tree `t`'s header. -/
def KeepF (m : MachineData) (t : Nat) (d d' : DataMem) : Prop :=
  ∀ o n, o + n ≤ 2368 → (o + n ≤ 160 ∨ (176 ≤ o ∧ o + n ≤ 544 + 24 * t) ∨
    (568 + 24 * t ≤ o ∧ o + n ≤ 672) ∨ 688 ≤ o) → Ag d d' (fa m o) n

omit [XHostV] in
/-- **The loop's words, `eq` and the other trees' buffers** through steps keeping `KeepF`. -/
theorem keepRest {point : List V} {j : Nat} {st st1 : MachineState}
    {t : Nat} (ht : t < 3) (hA : KeepF m t st.data.dmem st1.data.dmem) {Z : List (BitVec 64 × Nat)}
    (hagL : ∀ r ∈ Z, Ag st.data.dmem st1.data.dmem r.1 r.2 ∧
      (r.2 ≠ 0 → live st1.data.dmem r.1 = live st.data.dmem r.1))
    (hws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j))
    (heq : EqAt st.data.dmem m (eqOf point j)) (hZ : eqBlks st.data.dmem m (eqOf point j) ⊆ Z)
    (hsp : ∀ t' < 3, t' ≠ t → VecAt st.data.dmem (fa m (544 + 24 * t')) 16)
    (hspZ : ∀ t' < 3, t' ≠ t → blkR st.data.dmem (fa m (544 + 24 * t')) 16 ∈ Z) :
    WordsAt st1.data.dmem (B m) (spWs st1.data.dmem m point j) ∧ EqAt st1.data.dmem m (eqOf point j) ∧
      eqBlks st1.data.dmem m (eqOf point j) = eqBlks st.data.dmem m (eqOf point j) ∧
      ∀ t' < 3, t' ≠ t → VecAt st1.data.dmem (fa m (544 + 24 * t')) 16 ∧
        lenAt st1.data.dmem (fa m (544 + 24 * t')) = lenAt st.data.dmem (fa m (544 + 24 * t')) ∧
        blkR st1.data.dmem (fa m (544 + 24 * t')) 16 = blkR st.data.dmem (fa m (544 + 24 * t')) 16 := by
  have kw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 160 ∨ (176 ≤ o ∧ o + 8 ≤ 544 + 24 * t) ∨
      (568 + 24 * t ≤ o ∧ o + 8 ≤ 672) ∨ 688 ≤ o) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o h1 h2 => by
      have := (hA o 8 h1 h2).word (o := 0) (by decide)
      rwa [at_fa, Nat.add_zero] at this
  have h384 : ptrAt st1.data.dmem (fa m 376) = ptrAt st.data.dmem (fa m 376) := by
    unfold ptrAt; rw [fa_add]; exact kw 384 (by decide) (by omega)
  have hE : EqAt st1.data.dmem m (eqOf point j) ∧
      eqBlks st1.data.dmem m (eqOf point j) = eqBlks st.data.dmem m (eqOf point j) := by
    revert heq hZ
    cases eqOf point j with
    | none =>
      intro heq _
      exact ⟨show word _ _ = _ from (kw 1816 (by decide) (by omega)).trans heq, rfl⟩
    | some e =>
      intro heq hZ
      obtain ⟨l1, l2, h1, h2, w⟩ := heq
      have m1 : blkR st.data.dmem (fa m 1816) 16 ∈ Z := hZ (by simp [eqBlks])
      have m2 : blkR st.data.dmem (fa m 1840) 16 ∈ Z := hZ (by simp [eqBlks])
      have v1 := vec16_keep l1 (hA _ _ (by decide) (by omega)) (hagL _ m1).1 (hagL _ m1).2
      have v2 := vec16_keep h1 (hA _ _ (by decide) (by omega)) (hagL _ m2).1 (hagL _ m2).2
      exact ⟨⟨v1.1, v1.2.1.trans l2, v2.1, v2.2.1.trans h2, (kw 1864 (by decide) (by omega)).trans w⟩,
        by simp only [eqBlks, v1.2.2.1, v2.2.2.1]⟩
  refine ⟨fun p hp => ?_, hE.1, hE.2, fun t' ht' hne => ?_⟩
  · simp only [spWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (kw 16 (by decide) (by omega)).trans (hws (16, _) (by simp [spWs]))
    · rw [h384]; exact (kw 56 (by decide) (by omega)).trans (hws (56, _) (by simp [spWs]))
    · exact (kw 632 (by decide) (by omega)).trans (hws (632, _) (by simp [spWs]))
    · exact (kw 640 (by decide) (by omega)).trans (hws (640, _) (by simp [spWs]))
  have hh : Ag st.data.dmem st1.data.dmem (fa m (544 + 24 * t')) 24 := hA _ _ (by omega) (by omega)
  have mZ := hspZ t' ht' hne
  have v := vec16_keep (hsp t' ht' hne) hh (hagL _ mZ).1 (hagL _ mZ).2
  refine ⟨v.1, ?_, v.2.2.1⟩
  unfold lenAt
  rw [show fa m (544 + 24 * t') + BitVec.ofNat 64 16 = at' (fa m (544 + 24 * t')) 16 from rfl,
    hh.word (o := 16) (by decide)]

end

end

end X86.Pilot.LeafBalanceRound
