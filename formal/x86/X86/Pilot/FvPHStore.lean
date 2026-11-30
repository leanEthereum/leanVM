module

public import X86.Pilot.FvPHNext

/-!
# `leanvm_fv_prove`'s guest: the store's three cases

From the push point (213), by the groups `hs` and the record's pc: `StoreA` (the last group's pc, its vector with
room: the `RHint` stored at its end), `StoreB` (the last group's pc, its vector full: `grow_one` first), `StoreC` (no
group, or another pc: a new group, `malloc` and the groups' `grow_one` if full). `hStore`: `HStore` from them.
-/

namespace X86.Pilot.FvPH

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts

@[expose] public section

section
variable [XHost] [AllocModel] (M : Ms) (k K Kn Kc : Nat)

/-- The last group's vector, `n'` groups before it. -/
def lastV (m : MachineData) (d : DataMem) (n' : Nat) : BitVec 64 :=
  Drop4.vv (Drop4.eAt (ptrAt d (fa m 6384)) n')

/-- **The last group's, with room.** -/
def StoreA : Prop := Step M k K Kn Kc fun m => ∀ j hd ops l hs rest pc h rest2 st n',
  P213 k K m j hd ops l hs rest pc h rest2 st → (hn : hs.length = n' + 1) →
  (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc →
  lenAt st.data.dmem (lastV m st.data.dmem n') < capAt st.data.dmem (lastV m st.data.dmem n') →
  Eventually stepX (A307 k K m j hd) st

/-- **The last group's, full.** -/
def StoreB : Prop := Step M k K Kn Kc fun m => ∀ j hd ops l hs rest pc h rest2 st n',
  P213 k K m j hd ops l hs rest pc h rest2 st → (hn : hs.length = n' + 1) →
  (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc →
  lenAt st.data.dmem (lastV m st.data.dmem n') = capAt st.data.dmem (lastV m st.data.dmem n') →
  Eventually stepX (A307 k K m j hd) st

/-- **A new group.** -/
def StoreC : Prop := Step M k K Kn Kc fun m => ∀ j hd ops l hs rest pc h rest2 st,
  P213 k K m j hd ops l hs rest pc h rest2 st → (∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc) →
  Eventually stepX (A307 k K m j hd) st

variable {M k K Kn Kc}

theorem hStore (ha : StoreA M k K Kn Kc) (hb : StoreB M k K Kn Kc) (hc : StoreC M k K Kn Kc) :
    HStore M k K Kn Kc := by
  intro hp hcl m hpre j hd ops l hs rest pc h rest2 st hP
  by_cases hl : ∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc
  · exact hc hp hcl m hpre j hd ops l hs rest pc h rest2 st hP hl
  · have hne : hs ≠ [] := fun e => hl fun hne => absurd e hne
    obtain ⟨n', hn⟩ : ∃ n', hs.length = n' + 1 := by
      cases hs with
      | nil => exact absurd rfl hne
      | cons a t => exact ⟨t.length, rfl⟩
    have hpc : (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc := by
      refine Classical.byContradiction fun e => hl fun hne' => ?_
      exact e
    have hle := (hP.hl.hints.inner n' (by rw [hn]; exact Nat.lt_succ_self n')).1.le
    rcases Nat.lt_or_ge (lenAt st.data.dmem (lastV m st.data.dmem n'))
      (capAt st.data.dmem (lastV m st.data.dmem n')) with hlt | hge
    · exact ha hp hcl m hpre j hd ops l hs rest pc h rest2 st n' hP hn hpc hlt
    · exact hb hp hcl m hpre j hd ops l hs rest pc h rest2 st n' hP hn hpc (Nat.le_antisymm hle hge)

end

end

end X86.Pilot.FvPH
