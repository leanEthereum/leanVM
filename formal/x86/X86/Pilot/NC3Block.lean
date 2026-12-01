module

public import X86.Pilot.NC3Zero
public import X86.Pilot.Block

/-!
# `product::polynomial`'s pool task (`New_call_3`): the item's block

Back from `memset` (52): `block(i, n_tasks, blocks)` (`mstep`, to 58); back from `block`: the first task's head (67)
or the fold's end for an empty block (385) (`bstep`). A read-only word through the item (`rdI`), the sums through
writes missing them (`sums_keep`).
-/

namespace X86.Pilot.NC3Block

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero

@[expose] public section

variable [AllocModel] [XHostV]

/-- **A read-only word**: a range data memory at the entry, apart from the stack, the slots and the registry, keeps
its words through the item. -/
theorem rdI {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hI : It c m i d0 st) {a : BitVec 64} {n : Nat} (hmA : Mapped m.dmem a n) (hna : NoWrap a n)
    (hk : Apart a n (T0 m) (KN + 8)) (ho : Apart a n (outS m) (oN m)) (hg : Apart base size a n) {o : Nat}
    (hon : o + 8 ≤ n) : word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have o0 := hpre.oNw
  have bw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at o0 hna bw
  unfold Apart KN at hk
  unfold Apart at ho hg
  unfold oN at ho o0
  have hle : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by have := hI.lt; omega)
  have ha : ∀ j < 8, (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = a.toNat + o + j := fun j hj => by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hsome : ∀ j < 8, (m.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome := fun j hj => by
    rw [← add_ofNat_add]; exact hmA (o + j) (by omega)
  rw [show word st.data.dmem (a + BitVec.ofNat 64 o) = word d0 (a + BitVec.ofNat 64 o) from
    hI.fr.word fun j hj h => ?_]
  · refine hI.dn.frame.word fun j hj h => ?_
    rcases h with h | h | h | h
    · rw [inRange_iff (by omega), ha j hj] at h; omega
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha j hj] at h; unfold KN at h; omega
    · rw [inRange_iff bw, ha j hj] at h; omega
    · have := hsome j hj; rw [h] at this; exact absurd this (by decide)
  · rcases h with h | h | h
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha j hj] at h; unfold KN at h; omega
    · rw [inRange_iff bw, ha j hj] at h; omega
    · have := hI.k0 _ (hsome j hj); rw [h] at this; exact absurd this (by decide)

omit [XHostV] in
/-- **The sums**, through writes in data memory of the item's head. -/
theorem sums_keep {c : Cf} {m : MachineData} {i n : Nat} {d0 d d' : DataMem} {sp : BitVec 64}
    (hS : Sums c m i n d0 d sp) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → d0.get? p ≠ none)
    (hk : Kept d d') : Sums c m i n d0 d' sp :=
  ⟨nb_kept hS.nb hk, hS.al, fun w hw => (hf.word fun j hj h => hX _ h (by
    rw [← add_ofNat_add]; exact hS.nb.fresh (8 * w + j) (by omega))).trans (hS.acc w hw)⟩

end

end X86.Pilot.NC3Block
