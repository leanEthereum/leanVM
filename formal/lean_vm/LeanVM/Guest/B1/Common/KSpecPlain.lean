/-
  LeanVM.Guest.B1.Common.KSpecPlain

  A subtree of functions without `KECCAK` atoms or token values is decorated at every heap.
-/

module

public import LeanVM.Guest.B1.Tables.KeccakT
public import LeanVM.Guest.B1.Common.KSpecLocal
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.CoreIds

/-!
# Plain subtrees

`plainIn L`: no function `i + 1` of `L` has a `KECCAK` atom (`keccakFns`) or a token value (`tokBits`), and each lists
only callees of `L`. A valid tree of a function of such a set, its callees covered (`coverIn`), is decorated by
`KDec.of` at every heap (`Tree.KSpecAll.of_plain`, through `Tree.KSpec.of_none`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- **No function of `L` has a `KECCAK` atom or a token value, each lists only callees of `L`.** -/
noncomputable def plainIn (L : List ℕ) : Bool :=
  L.all fun i => !keccakFns.contains (i + 1) && Nat.beq (tokBits (i + 1)) 0 &&
    (Data.calleesJ i).all (inMask (Count.idxMask L))

/-- **The functions of a plain set within a covered one are call-closed**, each node without token values and
`KNode` with no states. -/
theorem coreProgram_plainIn {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : plainIn L = true) (rd : Reader) :
    coreProgram.EveryIn rd (fun g σ => (∀ v, guestTk g v = false) ∧
      KNode coreProgram guestTk g σ (fun _ => zeroState) []) (InL L) := by
  rintro g ⟨i, hi, hlt, rfl⟩ fn hf
  rw [← coreProgram_getElem_id hlt, coreProgram_find_getElem hlt, Option.some.injEq] at hf
  subst hf
  have h := List.all_eq_true.mp hL i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hk, ht⟩, hcal⟩ := h
  have hk' : i + 1 ∉ keccakFns := fun hm => by rw [List.contains_iff_mem.mpr hm] at hk; cases hk
  refine ⟨fun g hg => ?_, fun σ _ _ _ _ => ⟨fun v => ?_, KNode.of_free hk'⟩⟩
  · have hc := (coverIn_sound hM ((inMask_sound (List.all_eq_true.mp hLM i hi)).1)).2 g
      (by rw [List.getElem?_eq_getElem hlt, Option.get!_some]; exact hg)
    obtain ⟨hk, hkl⟩ := inMask_sound (hcal _ hc.2)
    exact ⟨g - 1, hk, hkl, by omega⟩
  · simp only [guestTk, tkOf, tb, ht, Nat.zero_testBit]

/-- **A valid tree of a function of a plain set is decorated at every heap.** -/
theorem Tree.KSpecAll.of_plain {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : plainIn L = true) {t : Tree} {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : InL L t.name) : t.KSpecAll coreProgram guestTk :=
  fun _ => ⟨KDec.of t, fun _ _ => Tree.KSpec.of_none t hv (every_of_everyIn (coreProgram_plainIn hM hLM hL rd) t hv hn)⟩

end

end LeanVM.Guest.B1
