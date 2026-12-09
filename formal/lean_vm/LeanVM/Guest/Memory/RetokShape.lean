/-
  LeanVM.Guest.Memory.RetokShape

  An event's reads but as a token load, by kind: a data load's word, a hint's heap words, a run's cells, for every
  event reading no heap bits but by a load.
-/

module

public import LeanVM.Guest.Memory.RetokPlain
public import LeanVM.Guest.Memory.HonestRead

/-!
# Plain reads by kind

`Ev.plainShaped`: `Ev.plainAddrs` of an event reading no heap word but by a load (`Ev.NoRead`: no `log2Ceil` of heap
bits, whose words `Ev.hintAddrs` does not list) is its data load's word, its hint's heap words or the cells of its
`frameAddr` run. So `own_plain_loc` and `plainLoc_of` apply to the trees of a program whose functions pass `calleesR`
(`every_noRead`), as the guest's do (`chkH_calleesR`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- **An event's plain reads by kind**, the event reading no heap bits but by a load. -/
theorem Ev.plainShaped {tkf : V → Bool} {σ : Val} : ∀ e : Ev, e.NoRead → e.PlainShaped tkf σ
  | .atom a, h => by
      intro A hA
      cases a with
      | load d p off =>
          left
          by_cases hd : tkf d = true
          · simp [Ev.plainAddrs, hd] at hA
          · simp only [Ev.plainAddrs, hd, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hA
            simp [Ev.loadAddr?, hA, ldAddr]
      | hint hh =>
          right; left
          cases hh with
          | witness _ d | bits _ _ _ d | bitsExp _ _ d | digitsExp _ _ _ _ _ _ d | windowsExp _ _ _ _ d =>
              cases d <;> simp_all [Ev.plainAddrs, Core.Hint.heapAddrs, Core.Dest.heapAddrs, Ev.hintAddrs,
                hintDest?, destHeap?]
          | log2Ceil b n fl d =>
              cases b with
              | stack _ => simp [Ev.plainAddrs, Core.Hint.heapAddrs, Core.Dest.heapAddrs] at hA
              | heap p off len => simp [Ev.NoRead, atomNoRead, hintNoRead, destNoHeap] at h
          | _ => simp [Ev.plainAddrs, Core.Hint.heapAddrs] at hA
      | frameAddr p run =>
          right; right
          simp only [Ev.plainAddrs, atomEqns, List.mem_map, List.mem_mapIdx] at hA
          obtain ⟨⟨A', w⟩, ⟨k, hk, hkA⟩, rfl⟩ := hA
          cases run with
          | nil => simp at hk
          | cons r rs =>
              simp only [Prod.mk.injEq] at hkA
              exact ⟨p, r, rs, List.mem_singleton_self _, k, by simpa using hk, hkA.1.symm⟩
      | _ => simp [Ev.plainAddrs, atomEqns] at hA
  | .inK _, _ => by intro A hA; simp [Ev.plainAddrs] at hA
  | .call .., _ => by intro A hA; simp [Ev.plainAddrs] at hA
  | .skip .., _ => by intro A hA; simp [Ev.plainAddrs] at hA

/-- **A tree's events by kind**, every node's events reading no heap bits but by a load. -/
theorem every_plainShaped {P : Core.Program} {tk : FnId → V → Bool} {t : Tree}
    (h : t.Every fun f σ => ∀ e ∈ (Tree.node f σ [] []).events P, e.NoRead) :
    t.Every fun f σ => ∀ e ∈ (Tree.node f σ [] []).events P, e.PlainShaped (tk f) σ :=
  h.mono fun _ _ hf e he => Ev.plainShaped e (hf e he)

end
end LeanVM.Guest.Memory
