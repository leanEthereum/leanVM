/-
  LeanVM.Guest.B1.Common.TokCoverPlain

  A subtree of functions whose bodies load no token is covered (`Tree.TokCover`): no node owns a token cell.
-/

module

public import LeanVM.Guest.B1.Tables.KeccakT
public import LeanVM.Guest.B1.Common.PathKeccak
public import LeanVM.Guest.Memory.RetokScope
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.CoreIds

/-!
# Subtrees without token loads

`noLoadIn L`: no function `i + 1` of `L` has a `load` whose destination is a token value (`guestTk`), and each lists
only callees of `L`. A valid tree of a function of such a set, its callees covered (`coverIn`), is covered:
every node takes the branch of `Tree.TokCover` without own token loads (`Tree.TokCover.of_noLoad`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- An atom that loads no token. -/
def noTokLoadB (tkf : V → Bool) : Atom → Bool
  | .load d _ _ => !tkf d
  | _ => true

theorem noTokLoad_of_B {tkf : V → Bool} : ∀ (e : Ev), (∀ a, e = .atom a → noTokLoadB tkf a = true) → NoTokLoad tkf e
  | .atom (.load d _ _), h => by simpa [NoTokLoad, noTokLoadB] using h _ rfl
  | .atom (.const ..), _ | .atom (.add ..), _ | .atom (.mul ..), _ | .atom (.copy ..), _ | .atom (.assertEq ..), _
  | .atom (.assertNe ..), _ | .atom (.rangeCheck ..), _ | .atom (.assertInK ..), _ | .atom (.frameAddr ..), _
  | .atom (.hint _), _ | .atom (.touch ..), _ | .atom (.keccak ..), _ => trivial
  | .inK _, _ | .call .., _ | .skip .., _ => trivial

/-- **No function of `L` loads a token, each lists only callees of `L`.** -/
noncomputable def noLoadIn (L : List ℕ) : Bool :=
  L.all fun i => Stmt.atomsAll (noTokLoadB (guestTk (i + 1))) ((coreProgram[i]?).getD default).body &&
    (Data.calleesJ i).all (inMask (Count.idxMask L))

/-- A node's own events load no token. -/
abbrev OwnNoLoad (tk : FnId → V → Bool) (f : FnId) (σ : Val) : Prop :=
  ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, NoTokLoad (tk f) e

/-- **The functions of a load-free set within a covered one are call-closed, their nodes loading no token.** -/
theorem coreProgram_noLoadIn {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : noLoadIn L = true) (rd : Reader) : coreProgram.EveryIn rd (OwnNoLoad guestTk) (InL L) := by
  rintro g ⟨i, hi, hlt, rfl⟩ fn hf
  have hf' := hf
  rw [← coreProgram_getElem_id hlt, coreProgram_find_getElem hlt, Option.some.injEq] at hf'
  subst hf'
  have h := List.all_eq_true.mp hL i hi
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hb, hcal⟩ := h
  rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hb
  refine ⟨fun g hg => ?_, fun σ es vs hw _ e he => ?_⟩
  · have hc := (coverIn_sound hM ((inMask_sound (List.all_eq_true.mp hLM i hi)).1)).2 g
      (by rw [List.getElem?_eq_getElem hlt, Option.get!_some]; exact hg)
    obtain ⟨hk, hkl⟩ := inMask_sound (hcal _ hc.2)
    exact ⟨g - 1, hk, hkl, by omega⟩
  · rw [events_node hf hw] at he
    refine noTokLoad_of_B e fun a ha => ?_
    subst ha
    exact walk_atomsAll hb a (by rw [hw]; exact he)

theorem everyKids_mem {Q : FnId → Val → Prop} : ∀ {ks : List Memory.Tree}, Memory.Tree.EveryKids Q ks →
    ∀ k ∈ ks, k.Every Q
  | [], _, _, h => (List.not_mem_nil h).elim
  | k :: ks, h, k', hm => by
    rw [Memory.Tree.EveryKids] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact everyKids_mem h.2 k' hm

/-- **A tree each of whose nodes loads no token is covered.** -/
theorem tokCover_of_every : ∀ t : Memory.Tree, t.Every (OwnNoLoad guestTk) → t.TokCover coreProgram guestTk := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro h
    rw [Tree.every_node] at h
    refine tokCover_node.mpr (Or.inr ⟨h.1, tokCoverKids_iff.mpr fun k hk => ih k hk ?_⟩)
    exact everyKids_mem h.2 k hk
  · intro _
    rw [Tree.TokCover]
    trivial

/-- **A valid tree of a function of a load-free set is covered.** -/
theorem Tree.TokCover.of_noLoad {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : noLoadIn L = true) {t : Memory.Tree} {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : InL L t.name) : t.TokCover coreProgram guestTk :=
  tokCover_of_every t (every_of_everyIn (coreProgram_noLoadIn hM hLM hL rd) t hv hn)

end

end LeanVM.Guest.B1
