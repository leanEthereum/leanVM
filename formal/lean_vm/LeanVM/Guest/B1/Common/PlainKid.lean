/-
  LeanVM.Guest.B1.Common.PlainKid

  Trees making no token access read only in their region or their own data.
-/

module

public import LeanVM.Guest.Memory.RetokPlain
public import LeanVM.Guest.Memory.GuestHints
public import LeanVM.Guest.Memory.PlacedIn
public import LeanVM.Guest.Memory.RetokShape
import LeanVM.Guest.Memory.HonestRead
public import LeanVM.Guest.B1.KeccakGkr.Reout

/-!
# Plain reads of a subtree without token accesses

`PlainShapedAll tk`: every valid tree's events read the memory, but by token loads, only at a data load's word, a
hint's heap word or a cell of its run (`Ev.PlainShaped`); `plainShapedAll`: the guest's do.

`plainIn_of_placed`: a placed tree loading from `R` and making no token access reads only in `R` or its data
(`Tree.PlainIn`); so does a tree placed somewhere loading from `R` (`Tree.PlacedIn.plainIn`), the predicate a caller
keeps of its callees' trees; `Tree.PlacedIn.readsIn`: one of functions placing nothing reads only in `R`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **Every valid tree's plain reads by kind**: a data load's word, a hint's heap word or a cell of a run. -/
def PlainShapedAll (tk : FnId → V → Bool) : Prop :=
  ∀ (rd : Reader) (t : Memory.Tree) (args rets : List E), t.Valid coreProgram rd args rets →
    t.Every fun f σ => ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram, e.PlainShaped (tk f) σ

/-- **The guest's trees read by kind**: no function reads heap bits but by a load (`chkH_calleesR`). -/
theorem plainShapedAll (tk : FnId → V → Bool) : PlainShapedAll tk := fun _ _ _ _ hv =>
  every_plainShaped (every_noRead (fun _ _ hf => ⟨_, chkH_calleesR (chkH_find hf).2⟩) hv)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {tk : FnId → V → Bool}

/-- **A placed tree loading from `R`, making no token access, reads only in `R` or its own data.** -/
theorem plainIn_of_placed {rd : Reader} {t : Memory.Tree} {args rets : List E}
    {R : ℕ → Prop} {p : ℕ × ℕ} (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram)
    (hp : t.Placed coreProgram fs cert p) (hl : t.LoadsIn coreProgram fs cert R p) (hS : HintsS t.name)
    (hacc : t.accs coreProgram tk = []) : t.PlainIn coreProgram tk R :=
  plainIn_of_nil hp hacc (plainLoc_of t R p hp hl
    (hintsIn_of_hintsQ t R R p hl (fun _ h => Or.inr h)
      (hintsQ_of_closed coreProgram_hintsClosed R t p hv hb hp hS))
    (plainShapedAll tk rd t args rets hv))

/-- **A tree placed somewhere loading from `R`, making no token access, reads only in `R` or its own data.** -/
theorem _root_.LeanVM.Guest.Memory.Tree.PlacedIn.plainIn {t : Memory.Tree} {R : ℕ → Prop}
    (h : t.PlacedIn coreProgram fs cert R) (hS : HintsS t.name) (hacc : t.accs coreProgram tk = []) :
    t.PlainIn coreProgram tk R :=
  let ⟨_, _, _, _, _, hv, hb, hp, hl⟩ := h
  plainIn_of_placed hv hb hp hl hS hacc

/-- **A tree placed loading from `R`, re-chosen**, is placed loading from `R`. -/
theorem _root_.LeanVM.Guest.Memory.Tree.PlacedIn.reout {U : FnId → List V} {ν : FnId → Val → V → E}
    (hU : ∀ g fn, coreProgram.find? g = some fn → outOnly (U g) fn = true) {t : Memory.Tree} {R : ℕ → Prop}
    (h : t.PlacedIn coreProgram fs cert R) : (t.reout U ν).PlacedIn coreProgram fs cert R :=
  let ⟨p, rd, args, rets, hf, hv, hb, hp, hl⟩ := h
  ⟨p, rd, args, rets, hf, valid_reout hU hf t hv, bufsOk_reout hU t hb, placed_reout hU t p hp,
    loadsIn_reout hU t R p hl⟩

/-- **A tree whose every node reads only in `Q` reads only in `Q`.** -/
theorem readsIn_of_every {Q : ℕ → Prop} :
    ∀ t : Memory.Tree, t.Every (fun f σ => ∀ e ∈ (Memory.Tree.node f σ [] []).events coreProgram,
      ∀ A ∈ e.plainAddrs (tk f) σ, ∃ i, A = addressOfIndex i ∧ Q i) →
      ∀ A ∈ t.plainAddrs coreProgram tk, ∃ i, A = addressOfIndex i ∧ Q i := by
  refine Memory.Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro h A hA
    rw [Memory.Tree.every_node] at h
    rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk, hAk⟩
    · exact h.1 e he A hAe
    · exact ih k hk (Memory.Tree.everyKids_mem h.2 k hk) A hAk
  · intro _ A hA
    rw [plainAddrs_phantom] at hA
    exact (List.not_mem_nil hA).elim

/-- **A placed tree of functions placing nothing, making no token access, reads only in its region**: it has no
data. -/
theorem _root_.LeanVM.Guest.Memory.Tree.PlacedIn.readsIn {S : List FnId} (hS : coreProgram.PureIn S) {t : Memory.Tree}
    {R : ℕ → Prop} (h : t.PlacedIn coreProgram fs cert R) (hn : t.name ∈ S) (hH : HintsS t.name) :
    ∀ A ∈ t.plainAddrs coreProgram tk, ∃ i, A = addressOfIndex i ∧ R i := by
  obtain ⟨p, rd, args, rets, -, hv, hb, hp, hl⟩ := h
  intro A hA
  obtain ⟨i, rfl, hi | hi⟩ := plainLoc_of t R p hp hl
    (hintsIn_of_hintsQ t R R p hl (fun _ h => Or.inr h)
      (hintsQ_of_closed coreProgram_hintsClosed R t p hv hb hp hH)) (plainShapedAll tk rd t args rets hv) A hA
  · exact (not_data_of_pure hS t hv hb hn p i hi).elim
  · exact ⟨i, rfl, hi⟩

end

end LeanVM.Guest.B1
