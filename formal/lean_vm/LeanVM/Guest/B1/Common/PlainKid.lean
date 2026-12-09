/-
  LeanVM.Guest.B1.Common.PlainKid

  A completeness lemma of a function making no token access, its trees reading only in its input region or their
  own data.
-/

module

public import LeanVM.Guest.Memory.RetokPlain
public import LeanVM.Guest.Memory.GuestHints
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.B1.Main.NodeHonestAt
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
keeps of its callees' trees. `RelAtInT.plainIn`, `CompleteAtDTB.plainIn`, `CompleteAtDTBR.plainIn`: a completeness
lemma of a function whose trees make no token access gains `t.PlainIn P tk (RegionL Lin)`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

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

/-- **`RelAtInT` by trees reading only in the region or their data**, the function's trees making no token
access. -/
theorem _root_.LeanVM.Guest.Memory.RelAtInT.plainIn {rd : Reader} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId}
    {args rets : List E} {T : Memory.Tree → Prop} (hS : HintsS f)
    (hacc : ∀ t : Memory.Tree, t.name = f → t.Valid coreProgram rd args rets → t.accs coreProgram tk = [])
    (h : RelAtInT coreProgram fs cert rd R D fp n f args rets T) :
    RelAtInT coreProgram fs cert rd R D fp n f args rets (fun t => T t ∧ t.PlainIn coreProgram tk R) :=
  let ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hT⟩ := h
  ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hT, plainIn_of_placed hv hb hp hl (hn ▸ hS) (hacc t hn hv)⟩

/-- **A completeness lemma by trees reading only in the input region or their data**, the function's trees
making no token access. -/
theorem CompleteAtDTB.plainIn {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Memory.Tree → Prop} {B : ℕ} (hS : HintsS f)
    (hacc : ∀ (rd : Reader) (t : Memory.Tree) (rets : List E), t.name = f → t.Valid coreProgram rd args rets →
      t.accs coreProgram tk = [])
    (h : CompleteAtDTB fs cert κ f Lin args Out T B) :
    CompleteAtDTB fs cert κ f Lin args Out (fun t => T t ∧ t.PlainIn coreProgram tk (RegionL Lin)) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => RelAtInT.plainIn hS (fun t => hacc rd t rets) (hr rd hl hm)⟩

/-- **`CompleteAtDTB.plainIn` with a predicate of the memory.** -/
theorem CompleteAtDTBR.plainIn {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Reader → Memory.Tree → Prop} {B : ℕ} (hS : HintsS f)
    (hacc : ∀ (rd : Reader) (t : Memory.Tree) (rets : List E), t.name = f → t.Valid coreProgram rd args rets →
      t.accs coreProgram tk = [])
    (h : CompleteAtDTBR fs cert κ f Lin args Out T B) :
    CompleteAtDTBR fs cert κ f Lin args Out
      (fun rd t => T rd t ∧ t.PlainIn coreProgram tk (RegionL Lin)) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => RelAtInT.plainIn hS (fun t => hacc rd t rets) (hr rd hl hm)⟩

end

end LeanVM.Guest.B1
