/-
  LeanVM.Guest.B1.KeccakGkr.FlatGBE

  Flat bodies placed within a bound by trees exact at every node.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.FlatGB
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.Memory.UniformF
public import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.KeccakGkr.FlatGI
import LeanVM.Guest.B1.Tables.FlatAtT
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Data.List.GetD

/-!
# Flat bodies, exact

`exT rd t`: `t` exact at every node on `rd`. `every_node_of_exact`: a node whose path is exact, its callees' trees
of `exT`, is of `exT`, by `exactAt_of_walk` and `everyKids_of_kidsT`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- A tree exact at every node on `rd`. -/
abbrev exT (rd : Reader) (t : Tree) : Prop := t.Every (ExactAt coreProgram rd)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- Calls complete within `bd` by trees of `T` are `KidsDTBR`. -/
theorem kidsDTBR_of (κ : ℕ) (T : Reader → Tree → Prop) (bd : Kid → ℕ) : ∀ ks : List Kid,
    (∀ k ∈ ks, k.taken = true → CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out T (bd k)) →
    KidsDTBR fs cert κ ks (fun rd => ks.map fun _ => T rd) (ks.map bd)
  | [], _ => trivial
  | k :: ks, h => ⟨fun ht => h k List.mem_cons_self ht,
      kidsDTBR_of κ T bd ks fun k' hk' ht => h k' (List.mem_cons_of_mem _ hk') ht⟩

theorem kidsBoundL_map (bd : Kid → ℕ) : ∀ ks : List Kid, kidsBoundL fs ks (ks.map bd) = kidsBound fs bd ks
  | [] => rfl
  | k :: ks => by
    simp only [kidsBoundL, List.map_cons, List.headD_cons, List.tail_cons, kidsBoundL_map bd ks, kidsBound,
      List.sum_cons]

/-- A node whose path is exact, its callees' trees of `exT`, is of `exT`. -/
theorem every_node_of_exact {rd : Reader} {f : FnId} {fn : Fn} {σ : Val} {es : List Ev} {vs : List V}
    {bufs : List ℕ} {ks : List Tree} {Ts : List (Tree → Prop)} {args rets : List E}
    (hf : coreProgram.find? f = some fn) (hw : walk σ fn.body = .ret es vs) (hex : ∀ e ∈ es, e.Exact rd σ)
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) (hl : (calls es).length ≤ Ts.length)
    (hT : ∀ T ∈ Ts, ∀ t, T t → exT rd t) (hK : KidsT (calls es) Ts ks) :
    exT rd (Memory.Tree.node f σ bufs ks) := by
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  exact Tree.every_node.mpr ⟨exactAt_of_walk hf hw hex,
    everyKids_of_kidsT hkv hl hK fun _ T hc _ t _ _ hTt => hT T (List.of_mem_zip hc).2 t hTt⟩

end
end LeanVM.Guest.B1
