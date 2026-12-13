/-
  Guest.Functions.Exact.FlatShape

  Nodes of flat shape: their callees' predicates weakened, and every node exact when the
  function's computed hints are pinned and its callees' predicates give exactness.
-/

module

public import Guest.CompletenessBounds.FlatShape
public import Guest.Functions.Main.CompleteE
public import Guest.Functions.Terminal.KidsDepBP
public import Guest.Exact.Ok
public import Guest.Exact.Kids

/-!
# Flat shapes, exact

`flatShape_mono`: a node of flat shape for some callees' predicates is one for weaker ones.
`flatShape_every`: a node of flat shape whose function's computed hints are pinned is exact at every
node when its callees' predicates give it. `everyOn_exactOk`: a function exact on every valid tree.
`namedP_every`: the named predicates give what their predicates give.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ}

theorem kidsT_mono' : ∀ (cs : List Call) (Ts Ts' : List (Tree → Prop)) (ks : List Tree),
    List.Forall₂ (fun T T' => ∀ t, T t → T' t) Ts Ts' → KidsT cs Ts ks → KidsT cs Ts' ks
  | _ :: cs, _ :: Ts, _ :: Ts', k :: ks, .cons h hs, ⟨h1, h2⟩ =>
    ⟨fun ht => h k (h1 ht), kidsT_mono' cs Ts Ts' ks hs h2⟩
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, [], _, _ => trivial

theorem flatShape_mono {f : FnId} {Ts Ts' : List (Tree → Prop)} {t : Tree}
    (h : Budget.FlatShape coreProgram f Ts t) (hT : List.Forall₂ (fun T T' => ∀ t, T t → T' t) Ts Ts') :
    Budget.FlatShape coreProgram f Ts' t := by
  obtain ⟨σ, bufs, ks, rfl, hw⟩ := h
  exact ⟨σ, bufs, ks, rfl, fun fn es vs hf hw' => ⟨by rw [← hT.length_eq]; exact (hw fn es vs hf hw').1,
    kidsT_mono' _ _ _ _ hT (hw fn es vs hf hw').2⟩⟩

theorem everyOn_exactOk {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E} (hg : ExactOk f) :
    EveryOn k f Lin args fun rd => ExactAt coreProgram rd :=
  fun _ _ _ _ _ hn hv => every_exact_of_ok hg hv hn

/-- **A node of flat shape whose function's computed hints are pinned is exact** when each of its callees'
predicates gives it. -/
theorem flatShape_every {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true) {Ts : List (Tree → Prop)} {t : Tree}
    {args rets : List E} (h : Budget.FlatShape coreProgram f Ts t) (hv : t.Valid coreProgram rd args rets)
    (hT : ∀ T ∈ Ts, ∀ t, T t → t.Every (ExactAt coreProgram rd)) : t.Every (ExactAt coreProgram rd) := by
  obtain ⟨σ, bufs, ks, rfl, hw⟩ := h
  have hv' := hv
  obtain ⟨fn', hf', -, es, vs, hwk, -, -, hkv⟩ := hv'
  rw [hf] at hf'
  cases hf'
  obtain ⟨hl, hK⟩ := hw fn es vs hf hwk
  exact Tree.every_node.mpr ⟨exactAt_of_body hf hpin hv rd, everyKids_of_kidsT hkv hl hK
    fun _ T hm _ t _ _ hTt => hT T (List.of_mem_zip hm).2 t hTt⟩

theorem namedP_every {Q : Tree → Prop} : ∀ (ns : List FnId) (Bs : List ℕ) (Ps : List (Tree → Prop)),
    (∀ P ∈ Ps, ∀ t, P t → Q t) → ∀ T ∈ namedP fs ns Bs Ps, ∀ t, T t → Q t
  | n :: ns, b :: Bs, P :: Ps, h, T, hT, t, hTt => by
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h P List.mem_cons_self t hTt.2
    · exact namedP_every ns Bs Ps (fun P' hP' => h P' (List.mem_cons_of_mem _ hP')) T hT t hTt
  | [], _, _, _, _, hT, _, _ => by simp [namedP] at hT
  | _ :: _, [], _, _, _, hT, _, _ => by simp [namedP] at hT
  | _ :: _, _ :: _, [], _, _, hT, _, _ => by simp [namedP] at hT

end
end LeanVM.Guest.Functions.VerifySub
