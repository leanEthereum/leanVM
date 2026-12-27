/-
  LeanVM.Guest.CoreMode.Fam.Nodes

  Facts of the placed call instances, at contexts passed down the tree, as facts of every node at
  its context (`Tree.AllAt`).
-/

module

public import LeanVM.Core.Memory.ModedCompose
public import LeanVM.Guest.CoreMode.Fam.RefAll

/-!
# Every node at its context, from the instances

`allAt_down`: given the contexts `G J` an instance `J` of `S` may have, a relation, such that an
entered callee has its caller's `kid` context at its call (`KidCtx`), a property of every instance
at each of its contexts, and the property at every phantom, a valid tree whose instances are in `S`,
its root's instance at `c`, has the property at every node at its context (`Tree.AllAt kid p c`).
`allAt_honest`: the honest tree of a run, its root's context one `main`'s instance has.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **Contexts passed down a valid tree**: where `c0` is a context of a node `I` of `S` (`G I c0`),
`kid c0 I.t i` is one of its callee `J` at its entered call `i` (`J.t` its `i`-th kid, `J.fp` its
`i`-th callee frame, `J.hdr = H I i`, valid on the call's words). -/
def KidCtx {C : Type} (P : Core.Program) (rd : Reader) (H : Inst → ℕ → E × E) (S : List Inst) (G : Inst → C → Prop)
    (kid : C → Tree → ℕ → C) : Prop :=
  ∀ I ∈ S, ∀ c0, G I c0 → ∀ f σ bufs kids, I.t = .node f σ bufs kids → ∀ fn, P.find? f = some fn → ∀ es vs,
    walk σ fn.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → ∀ (i : ℕ) (c : Call) (J : Inst),
    (calls es)[i]? = some c → c.taken = true → J ∈ S → kids[i]? = some J.t → I.kidFps[i]? = some J.fp →
    J.hdr = H I i → J.t.name = c.f → J.t.Valid P rd (c.args.map σ) (c.rets.map σ) → G J (kid c0 I.t i)

section

variable {P : Core.Program} {rd : Reader} {fs : FnId → ℕ} {lp : FnId → Bool} {H : Inst → ℕ → E × E}
  {C : Type} {kid : C → Tree → ℕ → C} {p : C → Tree → Prop} {S : List Inst} {G : Inst → C → Prop}

mutual
/-- **Every node at its context**: from each instance's property at each of its contexts. -/
theorem allAt_down (hs : KidCtx P rd H S G kid) (hp : ∀ J ∈ S, ∀ c, G J c → p c J.t)
    (hph : ∀ c f σ, p c (.phantom f σ)) :
    ∀ (t : Tree) (q : ℕ × ℕ) (hdr : E × E) (c : C) {args rets : List E}, t.Valid P rd args rets →
      (∀ J ∈ t.insts fs lp H q hdr, J ∈ S) → (∀ J rest, t.insts fs lp H q hdr = J :: rest → G J c) →
      t.AllAt kid p c
  | .node f σ bufs kids, q, hdr, c, args, rets, hv, hS, h0 => by
    rw [insts_node] at hS h0
    set ps := kidPos fs lp q f bufs (kids.map (Tree.sz fs lp)) with hps
    set I : Inst := ⟨.node f σ bufs kids, q.1, q.2, hdr, ps.map Prod.fst, bases q.2 bufs⟩ with hI
    have hGI : G I c := h0 _ _ rfl
    have hIS : I ∈ S := hS I List.mem_cons_self
    have hv' := hv
    obtain ⟨fn, hf, -, es, vs, hw, -, hh, hk⟩ := hv'
    refine ⟨hp I hIS c hGI, ?_⟩
    refine allKids_down hs hp hph I σ kids (calls es) 0 ps (by rw [hps, length_kidPos_kids]) hk
      (fun J' hJ' ↦ hS J' (List.mem_cons_of_mem _ hJ')) (fun i k q' c' hk' hq hc htk J0 rest hJ0 ↦ ?_)
    obtain ⟨J1, rest1, he, ht, hfp, -, hh0⟩ := head_insts (fs := fs) (lp := lp) (H := H) k q' (H I (0 + i))
    rw [he] at hJ0
    obtain ⟨rfl, -⟩ := List.cons.inj hJ0
    have hmem : J1 ∈ S := hS J1 (List.mem_cons_of_mem _
      (insts_sub_instsKids I kids ps 0 i hk' hq J1 (by rw [he]; exact List.mem_cons_self)))
    obtain ⟨hnm, hval, -⟩ := kidsValid_at hk hc hk'
    rw [Nat.zero_add]
    exact hs I hIS c hGI f σ bufs kids rfl fn hf es vs hw hh i c' J1 hc htk hmem
      (by rw [ht]; exact hk') (by simp only [hI, List.getElem?_map, hq, hfp]; rfl)
      (by rw [hh0, Nat.zero_add]) (by rw [ht]; exact hnm) (by rw [ht]; exact hval htk)
  | .phantom .., _, _, _, _, _, hv, _, _ => hv.elim

/-- `allAt_down` for the callees of `I` from its `j`-th, callee `i` at the context `k (j + i)`. -/
theorem allKids_down (hs : KidCtx P rd H S G kid) (hp : ∀ J ∈ S, ∀ c, G J c → p c J.t)
    (hph : ∀ c f σ, p c (.phantom f σ)) (I : Inst) (σ : Val) :
    ∀ (ks : List Tree) (cs : List Call) (j : ℕ) (ps : List (ℕ × ℕ)) {k : ℕ → C}, ps.length = ks.length →
      Tree.KidsValid P rd σ cs ks → (∀ J ∈ Tree.instsKids fs lp H I j ps ks, J ∈ S) →
      (∀ (i : ℕ) (t : Tree) (q : ℕ × ℕ) (c : Call), ks[i]? = some t → ps[i]? = some q → cs[i]? = some c →
        c.taken = true → ∀ J rest, t.insts fs lp H q (H I (j + i)) = J :: rest → G J (k (j + i))) →
      Tree.AllKidsAt kid p k j ks
  | [], _, _, _, _, _, _, _, _ => by simp [Tree.AllKidsAt]
  | _ :: _, _, _, [], _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _ :: _, _, _, hk, _, _ => hk.elim
  | t :: ks, c :: cs, j, q :: ps, k, hl, hk, hS, h0 => by
    rw [instsKids_cons] at hS
    simp only [Tree.AllKidsAt]
    have hk0 := kidsValid_at (P := P) (rd := rd) hk (i := 0) rfl rfl
    refine ⟨?_, allKids_down hs hp hph I σ ks cs (j + 1) ps (by simpa using hl) hk.2.2
      (fun J' h ↦ hS J' (List.mem_append_right _ h))
      (fun i t' q' c' h1 h2 h3 htk J' rest h ↦ by
        rw [show j + 1 + i = j + (i + 1) by omega] at h ⊢
        exact h0 (i + 1) t' q' c' (by simpa using h1) (by simpa using h2) (by simpa using h3) htk J' rest h)⟩
    cases ht : c.taken
    · obtain ⟨f', σ', rfl⟩ := hk0.2.2 ht
      exact hph _ _ _
    · exact allAt_down hs hp hph t q (H I j) (k j) (hk0.2.1 ht) (fun J' h ↦ hS J' (List.mem_append_left _ h))
        fun J rest h ↦ by
          have := h0 0 t q c rfl rfl rfl ht J rest (by rw [Nat.add_zero]; exact h)
          rwa [Nat.add_zero] at this
end

end

end

end LeanVM.Guest.Res

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

public section

/-- **Every node of the honest tree at its context**: each honest instance's property at each of its contexts,
the contexts passed down the calls (`Res.KidCtx`), `main`'s instance at `c0`. -/
theorem allAt_honest {r : PRef} (hr : r.Ok) {C : Type} {kid : C → Tree → ℕ → C} {p : C → Tree → Prop}
    {G : Inst → C → Prop} {c0 : C}
    (hs : Res.KidCtx coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T) G kid)
    (hp : ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ c, G J c → p c J.t)
    (hph : ∀ c f σ, p c (.phantom f σ))
    (hroot : ∀ J, (∀ f σ bufs kids, J.t = .node f σ bufs kids → f = fn_idx% «main») → G J c0) :
    r.T.AllAt kid p c0 :=
  Res.allAt_down hs hp hph r.T _ r.hdr c0 hr.valid (fun _ h ↦ h) fun J _ he ↦
    hroot J fun _ _ _ _ hJt ↦ root_main hr he hJt

end

end LeanVM.Guest.EndExec
