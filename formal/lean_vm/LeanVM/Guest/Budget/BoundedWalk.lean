/-
  LeanVM.Guest.Budget.BoundedWalk

  Placed completeness within a bound of a function with `HeapBuf`s and callees, from a valuation
  its body holds on and the path that valuation walks.
-/

module

public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Memory.Retemp

/-!
# Bounded placed completeness along a path

`completeAtDTB_of_relIn` places a pure function. A function that allocates `HeapBuf`s writes
cells the memory must hold before its tree exists, so its completeness names them: `own fp`, the
cells of its buffers when its frame is at `fp`.

* `WalkAt`: what a returning path at `σ` places with its frame at `fp`: its buffers `sizes` after
  its frame, its frame runs in its frame, its calls the callees `ks` with results `outs`, its
  loads in the caller's region or its own data.
* `WalkAtL`: one iteration of a loop, its buffers from the start `c` of its own words, its calls
  the callees then the tail call.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The events of `fn`'s body at `σ` when it returns, none otherwise. -/
noncomputable def retEvs (fn : Fn) (σ : Val) : List Ev :=
  match walk σ fn.body with
  | .ret es _ => es
  | _ => []

theorem retEvs_of_walk {fn : Fn} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) : retEvs fn σ = es := by
  rw [retEvs, hw]

/-- **A returning path placed at `fp`**: its `HeapBuf`s are `sizes`, at the frame's end; its frame
runs in its frame; its calls are the callees `ks` with results `outs`; its loads read `R` or its
own data. -/
def WalkAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (fp : ℕ) (sizes : List ℕ)
    (R : ℕ → Prop) (ks : List Kid) (outs : List (List E × Layout)) (σ : Val) (es : List Ev) :
    Prop :=
  allocs σ es = sizes ∧
    (allocDsts es).map σ = (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
    (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
    CallsMatch σ (calls es) ks outs ∧
    ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ (R i ∨ ownData cert fp (fp + fs f) f sizes es i)

private theorem callsMatch_length' {σ : Val} : ∀ {cs : List Call} {ks : List Kid}
    {outs : List (List E × Layout)}, CallsMatch σ cs ks outs → cs.length = ks.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, _, _, h⟩ => by simp [callsMatch_length' h]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- **One memory**: the node at `σ`, placed at `fp`, its callees from the frame's end and its
buffers. -/
private theorem relAtInT_walk {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) {κ : ℕ} {Lin L : Layout} {args rets : List E} {D : ℕ → Prop}
    {sizes : List ℕ} {fp : ℕ} {Lb : Layout} (hLb : ∀ i, RegionL Lb i →
      ∃ q ∈ sizes.zip (bases (fp + fs f) sizes), q.2 ≤ i ∧ i < q.2 + q.1)
    {ks : List Kid} {Ts : List (Tree → Prop)} {N : ℕ} {outs : List (List E × Layout)} {Q : Val → Prop}
    (hkl : ks.length ≤ Ts.length)
    (hkr : ∀ k ∈ ks, k.taken = true → ∀ i, RegionL k.Lin i → RegionL Lin i ∨ RegionL Lb i)
    (hK : ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop), CallsMatch σ cs ks outs →
        LowDef κ rd → MemL rd L → MemL rd (Kid.lins ks) → RegionsOk R Dacc ks outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs Ts (fp + fs f + sizes.sum) N
          (fun i => Dacc i ∨ outRegion ks outs i))
    (hD : ∀ i, D i → RegionL Lb i ∨ outRegion ks outs i)
    {rd : Reader} (hlow : LowDef κ rd) (hL : MemL rd L) (hLk : MemL rd (Kid.lins ks)) {σ : Val} {C : CallRel}
    (hp : fn.params.map σ = args) (hh : Stmt.HoldsList C rd σ fn.body False (fun r => r = rets))
    (hwk : ∀ es vs, walk σ fn.body = .ret es vs → WalkAt fs cert f fp sizes (RegionL Lin) ks outs σ es)
    (hQ : Q σ) :
    RelAtInT coreProgram fs cert rd (RegionL Lin) D fp (fs f + sizes.sum + N) f args rets
      (Budget.NodeHonest coreProgram f Q (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) Ts) := by
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  obtain ⟨es, vs, hw⟩ : ∃ es vs, walk σ fn.body = .ret es vs := by
    match walk σ fn.body, hsat with
    | .ret es vs, _ => exact ⟨es, vs, rfl⟩
    | .fall _, h => exact h.2.elim
    | .stuck, h => exact h.elim
  rw [hw] at hsat
  obtain ⟨hal, hbuf, haddr, hcm, hld⟩ := hwk es vs hw
  subst hal
  have hown : ∀ i, RegionL Lb i → ownData cert fp (fp + fs f) f (allocs σ es) es i :=
    fun i hi => Or.inl (hLb i hi)
  have hk := hK rd σ (calls es) (fun i => RegionL Lin i ∨ ownData cert fp (fp + fs f) f (allocs σ es) es i)
    (fun _ => False) hcm hlow hL hLk
    (regionsOk_of fun k hk ht i hi => Or.inl ((hkr k hk ht i hi).imp_right (hown i)))
  obtain ⟨t, ht, ks', rfl, hkT⟩ := relAtInWT_of_walk (P := coreProgram) (R := RegionL Lin) (D := D)
    (Dk := fun i => False ∨ outRegion ks outs i) coreProgram_wf hf (Or.inl hl) hp hw hsat.2
    (fun e he => (hsat.1 e he).1) hbuf haddr Ts hk
    (fun A hA => by
      obtain ⟨i, hi, h | h⟩ := hld A hA
      · exact ⟨i, hi, Or.inr (Or.inl h)⟩
      · exact ⟨i, hi, Or.inl h⟩)
    (fun i hi => (hD i hi).imp (hown i) Or.inr)
  refine ⟨_, ht, σ, ks', rfl, hQ, fun fn' es' vs' hf' hw' => ?_,
    by beta_reduce; rw [retEvs_of_walk hw, callsMatch_length' hcm]; exact hkl,
    by beta_reduce; rw [retEvs_of_walk hw]; exact hkT⟩
  rw [hf] at hf'
  cases hf'
  beta_reduce
  rw [retEvs_of_walk hw]
  rw [hw] at hw'
  cases hw'
  rfl

/-! ## Loops -/

/-- **A returning loop iteration placed at frame `fp`, its own words from `c`**: its `HeapBuf`s are
`sizes` from `c`; its frame runs in its frame; its calls are the callees `ks` with results `outs`,
then the tail call of `f` on `args'`, entered iff `tk`, returning nothing; its loads read `R` or its
own data. -/
def WalkAtL (cert : FnId → V → ℕ) (f : FnId) (fp c : ℕ) (sizes : List ℕ)
    (R : ℕ → Prop) (ks : List Kid) (outs : List (List E × Layout)) (tk : Bool) (args' : List E)
    (σ : Val) (es : List Ev) : Prop :=
  allocs σ es = sizes ∧
    (allocDsts es).map σ = (bases c sizes).map (fun b => ofK (addressOfIndex b)) ∧
    (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
    (∃ cs ct, calls es = cs ++ [ct] ∧ CallsMatch σ cs ks outs ∧ ct.f = f ∧ ct.taken = tk ∧
      ct.args.map σ = args' ∧ ct.rets = []) ∧
    ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ (R i ∨ ownData cert fp c f sizes es i)

/-- **Loop iterations from `i`, `t` of them**, iteration `i` by a tree of `S i` given the rest's
predicate; none past the last. -/
def iterT (S : ℕ → (Tree → Prop) → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _ => fun _ => False
  | t + 1, i => S i (iterT S t (i + 1))

end
end LeanVM.Guest.B1
