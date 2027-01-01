/-
  LeanVM.Guest.Exact.State

  Functions exact on every valid tree whose arguments satisfy a condition (`ExactWhen`), above all that a state they
  continue from memory was written as one (`State8`).
-/

module

public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.B1.Digest.Steps
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.CoreIds
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Digest.Chain

/-!
# Exact on a state from memory

`ExactFreeG` speaks of a function's paths on any memory. A function that continues a sponge's state from memory and
splits the cell its first two blocks share reads the low half as `state[8] + lo`: the `KECCAK` holds that sum to `8`
bytes, so `lo` is the cell's low half only when `state[8]` holds `8` bytes too, which its writer's `KECCAK` ensures.

* `State8 rd p`: word `8` of the state at `p` holds `8` bytes, if the memory has one there. Whoever writes a state shows
  it (`State8.of_load`), whoever loads the word uses it: the memory holds one word a cell.
* `ExactWhen f A`: **every valid tree of `f` whose arguments satisfy `A` is exact**, honest or not. A function exact for
  free is so whatever `A` (`exactWhen_of_free`); `exactWhen_node` gives it of a function from its paths, its self-calls
  and its callees, whose trees' validity it may use.
* `exactWhen_leaf`: of a function with no callee whose path is pinned but for the state's word `8`, loaded from one of
  its arguments (`stateLeafOk`, decided by the kernel).
* `exactWhen_leaves`: `exactWhen_leaf` for a function's specializations, one after another.
* `stateLoopOk`: a loop whose iteration `x` continues the state at `S·x^K` and writes the next one at `S·(x·g)^K`:
  `exactWhen_loop`, and `State8` at the state it leaves, `S·N^K` (`loop_state`).
* `stateChainOk`: a function that writes thirteen zeros at `S`, runs two loops over states from there, and ends with a
  function that continues the state they leave: `exactWhen_chain`.
* `exactWhen_pass`: a function that passes its first argument, a state, to exact ones.
* `exactWhen_calls`: a function whose callees are exact whatever their arguments.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak (WordHolds wordHolds_zero)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (loadHolds_mul_gen_pow word_zero word_one)
open LeanVM.Guest.B1.Digest

@[expose] public section

/-- **Word `8` of the state at `p` holds `8` bytes**, if the memory has a word there. -/
def State8 (rd : Reader) (p : E) : Prop := ∀ v, LoadHolds rd p 8 v → WordHolds 8 v

/-- A state whose word `8` is known. -/
theorem State8.of_load {rd : Reader} {p v : E} (h : LoadHolds rd p 8 v) (hv : WordHolds 8 v) : State8 rd p := by
  intro w hw
  rwa [Option.some.inj (hw.2.symm.trans h.2)]

/-- **Every valid tree of `f` whose arguments satisfy `A` is exact.** -/
def ExactWhen (f : FnId) (A : Reader → List E → Prop) : Prop :=
  ∀ (rd : Reader) (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets → t.name = f → A rd args →
    t.Every (ExactAt coreProgram rd)

/-- A function exact for free is exact where any condition holds. -/
theorem exactWhen_of_free {f : FnId} {A : Reader → List E → Prop} (h : ExactFreeG f) : ExactWhen f A :=
  fun rd _ _ _ hv hn _ ↦ every_exact_of_free h hv hn rd

/-- **A callee of `f` is exact at its arguments**: `f` itself where `A` holds, or a function exact where `A'` holds. -/
def CalleeExact (f : FnId) (A : Reader → List E → Prop) (rd : Reader) (σ : Val) (c : Call) : Prop :=
  (c.f = f ∧ A rd (c.args.map σ)) ∨ ∃ A', ExactWhen c.f A' ∧ A' rd (c.args.map σ)

section
variable {f : FnId} {fn : Fn} {A : Reader → List E → Prop} {rd : Reader}

mutual
/-- A valid tree of `f` is exact, its paths and callees being so (`exactWhen_node`). -/
theorem every_of_node (hf : coreProgram.find? f = some fn)
    (h : ∀ σ es vs kids, walk σ fn.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) →
      Tree.KidsValid coreProgram rd σ (calls es) kids → A rd (fn.params.map σ) →
      (∀ e ∈ es, e.Exact rd σ) ∧ ∀ c ∈ calls es, c.taken = true → CalleeExact f A rd σ c) :
    ∀ (t : Tree) {args rets : List E}, t.Valid coreProgram rd args rets → t.name = f → A rd args →
      t.Every (ExactAt coreProgram rd)
  | .node g σ _ kids, _, _, ⟨fn', hf', hp, es, vs, hw, _, hes, hk⟩, hn, hA => by
    have hg : g = f := hn
    rw [hg, hf] at hf'
    obtain rfl := Option.some.inj hf'
    obtain ⟨he, hc⟩ := h σ es vs kids hw hes hk (hp ▸ hA)
    rw [Tree.every_node, hg]
    exact ⟨exactAt_of_walk hf hw he, everyKids_of_node hf h kids σ (calls es) hk hc⟩
  | .phantom .., _, _, h, _, _ => h.elim

/-- `every_of_node` for the callees. -/
theorem everyKids_of_node (hf : coreProgram.find? f = some fn)
    (h : ∀ σ es vs kids, walk σ fn.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) →
      Tree.KidsValid coreProgram rd σ (calls es) kids → A rd (fn.params.map σ) →
      (∀ e ∈ es, e.Exact rd σ) ∧ ∀ c ∈ calls es, c.taken = true → CalleeExact f A rd σ c) :
    ∀ (ks : List Tree) (σ : Val) (cs : List Call), Tree.KidsValid coreProgram rd σ cs ks →
      (∀ c ∈ cs, c.taken = true → CalleeExact f A rd σ c) → Tree.EveryKids (ExactAt coreProgram rd) ks
  | [], _, _, _, _ => by rw [Tree.EveryKids]; trivial
  | k :: ks, σ, c :: cs, ⟨hn, hc, hks⟩, hS => by
    rw [Tree.EveryKids]
    refine ⟨?_, everyKids_of_node hf h ks σ cs hks fun c' h' => hS c' (List.mem_cons_of_mem _ h')⟩
    by_cases ht : c.taken = true
    · rw [ite_eq_left ht] at hc
      rcases hS c List.mem_cons_self ht with ⟨e, hA⟩ | ⟨A', hE, hA⟩
      · exact every_of_node hf h k hc (hn.trans e) hA
      · exact hE rd k _ _ hc hn hA
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
      exact Tree.every_phantom
  | _ :: _, _, [], h, _ => h.elim
end

mutual
/-- **What a function's valid trees satisfy of their arguments**, its self-calls' given. -/
theorem valid_induct {C : List E → Prop} (hf : coreProgram.find? f = some fn)
    (h : ∀ σ es vs, walk σ fn.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) →
      (∀ c ∈ calls es, c.taken = true → c.f = f → C (c.args.map σ)) → C (fn.params.map σ)) :
    ∀ (t : Tree) {args rets : List E}, t.Valid coreProgram rd args rets → t.name = f → C args
  | .node g σ _ kids, _, _, ⟨fn', hf', hp, es, vs, hw, _, hes, hk⟩, hn => by
    have hg : g = f := hn
    rw [hg, hf] at hf'
    obtain rfl := Option.some.inj hf'
    exact hp ▸ h σ es vs hw hes (kids_induct hf h kids σ (calls es) hk)
  | .phantom .., _, _, h, _ => h.elim

/-- `valid_induct` for the callees. -/
theorem kids_induct {C : List E → Prop} (hf : coreProgram.find? f = some fn)
    (h : ∀ σ es vs, walk σ fn.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) →
      (∀ c ∈ calls es, c.taken = true → c.f = f → C (c.args.map σ)) → C (fn.params.map σ)) :
    ∀ (ks : List Tree) (σ : Val) (cs : List Call), Tree.KidsValid coreProgram rd σ cs ks →
      ∀ c ∈ cs, c.taken = true → c.f = f → C (c.args.map σ)
  | [], _, [], _, _, hc, _, _ => (List.not_mem_nil hc).elim
  | k :: ks, σ, c :: cs, ⟨hn, hk, hks⟩, c', hc', ht, he => by
    rcases List.mem_cons.mp hc' with e | hc'
    · rw [e] at ht he ⊢
      rw [ite_eq_left ht] at hk
      exact valid_induct hf h k hk (hn.trans he)
    · exact kids_induct hf h ks σ cs hks c' hc' ht he
  | [], _, _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, _, [], h, _, _, _, _ => h.elim
end

end

/-- **A function is exact where `A` holds** if, on each of its paths that holds there, the events are exact and each
callee entered is exact at its arguments, the function itself where `A` holds again. -/
theorem exactWhen_node {f : FnId} {fn : Fn} {A : Reader → List E → Prop} (hf : coreProgram.find? f = some fn)
    (h : ∀ rd σ es vs kids, walk σ fn.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) →
      Tree.KidsValid coreProgram rd σ (calls es) kids → A rd (fn.params.map σ) →
      (∀ e ∈ es, e.Exact rd σ) ∧ ∀ c ∈ calls es, c.taken = true → CalleeExact f A rd σ c) : ExactWhen f A :=
  fun rd t _ _ hv hn hA ↦ every_of_node hf (h rd) t hv hn hA

/-! ## A function that continues a state and calls nothing -/

/-- The words loaded from offset `8` of the pointer `p` by the atoms `as`. -/
def loads8 (as : List Atom) (p : V) : List V := as.filterMap fun a ↦ match a with
  | .load d q off => if q = p ∧ off = 8 then some d else none
  | _ => none

/-- The words loaded from offset `8` of a state's pointer hold `8` bytes. -/
theorem loads8_holds {rd : Reader} {σ : Val} {as : List Atom} {p : V} (hh : ∀ a ∈ as, a.Holds rd σ)
    (h8 : State8 rd (σ p)) : ∀ v ∈ loads8 as p, WordHolds 8 (σ v) := by
  intro v hv
  obtain ⟨a, ha, hs⟩ := List.mem_filterMap.mp hv
  cases a with
  | load d q off =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact h8 _ (hh _ ha)
  | _ => simp at hs

/-- **Function `j` calls nothing and its computed hints are pinned**, the word `8` of the state at its parameter `i`
holding `8` bytes. -/
noncomputable def stateLeafOk (i j : ℕ) : Bool := match coreProgram[j]? with
  | none => false
  | some fn => (Stmt.blockCallees fn.body).isEmpty && decide (i < fn.params.length) &&
      Stmt.blockPinOk isComputed (pinsWith (loads8 (Stmt.runAtoms fn.body) (fn.params.getD i default))) [] fn.body

/-- `State8` at the argument `i`. -/
def StateArg (i : ℕ) (rd : Reader) (args : List E) : Prop := State8 rd (args.getD i 0)

/-- **A function passing `stateLeafOk i` is exact** where the state at its argument `i` has a word `8` of `8` bytes. -/
theorem exactWhen_leaf {f : FnId} {i j : ℕ} (hn : (coreProgram[j]?).map Fn.id = some f) (h : stateLeafOk i j = true) :
    ExactWhen f (StateArg i) := by
  obtain ⟨fn, hget, rfl⟩ := Option.map_eq_some_iff.mp hn
  rw [stateLeafOk, hget] at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hi⟩, hpin⟩ := h
  refine exactWhen_node (coreProgram_find?_at hget) fun rd σ es vs kids hw hes _ hA ↦
    ⟨exact_of_pinsWith hpin hw hes (loads8_holds (rd := rd) (fun a ha ↦ ?_) ?_) rd, fun c hc' _ ↦ ?_⟩
  · exact hes (.atom a) (by simpa [hw, Out.evs] using runAtoms_mem (σ := σ) fn.body (by rw [hw]; simp) a ha)
  · simpa [StateArg, List.getD_eq_getElem?_getD, hi] using hA
  · have := walk_callees (σ := σ) fn.body (by rw [hw]; exact hc')
    rw [hc] at this
    exact (List.not_mem_nil this).elim

/-- `exactWhen_leaf` for the `n` functions from the `j`-th. -/
theorem exactWhen_leaves {i j n : ℕ} (h : (List.range n).all (fun k ↦ stateLeafOk i (j + k)) = true) :
    ∀ g ∈ (List.range n).map (j + · + 1), ExactWhen g (StateArg i) := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
  have hk' := List.all_eq_true.mp h k hk
  have hlt : j + k < coreProgram.length := by
    by_contra hl
    rw [stateLeafOk, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at hk'
    exact Bool.false_ne_true hk'
  exact exactWhen_leaf (by rw [List.getElem?_eq_getElem hlt, Option.map_some, coreProgram_getElem_id hlt]) hk'

/-! ## A loop over states -/

/-- The pointer at whose offset `K + 8` an atom stores a word of `8` bytes that a `KECCAK` writes. -/
def stateOut (as : List Atom) (K : ℕ) : Option V := as.findSome? fun a ↦ match a with
  | .load o q off => if off = K + 8 ∧ as.any (outHalf o) = true then some q else none
  | _ => none

/-- **A loop over states**: `mul_range`'s helper (`loopShape`) of function `j`, at its counter `x` reading and writing
through the pointer `p = S·x^K`, `S` its parameter `s`: it stores the next state's word `8`, of `8` bytes, at
`p·g^(K + 8)`, and its computed hints are pinned when the word `8` at `p` holds `8` bytes. -/
noncomputable def stateLoopOk (s K j : ℕ) : Bool := match coreProgram[j]? with
  | none => false
  | some fn => match stateOut (loopAtoms fn) K with
    | none => false
    | some p => B1.Digest.loopShape fn fn.id && decide (1 < s ∧ s < fn.params.length) &&
        monoIs (loopAtoms fn) p (V.n s) (V.n 0) K && match loads8 (loopAtoms fn) p with
          | [v] => Stmt.blockPinOk isComputed (pinsWith [v]) [] fn.body
          | _ => false

/-- What `stateLoopOk` checks, the pointer `p` named. -/
theorem stateLoopOk_spec {s K j : ℕ} {fn : Fn} (hget : coreProgram[j]? = some fn) (h : stateLoopOk s K j = true) :
    ∃ p, stateOut (loopAtoms fn) K = some p ∧ B1.Digest.loopShape fn fn.id = true ∧ (1 < s ∧ s < fn.params.length) ∧
      monoIs (loopAtoms fn) p (V.n s) (V.n 0) K = true ∧
      Stmt.blockPinOk isComputed (pinsWith (loads8 (loopAtoms fn) p)) [] fn.body = true := by
  rw [stateLoopOk, hget] at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨p, hp, h.1.1.1, h.1.1.2, h.1.2, ?_⟩
    have h2 := h.2
    split at h2
    · rename_i v hv
      rwa [hv]
    · simp at h2

/-- `State8` at `S·x^K`, `x` the first argument and `S` the argument `s`: the state of the iteration `x`. -/
def StateLoopArg (s K : ℕ) (rd : Reader) (args : List E) : Prop := State8 rd (args.getD s 0 * args.getD 0 0 ^ K)

/-- The path of a loop helper's body: its atoms, the self-call taken or not. -/
theorem walk_loopBody {σ : Val} (as : List Atom) (c : V) (f : FnId) (args : List V) :
    walk σ (as.map Stmt.atom ++ [Stmt.callIf c f args, Stmt.ret []]) =
      .ret (as.map Ev.atom ++ [.inK c, if σ c = 0 then .skip f args else .call f args []]) [] := by
  induction as with
  | nil => simp [walk, walk1, Out.seq, Out.pre]
  | cons a as ih => rw [List.map_cons, List.cons_append, walk, ih, walk1]; rfl

/-- What an iteration of a loop over states gives: its atoms, its call's arguments, and the next state. -/
theorem stateLoop_step {fn : Fn} {s K : ℕ} {p : V} (hs : B1.Digest.loopShape fn fn.id = true)
    (hat : monoIs (loopAtoms fn) p (V.n s) (V.n 0) K = true) (hst : stateOut (loopAtoms fn) K = some p)
    {rd : Reader} {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) :
    (∀ a ∈ loopAtoms fn, a.Holds rd σ) ∧ σ p = σ (V.n s) * σ (V.n 0) ^ K ∧
      State8 rd (σ (V.n s) * (σ (V.n 0) * gen) ^ K) ∧
      (∀ i < fn.params.length, (fn.params.map σ).getD i 0 = σ (V.n i)) ∧
      ∃ args : List V, calls es = [⟨fn.id, args, [], decide (σ (V.n 0) * gen + σ (V.n 1) ≠ 0)⟩] ∧
        args.map σ = σ (V.n 0) * gen :: (fn.params.map σ).tail := by
  simp only [B1.Digest.loopShape, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨h2, hpar⟩, hs⟩ := hs
  split at hs
  · rename_i atoms c g args hsp
    have hla : loopAtoms fn = atoms := by rw [loopAtoms, hsp]; rfl
    rw [hla] at hat hst ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨rfl, hlen⟩, htail⟩, hg⟩, hadd⟩ := hs
    rw [splitLoop_eq hsp, walk_loopBody] at hw
    injection hw with he hv
    subst he
    have hA : ∀ a ∈ atoms, a.Holds rd σ := fun a ha ↦ hes (.atom a) (by simp [ha])
    have hp := monoIs_sound hat hA
    have hget : ∀ i < fn.params.length, (fn.params.map σ).getD i 0 = σ (V.n i) := by
      intro i hi
      rw [hpar]
      simp [List.getD_eq_getElem?_getD, hi]
    have hcv : σ c = σ (V.n 0) * gen + σ (V.n 1) := by
      split at hadd
      · rename_i a b hab
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hadd
        obtain ⟨hm, rfl⟩ := hadd
        rw [addOf_sound hab hA, genMul_sound hm hA]
      · simp at hadd
    refine ⟨hA, hp, ?_, hget, args, ?_, ?_⟩
    · obtain ⟨a, ha, hst⟩ := List.exists_of_findSome?_eq_some hst
      cases a with
      | load o q off =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, List.any_eq_true] at hst
        obtain ⟨⟨rfl, b, hb, ho⟩, rfl⟩ := hst
        have hl : LoadHolds rd (σ q) (K + 8) (σ o) := hA _ ha
        refine State8.of_load (v := σ o) ?_ (outHalf_holds ho (hA b hb))
        rw [mul_pow, ← mul_assoc, ← hp, loadHolds_mul_gen_pow]
        exact hl
      | _ => simp at hst
    · rw [calls, List.filterMap_append, List.filterMap_map,
        List.filterMap_eq_nil_iff (f := Ev.call? ∘ Ev.atom).mpr fun _ _ ↦ rfl, ← hcv]
      by_cases h0 : σ c = 0 <;> simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
        decide_false, decide_true] <;> rfl
    · exact loop_args hlen h2 hg hA htail rfl (List.map_tail ..)
  · simp at hs

/-- **A loop over states is exact** where its first state has a word `8` of `8` bytes. -/
theorem exactWhen_loop {f : FnId} {s K j : ℕ} (hn : (coreProgram[j]?).map Fn.id = some f)
    (h : stateLoopOk s K j = true) : ExactWhen f (StateLoopArg s K) := by
  obtain ⟨fn, hget, rfl⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨p, hst, hs, h1, hat, hpin⟩ := stateLoopOk_spec hget h
  refine exactWhen_node (coreProgram_find?_at hget) fun rd σ es vs kids hw hes _ hA ↦ ?_
  obtain ⟨hA', hp, hnext, hpar, args, hc, hargs⟩ := stateLoop_step hs hat hst hw hes
  rw [StateLoopArg, hpar s h1.2, hpar 0 (by omega), ← hp] at hA
  refine ⟨exact_of_pinsWith hpin hw hes (loads8_holds hA' hA) rd, fun c hc' _ ↦ .inl ?_⟩
  rw [hc, List.mem_singleton] at hc'
  subst hc'
  refine ⟨rfl, ?_⟩
  rw [StateLoopArg, hargs]
  obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
  have : (σ (V.n 0) * gen :: (fn.params.map σ).tail).getD (i + 1) 0 = σ (V.n (i + 1)) := by
    rw [← hpar (i + 1) h1.2]
    simp [List.getD_eq_getElem?_getD]
  rw [this]
  exact hnext

/-- **The state a loop over states leaves**, at `S·N^K`, has a word `8` of `8` bytes: `N`, the argument `1`, is the
counter past the last iteration. -/
theorem loop_state {f : FnId} {s K j : ℕ} (hn : (coreProgram[j]?).map Fn.id = some f)
    (h : stateLoopOk s K j = true) {rd : Reader} {t : Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (ht : t.name = f) : State8 rd (args.getD s 0 * args.getD 1 0 ^ K) := by
  obtain ⟨fn, hget, rfl⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨p, hst, hs, h1, hat, -⟩ := stateLoopOk_spec hget h
  refine valid_induct (C := fun args ↦ State8 rd (args.getD s 0 * args.getD 1 0 ^ K)) (coreProgram_find?_at hget)
    (fun σ es vs hw hes ih ↦ ?_) t hv ht
  obtain ⟨-, -, hnext, hpar, args, hc, hargs⟩ := stateLoop_step hs hat hst hw hes
  show State8 rd ((fn.params.map σ).getD s 0 * (fn.params.map σ).getD 1 0 ^ K)
  by_cases h0 : σ (V.n 0) * gen + σ (V.n 1) = 0
  · rw [hpar s h1.2, hpar 1 (by omega), ← e_add_eq_zero_iff.mp h0]
    exact hnext
  · have := ih _ (by rw [hc]; exact List.mem_singleton_self _) (by simp [h0]) rfl
    simp only [hargs] at this
    obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
    simpa [List.getD_eq_getElem?_getD] using this

/-! ## Two loops over states and what follows them -/

/-- The call `c` is the one the statement `s` makes. -/
def IsCallOf (σ : Val) : Stmt → Call → Prop
  | .call f args rets, c => c = ⟨f, args, rets, true⟩
  | .callIf x f args, c => c = ⟨f, args, [], decide (σ x ≠ 0)⟩
  | .dispatch _ fs args rets, c => ∃ f ∈ fs, c = ⟨f, args, rets, true⟩
  | _, _ => False

/-- A flat block's calls are its statements'. -/
theorem calls_flat {σ : Val} {vs : List V} {c : Call} : ∀ (ss : List Stmt), ss.all B1.Digest.Stmt.flat = true →
    c ∈ calls (walk σ (ss ++ [.ret vs])).evs → ∃ s ∈ ss, IsCallOf σ s c
  | [], _, h => by simp [walk, walk1, Out.seq, Out.evs, calls] at h
  | s :: ss, hf, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    rw [List.cons_append, walk] at h
    have key : c ∈ calls (walk1 σ s).evs ∨ c ∈ calls (walk σ (ss ++ [.ret vs])).evs := by
      cases h1 : walk1 σ s with
      | stuck => rw [h1] at h; simp [Out.seq, Out.evs, calls] at h
      | ret e vs' => rw [h1] at h; exact .inl h
      | fall e =>
        rw [h1] at h
        cases h2 : walk σ (ss ++ [.ret vs]) with
        | stuck => rw [h2] at h; simp [Out.seq, Out.pre, Out.evs, calls] at h
        | fall e' | ret e' _ =>
          rw [h2] at h
          simpa [Out.seq, Out.pre, Out.evs, calls, List.filterMap_append] using h
    rcases key with h | h
    · refine ⟨s, List.mem_cons_self, ?_⟩
      match s, hf.1 with
      | .atom _, _ => simp [walk1, Out.evs, calls, Ev.call?] at h
      | .ite x [] [], _ => simp [walk1, walk, Out.pre, Out.evs, calls, Ev.call?] at h
      | .call .., _ => simpa [walk1, Out.evs, calls, Ev.call?, IsCallOf] using h
      | .callIf x f args, _ =>
        by_cases h0 : σ x = 0 <;> simpa [walk1, Out.evs, calls, Ev.call?, IsCallOf, h0, eq_comm] using h
      | .dispatch x fs args rets, _ =>
        have hp : ∀ (j : ℕ) (fs : List FnId), c ∈ calls (pick σ x args rets j fs).evs →
            ∃ f ∈ fs, c = ⟨f, args, rets, true⟩ := by
          intro j fs
          induction fs generalizing j with
          | nil => intro h; simp [pick, Out.evs, calls] at h
          | cons f fs ih =>
            intro h
            unfold pick at h
            split at h
            · exact ⟨f, List.mem_cons_self, by simpa [Out.evs, calls, Ev.call?] using h⟩
            · obtain ⟨g, hg, e⟩ := ih _ h
              exact ⟨g, List.mem_cons_of_mem _ hg, e⟩
        exact hp 0 fs h
    · obtain ⟨s', hs', h'⟩ := calls_flat ss hf.2 h
      exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩

/-- **The block's calls continue the state at `S`**, each a call of a function in `last`. -/
def passOk (last : List FnId) (S : V) (ss : List Stmt) : Bool :=
  ss.all B1.Digest.Stmt.flat && ss.all fun st ↦ match st with
    | .call f a _ => decide (f ∈ last) && decide (a.head? = some S)
    | .dispatch _ fs a _ => fs.all (fun f ↦ decide (f ∈ last)) && decide (a.head? = some S)
    | .callIf .. => false
    | _ => true

/-- **A function that passes its first argument, a state, to exact functions is exact** where that state is one. -/
theorem exactWhen_pass {f : FnId} {fn : Fn} {last : List FnId} {ss : List Stmt} {vs : List V} {S : V}
    (hf : coreProgram.find? f = some fn) (hb : fn.body = ss ++ [.ret vs]) (hS : fn.params.head? = some S)
    (h : passOk last S ss = true) (hpin : Stmt.blockPinOk isComputed pinsAll [] fn.body = true)
    (hlast : ∀ g ∈ last, ExactWhen g (StateArg 0)) : ExactWhen f (StateArg 0) := by
  refine exactWhen_node hf fun rd σ es ws kids hw hes _ hA ↦ ⟨exact_of_pins hpin hw hes rd, fun c hc _ ↦ .inr ?_⟩
  simp only [passOk, Bool.and_eq_true] at h
  have hhead : ∀ a : List V, a.head? = some S → StateArg 0 rd (a.map σ) := by
    intro a ha
    have e : ∀ l : List V, l.head? = some S → (l.map σ).getD 0 0 = σ S := by
      intro l hl
      cases l <;> simp_all
    rw [StateArg, e a ha, ← e _ hS]
    exact hA
  obtain ⟨st, hst, hcs⟩ := calls_flat (σ := σ) (vs := vs) ss h.1 (by rw [← hb, hw]; exact hc)
  have hst' := List.all_eq_true.mp h.2 st hst
  cases st with
  | call g a r =>
    obtain rfl : c = _ := hcs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst'
    exact ⟨_, hlast g hst'.1, hhead a hst'.2⟩
  | dispatch x fs a r =>
    obtain ⟨g, hg, rfl⟩ := hcs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hst'
    exact ⟨_, hlast g (hst'.1 g hg), hhead a hst'.2⟩
  | callIf => simp at hst'
  | _ => exact hcs.elim

/-- `x = base·y^e`, by the factors of `x` and `base`. -/
def monoMul (as : List Atom) (x base y : V) (e : ℕ) : Bool :=
  (monoOf as 40 x).isPerm (monoOf as 40 base ++ List.replicate e y)

theorem monoMul_sound {rd : Reader} {σ : Val} {as : List Atom} {x base y : V} {e : ℕ}
    (h : monoMul as x base y e = true) (hat : ∀ a ∈ as, a.Holds rd σ) : σ x = σ base * σ y ^ e := by
  rw [mono_sound hat 40 x, mono_sound hat 40 base, (List.isPerm_iff.mp h).map σ |>.prod_eq]
  simp

/-- The guard `x = 1 + N` of a loop's first call, and its counter `1`: `N` its argument `1`. -/
def firstIter (as : List Atom) (x : V) (args : List V) : Bool :=
  as.any (isConstAt (args.getD 0 default) 1 0) && match addOf as x with
    | some (p, q) => as.any (isConstAt p 1 0) && decide (q = args.getD 1 default)
    | none => false

theorem firstIter_sound {rd : Reader} {σ : Val} {as : List Atom} {x : V} {args : List V}
    (h : firstIter as x args = true) (hat : ∀ a ∈ as, a.Holds rd σ) :
    σ (args.getD 0 default) = 1 ∧ (σ x = 0 → σ (args.getD 1 default) = 1) := by
  simp only [firstIter, Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨by rw [const_sound h0 hat, word_one], fun hx ↦ ?_⟩
  split at h
  · rename_i p q hpq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [addOf_sound hpq hat, const_sound h.1 hat, word_one, e_add_eq_zero_iff, h.2] at hx
    exact hx.symm
  · simp at h

/-- The word `8` stored at the pointer `S` is zero. -/
def zeroState (as : List Atom) (S : V) : Bool := as.any fun a ↦ match a with
  | .load z q off => decide (q = S) && decide (off = 8) && as.any (isConstAt z 0 0)
  | _ => false

theorem zeroState_sound {rd : Reader} {σ : Val} {as : List Atom} {S : V} (h : zeroState as S = true)
    (hat : ∀ a ∈ as, a.Holds rd σ) : State8 rd (σ S) := by
  simp only [zeroState, List.any_eq_true] at h
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | load z q off =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hz⟩ := h
    refine State8.of_load (v := σ z) (hat _ ha) ?_
    rw [const_sound hz hat, word_zero]
    exact wordHolds_zero 8
  | _ => simp at h

/-- The conditional calls of a block. -/
def callIfs (ss : List Stmt) : List (V × FnId × List V) := ss.filterMap fun s ↦ match s with
  | .callIf x f args => some (x, f, args)
  | _ => none

/-- **Two loops over states and what follows them**: the block `ss` is flat, its conditional calls are the loops `f0`
from `S`, whose word `8` it sets to zero, and `f1` from `S·N₀^K`, each from the counter `1` to its end `N`, and its other
calls, of functions in `last`, continue the state at `S·N₀^K·N₁^K`. -/
noncomputable def stateChainOk (s K : ℕ) (f0 f1 : FnId) (last : List FnId) (ss : List Stmt) : Bool :=
  ss.all B1.Digest.Stmt.flat && match callIfs ss with
    | [(x0, g0, a0), (x1, g1, a1)] =>
      let as := atomsIn ss
      decide (g0 = f0) && decide (g1 = f1) && decide (s < a0.length ∧ 1 < a0.length ∧ s < a1.length ∧ 1 < a1.length) &&
        firstIter as x0 a0 && firstIter as x1 a1 && zeroState as (a0.getD s default) &&
        monoMul as (a1.getD s default) (a0.getD s default) (a0.getD 1 default) K &&
        ss.all fun st ↦ match st with
          | .call f a _ => decide (f ∈ last) && decide (0 < a.length) &&
              monoMul as (a.getD 0 default) (a1.getD s default) (a1.getD 1 default) K
          | .dispatch _ fs a _ => fs.all (fun f ↦ decide (f ∈ last)) && decide (0 < a.length) &&
              monoMul as (a.getD 0 default) (a1.getD s default) (a1.getD 1 default) K
          | _ => true
    | _ => false

/-- **A function that runs two loops over states and continues what they leave is exact**, whatever its arguments. -/
theorem exactWhen_chain {f : FnId} {fn : Fn} {s K j0 j1 : ℕ} {f0 f1 : FnId} {last : List FnId} {ss : List Stmt}
    {vs : List V} {A : Reader → List E → Prop} (hf : coreProgram.find? f = some fn) (hb : fn.body = ss ++ [.ret vs])
    (h : stateChainOk s K f0 f1 last ss = true) (hpin : Stmt.blockPinOk isComputed pinsAll [] fn.body = true)
    (hn0 : (coreProgram[j0]?).map Fn.id = some f0) (h0 : stateLoopOk s K j0 = true)
    (hn1 : (coreProgram[j1]?).map Fn.id = some f1) (h1 : stateLoopOk s K j1 = true)
    (hlast : ∀ g ∈ last, ExactWhen g (StateArg 0)) : ExactWhen f A := by
  refine exactWhen_node hf fun rd σ es ws kids hw hes hk _ ↦ ⟨exact_of_pins hpin hw hes rd, ?_⟩
  let C : CallRel := fun g args rets ↦ ∃ t : Tree, t.name = g ∧ t.Valid coreProgram rd args rets
  have hC : ∀ c ∈ calls es, c.taken = true → C c.f (c.args.map σ) (c.rets.map σ) := kidsValid_tree kids σ (calls es) hk
  have hH : Stmt.HoldsList C rd σ (ss ++ [.ret vs]) False fun _ ↦ True := by
    rw [← hb]
    refine holdsList_of_walk fn.body ?_
    rw [hw]
    refine ⟨fun e he ↦ ⟨hes e he, fun g a r hg ↦ ?_⟩, trivial⟩
    subst hg
    exact hC _ (mem_calls_of_call he) rfl
  simp only [stateChainOk, Bool.and_eq_true] at h
  obtain ⟨hflat, h⟩ := h
  rw [holdsList_append] at hH
  have hall := (holdsList_flat ss hflat _ _ hH).1
  have hat := atoms_of_flat hall
  split at h
  · rename_i x0 g0 a0 x1 g1 a1 hci
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, l0s, l01, l1s, l11⟩, i0⟩, i1⟩, hz⟩, m1⟩, hall'⟩ := h
    have memIf : ∀ {x g a}, (x, g, a) ∈ callIfs ss → Stmt.callIf x g a ∈ ss := by
      intro x g a hm
      obtain ⟨st, hst, he⟩ := List.mem_filterMap.mp hm
      cases st <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact hst
    have hc0 := (hall _ (memIf (x := x0) (g := g0) (a := a0) (by rw [hci]; simp))).2.1
    have hc1 := (hall _ (memIf (x := x1) (g := g1) (a := a1) (by rw [hci]; simp))).2.1
    obtain ⟨o0, e0⟩ := firstIter_sound i0 hat
    obtain ⟨o1, e1⟩ := firstIter_sound i1 hat
    have hget : ∀ (a : List V) (i : ℕ), i < a.length → (a.map σ).getD i 0 = σ (a.getD i default) := by
      intro a i hi
      simp [List.getD_eq_getElem?_getD, hi]
    have s0 := zeroState_sound hz hat
    have s1 : State8 rd (σ (a1.getD s default)) := by
      rw [monoMul_sound m1 hat]
      by_cases hx : σ x0 = 0
      · rw [e0 hx, one_pow, mul_one]; exact s0
      · obtain ⟨t, hn, hv⟩ := hc0 hx
        have := loop_state hn0 h0 hv hn
        rwa [hget a0 s l0s, hget a0 1 l01] at this
    have s2 : ∀ v : V, monoMul (atomsIn ss) v (a1.getD s default) (a1.getD 1 default) K = true → State8 rd (σ v) := by
      intro v hv'
      rw [monoMul_sound hv' hat]
      by_cases hx : σ x1 = 0
      · rw [e1 hx, one_pow, mul_one]; exact s1
      · obtain ⟨t, hn, hv⟩ := hc1 hx
        have := loop_state hn1 h1 hv hn
        rwa [hget a1 s l1s, hget a1 1 l11] at this
    intro c hc _
    obtain ⟨st, hst, hcs⟩ := calls_flat (σ := σ) (vs := vs) ss hflat (by rw [← hb, hw]; exact hc)
    have hst' := List.all_eq_true.mp hall' st hst
    refine .inr ?_
    cases st with
    | call g a r =>
      obtain rfl : c = _ := hcs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst'
      exact ⟨_, hlast g hst'.1.1, by rw [StateArg, hget a 0 hst'.1.2]; exact s2 _ hst'.2⟩
    | dispatch x fs a r =>
      obtain ⟨g, hg, rfl⟩ := hcs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hst'
      exact ⟨_, hlast g (hst'.1.1 g hg), by rw [StateArg, hget a 0 hst'.1.2]; exact s2 _ hst'.2⟩
    | callIf x g a =>
      obtain rfl : c = _ := hcs
      have hm : (x, g, a) ∈ callIfs ss := List.mem_filterMap.mpr ⟨_, hst, rfl⟩
      rw [hci] at hm
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, exactWhen_loop hn0 h0, by
          rw [StateLoopArg, hget _ s l0s, hget _ 0 (Nat.lt_trans Nat.zero_lt_one l01), o0, one_pow, mul_one]; exact s0⟩
      · exact ⟨_, exactWhen_loop hn1 h1, by
          rw [StateLoopArg, hget _ s l1s, hget _ 0 (Nat.lt_trans Nat.zero_lt_one l11), o1, one_pow, mul_one]; exact s1⟩
    | _ => exact hcs.elim
  · simp at h
where
  /-- The tree of a call entered. -/
  kidsValid_tree {rd : Reader} : ∀ (ks : List Tree) (σ : Val) (cs : List Call), Tree.KidsValid coreProgram rd σ cs ks →
      ∀ c ∈ cs, c.taken = true → ∃ t : Tree, t.name = c.f ∧ t.Valid coreProgram rd (c.args.map σ) (c.rets.map σ)
    | [], _, [], _, _, hc, _ => (List.not_mem_nil hc).elim
    | k :: ks, σ, c :: cs, ⟨hn, hk, hks⟩, c', hc', ht => by
      rcases List.mem_cons.mp hc' with e | hc'
      · rw [e] at ht ⊢
        rw [ite_eq_left ht] at hk
        exact ⟨k, hn, hk⟩
      · exact kidsValid_tree ks σ cs hks c' hc' ht
    | [], _, _ :: _, h, _, _, _ => h.elim
    | _ :: _, _, [], h, _, _, _ => h.elim

/-- **A function whose computed hints are pinned and whose callees are exact is exact**, whatever its arguments. -/
theorem exactWhen_calls {f : FnId} {fn : Fn} {A : Reader → List E → Prop} (hf : coreProgram.find? f = some fn)
    (hpin : Stmt.blockPinOk isComputed pinsAll [] fn.body = true)
    (h : ∀ g ∈ Stmt.blockCallees fn.body, ExactWhen g fun _ _ ↦ True) : ExactWhen f A :=
  exactWhen_node hf fun rd σ _ _ _ hw hes _ _ ↦ ⟨exact_of_pins hpin hw hes rd, fun c hc _ ↦
    .inr ⟨_, h c.f (walk_callees (σ := σ) fn.body (by rw [hw]; exact hc)), trivial⟩⟩

end
end LeanVM.Guest.Memory
