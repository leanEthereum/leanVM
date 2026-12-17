/-
  LeanVM.Guest.Bridge.CanonKeep

  Taking the dead values canonical keeps a tree's exactness, its pops and its instruction counts.
-/

module

import LeanVM.Guest.B2C.Cells
public import LeanVM.Guest.Memory.Canon
public import LeanVM.Guest.Bridge.PairEvery
public import LeanVM.Guest.Bridge.RetempPops
public import LeanVM.Guest.B2C.KRetemp

/-!
# What the canonical tree keeps

`Memory.Tree.canon D` takes the dead values of every instance canonical (`Memory/Canon.lean`). Only a `KECCAK` names a
dead value, and a `KECCAK` is no hint, pops nothing and is no control statement, so a hint's exactness
(`every_exact_canon`), a path's entries (`pops_canon`) and a path's count (`cnt_canon`) read only values the canonical
valuation keeps. The congruence lemmas of `Retemp.lean`, `PairEvery.lean` and `KRetemp.lean` take a full `EvAgree`;
`EvAgreeNoK` is the form of it that leaves the `KECCAK` events out.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B2C

public section

/-- **A path's events but the `KECCAK` atoms agree under two valuations.** -/
def EvAgreeNoK (σ σ' : Val) (es : List Ev) : Prop :=
  ∀ e ∈ es, (∀ ins outs fl, e ≠ .atom (.keccak ins outs fl)) → ∀ v ∈ e.uses, σ' v = σ v

theorem EvAgreeNoK.of_evAgree {σ σ' : Val} {es : List Ev} (h : EvAgree σ σ' es) : EvAgreeNoK σ σ' es :=
  fun e he _ v hv ↦ h e he v hv

/-! ## Exactness -/

theorem Ev.Exact.congrK {rd : Reader} {σ σ' : Val} {e : Ev}
    (hu : (∀ ins outs fl, e ≠ .atom (.keccak ins outs fl)) → ∀ v ∈ e.uses, σ' v = σ v) (hx : e.Exact rd σ) :
    e.Exact rd σ' := by
  rcases e with a | _ | _ | _
  · cases a with
    | hint h => exact Hint.Exact.congr (h := h) (hu fun _ _ _ he ↦ by cases he) hx
    | _ => trivial
  all_goals trivial

variable {P : Core.Program} {D : FnId → List V}

/-- A node's events are the canonical node's, whether or not its function is found. -/
theorem events_canon_all (hD : ProgDeadOk P D) {f : FnId} {σ : Val} {bufs bufs' : List ℕ} {ks ks' : List Tree} :
    (Tree.node f (canonVal D f σ) bufs ks).events P = (Tree.node f σ bufs' ks').events P := by
  cases hf : P.find? f with
  | some fn => exact events_canon hD hf
  | none => simp [Tree.events, Tree.name, hf]

variable {rd : Reader}

mutual
/-- **An exact tree's canonical tree is exact.** -/
theorem every_exact_canon (hD : ProgDeadOk P D) :
    ∀ (t : Tree), t.Every (ExactAt P rd) → (t.canon D).Every (ExactAt P rd)
  | .node f σ bufs kids, h => by
    rw [Tree.every_node] at h
    rw [canon_node, Tree.every_node]
    refine ⟨fun e he ↦ ?_, everyKids_exact_canon hD kids h.2⟩
    rw [events_canon_all hD (bufs' := []) (ks' := [])] at he
    have hx := h.1 e he
    unfold Tree.events at he
    simp only [Tree.name, Tree.val] at he
    cases hf : P.find? f with
    | none => simp [hf] at he
    | some fn =>
      simp only [hf] at he
      cases hw : walk σ fn.body with
      | ret es vs =>
        simp only [hw] at he
        exact Ev.Exact.congrK (evAgreeK_canon hD hf hw e he) hx
      | fall _ => simp [hw] at he
      | stuck => simp [hw] at he
  | .phantom f σ, _ => by rw [canon_phantom]; exact Tree.every_phantom

/-- `every_exact_canon` for the callees. -/
theorem everyKids_exact_canon (hD : ProgDeadOk P D) :
    ∀ (ks : List Tree), Tree.EveryKids (ExactAt P rd) ks → Tree.EveryKids (ExactAt P rd) (Tree.canonKids D ks)
  | [], h => by rw [canonKids_nil]; exact h
  | k :: ks, h => by
    rw [Tree.EveryKids] at h
    rw [canonKids_cons, Tree.EveryKids]
    exact ⟨every_exact_canon hD k h.1, everyKids_exact_canon hD ks h.2⟩
end

/-! ## Pops -/

/-- **A path's entries depend only on the values its events but the `KECCAK`s name.** -/
theorem splice_congrK {σ σ' : Val} :
    ∀ {es : List Ev} (ks : List (List Pop)), EvAgreeNoK σ σ' es → splice rd σ' es ks = splice rd σ es ks
  | [], _, _ => rfl
  | .atom a :: es, ks, h => by
    have ih := splice_congrK (es := es) ks fun e he ↦ h e (List.mem_cons_of_mem _ he)
    rw [splice, splice, ih]
    congr 1
    cases a with
    | hint hh =>
      have hu : ∀ v ∈ atomUses (.hint hh), σ' v = σ v := fun v hv ↦
        h _ List.mem_cons_self (fun _ _ _ he ↦ by cases he) v hv
      cases hh with
      | witness s d =>
        cases d with
        | stack vs =>
          simp only [Atom.pops, Core.Hint.pops, Dest.words, List.cons.injEq, Prod.mk.injEq, true_and,
            and_true]
          exact List.map_congr_left fun v hv ↦ hu v hv
        | heap p off len =>
          simp only [Atom.pops, Core.Hint.pops, Dest.words]
          rw [hu p (by simp [atomUses, hintUses, destUses])]
      | _ => rfl
    | _ => rfl
  | .inK _ :: es, ks, h => by
    rw [splice, splice, splice_congrK ks fun e he ↦ h e (List.mem_cons_of_mem _ he)]
  | .call .. :: es, ks, h => by
    rw [splice, splice, splice_congrK ks.tail fun e he ↦ h e (List.mem_cons_of_mem _ he)]
  | .skip .. :: es, ks, h => by
    rw [splice, splice, splice_congrK ks.tail fun e he ↦ h e (List.mem_cons_of_mem _ he)]

mutual
/-- **A canonical tree pops what the tree pops.** -/
theorem pops_canon (hD : ProgDeadOk P D) : ∀ (t : Tree), (t.canon D).pops P rd = t.pops P rd
  | .node f σ bufs kids => by
    rw [canon_node, Tree.pops, Tree.pops, events_canon_all hD (bufs' := bufs) (ks' := kids),
      popsKids_canonKids hD]
    apply splice_congrK
    intro e he hne v hv
    unfold Tree.events at he
    simp only [Tree.name, Tree.val] at he
    cases hf : P.find? f with
    | none => simp [hf] at he
    | some fn =>
      simp only [hf] at he
      cases hw : walk σ fn.body with
      | ret es vs => simp only [hw] at he; exact evAgreeK_canon hD hf hw e he hne v hv
      | fall _ => simp [hw] at he
      | stuck => simp [hw] at he
  | .phantom f σ => by rw [canon_phantom]

/-- `pops_canon` for the callees. -/
theorem popsKids_canonKids (hD : ProgDeadOk P D) :
    ∀ (ks : List Tree), Tree.popsKids P rd (Tree.canonKids D ks) = Tree.popsKids P rd ks
  | [] => by rw [canonKids_nil]
  | k :: ks => by
    rw [canonKids_cons, Tree.popsKids, Tree.popsKids, pops_canon hD k, popsKids_canonKids hD ks]
end

/-! ## Counts -/

theorem canonVal_of_not {f : FnId} {σ : Val} {v : V} (h : v ∉ D f) : canonVal D f σ v = σ v := by
  simp only [canonVal, h, ↓reduceIte]

private theorem not_mem_of_contains {l : List V} {v : V} (h : (!l.contains v) = true) : v ∉ l := by
  simpa using h

section Cost

variable (acs : List (ℕ × List (List ℕ))) {f : FnId} {σ : Val}

mutual
theorem costW_canon : ∀ ss : List Stmt, listDeadOk (D f) ss = true →
    costW acs (canonVal D f σ) ss = costW acs σ ss
  | [], _ => by rw [costW, costW]
  | s :: ss, h => by
    rw [listDeadOk, Bool.and_eq_true] at h
    rw [costW, costW, cost1_canon s h.1, costW_canon ss h.2]

theorem cost1_canon : ∀ s : Stmt, stmtDeadOk (D f) s = true →
    cost1 acs (canonVal D f σ) s = cost1 acs σ s
  | .ite c z n, h => by
    simp only [stmtDeadOk, Bool.and_eq_true] at h
    rw [cost1, cost1, canonVal_of_not (not_mem_of_contains h.1.1), costW_canon z h.1.2, costW_canon n h.2]
  | .match_ x arms, h => by
    simp only [stmtDeadOk, Bool.and_eq_true] at h
    rw [cost1, cost1]
    exact costArms_canon x _ 0 arms (canonVal_of_not (not_mem_of_contains h.1)) h.2
  | .atom _, _ => rfl
  | .call .., _ => rfl
  | .callIf .., _ => rfl
  | .dispatch .., _ => rfl
  | .ret _, _ => rfl

theorem costArms_canon (x : V) (key : Option (List (List ℕ))) :
    ∀ (k : ℕ) (arms : List (List Stmt)), canonVal D f σ x = σ x → armsDeadOk (D f) arms = true →
      costArms acs (canonVal D f σ) x key k arms = costArms acs σ x key k arms
  | _, [], _, _ => by rw [costArms, costArms]
  | k, a :: as, hx, h => by
    rw [armsDeadOk, Bool.and_eq_true] at h
    rw [costArms, costArms, hx, costW_canon a h.1, costArms_canon x key (k + 1) as hx h.2]
end

end Cost

/-- A path's count does not see the dead values. -/
theorem pathCountN_canon (hD : ProgDeadOk coreProgram D) (f : FnId) (σ : Val) (op : Opcode) :
    pathCountN f (canonVal D f σ) op = pathCountN f σ op := by
  unfold pathCountN
  split
  · rename_i j hj
    obtain ⟨i, rfl, hi, hid, hfind, hcore, -⟩ := fn_of_idx hj
    have hfn := hD _ (List.mem_of_find?_eq_some hfind)
    rw [hid, fnDeadOk, Bool.and_eq_true] at hfn
    unfold pathCount
    rw [hcore, costW_canon _ _ hfn.1]
  · rfl

mutual
theorem weightV_canon (hD : ProgDeadOk coreProgram D) (op : Opcode) :
    ∀ (t : Tree), weightV (fun f σ ↦ pathCountN f σ op) (t.canon D) = weightV (fun f σ ↦ pathCountN f σ op) t
  | .node f σ bufs kids => by
    rw [canon_node, weightV, weightV, pathCountN_canon hD, weightVKids_canonKids hD op kids]
  | .phantom .. => by rw [canon_phantom]

theorem weightVKids_canonKids (hD : ProgDeadOk coreProgram D) (op : Opcode) :
    ∀ (ks : List Tree), weightVKids (fun f σ ↦ pathCountN f σ op) (Tree.canonKids D ks) =
      weightVKids (fun f σ ↦ pathCountN f σ op) ks
  | [] => by rw [canonKids_nil]
  | k :: ks => by
    rw [canonKids_cons, weightVKids, weightVKids, weightV_canon hD op k, weightVKids_canonKids hD op ks]
end

/-- **The instruction counts do not see the dead values.** -/
theorem cnt_canon (hD : ProgDeadOk coreProgram D) (t : Tree) : cnt (t.canon D) = cnt t := by
  funext op
  simp only [cnt, weightV_canon hD]

end

end LeanVM.Guest.Bridge
