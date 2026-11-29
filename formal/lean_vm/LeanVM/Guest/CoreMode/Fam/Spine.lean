/-
  LeanVM.Guest.CoreMode.Fam.Spine

  A body's spine (its top-level atoms on every path that returns), its allocations and loads, and
  checks of every atom at any depth: the core-level checks the carried facts read.
-/

module

public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Core.Memory
public import LeanVM.Core.Memory.Placed

/-!
# Spines and every atom

`spine ss`: the top-level atoms of a block before the first return, a branch or `match` that may
return included; each is on every path that returns (`spine_on_path`). `blockAll p ss`: every atom
at any depth passes `p` (`blockAll_sound`). `ptrOk sp p`: the spine pins a heap pointer, in `K` by its
allocation or a load through it, a word of the memory by a load through it at offset `0` or a heap
hint writing from offset `0`.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- No `ret` in a block, nested ones included: by the recursor, for the kernel. -/
noncomputable def noRet : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- No `ret` in arms. -/
noncomputable def noRetArms : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- **A body's spine**: its top-level atoms before the first return, a branch or `match` that may
return included. -/
noncomputable def spine : List Stmt → List Atom
  | .atom a :: ss => a :: spine ss
  | .call .. :: ss => spine ss
  | .callIf .. :: ss => spine ss
  | .dispatch .. :: ss => spine ss
  | .ite _ z n :: ss => bif noRet z && noRet n then spine ss else []
  | .match_ _ arms :: ss => bif noRetArms arms then spine ss else []
  | _ => []

/-- An allocation atom's pointer. -/
def allocOf : Atom → Option V
  | .hint (.alloc d _) => some d
  | .hint (.allocDyn d _) => some d
  | _ => none

/-- Every atom of a block, at any depth, passes `p`: by the recursor, for the kernel. -/
noncomputable def blockAll (p : Atom → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- Every atom of arms, at any depth, passes `p`. -/
noncomputable def armsAll (p : Atom → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- A load's pointer. -/
def loadPtr : Atom → Option V
  | .load _ p _ => some p
  | _ => none

/-- A load's pointer, at offset `0`. -/
def loadPtr0 : Atom → Option V
  | .load _ p 0 => some p
  | _ => none

/-- A heap hint's pointer, writing from offset `0` at least one word. -/
def heapPtr0 (a : Atom) : Option V :=
  match atomHeapDest? a with
  | some (p, 0, _ + 1) => some p
  | _ => none

/-- **The spine pins a heap pointer**: in `K` by its allocation or a load through it, a word of
the memory by a load through it at offset `0` or a heap hint writing from offset `0`. -/
def ptrOk (sp : List Atom) (p : V) : Bool :=
  (sp.any (fun a ↦ allocOf a == some p) || sp.any (fun a ↦ loadPtr a == some p)) &&
    (sp.any (fun a ↦ loadPtr0 a == some p) || sp.any (fun a ↦ heapPtr0 a == some p))

theorem out_pre_nil : ∀ o : Out, o.pre [] = o
  | .fall _ | .ret _ _ | .stuck => by simp [Out.pre]

theorem out_pre_pre (a b : List Ev) : ∀ o : Out, (o.pre b).pre a = o.pre (a ++ b)
  | .fall _ | .ret _ _ | .stuck => by simp [Out.pre]

theorem out_seq_pre (es : List Ev) (k : Out) : ∀ o : Out, (o.pre es).seq k = (o.seq k).pre es
  | .fall _ => by cases k <;> simp [Out.pre, Out.seq, List.append_assoc]
  | .ret _ _ | .stuck => by simp [Out.pre, Out.seq]

theorem out_seq_assoc (k1 k2 : Out) : ∀ o : Out, (o.seq k1).seq k2 = o.seq (k1.seq k2)
  | .fall es => out_seq_pre es k2 k1
  | .ret _ _ | .stuck => rfl

theorem walk_append (σ : Val) : ∀ xs ys : List Stmt, walk σ (xs ++ ys) = (walk σ xs).seq (walk σ ys)
  | [], ys => by simp only [List.nil_append, walk, Out.seq, out_pre_nil]
  | s :: xs, ys => by rw [List.cons_append, walk, walk, walk_append σ xs ys, out_seq_assoc]

theorem seq_eq_ret {o k : Out} {es : List Ev} {vs : List V} (h : o.seq k = .ret es vs) :
    (∃ es1 es2, o = .fall es1 ∧ k = .ret es2 vs ∧ es = es1 ++ es2) ∨ o = .ret es vs := by
  cases o with
  | fall es1 =>
    left
    cases k with
    | fall _ => simp [Out.seq, Out.pre] at h
    | ret es2 vs2 =>
      simp only [Out.seq, Out.pre, Out.ret.injEq] at h
      exact ⟨es1, es2, rfl, by rw [h.2], h.1.symm⟩
    | stuck => simp [Out.seq, Out.pre] at h
  | ret => right; simpa [Out.seq] using h
  | stuck => simp [Out.seq] at h

theorem pre_eq_ret {o : Out} {pre es : List Ev} {vs : List V} (h : o.pre pre = .ret es vs) :
    ∃ es', o = .ret es' vs ∧ es = pre ++ es' := by
  cases o with
  | ret es' vs' =>
    simp only [Out.pre, Out.ret.injEq] at h
    exact ⟨es', by rw [h.2], h.1.symm⟩
  | _ => simp [Out.pre] at h

section Walk

variable {σ : Val}

theorem walk_atom_cons (a : Atom) (ps : List Stmt) : walk σ (.atom a :: ps) = (walk σ ps).pre [.atom a] := by
  rw [walk, walk1, Out.seq]

theorem walk_ite_cons (c : V) (z n ps : List Stmt) :
    walk σ (.ite c z n :: ps) = (walk σ ((if σ c = 0 then z else n) ++ ps)).pre [.inK c] := by
  rw [walk, walk1, out_seq_pre, walk_append]
  split_ifs <;> rfl

theorem walk_call_cons (f : String) (args rets : List V) (ps : List Stmt) :
    walk σ (.call f args rets :: ps) = (walk σ ps).pre [.call f args rets] := by
  rw [walk, walk1, Out.seq]

theorem walk_callIf_cons (c : V) (f : String) (args : List V) (ps : List Stmt) :
    walk σ (.callIf c f args :: ps) =
      (walk σ ps).pre [.inK c, if σ c = 0 then .skip f args else .call f args []] := by
  rw [walk, walk1, Out.seq]

theorem walk_ret_cons (vs : List V) (ps : List Stmt) : walk σ (.ret vs :: ps) = .ret [] vs := by
  rw [walk, walk1, Out.seq]

theorem walk_match_cons (x : V) (arms : List (List Stmt)) (ps : List Stmt) :
    walk σ (.match_ x arms :: ps) = (walkArms σ x 0 arms).seq (walk σ ps) := by
  rw [walk, walk1]

theorem walk_dispatch_cons (x : V) (fs : List String) (args rets : List V) (ps : List Stmt) :
    walk σ (.dispatch x fs args rets :: ps) = (pick σ x args rets 0 fs).seq (walk σ ps) := by
  rw [walk, walk1]

end Walk

section

variable {σ : Val}

theorem pick_ne_ret {x : V} {args rets : List V} {es : List Ev} {vs : List V} :
    ∀ (fs : List String) (j : ℕ), pick σ x args rets j fs ≠ .ret es vs
  | [], _ => by simp [pick]
  | f :: fs, j => by
    unfold pick
    split
    · simp
    · exact pick_ne_ret fs (j + 1)

theorem noRet_cons (s : Stmt) (ss : List Stmt) : noRet (s :: ss) = (noRet [s] && noRet ss) := by
  show (_ && _) = ((_ && true) && _)
  rw [Bool.and_true]
  rfl

mutual
/-- **A statement without `ret` does not return.** -/
theorem walk1_noRet : ∀ (s : Stmt), noRet [s] = true → ∀ es vs, walk1 σ s ≠ .ret es vs
  | .atom _, _, _, _ => by simp [walk1]
  | .ite c z n, h, es, vs => by
    have h' : ((noRet z && noRet n) && true) = true := h
    simp only [Bool.and_true, Bool.and_eq_true] at h'
    intro he
    rw [walk1] at he
    obtain ⟨es', he', -⟩ := pre_eq_ret he
    split at he'
    · exact walk_noRet z h'.1 es' vs he'
    · exact walk_noRet n h'.2 es' vs he'
  | .match_ x arms, h, es, vs => by
    have h' : (noRetArms arms && true) = true := h
    simp only [Bool.and_true] at h'
    rw [walk1]
    exact walkArms_noRet x arms 0 h' es vs
  | .call .., _, _, _ => by simp [walk1]
  | .callIf .., _, _, _ => by simp [walk1]
  | .dispatch x fs args rets, _, es, vs => by rw [walk1]; exact pick_ne_ret fs 0
  | .ret _, h, _, _ => absurd (show (false && true) = true from h) (by decide)

theorem walk_noRet : ∀ (ss : List Stmt), noRet ss = true → ∀ es vs, walk σ ss ≠ .ret es vs
  | [], _, _, _ => by simp [walk]
  | s :: ss, h, es, vs => by
    rw [noRet_cons, Bool.and_eq_true] at h
    intro he
    rw [walk] at he
    rcases seq_eq_ret he with ⟨es1, es2, -, h2, -⟩ | h1
    · exact walk_noRet ss h.2 es2 vs h2
    · exact walk1_noRet s h.1 es vs h1

theorem walkArms_noRet (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), noRetArms arms = true →
    ∀ es vs, walkArms σ x j arms ≠ .ret es vs
  | [], _, _, _, _ => by simp [walkArms]
  | a :: as, j, h, es, vs => by
    have h' : (noRet a && noRetArms as) = true := h
    rw [Bool.and_eq_true] at h'
    rw [walkArms]
    split
    · exact walk_noRet a h'.1 es vs
    · exact walkArms_noRet x as (j + 1) h'.2 es vs
end

/-- **The spine is on every path that returns.** -/
theorem spine_on_path : ∀ (ss : List Stmt) {es : List Ev} {vs : List V}, walk σ ss = .ret es vs →
    ∀ a ∈ spine ss, Ev.atom a ∈ es
  | [], _, _, _, a, ha => by simp [spine] at ha
  | .atom b :: ss, es, vs, h, a, ha => by
    rw [walk_atom_cons] at h
    obtain ⟨es', h', rfl⟩ := pre_eq_ret h
    simp only [spine, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (spine_on_path ss h' a ha)
  | .call f args rets :: ss, es, vs, h, a, ha => by
    rw [walk_call_cons] at h
    obtain ⟨es', h', rfl⟩ := pre_eq_ret h
    exact List.mem_append_right _ (spine_on_path ss h' a ha)
  | .callIf c f args :: ss, es, vs, h, a, ha => by
    rw [walk_callIf_cons] at h
    obtain ⟨es', h', rfl⟩ := pre_eq_ret h
    exact List.mem_append_right _ (spine_on_path ss h' a ha)
  | .dispatch x fs args rets :: ss, es, vs, h, a, ha => by
    rw [walk_dispatch_cons] at h
    rcases seq_eq_ret h with ⟨es1, es2, -, h2, rfl⟩ | h1
    · exact List.mem_append_right _ (spine_on_path ss h2 a ha)
    · exact absurd h1 (pick_ne_ret fs 0)
  | .ite c z n :: ss, es, vs, h, a, ha => by
    simp only [spine, Bool.cond_eq_ite, Bool.and_eq_true] at ha
    split at ha
    · rename_i hn
      rw [walk] at h
      rcases seq_eq_ret h with ⟨es1, es2, -, h2, rfl⟩ | h1
      · exact List.mem_append_right _ (spine_on_path ss h2 a ha)
      · exact absurd h1 (walk1_noRet (.ite c z n) (show ((noRet z && noRet n) && true) = true by
          simp [hn.1, hn.2]) es vs)
    · simp at ha
  | .match_ x arms :: ss, es, vs, h, a, ha => by
    simp only [spine, Bool.cond_eq_ite] at ha
    split at ha
    · rename_i hn
      rw [walk] at h
      rcases seq_eq_ret h with ⟨es1, es2, -, h2, rfl⟩ | h1
      · exact List.mem_append_right _ (spine_on_path ss h2 a ha)
      · exact absurd h1 (walk1_noRet (.match_ x arms) (show (noRetArms arms && true) = true by
          simp [hn]) es vs)
    · simp at ha
  | .ret _ :: _, _, _, _, a, ha => by simp [spine] at ha

/-- An allocation atom on a path allocates its pointer. -/
theorem allocDsts_of_mem {es : List Ev} {a : Atom} {p : V} (ha : Ev.atom a ∈ es) (hp : allocOf a = some p) :
    p ∈ allocDsts es := by
  refine List.mem_filterMap.mpr ⟨.atom a, ha, ?_⟩
  cases a with
  | hint h => cases h <;> simp_all [allocOf, Ev.allocDst?]
  | _ => simp [allocOf] at hp

end

end

end LeanVM.Guest.Res
