/-
  LeanVM.Guest.Memory.HonestRead

  A tree's exactness and pops read the memory only at its hints' heap words, once no `log2Ceil`
  reads heap bits; a node predicate holding at every placed instance holds at every node; a re-choice
  of the temporaries keeping each value is the tree.
-/

module

public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.Memory.HintsIn
public import LeanVM.Guest.Memory.Retemp
public import LeanVM.Guest.Memory.Placed
public import LeanVM.Guest.Memory.Tree

/-!
# What a tree reads of the memory

A hint's exactness (`Hint.Exact`) and a witness hint's pop read the memory only at its heap
destination's words (`Ev.hintAddrs`), but a `log2Ceil` of heap bits, which reads its bits there.
`calleesR` rejects those (`atomNoRead`), so on a path of a block passing it every event is
`Ev.NoRead` (`walk_noRead`), and every node of a valid tree of a program whose functions pass it is
(`every_noRead`). Two readers agreeing at every node's heap hint words (`HeapAgree`) then give
the same exactness (`every_exactAt_agree`) and the same pops (`pops_agree`).

`every_of_insts`: a node predicate at each placed instance holds at every node (the converse of
`Bridge.every_insts`). `retemp_keep`: the re-choice keeping every value is the tree.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-! ## No heap bits read -/

/-- An event reading no heap word but by a `load` (`atomNoRead`). -/
def Ev.NoRead : Ev → Prop
  | .atom a => atomNoRead a = true
  | _ => True

section Walk

variable {σ : Val} {p : FnId → Bool}

theorem pick_noRead {x : V} {args rets : List V} :
    ∀ (gs : List FnId) (j : ℕ), (pick σ x args rets j gs).All Ev.NoRead
  | [], _ => trivial
  | g :: gs, j => by
      unfold pick
      split_ifs
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        trivial
      · exact pick_noRead gs (j + 1)

mutual
theorem walk1_noRead : ∀ (s : Stmt), calleesS p s = true → (walk1 σ s).All Ev.NoRead
  | .atom a, h => by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      exact h
  | .ite c z n, h => by
      have h' : (calleesR p z && calleesR p n) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [walk1]
      refine Out.all_pre (fun e he => by rw [List.mem_singleton] at he; subst he; trivial) ?_
      split_ifs
      · exact walk_noRead z h'.1
      · exact walk_noRead n h'.2
  | .match_ x arms, h => walkArms_noRead x arms 0 h
  | .call .., _ => by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      trivial
  | .callIf c f args, _ => by
      rw [walk1]
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · split_ifs <;> trivial
  | .dispatch x fs args rets, _ => pick_noRead fs 0
  | .ret _, _ => fun _ he => (List.not_mem_nil he).elim

/-- **On a path of a block passing `calleesR`, no event reads heap bits.** -/
theorem walk_noRead : ∀ (ss : List Stmt), calleesR p ss = true → (walk σ ss).All Ev.NoRead
  | [], _ => fun _ he => (List.not_mem_nil he).elim
  | s :: ss, h => by
      have h' : (calleesS p s && calleesR p ss) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [walk]
      exact Out.all_seq (walk_noRead ss h'.2) (walk1_noRead s h'.1)

theorem walkArms_noRead (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), calleesA p arms = true →
    (walkArms σ x j arms).All Ev.NoRead
  | [], _, _ => trivial
  | a :: as, j, h => by
      have h' : (calleesR p a && calleesA p as) = true := h
      simp only [Bool.and_eq_true] at h'
      unfold walkArms
      split_ifs
      · exact walk_noRead a h'.1
      · exact walkArms_noRead x as (j + 1) h'.2
end

end Walk

/-- **Every node of a valid tree reads no heap bits** when every function passes `calleesR`. -/
theorem every_noRead {P : Core.Program} {rd : Reader} {t : Tree} {args rets : List E}
    (hP : ∀ f fn, P.find? f = some fn → ∃ p, calleesR p fn.body = true) (hv : t.Valid P rd args rets) :
    t.Every fun f σ => ∀ e ∈ (Tree.node f σ [] []).events P, e.NoRead :=
  every_of_everyIn (S := fun _ => True) (fun f _ fn hf => ⟨fun _ _ => trivial, fun σ es vs hw _ e he => by
    rw [events_node hf hw] at he
    obtain ⟨p, hp⟩ := hP f fn hf
    have := walk_noRead (σ := σ) fn.body hp
    rw [hw] at this
    exact this e he⟩) t hv trivial

/-! ## Readers agreeing at the heap hint words -/

/-- **Two readers agree at a node's heap hint words.** -/
def HeapAgree (P : Core.Program) (rd rd' : Reader) (f : FnId) (σ : Val) : Prop :=
  ∀ x ∈ heapHintAddrs σ ((Tree.node f σ [] []).events P), rd x = rd' x

section Agree

variable {P : Core.Program} {rd rd' : Reader} {σ : Val}

/-- A hint's destination reads the same on readers agreeing at its heap words. -/
theorem words_agree {h : Hint} {d : Dest} (hd : hintDest? h = some d)
    (ha : ∀ x ∈ Ev.hintAddrs σ (.atom (.hint h)), rd x = rd' x) : d.words rd σ = d.words rd' σ := by
  cases d with
  | stack vs => rfl
  | heap p off len =>
    have hx : Ev.hintAddrs σ (.atom (.hint h)) =
        (List.range len).map fun k => (σ p).limb 0 * addressOfIndex (off + k) := by
      simp only [Ev.hintAddrs, hd, Option.bind_some, destHeap?]
    rw [hx] at ha
    exact List.map_congr_left fun k hk => by rw [ha _ (List.mem_map_of_mem hk)]

/-- **A hint reading no heap bits is exact on readers agreeing at its heap words.** -/
theorem Hint.Exact.agree : ∀ {h : Hint}, hintNoRead h = true →
    (∀ x ∈ Ev.hintAddrs σ (.atom (.hint h)), rd x = rd' x) → h.Exact rd σ → h.Exact rd' σ
  | .witness .., _, _, _ => trivial
  | .alloc .., _, _, _ => trivial
  | .allocDyn .., _, _, _ => trivial
  | .keccakFree _, _, _, _ => trivial
  | .bits _ _ _ d, _, ha, hx => by
    simp only [Core.Hint.Exact] at hx ⊢
    rw [← words_agree (d := d) rfl ha, hx]
  | .bitsExp _ _ d, _, ha, hx => by
    obtain ⟨n, h1, h2, h3⟩ := hx
    exact ⟨n, h1, h2, by rw [← words_agree (d := d) rfl ha, h3]⟩
  | .digitsExp _ _ _ _ _ _ d, _, ha, hx => by
    obtain ⟨n, st, h1, h2, h3, h4⟩ := hx
    exact ⟨n, st, h1, h2, h3, by rw [← words_agree (d := d) rfl ha, h4]⟩
  | .windowsExp _ _ _ _ d, _, ha, hx => by
    simp only [Core.Hint.Exact] at hx ⊢
    rw [← words_agree (d := d) rfl ha, hx]
  | .limbs .., _, _, hx => hx
  | .inverse .., _, _, hx => hx
  | .log2Ceil (.stack _) .., _, _, hx => hx
  | .log2Ceil (.heap ..) .., hn, _, _ => absurd hn Bool.false_ne_true

/-- **A node's exactness transfers** to a reader agreeing at its heap hint words, its path reading no heap
bits. -/
theorem ExactAt.agree {f : FnId} (hn : ∀ e ∈ (Tree.node f σ [] []).events P, e.NoRead)
    (ha : HeapAgree P rd rd' f σ) (hx : ExactAt P rd f σ) : ExactAt P rd' f σ := by
  intro e he
  have hxe := hx e he
  rcases e with a | _ | _ | _
  · cases a with
    | hint h =>
      exact Hint.Exact.agree (h := h) (hn _ he) (fun x hx' => ha x (List.mem_flatMap.mpr ⟨_, he, hx'⟩)) hxe
    | _ => trivial
  all_goals trivial

/-- A node predicate's conjunction with `HeapAgree` and no heap bits read gives exactness on the other
reader, at every node. -/
theorem every_exactAt_agree {t : Tree} (hn : t.Every fun f σ => ∀ e ∈ (Tree.node f σ [] []).events P, e.NoRead)
    (ha : t.Every (HeapAgree P rd rd')) (hx : t.Every (ExactAt P rd)) : t.Every (ExactAt P rd') :=
  ((hn.and ha).and hx).mono fun _ _ h => ExactAt.agree h.1.1 h.1.2 h.2

/-- An atom's pops read the same on readers agreeing at its heap hint words. -/
theorem atom_pops_agree (a : Atom) (ha : ∀ x ∈ Ev.hintAddrs σ (.atom a), rd x = rd' x) :
    a.pops rd σ = a.pops rd' σ := by
  cases a with
  | hint h =>
    cases h with
    | witness s d =>
      simp only [Atom.pops, Hint.pops]
      rw [words_agree (d := d) rfl ha]
    | _ => rfl
  | _ => rfl

theorem splice_agree : ∀ (es : List Ev) (ks : List (List Pop)),
    (∀ e ∈ es, ∀ x ∈ Ev.hintAddrs σ e, rd x = rd' x) → splice rd σ es ks = splice rd' σ es ks
  | [], _, _ => rfl
  | .atom a :: es, ks, ha => by
    rw [splice, splice, atom_pops_agree a (ha _ List.mem_cons_self),
      splice_agree es ks fun e he => ha e (List.mem_cons_of_mem _ he)]
  | .inK _ :: es, ks, ha => by
    rw [splice, splice]; exact splice_agree es ks fun e he => ha e (List.mem_cons_of_mem _ he)
  | .call .. :: es, ks, ha => by
    rw [splice, splice, splice_agree es ks.tail fun e he => ha e (List.mem_cons_of_mem _ he)]
  | .skip .. :: es, ks, ha => by
    rw [splice, splice, splice_agree es ks.tail fun e he => ha e (List.mem_cons_of_mem _ he)]

mutual
/-- **A tree pops the same on readers agreeing at every node's heap hint words.** -/
theorem pops_agree : ∀ (t : Tree), t.Every (HeapAgree P rd rd') → t.pops P rd = t.pops P rd'
  | .node f σ bufs kids, h => by
    rw [Tree.every_node] at h
    rw [Tree.pops, Tree.pops, popsKids_agree kids h.2]
    exact splice_agree _ _ fun e he x hx => h.1 x (List.mem_flatMap.mpr ⟨e, he, hx⟩)
  | .phantom .., _ => by rw [Tree.pops, Tree.pops]

/-- `pops_agree` for the callees. -/
theorem popsKids_agree : ∀ (ks : List Tree), Tree.EveryKids (HeapAgree P rd rd') ks →
    Tree.popsKids P rd ks = Tree.popsKids P rd' ks
  | [], _ => by rw [Tree.popsKids, Tree.popsKids]
  | k :: ks, h => by
    rw [Tree.EveryKids] at h
    rw [Tree.popsKids, Tree.popsKids, pops_agree k h.1, popsKids_agree ks h.2]
end

end Agree

/-! ## Every node from every instance -/

section Insts

variable {fs : FnId → ℕ} {lp : FnId → Bool} {H : Inst → ℕ → E × E} {Q : FnId → Val → Prop}

mutual
/-- **A node predicate at each placed instance holds at every node.** -/
theorem every_of_insts : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E),
    (∀ I ∈ t.insts fs lp H p hdr, ∀ f σ bufs kids, I.t = .node f σ bufs kids → Q f σ) → t.Every Q
  | .node f σ bufs kids, p, hdr, h => by
    rw [insts_node] at h
    rw [Tree.every_node]
    exact ⟨h _ List.mem_cons_self f σ bufs kids rfl,
      everyKids_of_insts kids (kidPos fs lp p f bufs (kids.map (Tree.sz fs lp))) _ 0 length_kidPos_kids
        fun I hI => h I (List.mem_cons_of_mem _ hI)⟩
  | .phantom .., _, _, _ => Tree.every_phantom

/-- `every_of_insts` for the callees. -/
theorem everyKids_of_insts : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (J : Inst) (j : ℕ),
    ps.length = ks.length →
      (∀ I ∈ Tree.instsKids fs lp H J j ps ks, ∀ f σ bufs kids, I.t = .node f σ bufs kids → Q f σ) →
        Tree.EveryKids Q ks
  | [], _, _, _, _, _ => by rw [Tree.EveryKids]; trivial
  | _ :: _, [], _, _, hl, _ => absurd hl (by simp)
  | k :: ks, p :: ps, J, j, hl, h => by
    rw [instsKids_cons] at h
    rw [Tree.EveryKids]
    exact ⟨every_of_insts k p _ fun I hI => h I (List.mem_append_left _ hI),
      everyKids_of_insts ks ps J (j + 1) (by simpa using hl) fun I hI => h I (List.mem_append_right _ hI)⟩
end

end Insts

/-! ## The re-choice keeping every value -/

section Keep

variable {P : Core.Program} {fs : FnId → ℕ}

mutual
/-- **Re-choosing each temporary as its own value keeps the tree.** -/
theorem retemp_keep : ∀ (t : Tree) (pos : ℕ × ℕ), t.retemp P fs (fun _ _ σ v => σ v) pos = t
  | .node f σ bufs kids, pos => by
    rw [retemp_node, retempKids_keep]
    congr 1
    funext v
    simp only [retempVal, ite_self]
  | .phantom .., _ => retemp_phantom

/-- `retemp_keep` for the callees. -/
theorem retempKids_keep : ∀ (ps : List (ℕ × ℕ)) (ks : List Tree),
    Tree.retempKids P fs (fun _ _ σ v => σ v) ps ks = ks
  | _, [] => retempKids_nil
  | [], _ :: _ => by rw [Tree.retempKids]
  | p :: ps, k :: ks => by rw [retempKids_cons, retemp_keep k p, retempKids_keep ps ks]
end

end Keep

end
end LeanVM.Guest.Memory
