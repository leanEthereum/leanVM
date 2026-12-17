/-
  LeanVM.Guest.Memory.CanonKeep

  What the canonical tree keeps: it is valid on the same reader and has the same name, size, `HeapBuf`s,
  placement, data and loads, and its dead values are canonical at every instance.
-/

module

public import LeanVM.Guest.Memory.Canon

/-!
# The canonical tree keeps the tree's properties

`Tree.canon D` changes only dead values, which no event names but a `KECCAK` atom as its second output, so a path
event other than a `KECCAK` names the same values (`EvAgreeK`), and the allocations, placements, runs and loads of a
path, which are no `KECCAK`, are unchanged. The reader never changes.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-! ## Congruences on the events but a `KECCAK` -/

/-- A path whose events' values agree under two valuations, a `KECCAK` atom's apart. -/
def EvAgreeK (σ σ' : Val) (es : List Ev) : Prop :=
  ∀ e ∈ es, (∀ ins outs fl, e ≠ .atom (.keccak ins outs fl)) → ∀ v ∈ e.uses, σ' v = σ v

section Congr

variable {σ σ' : Val}

theorem allocs_congrK {es : List Ev} (h : EvAgreeK σ σ' es) : allocs σ' es = allocs σ es := by
  refine filterMap_congr' fun e he => ?_
  rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _⟩ | _⟩ | _ | _ | _ <;>
    try rfl
  rename_i d s
  simp only [Ev.alloc?, h _ he (fun _ _ _ ↦ by simp) s (by simp [Ev.uses, atomUses, hintUses])]

theorem allocDsts_congrK {es : List Ev} (h : EvAgreeK σ σ' es) :
    (allocDsts es).map σ' = (allocDsts es).map σ := by
  refine List.map_congr_left fun d hd => ?_
  obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
  rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _⟩ | _⟩ | _ | _ | _ <;>
    simp only [Ev.allocDst?, reduceCtorEq, Option.some.injEq] at hed
  · subst hed; exact h _ he (fun _ _ _ ↦ by simp) _ (by simp [Ev.uses, atomUses, hintUses])
  · subst hed; exact h _ he (fun _ _ _ ↦ by simp) _ (by simp [Ev.uses, atomUses, hintUses])

theorem addrs_congrK {es : List Ev} (h : EvAgreeK σ σ' es) : ∀ q ∈ addrs es, σ' q.1 = σ q.1 := by
  intro q hq
  obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hq
  rcases e with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨p, _ | ⟨r, rs⟩⟩ | _ | _⟩ | _ | _ | _ <;>
    simp only [Ev.addr?, reduceCtorEq, Option.some.injEq] at heq
  subst heq
  exact h _ he (fun _ _ _ ↦ by simp) p (by simp [Ev.uses, atomUses])

theorem loadAddrs_congrK {es : List Ev} (h : EvAgreeK σ σ' es) : loadAddrs σ' es = loadAddrs σ es := by
  refine filterMap_congr' fun e he => ?_
  cases e with
  | atom a =>
      cases a with
      | load d p off => simp only [Ev.loadAddr?, h _ he (fun _ _ _ ↦ by simp) p (by simp [Ev.uses, atomUses])]
      | _ => rfl
  | _ => rfl

end Congr

/-! ## The canonical tree's shape -/

variable {P : Core.Program} {fs : FnId → ℕ} {lp : FnId → Bool} {D : FnId → List V}

theorem name_canon : ∀ t : Tree, (t.canon D).name = t.name
  | .node .. => by rw [canon_node]; rfl
  | .phantom .. => by rw [canon_phantom]

mutual
theorem sz_canon : ∀ t : Tree, (t.canon D).sz fs lp = t.sz fs lp
  | .node f σ bufs kids => by
      rw [canon_node, Tree.sz, Tree.sz, total_node, total_node, block_node, block_node,
        ← sum_map_sz (lp := lp), ← sum_map_sz (lp := lp) kids, map_sz_canonKids kids]
  | .phantom .. => by rw [canon_phantom]

theorem map_sz_canonKids : ∀ ks : List Tree,
    (Tree.canonKids D ks).map (Tree.sz fs lp) = ks.map (Tree.sz fs lp)
  | [] => by rw [canonKids_nil]
  | k :: ks => by
      rw [canonKids_cons, List.map_cons, List.map_cons, sz_canon k, map_sz_canonKids ks]
end

theorem total_canon (t : Tree) : (t.canon D).total fs = t.total fs :=
  congrArg Prod.fst (sz_canon (lp := fun _ ↦ false) t)

theorem block_canon (t : Tree) : (t.canon D).block fs lp = t.block fs lp :=
  congrArg Prod.snd (sz_canon t)

/-- A canonical instance's events are the old ones, on a program whose dead values are `D`. -/
theorem events_canon_any (hD : ProgDeadOk P D) {f : FnId} {σ : Val} {bufs bufs' : List ℕ} {ks ks' : List Tree} :
    (Tree.node f (canonVal D f σ) bufs ks).events P = (Tree.node f σ bufs' ks').events P := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : P.find? f with
  | none => rfl
  | some fn => dsimp only; rw [walk_canon hD hf]

/-! ## Validity -/

variable {rd : Reader}

mutual
/-- **The canonical tree is valid** on the same reader. -/
theorem canon_valid (hD : ProgDeadOk P D) : ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets →
    (t.canon D).Valid P rd args rets
  | .node f σ bufs kids, args, rets, ⟨fn, hf, hp, es, vs, hw, hr, hes, hk⟩ => by
      have hag := evAgreeK_canon hD hf hw
      rw [canon_node]
      refine ⟨fn, hf, by rw [canon_params hD hf]; exact hp, es, vs, by rw [walk_canon hD hf]; exact hw,
        by rw [canon_rets hD hf hw]; exact hr, events_holds_canon hD hf hw hes, ?_⟩
      refine canonKids_valid hD kids σ _ (calls es) (fun c hc v hv => ?_) hk
      obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hc
      cases e with
      | call g a r =>
          cases hce
          exact hag _ he (fun _ _ _ ↦ by simp) v (by simpa [Ev.uses] using hv)
      | skip g a =>
          cases hce
          exact hag _ he (fun _ _ _ ↦ by simp) v (by simpa [Ev.uses] using hv)
      | atom _ => simp [Ev.call?] at hce
      | inK _ => simp [Ev.call?] at hce
  | .phantom .., _, _, h => h.elim

/-- `canon_valid` for the callees. -/
theorem canonKids_valid (hD : ProgDeadOk P D) : ∀ (ks : List Tree) (σ σ' : Val) (cs : List Call),
    (∀ c ∈ cs, ∀ v ∈ c.args ++ c.rets, σ' v = σ v) → Tree.KidsValid P rd σ cs ks →
      Tree.KidsValid P rd σ' cs (Tree.canonKids D ks)
  | [], _, _, [], _, _ => by rw [canonKids_nil]; trivial
  | k :: ks, σ, σ', c :: cs, hag, ⟨hn, hc, hks⟩ => by
      rw [canonKids_cons]
      have hargs : c.args.map σ' = c.args.map σ :=
        List.map_congr_left fun v hv => hag c List.mem_cons_self v (List.mem_append_left _ hv)
      have hrets : c.rets.map σ' = c.rets.map σ :=
        List.map_congr_left fun v hv => hag c List.mem_cons_self v (List.mem_append_right _ hv)
      refine ⟨by rw [name_canon]; exact hn, ?_, canonKids_valid hD ks σ σ' cs
        (fun c' hc' => hag c' (List.mem_cons_of_mem _ hc')) hks⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc ⊢
        rw [hargs, hrets]
        exact canon_valid hD k hc
      · rw [ite_eq_right ht] at hc ⊢
        obtain ⟨⟨f, σk, rfl⟩, hph⟩ := hc
        rw [canon_phantom, hargs]
        exact ⟨⟨f, σk, rfl⟩, hph⟩
  | [], _, _, _ :: _, _, h => h.elim
  | _ :: _, _, _, [], _, h => h.elim
end

/-! ## What a canonical valid tree keeps -/

section Keep

variable {cert : FnId → V → ℕ}

mutual
theorem bufsOk_canon (hD : ProgDeadOk P D) : ∀ (t : Tree) {args rets : List E}, t.Valid P rd args rets →
    t.BufsOk P → (t.canon D).BufsOk P
  | .node f σ bufs kids, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hk⟩, hb => by
      rw [Tree.BufsOk, events_node hf hw] at hb
      rw [canon_node, Tree.BufsOk, events_canon_any hD (bufs' := bufs) (ks' := kids),
        events_node hf hw (bufs := bufs) (kids := kids), allocs_congrK (evAgreeK_canon hD hf hw)]
      exact ⟨hb.1, bufsOkKids_canon hD kids σ (calls es) hk hb.2⟩
  | .phantom .., _, _, _, _ => by rw [canon_phantom, Tree.BufsOk]; trivial

theorem bufsOkKids_canon (hD : ProgDeadOk P D) : ∀ (ks : List Tree) (σ : Val) (cs : List Call),
    Tree.KidsValid P rd σ cs ks → Tree.BufsOkKids P ks → Tree.BufsOkKids P (Tree.canonKids D ks)
  | [], _, _, _, _ => by rw [canonKids_nil, Tree.BufsOkKids]; trivial
  | k :: ks, σ, c :: cs, ⟨_, hc, hks⟩, hb => by
      rw [Tree.BufsOkKids] at hb
      rw [canonKids_cons, Tree.BufsOkKids]
      refine ⟨?_, bufsOkKids_canon hD ks σ cs hks hb.2⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        exact bufsOk_canon hD k hc hb.1
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σk, rfl⟩, -⟩ := hc
        rw [canon_phantom, Tree.BufsOk]; trivial
  | _ :: _, _, [], h, _ => h.elim
end

mutual
theorem placed_canon (hD : ProgDeadOk P D) : ∀ (t : Tree) (pos : ℕ × ℕ) {args rets : List E},
    t.Valid P rd args rets → t.Placed P fs cert pos → (t.canon D).Placed P fs cert pos
  | .node f σ bufs kids, pos, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hk⟩, hp => by
      rw [placed_node, events_node hf hw] at hp
      have hag := evAgreeK_canon hD hf hw
      rw [canon_node, placed_node, events_canon_any hD (bufs' := bufs) (ks' := kids),
        events_node hf hw (bufs := bufs) (kids := kids), map_sz_canonKids]
      refine ⟨⟨by rw [allocDsts_congrK hag]; exact hp.1.1, fun q hq => by
        rw [addrs_congrK hag q hq]; exact hp.1.2 q hq⟩, ?_⟩
      exact placedKids_canon hD kids σ (calls es) _ hk hp.2
  | .phantom .., pos, _, _, _, _ => by rw [canon_phantom]; exact placed_phantom

theorem placedKids_canon (hD : ProgDeadOk P D) : ∀ (ks : List Tree) (σ : Val) (cs : List Call)
    (ps : List (ℕ × ℕ)), Tree.KidsValid P rd σ cs ks → Tree.PlacedKids P fs cert ps ks →
      Tree.PlacedKids P fs cert ps (Tree.canonKids D ks)
  | [], _, _, _, _, _ => by rw [canonKids_nil]; exact placedKids_nil
  | _ :: _, _, _, [], _, h => by rw [Tree.canonKids]; exact h
  | k :: ks, σ, c :: cs, p :: ps, ⟨_, hc, hks⟩, hp => by
      rw [placedKids_cons] at hp
      rw [canonKids_cons, placedKids_cons]
      refine ⟨?_, placedKids_canon hD ks σ cs ps hks hp.2⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        exact placed_canon hD k p hc hp.1
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σk, rfl⟩, -⟩ := hc
        rw [canon_phantom]; exact placed_phantom
  | _ :: _, _, [], _ :: _, h, _ => h.elim
end

mutual
theorem data_canon (hD : ProgDeadOk P D) : ∀ (t : Tree) (pos : ℕ × ℕ) (i : ℕ),
    (t.canon D).Data P fs cert pos i ↔ t.Data P fs cert pos i
  | .node f σ bufs kids, pos, i => by
      rw [canon_node, data_node, data_node, events_canon_any hD (bufs' := bufs) (ks' := kids),
        map_sz_canonKids, dataKids_canon hD kids _ i]
  | .phantom .., pos, i => by rw [canon_phantom]

theorem dataKids_canon (hD : ProgDeadOk P D) : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (i : ℕ),
    Tree.DataKids P fs cert ps (Tree.canonKids D ks) i ↔ Tree.DataKids P fs cert ps ks i
  | [], _, i => by rw [canonKids_nil]
  | k :: ks, [], i => by rw [canonKids_cons, Tree.DataKids, Tree.DataKids]
  | k :: ks, p :: ps, i => by
      rw [canonKids_cons, dataKids_cons, dataKids_cons, data_canon hD k p i, dataKids_canon hD ks ps i]
end

mutual
theorem loadsIn_canon (hD : ProgDeadOk P D) : ∀ (t : Tree) (R : ℕ → Prop) (pos : ℕ × ℕ) {args rets : List E},
    t.Valid P rd args rets → t.LoadsIn P fs cert R pos → (t.canon D).LoadsIn P fs cert R pos
  | .node f σ bufs kids, R, pos, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hk⟩, hl => by
      have hag := evAgreeK_canon hD hf hw
      rw [loadsIn_node, events_node hf hw] at hl
      have hd : ∀ i, (Tree.node f (canonVal D f σ) bufs (Tree.canonKids D kids)).Data P fs cert pos i ↔
          (Tree.node f σ bufs kids).Data P fs cert pos i := fun i => by
        rw [← canon_node]; exact data_canon hD _ pos i
      rw [canon_node, loadsIn_node, events_canon_any hD (bufs' := bufs) (ks' := kids),
        events_node hf hw (bufs := bufs) (kids := kids), map_sz_canonKids, loadAddrs_congrK hag]
      refine ⟨fun A hA => ?_, ?_⟩
      · obtain ⟨i, hi, h⟩ := hl.1 A hA
        exact ⟨i, hi, h.imp_left (hd i).mpr⟩
      · exact loadsInKids_mono _ _ (fun i h => h.imp_left (hd i).mpr)
          (loadsInKids_canon hD kids σ (calls es) _ _ hk hl.2)
  | .phantom .., _, pos, _, _, _, _ => by rw [canon_phantom]; exact loadsIn_phantom

theorem loadsInKids_canon (hD : ProgDeadOk P D) : ∀ (ks : List Tree) (σ : Val) (cs : List Call) (R : ℕ → Prop)
    (ps : List (ℕ × ℕ)), Tree.KidsValid P rd σ cs ks → Tree.LoadsInKids P fs cert R ps ks →
      Tree.LoadsInKids P fs cert R ps (Tree.canonKids D ks)
  | [], _, _, _, _, _, _ => by rw [canonKids_nil]; exact loadsInKids_nil
  | _ :: _, _, _, _, [], _, h => by rw [Tree.canonKids]; exact h
  | k :: ks, σ, c :: cs, R, p :: ps, ⟨_, hc, hks⟩, hl => by
      rw [loadsInKids_cons] at hl
      rw [canonKids_cons, loadsInKids_cons]
      refine ⟨?_, loadsInKids_canon hD ks σ cs R ps hks hl.2⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        exact loadsIn_canon hD k R p hc hl.1
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σk, rfl⟩, -⟩ := hc
        rw [canon_phantom]; exact loadsIn_phantom
  | _ :: _, _, [], _, _ :: _, h, _ => h.elim
end

end Keep

/-! ## The dead values of the canonical tree -/

variable (D) in
mutual
/-- **Every instance's dead values are canonical words**, hence slots (`slotTail_canonE`). -/
def _root_.LeanVM.Core.Memory.Tree.DeadCanon : Tree → Prop
  | .node f σ _ kids => (∀ v ∈ D f, ∃ w, σ v = canonE w) ∧ LeanVM.Core.Memory.Tree.DeadCanonKids kids
  | .phantom .. => True

/-- `LeanVM.Core.Memory.Tree.DeadCanon` of the callees. -/
def _root_.LeanVM.Core.Memory.Tree.DeadCanonKids : List Tree → Prop
  | [] => True
  | k :: ks => k.DeadCanon ∧ LeanVM.Core.Memory.Tree.DeadCanonKids ks
end

mutual
/-- **The canonical tree's dead values are canonical.** -/
theorem deadCanon_canon : ∀ t : Tree, (t.canon D).DeadCanon D
  | .node f σ bufs kids => by
      rw [canon_node, Tree.DeadCanon]
      exact ⟨fun v hv => ⟨σ v, by simp [canonVal, hv]⟩, deadCanonKids_canon kids⟩
  | .phantom .. => by rw [canon_phantom, Tree.DeadCanon]; trivial

theorem deadCanonKids_canon : ∀ ks : List Tree, Tree.DeadCanonKids D (Tree.canonKids D ks)
  | [] => by rw [canonKids_nil, Tree.DeadCanonKids]; trivial
  | k :: ks => by
      rw [canonKids_cons, Tree.DeadCanonKids]
      exact ⟨deadCanon_canon k, deadCanonKids_canon ks⟩
end

end

end LeanVM.Guest.Memory
