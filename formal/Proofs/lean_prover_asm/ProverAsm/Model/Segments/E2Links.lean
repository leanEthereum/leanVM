module

public import ProverAsm.Model.Segments.E3Links

/-!
# The merge's links (E2c's `hl`, `hr` and E3's `hm1Linked`)

The links the merge starts from, `mergeMem0'`'s, join linked cells and go back (`hl_of`,
`hr_of`); a linked cell outside the later segments has a link in the replay's result
(`hm1Linked_of`). Two sources of links: the merged memory `m`'s, which `MergeRel` relates to the
serial `t`'s, under a statement's memory; and segment `c`'s own cells' links, which a segment's
walk keeps symmetric between linked cells (`LinkSym`, `E3Links.lean`), with each own linked cell
holding one (`OwnLinked`).
-/

namespace ProverAsm.Model.Execute.Mem

open LeanVM LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## A memory's linked cells have links, on some cells -/


variable {T : Type} {X : Nat → Prop} {m m' : Mem T}

/-- **A linked cell of `X` has a link.** -/
def LinkedOn (X : Nat → Prop) (m : Mem T) : Prop :=
  ∀ x, X x → (m.cells x).state = .linked → ∃ z, z ∈ m.links x

theorem LinkedOn.ensure (h : m.LinkedOn X) (c : Nat) : (m.ensure c).LinkedOn X := by
  intro x hX hx
  rw [Execute.Mem.cells_ensure] at hx
  rw [Execute.Mem.links_ensure]
  exact h x hX hx

theorem LinkedOn.store {c : Nat} {v : E} {b : Bool} (h : m.LinkedOn X)
    (hs : m.store c v = .ok (b, m')) :
    m'.LinkedOn X ∧ (m'.cells c).state = .written ∧ ∀ i, i ≠ c → m'.cells i = m.cells i := by
  rw [Execute.store_eq] at hs
  split at hs
  · cases hs
  · cases hs
    refine ⟨fun x hX hx ↦ ?_, by simp, fun i hi ↦ by simp [hi]⟩
    simp only [Execute.Mem.cells_setCell, Execute.Mem.cells_ensure] at hx
    split at hx
    · cases hx
    · simpa using h x hX hx

theorem LinkedOn.spreadTo {v : E} : ∀ {ps todo todo' : List Nat} {m m' : Mem T},
    m.LinkedOn X → (∀ c ∈ todo, (m.cells c).state ≠ .linked) →
    Mem.spreadTo v ps (todo, m) = .ok (todo', m') →
    m'.LinkedOn X ∧ ∀ c ∈ todo', (m'.cells c).state ≠ .linked
  | [], _, _, _, _, h, ht, hs => by cases hs; exact ⟨h, ht⟩
  | p :: ps, todo, todo', m, m', h, ht, hs => by
    rw [Execute.Mem.spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      obtain ⟨h1, hp, hother⟩ := h.store hst
      refine LinkedOn.spreadTo h1 ?_ hs
      have ht1 : ∀ c ∈ todo, (m1.cells c).state ≠ .linked := fun c hc ↦ by
        by_cases hcp : c = p
        · subst hcp; rw [hp]; exact fun h ↦ by cases h
        · rw [hother c hcp]; exact ht c hc
      split
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [hp]; exact fun h ↦ by cases h
        · exact ht1 c hc
      · exact ht1

theorem LinkedOn.spreadLoop {v : E} : ∀ (n : Nat) {todo : List Nat} {m m' : Mem T},
    m.LinkedOn X → (∀ c ∈ todo, (m.cells c).state ≠ .linked) →
    Mem.spreadLoop v n todo m = .ok m' → m'.LinkedOn X
  | 0, _, _, _, h, _, hs => by cases hs; exact h
  | n + 1, todo, m, m', h, ht, hs => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [Execute.Mem.spreadLoop_nil] at hs; cases hs; exact h
    · rw [Execute.Mem.spreadLoop_cons] at hs
      split at hs
      · cases hs
      · rename_i todo1 m1 hst
        have hq : (m.setLinks q []).LinkedOn X := by
          intro x hX hx
          rw [Execute.Mem.cells_setLinks] at hx
          have hxq : x ≠ q := fun hxq ↦ ht q List.mem_cons_self (hxq ▸ hx)
          obtain ⟨z, hz⟩ := h x hX hx
          exact ⟨z, by simp [hxq, hz]⟩
        obtain ⟨h1, ht1⟩ := hq.spreadTo
          (fun c hc ↦ by rw [Execute.Mem.cells_setLinks]; exact ht c (List.mem_cons_of_mem _ hc))
          hst
        exact LinkedOn.spreadLoop n h1 ht1 hs

theorem LinkedOn.put {c : Nat} {v : E} (h : m.LinkedOn X) (hs : m.put c v = .ok m') :
    m'.LinkedOn X := by
  rw [Execute.put_eq] at hs
  split at hs
  · cases hs
  · rename_i b m1 hst
    obtain ⟨h1, hc, -⟩ := h.store hst
    split at hs
    · exact h1.spreadLoop _ (fun c' hc' ↦ by
        rw [List.mem_singleton.1 hc', hc]; exact fun h ↦ by cases h) hs
    · cases hs; exact h1

theorem LinkedOn.linkTo (h : m.LinkedOn X) (x y : Nat) : (m.linkTo x y).LinkedOn X := by
  have he := h.ensure x
  unfold Mem.linkTo
  dsimp only
  generalize hm1 : (if ((m.ensure x).cells x).state = .unwritten then
    (m.ensure x).setCell x { (m.ensure x).cells x with state := .linked } else m.ensure x) = m1
  have hl1 : m1.links = (m.ensure x).links := by subst hm1; split <;> rfl
  have hc1 : ∀ i, i ≠ x → m1.cells i = (m.ensure x).cells i := by
    intro i hi; subst hm1; split <;> simp [hi]
  intro z hX hz
  by_cases hzx : z = x
  · subst hzx; exact ⟨y, by simp⟩
  · simp only [Execute.Mem.cells_setLinks, hc1 z hzx] at hz
    obtain ⟨w, hw⟩ := he z hX hz
    rw [Execute.Mem.links_ensure] at hw
    exact ⟨w, by simp [hzx, hl1, hw]⟩

theorem LinkedOn.derefCell {a2 a3 : Nat} (h : m.LinkedOn X) (hs : m.derefCell a2 a3 = .ok m') :
    m'.LinkedOn X := by
  unfold Mem.derefCell at hs
  split at hs
  · exact h.put hs
  · split at hs
    · exact h.put hs
    · cases hs; exact (h.linkTo a2 a3).linkTo a3 a2

theorem LinkedOn.replay {skip : Nat → Bool} {e : Segments.Event} (h : m.LinkedOn X)
    (hr : Segments.replay skip m e = some m') : m'.LinkedOn X := by
  cases e with
  | put c v =>
    simp only [Segments.replay] at hr
    split at hr
    · cases hr; exact h
    · rcases hp : m.put c v with _ | m1
      · rw [hp] at hr; cases hr
      · rw [hp] at hr; cases hr; exact h.put hp
  | link a b =>
    simp only [Segments.replay] at hr
    split at hr
    · rcases hp : m.derefCell a b with _ | m1
      · rw [hp] at hr; cases hr
      · rw [hp] at hr; cases hr; exact h.derefCell hp
    · cases hr
    · split at hr
      · cases hr; exact h
      · cases hr
  | unwritten c =>
    simp only [Segments.replay] at hr
    split at hr
    · cases hr; exact h
    · cases hr

theorem LinkedOn.replayAll {skip : Nat → Bool} :
    ∀ {evs : List Segments.Event} {m m' : Mem T}, m.LinkedOn X →
      evs.foldlM (Segments.replay skip) m = some m' →
      m'.LinkedOn X
  | [], m, m', h, hr => by cases hr; exact h
  | e :: evs, m, m', h, hr => by
    simp only [List.foldlM_cons] at hr
    rcases he : Segments.replay skip m e with _ | m1
    · rw [he] at hr; cases hr
    · rw [he] at hr
      exact LinkedOn.replayAll (h.replay he) hr


end

end ProverAsm.Model.Execute.Mem

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  MemRel Preserves Arms)

@[expose] public section

/-! ## A segment's own linked cells have links -/

namespace SegMem

variable {T : Type}

/-- **An own linked cell has a link.** -/
def OwnLinked (s : SegMem T) : Prop :=
  ∀ k, s.own k = true → (s.view k).state = .linked → s.seg.links k ≠ []

/-- `t` keeps `s`'s own ranges, and a cell linked in `t` was linked in `s` with no fewer links,
or has a link. -/
def LinkedKeeps (s t : SegMem T) : Prop :=
  t.seg.own = s.seg.own ∧ ∀ k, (t.view k).state = .linked →
    ((s.view k).state = .linked ∧ (s.seg.links k ≠ [] → t.seg.links k ≠ [])) ∨
      t.seg.links k ≠ []

theorem LinkedKeeps.refl (s : SegMem T) : LinkedKeeps s s := ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩

theorem LinkedKeeps.trans {s t u : SegMem T} (h : LinkedKeeps s t) (h' : LinkedKeeps t u) :
    LinkedKeeps s u := by
  refine ⟨h'.1.trans h.1, fun k hk ↦ ?_⟩
  rcases h'.2 k hk with ⟨ht, hl⟩ | hl
  · rcases h.2 k ht with ⟨hs, hl'⟩ | hl'
    · exact .inl ⟨hs, hl ∘ hl'⟩
    · exact .inr (hl hl')
  · exact .inr hl

theorem LinkedKeeps.ownLinked {s t : SegMem T} (h : LinkedKeeps s t) (hs : s.OwnLinked) :
    t.OwnLinked := by
  intro k ho hk
  have ho' : s.own k = true := by simpa [SegMem.own, h.1] using ho
  rcases h.2 k hk with ⟨hl, hl'⟩ | hl
  · exact hl' (hs k ho' hl)
  · exact hl

theorem SameLinks.linkedKeeps {s t : SegMem T} (h : SameLinks s t) (ho : t.seg.own = s.seg.own) :
    LinkedKeeps s t :=
  ⟨ho, fun k hk ↦ .inl ⟨(h.2 k).symm.trans hk, fun hl ↦ h.1 ▸ hl⟩⟩

theorem TrGrows.sameLinks_keeps {s t : SegMem T} (h : SameLinks s t) (h' : TrGrows s t) :
    LinkedKeeps s t := h.linkedKeeps h'.own

/-- A store makes no cell linked and keeps the links. -/
theorem store_keeps (s : SegMem T) (c : Nat) (v : E) : LinkedKeeps s (s.store c v).2 := by
  obtain ⟨hl, hk, hp, -⟩ := store_state s c v
  refine ⟨(store_tr s c v).own, fun k hlk ↦ .inl ⟨?_, fun h ↦ hl ▸ h⟩⟩
  by_cases hkc : k = c
  · subst hkc
    rcases hp with hp | hp
    · rw [← hp]; exact hlk
    · rw [hp] at hlk; cases hlk
  · rw [← hk k hkc]; exact hlk

/-- A spread's pass, its stack not linked: keeps the stack and its links unlinked. -/
theorem spreadTo_keeps (v : E) : ∀ (ps todo : List Nat) (s : SegMem T),
    (∀ q ∈ todo, (s.view q).state ≠ .linked) →
    LinkedKeeps s (spreadTo v ps (todo, s)).2 ∧
      ∀ q ∈ (spreadTo v ps (todo, s)).1, ((spreadTo v ps (todo, s)).2.view q).state ≠ .linked
  | [], _, s, h => ⟨LinkedKeeps.refl s, h⟩
  | p :: ps, todo, s, h => by
    rw [spreadTo_cons]
    obtain ⟨hl, hk, hp, hb⟩ := store_state s p v
    have h1 : ∀ q ∈ (if (s.store p v).1 then p :: todo else todo),
        ((s.store p v).2.view q).state ≠ .linked := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨x, hx, hxs, hxl⟩ := store_view s q v
        rw [hx]
        simp only [setAt, ↓reduceIte]
        split at hq
        · rename_i hlk
          rw [(hxl hlk).2]; nofun
        · rcases hxs with rfl | hw
          · exact h q hq
          · rw [hw]; nofun
      · rw [hk q hqp]
        have : q ∈ todo := by
          split at hq
          · rcases List.mem_cons.1 hq with rfl | hq
            · exact absurd rfl hqp
            · exact hq
          · exact hq
        exact h q this
    obtain ⟨g1, g2⟩ := spreadTo_keeps v ps _ _ h1
    exact ⟨(store_keeps s p v).trans g1, g2⟩

theorem spreadLoop_keeps (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    (∀ q ∈ todo, (s.view q).state ≠ .linked) → LinkedKeeps s (spreadLoop v n todo s)
  | 0, _, s, _ => LinkedKeeps.refl s
  | _ + 1, [], s, _ => by rw [spreadLoop_nil]; exact LinkedKeeps.refl s
  | n + 1, c :: todo, s, h => by
    rw [spreadLoop_cons]
    have hc : LinkedKeeps s (s.clearLinks c) := by
      refine ⟨rfl, fun k hk ↦ .inl ⟨hk, fun hl ↦ ?_⟩⟩
      have hkc : k ≠ c := fun e ↦ h c List.mem_cons_self (e ▸ hk)
      simpa [clearLinks, setAt, hkc] using hl
    obtain ⟨g1, g2⟩ := spreadTo_keeps v (s.seg.links c) todo (s.clearLinks c)
      fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact hc.trans (g1.trans (spreadLoop_keeps v n _ _ g2))

theorem put_keeps (s : SegMem T) (c : Nat) (v : E) : LinkedKeeps s (s.put c v) := by
  unfold put
  dsimp only
  have h0 : LinkedKeeps s (s.ensure c) := ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩
  refine h0.trans ?_
  have hs := store_keeps (s.ensure c) c v
  obtain ⟨-, -, hp, hb⟩ := store_state (s.ensure c) c v
  obtain ⟨x, hx, -, hxl⟩ := store_view (s.ensure c) c v
  generalize hr : (s.ensure c).store c v = r at hs hp hb hx hxl
  obtain ⟨l, s2⟩ := r
  dsimp only at hs hp hb hx hxl ⊢
  refine hs.trans ?_
  split
  · rename_i hlk
    refine spreadLoop_keeps v _ [c] s2 fun q hq ↦ ?_
    rw [List.mem_singleton.1 hq, hx]
    simp only [setAt, ↓reduceIte, (hxl hlk).2]
    nofun
  · exact LinkedKeeps.refl _

/-- `linkTo x` gives `x` a link, and makes no other cell linked. -/
theorem linkTo_keeps (s : SegMem T) (x y : Nat) : LinkedKeeps s (s.linkTo x y) := by
  obtain ⟨z, hz⟩ := linkTo_view s x y
  have hl := linkTo_links s x y
  refine ⟨(linkTo_tr s x y).own, fun k hk ↦ ?_⟩
  by_cases hkx : k = x
  · subst hkx
    right
    rw [hl]
    simp [setAt]
  · left
    rw [hz] at hk
    simp only [setAt, hkx, ↓reduceIte] at hk
    refine ⟨hk, fun hne ↦ ?_⟩
    rw [hl]
    simpa [setAt, hkx] using hne

theorem link_keeps (s : SegMem T) (a b : Nat) : LinkedKeeps s (s.link a b) :=
  (linkTo_keeps s a b).trans (linkTo_keeps _ b a)

theorem derefCell_keeps (s : SegMem T) (a b : Nat) : LinkedKeeps s (s.derefCell a b) := by
  rw [derefCell_eq]
  generalize hs0 : (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0
  have h0 : LinkedKeeps s s0 := by
    rw [← hs0]; split
    · exact SameLinks.linkedKeeps (s := s) ⟨rfl, fun _ ↦ rfl⟩ rfl
    · exact LinkedKeeps.refl s
  beta_reduce
  have h1 := (slot_same s0 a).linkedKeeps (slot_tr s0 a).own
  generalize s0.slot a = p1 at h1 ⊢
  obtain ⟨c2, s1⟩ := p1
  have h2 := (slot_same s1 b).linkedKeeps (slot_tr s1 b).own
  generalize s1.slot b = p2 at h2 ⊢
  obtain ⟨c3, s2⟩ := p2
  dsimp only at h1 h2 ⊢
  refine h0.trans (h1.trans (h2.trans ?_))
  split
  · exact put_keeps _ _ _
  · split
    · exact put_keeps _ _ _
    · exact link_keeps _ _ _

/-- **Every segment operation keeps `OwnLinked`.** -/
theorem ownLinked_preserves [GPowTable T] [SharedGPowTable T] :
    Preserves (M := SegMem T) OwnLinked where
  ensure s c h := LinkedKeeps.ownLinked ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩ h
  written s c h := by
    show OwnLinked (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := ((observe_same s c).linkedKeeps (observe_tr s c).own).ownLinked h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show OwnLinked (match s.observe c with | (x, s) => (x.word, s)).2
    have := ((observe_same s c).linkedKeeps (observe_tr s c).own).ownLinked h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := ((read_same s c).linkedKeeps (read_tr s c).own).ownLinked h
  put s c v m' h e := by cases e; exact (put_keeps s c v).ownLinked h
  bump s c h := ((bump_same s c).linkedKeeps (bump_tr s c).own).ownLinked h
  derefCell s a b m' h e := by cases e; exact (derefCell_keeps s a b).ownLinked h
  row s t h := LinkedKeeps.ownLinked ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩ h
  gNote s k h := by
    refine LinkedKeeps.ownLinked (s := s) (t := (s.gNote k)) ?_ h
    unfold gNote; split
    · exact ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩
    · exact ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩
  gGrow s k h := by
    refine LinkedKeeps.ownLinked (s := s) (t := (s.gGrow k)) ?_ h
    unfold gGrow; split
    · exact LinkedKeeps.refl _
    · exact ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩
  gPow s k h := by
    refine LinkedKeeps.ownLinked (s := s) (t := (s.gPow k).2) ?_ h
    unfold gPow; split
    · exact LinkedKeeps.refl _
    · exact ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩
  gLogBelow s x b h := by
    refine LinkedKeeps.ownLinked (s := s) (t := (s.gLogBelow x b).2) ?_ h
    unfold gLogBelow
    split
    · exact LinkedKeeps.refl _
    · split
      · exact LinkedKeeps.refl _
      · exact ⟨rfl, fun _ h ↦ .inl ⟨h, id⟩⟩

end SegMem

/-! ## The merge's links in `mergeInv_step`'s context -/

/-- The links of `mergeMem0'`: `m`'s, and the own cells' links to own cells. -/
theorem mergeMem0'_links {T : Type} {m : Mem T} {seg : Segment} {x y : Nat}
    (h : y ∈ (mergeMem0' m seg).links x) :
    y ∈ m.links x ∨ (seg.ownIn x = true ∧ seg.ownIn y = true ∧ y ∈ seg.links x) := by
  have hu : (mergeUsed m seg).links = m.links := by
    unfold mergeUsed; split <;> simp
  simp only [mergeMem0', hu] at h
  split at h
  · rcases List.mem_append.1 h with h | h
    · exact .inl h
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      exact .inr ⟨by assumption, h2, h1⟩
  · exact .inl h

theorem mergeMem0_cells {T : Type} (m : Mem T) (seg : Segment) :
    (mergeMem0 m seg).cells = m.cells := by
  show (mergeUsed m seg).cells = _
  unfold mergeUsed; split
  · exact Execute.Mem.cells_ensure _
  · rfl

theorem mergeMem0_links {T : Type} {m : Mem T} {seg : Segment} {x y : Nat} :
    y ∈ m.links x ∨ (seg.ownIn x = true ∧ y ∈ seg.links x) → y ∈ (mergeMem0 m seg).links x := by
  have hu : (mergeUsed m seg).links = m.links := by
    unfold mergeUsed; split <;> simp
  intro h
  show y ∈ (if seg.ownIn x then (mergeUsed m seg).links x ++ seg.links x
    else (mergeUsed m seg).links x)
  rw [hu]
  rcases h with h | ⟨ho, h⟩
  · split <;> simp [h]
  · simp [ho, h]

/-- A path of `r` whose steps are paths of `r'` is a path of `r'`. -/
theorem reflTransGen_of_steps {r r' : Nat → Nat → Prop}
    (hs : ∀ a b, r a b → Relation.ReflTransGen r' a b)
    {x y : Nat} (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r' x y := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.trans (hs _ _ hab)

section Step

variable {T : Type} [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] {plan : Plan}
  {threads : Nat} {s v s' m t si si' : WalkState T} {p : Prediction Arg} {n c : Nat}
  {g : SegOut} {gs : List SegOut} {σt : Exec.Mem}

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **A segment's cell is not linked at the dispatch's start**: it has no link there
(`unseenIsEmpty`), and a linked cell has one. -/
theorem segCell_not_linked (hq : prep (execDriver plan) threads s (.ready p n v))
    (hv : v.1.LinkedLinks) {j k : Nat} (hj : j < segmentCount n threads)
    (hkj : SegCells p (bounds n (segmentCount n threads)) j k) :
    ((dispatchStart plan v p n).1.cells k).state ≠ .linked := by
  intro hlk
  have h := segCells_owns hq hj hkj
  obtain ⟨_, _, -, -, -, -, -, -, hun⟩ := prep_ready hq
  have hun' : unseenIsEmpty v p (bounds n (segmentCount n threads)) = true := hun
  unfold unseenIsEmpty at hun'
  simp only [Bool.and_eq_true, List.all_eq_true] at hun'
  have ha : (bounds n (segmentCount n threads)).headD 0 = bound n (segmentCount n threads) 0 := by
    rw [List.headD_eq_getD, bounds_getD (Nat.zero_le _)]
  have hb : (bounds n (segmentCount n threads)).getLastD 0 =
      bound n (segmentCount n threads) (segmentCount n threads) := by
    simp [bounds, List.getLastD_eq_getLast?, List.getLast?_range]
  have f0 := p.start_fp_mono (bound_mono n (segmentCount n threads) (Nat.zero_le j))
  have f1 := p.start_fp_mono
    (bound_mono n (segmentCount n threads) (c := j + 1) (d := segmentCount n threads) hj)
  have n0 := p.start_nextFree_mono (bound_mono n (segmentCount n threads) (Nat.zero_le j))
  have n1 := p.start_nextFree_mono
    (bound_mono n (segmentCount n threads) (c := j + 1) (d := segmentCount n threads) hj)
  have hown : k ∈ cellRange (max (p.start ((bounds n (segmentCount n threads)).headD 0)).fp low)
      (max (p.start ((bounds n (segmentCount n threads)).getLastD 0)).fp low) ++
      cellRange (max (p.start ((bounds n (segmentCount n threads)).headD 0)).nextFree low)
      (max (p.start ((bounds n (segmentCount n threads)).getLastD 0)).nextFree low) := by
    rw [ha, hb]
    unfold Prediction.Owns at h
    simp only [cellRange, List.mem_append, List.mem_range'_1]
    omega
  have hl := hun'.1 k hown
  obtain ⟨z, hz⟩ := hv k hlk
  simp only [List.isEmpty_iff] at hl
  rw [hl] at hz
  cases hz

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **No cell of a segment from `c` on is linked in the serial `t`**: segment `c`'s are as it
started, the dispatch start's or written arguments, and the later ones the dispatch start's. -/
theorem later_t_not_linked (hq : prep (execDriver plan) threads s (.ready p n v))
    (hv : v.1.LinkedLinks)
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hc : c < segmentCount n threads) {k : Nat}
    (hk : Later p (bounds n (segmentCount n threads)) c k) : (t.1.cells k).state ≠ .linked := by
  have hlen : c + 1 < (bounds n (segmentCount n threads)).length := by
    rw [bounds_length]; omega
  by_cases hkc : SegCells p (bounds n (segmentCount n threads)) c k
  · rw [hrel.cellsNow hlen k hkc]
    rcases segInit_cells_cases (dispatchStart plan v p n) p
        (bounds n (segmentCount n threads)) c k with h | ⟨x, hx, h⟩
    · rw [h]; exact segCell_not_linked hq hv hc hkc
    · rw [h]
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rw [(prep_args hq a ha).2]; nofun
  · obtain ⟨j, hj, hj', hkj⟩ := hk
    have hjc : c < j := by
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact absurd hkj hkc
      · exact h
    rw [hrel.cellsAfter k ⟨j, hjc, hj', hkj⟩ hkc]
    exact segCell_not_linked hq hv (by rw [bounds_length] at hj'; omega) hkj

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **A link of `m` joins two cells linked in `m`, out of the segments from `c` on, and goes back
along `m`'s links.** -/
theorem m_link (hq : prep (execDriver plan) threads s (.ready p n v)) (hv : v.1.LinkedLinks)
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hσt : MemRel t.1 σt) (hc : c < segmentCount n threads) {x y : Nat} (h : y ∈ m.1.links x) :
    (m.1.cells x).state = .linked ∧ (m.1.cells y).state = .linked ∧
      Relation.ReflTransGen (fun a b ↦ b ∈ m.1.links a) y x := by
  -- `x` and `y` are one class of the statement's memory without a value.
  obtain ⟨i, hi, hiv, hyi⟩ : ∃ i, σt.clsOf x = some i ∧ (σt.vals[i]?).join = none ∧
      σt.clsOf y = some i := by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨i, hi, hiv⟩ := MemRel.pending_of_linked hσt (hrel.linksSelf x h)
      exact ⟨i, hi, hiv, hi⟩
    · have ht := hrel.linksIn x y h hxy
      obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 ht
      obtain ⟨⟨i, hi, hiv⟩, -⟩ := hσt.links x b hb
      refine ⟨i, hi, hiv, ?_⟩
      clear h hxy
      induction ht with
      | single hab => exact (hσt.links _ _ hab).2.trans hi
      | tail _ hbc ih => exact (hσt.links _ _ hbc).2.trans ih
  have hlx := MemRel.linked_of_cls hσt hi hiv
  have hly := MemRel.linked_of_cls hσt hyi hiv
  have hnx : ¬ Later p (bounds n (segmentCount n threads)) c x := fun hl ↦
    later_t_not_linked hq hv hrel hc hl hlx
  have hny : ¬ Later p (bounds n (segmentCount n threads)) c y := fun hl ↦
    later_t_not_linked hq hv hrel hc hl hly
  refine ⟨by rw [hrel.cellsOut x hnx]; exact hlx, by rw [hrel.cellsOut y hny]; exact hly, ?_⟩
  exact reflTransGen_of_steps (fun a b hab ↦ hrel.linksOut a b hab) (hσt.conn y x i hyi hi hiv)

omit [SharedGPowTable T] in
/-- Segment `c`'s own cell is, in the merged memory, as segment `c` ended. -/
theorem own_m_cells (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hc : c < segmentCount n threads)
    (hoff : MemOff (fun k ↦ ∃ j, 0 + c < j ∧ j + 1 < (bounds n (segmentCount n threads)).length ∧
      SegCells p (bounds n (segmentCount n threads)) j k) si'.1 s'.1) {x : Nat}
    (hx : ownIn (segOwn p (bounds n (segmentCount n threads)) c) x = true) :
    m.1.cells x = si'.1.cells x := by
  have hown := (ownIn_segOwn hc).1 hx
  rw [hrel.cellsLater x ⟨c, le_rfl, by rw [bounds_length]; omega, .inl hx⟩]
  refine hoff.1 x ?_
  rintro ⟨j, hj, hj', hkj⟩
  have hjs : j < segmentCount n threads := by rw [bounds_length] at hj'; omega
  have := owns_unique Ar hq hjs hc (segCells_owns hq hjs hkj) hown
  omega

omit [SharedGPowTable T] in
/-- Segment `c`'s own cells are not linked at its start: the dispatch start's, which are not, or
written arguments. -/
theorem segInit_own_not_linked (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hv : v.1.LinkedLinks) (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    {k : Nat} (hk : ownIn (segOwn p (bounds n (segmentCount n threads)) c) k = true) :
    ((segInit si p (bounds n (segmentCount n threads)) c).1.1.cells k).state ≠ .linked := by
  rcases segInit_cells_cases si p (bounds n (segmentCount n threads)) c k with h | ⟨x, hx, h⟩
  · rw [h]
    have hsk : si.1.cells k = (dispatchStart plan v p n).1.cells k := by
      refine hsi.1 k ?_
      rintro ⟨j, -, hj, hkj⟩
      have hjs : j < segmentCount n threads := by omega
      have := owns_unique Ar hq hjs hc (segCells_owns hq hjs hkj) ((ownIn_segOwn hc).1 hk)
      omega
    rw [hsk]
    exact segCell_not_linked hq hv hc (.inl hk)
  · rw [h]
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [(prep_args hq a ha).2]; nofun

/-- **E2c's `hl`**: a link of the merge's start joins two linked cells of `m`. -/
theorem hl_of (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hv : v.1.LinkedLinks)
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hσt : MemRel t.1 σt) (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hclean : (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).Clean)
    (hoff : MemOff (fun k ↦ ∃ j, 0 + c < j ∧ j + 1 < (bounds n (segmentCount n threads)).length ∧
      SegCells p (bounds n (segmentCount n threads)) j k) si'.1 s'.1) :
    ∀ x y, y ∈ (mergeMem0' m.1 g.2.1).links x →
      (m.1.cells x).state = .linked ∧ (m.1.cells y).state = .linked := by
  intro x y h
  rcases mergeMem0'_links h with h | ⟨hx, hy, h⟩
  · obtain ⟨h1, h2, -⟩ := m_link hq hv hrel hσt hc h
    exact ⟨h1, h2⟩
  · have hsym := segWalk_linkSym hw (segInit_linkSym hclean)
    obtain ⟨h1, h2, -⟩ := ownLinks_of_linkSym hsym hx hy h
    have hown := (segWalk_frame hw).1
    have hx' : ownIn (segOwn p (bounds n (segmentCount n threads)) c) x = true := by
      rw [← segInit_own si, ← hown]; exact hx
    have hy' : ownIn (segOwn p (bounds n (segmentCount n threads)) c) y = true := by
      rw [← segInit_own si, ← hown]; exact hy
    rw [own_m_cells Ar hq hrel hc hoff hx', own_m_cells Ar hq hrel hc hoff hy']
    exact ⟨h1, h2⟩

omit [LawfulGPowTable T] in
/-- **E2c's `hr`**: a link of the merge's start is reached back along its links. -/
theorem hr_of (hq : prep (execDriver plan) threads s (.ready p n v)) (hv : v.1.LinkedLinks)
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (hσt : MemRel t.1 σt) (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hclean : (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).Clean) :
    ∀ x y, y ∈ (mergeMem0' m.1 g.2.1).links x →
      Relation.ReflTransGen (fun a b ↦ b ∈ (mergeMem0' m.1 g.2.1).links a) y x := by
  have hsub : ∀ a b, b ∈ m.1.links a → b ∈ (mergeMem0' m.1 g.2.1).links a := by
    intro a b hab
    have hu : (mergeUsed m.1 g.2.1).links = m.1.links := by
      unfold mergeUsed; split <;> simp
    show b ∈ (if g.2.1.ownIn a then (mergeUsed m.1 g.2.1).links a ++ _
      else (mergeUsed m.1 g.2.1).links a)
    rw [hu]
    split <;> simp [hab]
  intro x y h
  rcases mergeMem0'_links h with h | ⟨hx, hy, h⟩
  · obtain ⟨-, -, hb⟩ := m_link hq hv hrel hσt hc h
    exact reflTransGen_of_steps (fun a b hab ↦ .single (hsub a b hab)) hb
  · have hsym := segWalk_linkSym hw (segInit_linkSym hclean)
    obtain ⟨-, -, hback⟩ := ownLinks_of_linkSym hsym hx hy h
    refine .single ?_
    have hu : (mergeUsed m.1 g.2.1).links = m.1.links := by
      unfold mergeUsed; split <;> simp
    show x ∈ (if g.2.1.ownIn y then (mergeUsed m.1 g.2.1).links y ++
      (g.2.1.links y).filter g.2.1.ownIn else (mergeUsed m.1 g.2.1).links y)
    have hy' : g.2.1.ownIn y = true := hy
    simp only [hy', ↓reduceIte, List.mem_append, List.mem_filter]
    exact .inr ⟨hback, hx⟩

/-- **E3's `hm1Linked`**: a linked cell outside the later segments of the replay's result has a
link. The merge's start has: a cell out of the segments from `c` on is `t`'s, whose link `m`
reaches; one of segment `c`'s is as the segment ended, with its own links installed. The replay
keeps it (`Mem.LinkedOn.replayAll`). -/
theorem hm1Linked_of (Ar : Arms T) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hv : v.1.LinkedLinks)
    (hrel : MergeRel p (bounds n (segmentCount n threads)) gs c (dispatchStart plan v p n) s' m t)
    (htLL : t.1.LinkedLinks) (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, 0 ≤ j ∧ j < 0 + c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) (dispatchStart plan v p n).1 si.1)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hoff : MemOff (fun k ↦ ∃ j, 0 + c < j ∧ j + 1 < (bounds n (segmentCount n threads)).length ∧
      SegCells p (bounds n (segmentCount n threads)) j k) si'.1 s'.1) {last : Bool} :
    ∀ m1, g.2.1.events.toList.foldlM (replay (mergeSkip g.2.1 last)) (mergeMem0 m.1 g.2.1) =
        some m1 →
      ∀ x, ¬ Later p (bounds n (segmentCount n threads)) (c + 1) x →
        (m1.cells x).state = .linked → ∃ z, z ∈ m1.links x := by
  intro m1 hrep
  refine Mem.LinkedOn.replayAll ?_ hrep
  have hown := (segWalk_frame hw).1
  -- The segment's own linked cells have links at its end.
  have hol : (toSegMem (si', g)).OwnLinked := by
    refine segWalk_pres SegMem.ownLinked_preserves hw fun k hk hl ↦ ?_
    have hk' : ownIn (segOwn p (bounds n (segmentCount n threads)) c) k = true := hk
    simp only [SegMem.view, hk, ↓reduceIte] at hl
    exact absurd hl (segInit_own_not_linked Ar hq hv hc hsi hk')
  intro x hx hl
  rw [mergeMem0_cells] at hl
  by_cases hxc : Later p (bounds n (segmentCount n threads)) c x
  · -- One of segment `c`'s own cells.
    obtain ⟨j, hj, hj', hkj⟩ := hxc
    have hjc : j = c := by
      rcases Nat.eq_or_lt_of_le hj with h | h
      · exact h.symm
      · exact absurd ⟨j, h, hj', hkj⟩ hx
    subst hjc
    have ho := segCells_ownIn hq hc x hkj
    rw [own_m_cells Ar hq hrel hc hoff ho] at hl
    have hog : g.2.1.ownIn x = true := by
      have : ownIn g.2.1.own x = true := by rw [hown]; exact ho
      exact this
    have hyo : (toSegMem (si', g)).own x = true := hog
    have hlv : ((toSegMem (si', g)).view x).state = .linked := by
      simp only [SegMem.view, hyo, ↓reduceIte]; exact hl
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hol x hyo hlv)
    exact ⟨z, mergeMem0_links (.inr ⟨hog, hz⟩)⟩
  · -- Out of the segments from `c` on: `t`'s cell, whose link `m` reaches.
    rw [hrel.cellsOut x hxc] at hl
    obtain ⟨z, hz⟩ := htLL x hl
    rcases (hrel.linksOut x z hz).cases_head with e | ⟨w, hw, -⟩
    · subst e
      obtain ⟨w, hw⟩ := hrel.linksSelfOut x hz
      exact ⟨w, mergeMem0_links (.inl hw)⟩
    · exact ⟨w, mergeMem0_links (.inl hw)⟩

end Step

end

end ProverAsm.Model.Segments
