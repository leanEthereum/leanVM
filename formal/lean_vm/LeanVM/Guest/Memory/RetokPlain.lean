/-
  LeanVM.Guest.Memory.RetokPlain

  The reads of a call tree but its token loads, located: each in a region its caller hands it or in a data cell of
  the tree no token load stores at; how that composes at a node loading no token, holds of a tree without token
  loads, and gives `tokHeapOk_of_cover`'s last hypothesis at the root.
-/

module

public import LeanVM.Guest.Memory.RetokScope
import LeanVM.Parameters.Generator

/-!
# Plain reads off the token cells

`Tree.RunAddrs P t`: the cells of the `frameAddr` runs of `t`'s instances, by their pointers; `Tree.DataAddrs`: those
and the `HeapBuf` cells (`Tree.BufAddrs`). `Tree.PlainIn P tk R t`: every read of `t` but a token load
(`Tree.plainAddrs`) reads a word of `R` or a data cell of `t` no token load of `t` stores at. It names no placement,
so a function's completeness can carry it for its input region.

Where the reads lie: an instance's own reads, its events of the kinds `Ev.PlainShaped` lists, lie where its loads, its
heap hint words and its own data do (`own_plain_loc`); a tree's lie in its data or a region when its loads and heap
hints do (`plainLoc_of`).

On a placed tree whose runs fit their frames (`RunsFitAt`) the data cells lie in the tree's region (`dataAddrs_reg`),
and so do the token cells of a covered tree (`accs_reg`). Hence:

* `plainIn_node`: at a node loading no token, its callees covered, the callees' `PlainIn` on regions within the
  node's region, its own data and cells its callees hand back off their token cells, with the node's own reads
  there too, give the node's `PlainIn`;
* `plainIn_of_nil`: a tree without token loads whose reads lie in its data or a region has `PlainIn` on it;
* `plain_of_plainIn`: at a covered root, `PlainIn` on a region below its cursor is `tokHeapOk_of_cover`'s `hpl`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable (P : Core.Program) (tk : FnId → V → Bool)

/-- **An instance's `frameAddr` run cells**, by their pointers: word `k` of a run of `n` values, `k < n`. -/
def ownRunAddrs (σ : Val) (es : List Ev) (A : K) : Prop :=
  ∃ p r rs, Ev.atom (.frameAddr p (r :: rs)) ∈ es ∧ ∃ k < rs.length + 1, A = (σ p).limb 0 * addressOfIndex k

mutual
/-- **The cells of a subtree's `frameAddr` runs**, by their pointers. -/
def Tree.RunAddrs : Tree → K → Prop
  | t@(.node _ σ _ kids), A => ownRunAddrs σ (t.events P) A ∨ Tree.RunAddrsKids kids A
  | .phantom .., _ => False

/-- `Tree.RunAddrs` of some callee. -/
def Tree.RunAddrsKids : List Tree → K → Prop
  | [], _ => False
  | k :: ks, A => k.RunAddrs A ∨ Tree.RunAddrsKids ks A
end

/-- **A subtree's data cells**, by its pointers: its `HeapBuf`s' and its `frameAddr` runs'. -/
def Tree.DataAddrs (t : Tree) (A : K) : Prop := t.BufAddrs P A ∨ t.RunAddrs P A

/-- **Reads in a region or off the token cells**: every read of `t` but a token load reads a word of `R`, or a data
cell of `t` no token load of `t` stores at. -/
def Tree.PlainIn (R : ℕ → Prop) (t : Tree) : Prop :=
  ∀ A ∈ t.plainAddrs P tk, (∃ i, A = addressOfIndex i ∧ R i) ∨ (t.DataAddrs P A ∧ (true, A) ∉ t.accs P tk)

/-- **An instance's runs fit its frame**: each `frameAddr` run of its path, from the certificate's cell of its first
value on, within the frame of its function. -/
def RunsFitAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (σ : Val) : Prop :=
  ∀ p r rs, Ev.atom (.frameAddr p (r :: rs)) ∈ (Tree.node f σ [] []).events P → cert f r + (rs.length + 1) ≤ fs f

/-- **An event's plain reads by kind**: each a data load's word, a hint's heap word or a cell of its run. -/
def Ev.PlainShaped (tkf : V → Bool) (σ : Val) (e : Ev) : Prop :=
  ∀ A ∈ e.plainAddrs tkf σ, A ∈ (e.loadAddr? σ).toList ∨ A ∈ e.hintAddrs σ ∨ ownRunAddrs σ [e] A

variable {P tk}

/-! ## Unfolding -/

theorem runAddrs_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {A : K} :
    (Tree.node f σ bufs kids).RunAddrs P A ↔
      ownRunAddrs σ ((Tree.node f σ bufs kids).events P) A ∨ Tree.RunAddrsKids P kids A := by
  rw [Tree.RunAddrs]

theorem not_runAddrs_phantom {f : FnId} {σ : Val} {A : K} : ¬ (Tree.phantom f σ).RunAddrs P A := by
  rw [Tree.RunAddrs]; exact id

theorem runAddrsKids_iff : ∀ {ks : List Tree} {A : K}, Tree.RunAddrsKids P ks A ↔ ∃ k ∈ ks, k.RunAddrs P A
  | [], A => by rw [Tree.RunAddrsKids]; simp
  | k :: ks, A => by rw [Tree.RunAddrsKids, runAddrsKids_iff]; simp

/-- A callee's data cells are its caller's. -/
theorem dataAddrs_kid {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {k : Tree} {A : K} (hk : k ∈ kids)
    (h : k.DataAddrs P A) : (Tree.node f σ bufs kids).DataAddrs P A :=
  h.imp (fun h => bufAddrs_node.mpr (Or.inr (bufAddrsKids_iff.mpr ⟨k, hk, h⟩)))
    fun h => runAddrs_node.mpr (Or.inr (runAddrsKids_iff.mpr ⟨k, hk, h⟩))

theorem mem_plainAddrsKids_iff {A : K} :
    ∀ {ks : List Tree}, A ∈ Tree.plainAddrsKids P tk ks ↔ ∃ k ∈ ks, A ∈ k.plainAddrs P tk
  | [] => by rw [Tree.plainAddrsKids]; simp
  | k :: ks => by rw [Tree.plainAddrsKids, List.mem_append, mem_plainAddrsKids_iff]; simp

theorem mem_plainAddrs_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {A : K} :
    A ∈ (Tree.node f σ bufs kids).plainAddrs P tk ↔
      (∃ e ∈ (Tree.node f σ bufs kids).events P, A ∈ e.plainAddrs (tk f) σ) ∨
        ∃ k ∈ kids, A ∈ k.plainAddrs P tk := by
  rw [Tree.plainAddrs, List.mem_append, List.mem_flatMap, mem_plainAddrsKids_iff]

theorem plainAddrs_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).plainAddrs P tk = [] := by
  rw [Tree.plainAddrs]

theorem Tree.everyKids_mem {Q : FnId → Val → Prop} : ∀ {ks : List Tree}, Tree.EveryKids Q ks → ∀ k ∈ ks, k.Every Q
  | [], _, k, hk => (List.not_mem_nil hk).elim
  | k :: ks, h, k', hk => by
      rw [Tree.EveryKids] at h
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h.1
      · exact Tree.everyKids_mem h.2 k' hk

/-- A `frameAddr` run of a path: its pointer, its values. -/
theorem mem_runs {es : List Ev} {q : V × ℕ} (h : q ∈ runs es) :
    ∃ p r rs, Ev.atom (.frameAddr p (r :: rs)) ∈ es ∧ q = (r, rs.length + 1) := by
  obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp h
  cases e with
  | atom a =>
      cases a with
      | frameAddr p run =>
          cases run with
          | nil => simp [Ev.run?] at hq
          | cons r rs =>
              simp only [Ev.run?, Option.some.injEq] at hq
              exact ⟨p, r, rs, he, hq.symm⟩
      | _ => simp [Ev.run?] at hq
  | _ => simp [Ev.run?] at hq

/-! ## Where data cells lie -/

section Place

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **An instance's own data by its pointers**: a cell of its `HeapBuf`s or runs placed from `p` is one by the
pointers. -/
theorem ownData_addrs {f : FnId} {σ : Val} {bufs : List ℕ} {es : List Ev} {p : ℕ × ℕ} {i : ℕ}
    (hn : NodeAt cert p f σ bufs es) (h : ownData cert p.1 p.2 f bufs es i) :
    ownBufAddrs σ bufs es (addressOfIndex i) ∨ ownRunAddrs σ es (addressOfIndex i) := by
  rcases h with ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨hbj, hcj⟩ := hj
    have h1' := congrArg (·[j]?) hn.1
    simp only [List.getElem?_map, hcj, Option.map_some] at h1'
    obtain ⟨d, hd, hσ⟩ : ∃ d, (allocDsts es)[j]? = some d ∧ σ d = ofK (addressOfIndex q.2) := by
      cases hdj : (allocDsts es)[j]? with
      | none => rw [hdj] at h1'; cases h1'
      | some d => rw [hdj] at h1'; exact ⟨d, rfl, Option.some.inj h1'⟩
    refine Or.inl ⟨(d, q.1), List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hd, hbj⟩⟩,
      i - q.2, show i - q.2 < q.1 by omega, ?_⟩
    show addressOfIndex i = (σ d).limb 0 * addressOfIndex (i - q.2)
    rw [hσ, addr_gpow]
    congr 1
    omega
  · obtain ⟨p', r, rs, he, hq'⟩ := mem_runs hq
    subst hq'
    dsimp only at h1 h2
    have hσ : σ p' = ofK (addressOfIndex (p.1 + cert f r)) := hn.2 (p', r) (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
    refine Or.inr ⟨p', r, rs, he, i - (p.1 + cert f r), by omega, ?_⟩
    rw [hσ, addr_gpow]
    congr 1
    omega

/-- **An instance's own data lies in its frame or its `HeapBuf`s**, its runs fitting its frame. -/
theorem ownData_own {f : FnId} {bufs : List ℕ} {es : List Ev} {p : ℕ × ℕ} {i : ℕ}
    (hfit : ∀ p' r rs, Ev.atom (.frameAddr p' (r :: rs)) ∈ es → cert f r + (rs.length + 1) ≤ fs f)
    (h : ownData cert p.1 p.2 f bufs es i) : (p.1 ≤ i ∧ i < p.1 + fs f) ∨ (p.2 ≤ i ∧ i < p.2 + bufs.sum) := by
  rcases h with ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩
  · have := bases_zip hq
    exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨p', r, rs, he, hq'⟩ := mem_runs hq
    subst hq'
    dsimp only at h1 h2
    have := hfit p' r rs he
    exact Or.inl ⟨by omega, by omega⟩

theorem sz_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} :
    (Tree.node f σ bufs kids).sz fs P.loop = (fs f + ((kids.map (Tree.sz fs P.loop)).map Prod.fst).sum + bufs.sum,
      nodeBlock fs P.loop f (kids.map (Tree.sz fs P.loop))) := by
  rw [Tree.sz, total_node, block_node, sum_map_sz]

/-- **A placed node's callees**: each placed at its position within the node's words, its region in the node's and
apart from the node's frame and `HeapBuf`s. -/
theorem kids_place {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (hbd : p.2 + (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop) :
    ∀ x ∈ kids.zip (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))),
      x.1.Placed P fs cert x.2 ∧ x.1.BufsOk P ∧ x.2.1 + x.1.block fs P.loop ≤ x.2.2 ∧
        x.2.2 + x.1.total fs ≤ 2 ^ 64 - 1 + x.1.block fs P.loop ∧
        ∀ i, InReg (x.1.sz fs P.loop) x.2 i → InReg ((Tree.node f σ bufs kids).sz fs P.loop) p i ∧
          ¬ (p.1 ≤ i ∧ i < p.1 + fs f) ∧ ¬ (p.2 ≤ i ∧ i < p.2 + bufs.sum) := by
  intro x hx
  rw [placed_node] at hp
  rw [Tree.BufsOk] at hb
  rw [block_node] at hpb
  have hxz : (x.1.sz fs P.loop, x.2) ∈ (kids.map (Tree.sz fs P.loop)).zip
      (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) := by
    rw [List.zip_map_left]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨h1, hreg⟩ := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb _ hxz
  obtain ⟨-, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz
  have c2' : x.2.2 + x.1.total fs + (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
      p.2 + bufs.sum + Tree.totalKids fs kids + x.1.block fs P.loop := by
    have := c2; rw [sum_map_sz] at this; exact this
  have hbd' : p.2 + (fs f + Tree.totalKids fs kids + bufs.sum) ≤ 2 ^ 64 - 1 +
      (fs f + if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) := by
    rw [total_node, block_node, nodeBlock] at hbd; exact hbd
  refine ⟨placedKids_zip hp.2 x hx, bufsOkKids_mem hb.2 x.1 (List.of_mem_zip hx).1, h1, ?_, fun i hi => ?_⟩
  · clear hbd
    generalize (2 : ℕ) ^ 64 - 1 = B at hbd' ⊢
    omega
  · rw [sz_node]
    exact hreg i hi

/-- A word of a placed subtree's region is below `2^64 - 1`. -/
theorem inReg_lt {t : Tree} {p : ℕ × ℕ} {i : ℕ} (hpb : p.1 + t.block fs P.loop ≤ p.2)
    (hbd : p.2 + t.total fs ≤ 2 ^ 64 - 1 + t.block fs P.loop) (h : InReg (t.sz fs P.loop) p i) :
    i < 2 ^ 64 - 1 := by
  have := block_le_total (fs := fs) (lp := P.loop) t
  simp only [InReg, Tree.sz] at h
  generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢
  omega

/-- **A subtree's run cells lie in its region**, its runs fitting their frames. -/
theorem runAddrs_reg : ∀ (t : Tree) (p : ℕ × ℕ), t.Placed P fs cert p → p.1 + t.block fs P.loop ≤ p.2 →
    t.Every (RunsFitAt P fs cert) → ∀ A, t.RunAddrs P A → ∃ i, A = addressOfIndex i ∧ InReg (t.sz fs P.loop) p i := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro p hp hpb hfit A hA
    have hp' := hp
    rw [placed_node] at hp'
    rw [Tree.every_node] at hfit
    rw [runAddrs_node] at hA
    rcases hA with ⟨q, r, rs, he, k, hk, rfl⟩ | hA
    · have hσ : σ q = ofK (addressOfIndex (p.1 + cert f r)) := hp'.1.2 (q, r) (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
      have hfr := hfit.1 q r rs he
      have hbl := le_block (fs := fs) (lp := P.loop) (Tree.node f σ bufs kids)
      simp only [Tree.fsz] at hbl
      refine ⟨p.1 + cert f r + k, by rw [hσ, addr_gpow], Or.inl ⟨by omega, ?_⟩⟩
      simp only [Tree.sz]
      omega
    · obtain ⟨k, hk, hkA⟩ := runAddrsKids_iff.mp hA
      have hl := length_kidPos (fs := fs) (lp := P.loop) p f bufs (kids.map (Tree.sz fs P.loop))
      rw [List.length_map] at hl
      obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)))
        (by omega) hk
      have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip
          (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) := by
        rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
      rw [block_node] at hpb
      obtain ⟨hq1, hreg⟩ := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb _ hxz
      obtain ⟨i, rfl, hi⟩ := ih k hk q (placedKids_zip hp'.2 _ hx) hq1 (Tree.everyKids_mem hfit.2 k hk) A hkA
      refine ⟨i, rfl, ?_⟩
      rw [sz_node]
      exact (hreg i hi).1
  · intro p _ _ _ A hA
    exact (not_runAddrs_phantom hA).elim

/-- **A subtree's data cells lie in its region**, its runs fitting their frames. -/
theorem dataAddrs_reg {t : Tree} {p : ℕ × ℕ} (hp : t.Placed P fs cert p) (hb : t.BufsOk P)
    (hpb : p.1 + t.block fs P.loop ≤ p.2) (hfit : t.Every (RunsFitAt P fs cert)) {A : K} (hA : t.DataAddrs P A) :
    ∃ i, A = addressOfIndex i ∧ InReg (t.sz fs P.loop) p i := by
  rcases hA with hA | hA
  · obtain ⟨i, rfl, h1, h2⟩ := bufAddrs_reg t p hp hb A hA
    exact ⟨i, rfl, Or.inr ⟨h1, by simpa only [Tree.sz] using h2⟩⟩
  · exact runAddrs_reg t p hp hpb hfit A hA

/-- **A covered subtree's token cells lie past its cursor, in its region.** -/
theorem accs_reg {rd : Reader} {t : Tree} {p : ℕ × ℕ} {args rets : List E} (hv : t.Valid P rd args rets)
    (hb : t.BufsOk P) (hp : t.Placed P fs cert p) (hpb : p.1 + t.block fs P.loop ≤ p.2)
    (hbd : p.2 + t.total fs ≤ 2 ^ 64 - 1 + t.block fs P.loop) (hc : t.TokCover P tk) {a : TokAcc}
    (ha : a ∈ t.accs P tk) : ∃ i, a.2 = addressOfIndex i ∧ p.2 ≤ i ∧ i + t.block fs P.loop < p.2 + t.total fs :=
  bufAddrs_reg t p hp hb a.2 ((tokOwn_of_cover t p hv hb hp hpb hbd hc).1 a ha)

/-- **A subtree's data cells by its placement are data cells by its pointers.** -/
theorem dataAddrs_of_data : ∀ (t : Tree) (p : ℕ × ℕ), t.Placed P fs cert p → ∀ i, t.Data P fs cert p i →
    t.DataAddrs P (addressOfIndex i) := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro p hp i hi
    have hp' := hp
    rw [placed_node] at hp'
    rw [data_node] at hi
    rcases hi with hi | hi
    · rcases ownData_addrs hp'.1 hi with h | h
      · exact Or.inl (bufAddrs_node.mpr (Or.inl h))
      · exact Or.inr (runAddrs_node.mpr (Or.inl h))
    · suffices ∀ (ps : List (ℕ × ℕ)) (ks : List Tree), (∀ k ∈ ks, k ∈ kids) → Tree.PlacedKids P fs cert ps ks →
          Tree.DataKids P fs cert ps ks i → (Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) from
        this _ kids (fun _ h => h) hp'.2 hi
      intro ps ks hks hps hd
      induction ks generalizing ps with
      | nil => exact (not_dataKids_nil hd).elim
      | cons k ks ihk =>
          cases ps with
          | nil => rw [Tree.DataKids] at hd; exact hd.elim
          | cons q ps =>
              rw [placedKids_cons] at hps
              rcases dataKids_cons.mp hd with hd | hd
              · exact dataAddrs_kid (hks k List.mem_cons_self) (ih k (hks k List.mem_cons_self) q hps.1 i hd)
              · exact ihk ps (fun k' h => hks k' (List.mem_cons_of_mem _ h)) hps.2 hd
  · intro p _ i hi
    exact (data_phantom hi).elim

end Place

/-! ## Where plain reads lie -/

section Locate

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **An instance's own plain reads**, its events shaped: in `X` when its loads are, its heap hint words are loaded
or in `X`, and `X` holds its own data. -/
theorem own_plain_loc {tkf : V → Bool} {f : FnId} {σ : Val} {bufs : List ℕ} {es : List Ev} {p : ℕ × ℕ}
    {X : ℕ → Prop} (hn : NodeAt cert p f σ bufs es) (hsh : ∀ e ∈ es, e.PlainShaped tkf σ)
    (hload : ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ X i)
    (hhint : ∀ A ∈ heapHintAddrs σ es, A ∈ loadAddrs σ es ∨ ∃ i, A = addressOfIndex i ∧ X i)
    (hown : ∀ i, ownData cert p.1 p.2 f bufs es i → X i) :
    ∀ e ∈ es, ∀ A ∈ e.plainAddrs tkf σ, ∃ i, A = addressOfIndex i ∧ X i := by
  intro e he A hA
  rcases hsh e he A hA with hA | hA | ⟨p', r, rs, hm, k, hk, rfl⟩
  · exact hload A (List.mem_filterMap.mpr ⟨e, he, Option.mem_toList.mp hA⟩)
  · rcases hhint A (List.mem_flatMap.mpr ⟨e, he, hA⟩) with hA | hA
    · exact hload A hA
    · exact hA
  · have hm' : Ev.atom (.frameAddr p' (r :: rs)) ∈ es := by
      rw [List.mem_singleton] at hm; rw [hm]; exact he
    have hσ : σ p' = ofK (addressOfIndex (p.1 + cert f r)) := hn.2 (p', r) (List.mem_filterMap.mpr ⟨_, hm', rfl⟩)
    refine ⟨p.1 + cert f r + k, by rw [hσ, addr_gpow], hown _ (Or.inr ⟨(r, rs.length + 1),
      List.mem_filterMap.mpr ⟨_, hm', rfl⟩, ?_, ?_⟩)⟩
    · show p.1 + cert f r ≤ p.1 + cert f r + k
      omega
    · show p.1 + cert f r + k < p.1 + cert f r + (rs.length + 1)
      omega

theorem kid_data {ps : List (ℕ × ℕ)} {ks : List Tree} {x : Tree × (ℕ × ℕ)} (hx : x ∈ ks.zip ps) {i : ℕ}
    (h : x.1.Data P fs cert x.2 i) : Tree.DataKids P fs cert ps ks i := by
  induction ks generalizing ps with
  | nil => simp at hx
  | cons k ks ih =>
      cases ps with
      | nil => simp at hx
      | cons q ps =>
          rw [dataKids_cons]
          rw [List.zip_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl h
          · exact Or.inr (ih hx)

theorem loadsInKids_zip {R : ℕ → Prop} : ∀ {ps : List (ℕ × ℕ)} {ks : List Tree},
    Tree.LoadsInKids P fs cert R ps ks → ∀ x ∈ ks.zip ps, x.1.LoadsIn P fs cert R x.2
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], _, x, hx => by simp at hx
  | p :: ps, k :: ks, h, x, hx => by
      rw [loadsInKids_cons] at h
      rw [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact loadsInKids_zip h.2 x hx

theorem hintsInKids_zip {R : ℕ → Prop} : ∀ {ps : List (ℕ × ℕ)} {ks : List Tree},
    Tree.HintsInKids P fs cert R ps ks → ∀ x ∈ ks.zip ps, x.1.HintsIn P fs cert R x.2
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], _, x, hx => by simp at hx
  | p :: ps, k :: ks, h, x, hx => by
      rw [hintsInKids_cons] at h
      rw [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact hintsInKids_zip h.2 x hx

/-- **A tree's plain reads lie in its data or its region** when its loads and heap hints do, its events shaped. -/
theorem plainLoc_of : ∀ (t : Tree) (R : ℕ → Prop) (p : ℕ × ℕ), t.Placed P fs cert p → t.LoadsIn P fs cert R p →
    t.HintsIn P fs cert R p → t.Every (fun f σ => ∀ e ∈ (Tree.node f σ [] []).events P, e.PlainShaped (tk f) σ) →
    ∀ A ∈ t.plainAddrs P tk, ∃ i, A = addressOfIndex i ∧ (t.Data P fs cert p i ∨ R i) := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro R p hp hl hh hsh A hA
    have hp' := hp
    rw [placed_node] at hp'
    rw [loadsIn_node] at hl
    rw [hintsIn_node] at hh
    rw [Tree.every_node] at hsh
    rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk, hAk⟩
    · exact own_plain_loc hp'.1 hsh.1 hl.1 (fun A hA => Or.inr (hh.1 A hA))
        (fun i hi => Or.inl (data_node.mpr (Or.inl hi))) e he A hAe
    · have hlen := length_kidPos (fs := fs) (lp := P.loop) p f bufs (kids.map (Tree.sz fs P.loop))
      rw [List.length_map] at hlen
      obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)))
        (by omega) hk
      obtain ⟨i, rfl, hi⟩ := ih k hk _ q (placedKids_zip hp'.2 _ hx) (loadsInKids_zip hl.2 _ hx)
        (hintsInKids_zip hh.2 _ hx) (Tree.everyKids_mem hsh.2 k hk) A hAk
      refine ⟨i, rfl, ?_⟩
      rcases hi with hi | hi | hi
      · exact Or.inl (data_node.mpr (Or.inr (kid_data hx hi)))
      · exact Or.inl hi
      · exact Or.inr hi
  · intro R p _ _ _ _ A hA
    rw [plainAddrs_phantom] at hA
    exact (List.not_mem_nil hA).elim

end Locate

/-! ## Composition -/

section Compose

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- Members of a list whose members' cells are pairwise apart, sharing a cell, are equal. -/
theorem eq_of_pairwise_apart {α : Type} {S : α → K → Prop} :
    ∀ {l : List α}, l.Pairwise (fun x y => ∀ A, S x A → S y A → False) →
      ∀ {x y : α}, x ∈ l → y ∈ l → ∀ A, S x A → S y A → x = y
  | [], _, _, _, hx, _, _, _, _ => (List.not_mem_nil hx).elim
  | z :: l, hp, x, y, hx, hy, A, hxA, hyA => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact (hp.1 y hy' A hxA hyA).elim
      · exact (hp.1 x hx' A hyA hxA).elim
      · exact eq_of_pairwise_apart hp.2 hx' hy' A hxA hyA

/-- **Reads at a node loading no token**: the node's own reads and its callees' regions within the node's region
`R`, its own data and cells `C` within its data off its token cells, each callee `PlainIn` on its region, every
callee covered, give the node's `PlainIn R`. -/
theorem plainIn_node {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    {args rets : List E} {R C : ℕ → Prop}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (hbd : p.2 + (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hfit : (Tree.node f σ bufs kids).Every (RunsFitAt P fs cert))
    (hn : ∀ e ∈ (Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e)
    (hkc : ∀ k ∈ kids, k.TokCover P tk)
    (hC : ∀ i, C i → (Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
      (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk)
    (hown : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ A ∈ e.plainAddrs (tk f) σ, ∃ i, A = addressOfIndex i ∧
      (R i ∨ C i ∨ ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i))
    (hkids : ∀ k ∈ kids, ∃ Q : ℕ → Prop, k.PlainIn P tk Q ∧
      ∀ i, Q i → R i ∨ C i ∨ ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i) :
    (Tree.node f σ bufs kids).PlainIn P tk R := by
  have hacc := accs_noLoad hv hn
  have hkv : Tree.KidsValid P rd σ (calls ((Tree.node f σ bufs kids).events P)) kids := by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
    rw [events_node hf hw]; exact hk
  have hp' := hp
  rw [placed_node] at hp'
  have hfit' := hfit
  rw [Tree.every_node] at hfit'
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hlen : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
  have hplace := kids_place hp hb hpb hbd
  -- a callee's cells: words of its region below `2^64 - 1`
  let S : Tree × (ℕ × ℕ) → K → Prop := fun x A =>
    ∃ i, A = addressOfIndex i ∧ InReg (x.1.sz fs P.loop) x.2 i ∧ i < 2 ^ 64 - 1
  have hapart : (kids.zip ps).Pairwise fun x y => ∀ A, S x A → S y A → False := by
    have hpw := kidPos_pairwise (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids)
      (by rw [← block_node]; exact hpb)
    rw [← hps, List.zip_map_left, List.pairwise_map] at hpw
    refine hpw.imp_of_mem fun {x y} _ _ hd A ⟨i, hi, hix, hib⟩ ⟨j, hj, hjy, hjb⟩ => ?_
    have : i = j := gpow_injOn (by simpa using hib) (by simpa using hjb) (hi.symm.trans hj)
    subst this
    exact hd i hix hjy
  -- each callee's position
  have hpos : ∀ k ∈ kids, ∃ q, (k, q) ∈ kids.zip ps := fun k hk => exists_zip_of_mem (by omega) hk
  -- a token cell of the node is a callee's, in its cells
  have htok : ∀ A, (true, A) ∈ (Tree.node f σ bufs kids).accs P tk →
      ∃ x ∈ kids.zip ps, (true, A) ∈ x.1.accs P tk ∧ S x A := by
    intro A hA
    rw [hacc] at hA
    obtain ⟨l, hl, hAl⟩ := List.mem_flatten.mp hA
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    obtain ⟨q, hx⟩ := hpos k hk
    obtain ⟨hkp, hkb, hkpb, hkbd, -⟩ := hplace _ hx
    rcases kidsValid_mem hkv hk with ⟨a, r, hkv'⟩ | ⟨g, σ', rfl⟩
    · obtain ⟨i, hi, h1, h2⟩ := accs_reg hkv' hkb hkp hkpb hkbd (hkc _ hk) hAl
      have hin : InReg (k.sz fs P.loop) q i := Or.inr ⟨h1, by simpa only [Tree.sz] using h2⟩
      exact ⟨(k, q), hx, hAl, i, hi, hin, inReg_lt hkpb hkbd hin⟩
    · rw [accs_phantom] at hAl; exact (List.not_mem_nil hAl).elim
  -- the node's own data: data cells off its token cells
  have hownD : ∀ i, ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i →
      (Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
        (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk := by
    intro i hi
    refine ⟨?_, fun hT => ?_⟩
    · rcases ownData_addrs hp'.1 hi with h | h
      · exact Or.inl (bufAddrs_node.mpr (Or.inl h))
      · exact Or.inr (runAddrs_node.mpr (Or.inl h))
    · obtain ⟨x, hx, -, j, hj, hjx, hjb⟩ := htok _ hT
      have hown' := ownData_own (fs := fs) (fun p' r rs he => hfit'.1 p' r rs he) hi
      have hlb := lastBlock_le_sum _ (sz_le (fs := fs) (lp := P.loop) kids)
      rw [sum_map_sz] at hlb
      have hib : i < 2 ^ 64 - 1 := by
        have hX : (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
            Tree.totalKids fs kids := by
          split <;> omega
        rw [total_node, block_node, nodeBlock] at hbd
        rw [block_node, nodeBlock] at hpb
        generalize (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) = X at hbd hpb hX
        generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢
        omega
      have : i = j := gpow_injOn (by simpa using hib) (by simpa using hjb) hj
      subst this
      obtain ⟨-, hf1, hf2⟩ := (hplace x hx).2.2.2.2 i hjx
      rcases hown' with h | h
      · exact hf1 h
      · exact hf2 h
  -- a word of the node's region, its own data or the callees' claims: in `R` or off the token cells
  have hloc : ∀ i, R i ∨ C i ∨ ownData cert p.1 p.2 f bufs ((Tree.node f σ bufs kids).events P) i →
      (∃ j, addressOfIndex i = addressOfIndex j ∧ R j) ∨
        ((Tree.node f σ bufs kids).DataAddrs P (addressOfIndex i) ∧
          (true, addressOfIndex i) ∉ (Tree.node f σ bufs kids).accs P tk) := by
    intro i hi
    rcases hi with hi | hi | hi
    · exact Or.inl ⟨i, rfl, hi⟩
    · exact Or.inr (hC i hi)
    · exact Or.inr (hownD i hi)
  intro A hA
  rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk, hAk⟩
  · obtain ⟨i, rfl, hi⟩ := hown e he A hAe
    exact hloc i hi
  · obtain ⟨Q, hQ, hQR⟩ := hkids k hk
    rcases hQ A hAk with ⟨i, rfl, hi⟩ | ⟨hd, hnt⟩
    · exact hloc i (hQR i hi)
    · refine Or.inr ⟨dataAddrs_kid hk hd, fun hT => ?_⟩
      obtain ⟨q, hx⟩ := hpos k hk
      obtain ⟨hkp, hkb, hkpb, hkbd, -⟩ := hplace _ hx
      obtain ⟨i, rfl, hi⟩ := dataAddrs_reg hkp hkb hkpb (Tree.everyKids_mem hfit'.2 k hk) hd
      obtain ⟨y, hy, hyT, hyS⟩ := htok _ hT
      have hxy := eq_of_pairwise_apart hapart hx hy _ ⟨i, rfl, hi, inReg_lt hkpb hkbd hi⟩ hyS
      subst hxy
      exact hnt hyT

/-- **A tree without token loads** has its reads in `R` or off its token cells when they lie in its data or `R`. -/
theorem plainIn_of_nil {t : Tree} {p : ℕ × ℕ} {R : ℕ → Prop} (hp : t.Placed P fs cert p) (hacc : t.accs P tk = [])
    (hloc : ∀ A ∈ t.plainAddrs P tk, ∃ i, A = addressOfIndex i ∧ (t.Data P fs cert p i ∨ R i)) :
    t.PlainIn P tk R := by
  intro A hA
  obtain ⟨i, rfl, hi | hi⟩ := hloc A hA
  · exact Or.inr ⟨dataAddrs_of_data t p hp i hi, by rw [hacc]; exact List.not_mem_nil⟩
  · exact Or.inl ⟨i, rfl, hi⟩

/-- **At a covered root**, reads in a region below its cursor or off its token cells meet no token cell:
`tokHeapOk_of_cover`'s last hypothesis. -/
theorem plain_of_plainIn {rd : Reader} {t : Tree} {p : ℕ × ℕ} {args rets : List E} {R : ℕ → Prop}
    (hv : t.Valid P rd args rets) (hb : t.BufsOk P) (hp : t.Placed P fs cert p)
    (hpb : p.1 + t.block fs P.loop ≤ p.2) (hbd : p.2 + t.total fs ≤ 2 ^ 64 - 1 + t.block fs P.loop)
    (hc : t.TokCover P tk) (hR : ∀ i, R i → i < p.2) (h : t.PlainIn P tk R) :
    ∀ A ∈ t.plainAddrs P tk, (true, A) ∉ t.accs P tk := by
  intro A hA hT
  rcases h A hA with ⟨i, rfl, hi⟩ | ⟨-, hn⟩
  · obtain ⟨j, hj, h1, h2⟩ := accs_reg hv hb hp hpb hbd hc hT
    have hi' := hR i hi
    have hbt := block_le_total (fs := fs) (lp := P.loop) t
    have hjb : j < 2 ^ 64 - 1 := by
      generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢
      omega
    have hib : i < 2 ^ 64 - 1 := by
      generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢
      omega
    have : i = j := gpow_injOn (by simpa using hib) (by simpa using hjb) hj
    omega
  · exact hn hT

end Compose

end
end LeanVM.Guest.Memory
