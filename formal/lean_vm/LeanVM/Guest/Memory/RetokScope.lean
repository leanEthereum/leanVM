/-
  LeanVM.Guest.Memory.RetokScope

  The heap's token cells owner by owner: the cells of a subtree's `HeapBuf`s by their pointers, a subtree whose
  token loads stay in them, each cell stored once and read at most once, how that composes up a tree whose other
  nodes load no token, what it gives `Tree.TokHeapOk`, and the facts a re-choice of temporaries keeps.
-/

module

public import LeanVM.Guest.Memory.RetokOwner
import LeanVM.Parameters.Generator

/-!
# The heap's token cells, owner by owner

`Tree.BufAddrs P t`: the cells of the `HeapBuf`s of `t`'s instances, by their pointers (no placement). An owner
(`Tree.TokOwn`) is a subtree whose token loads stay in its `HeapBuf`s, agree (`AccsOk`: each cell stored once, read
only after its store), and read each cell at most once (`readAddrs` without repeats). `Tree.TokCover`: every node is
an owner or loads no token itself, its callees covered.

On a placed tree the `HeapBuf`s of a subtree lie past its cursor, within its words (`bufAddrs_reg`), so distinct
callees' `HeapBuf`s are apart (`kids_bufAddrs_pairwise`). Hence a covered tree is an owner (`tokOwn_of_cover`), the
callees' token cells are pairwise apart (`accs_kids_pairwise`), and a covered root whose other reads meet no stored
cell has `TokHeapOk` (`tokHeapOk_of_cover`), its token cells past its cursor (`accs_cursor`).

A re-choice of temporaries keeps the token loads, the other reads, the `HeapBuf` cells and the cover
(`accs_retemp`, `plainAddrs_retemp`, `bufAddrs_retemp`, `tokCover_retemp`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable (P : Core.Program) (tk : FnId → V → Bool)

/-- **An instance's `HeapBuf` cells**, by its pointers: word `k` of a `HeapBuf` of `n` words, `k < n`. -/
def ownBufAddrs (σ : Val) (bufs : List ℕ) (es : List Ev) (A : K) : Prop :=
  ∃ q ∈ (allocDsts es).zip bufs, ∃ k < q.2, A = (σ q.1).limb 0 * addressOfIndex k

mutual
/-- **The cells of a subtree's `HeapBuf`s**, by their pointers. -/
def Tree.BufAddrs : Tree → K → Prop
  | t@(.node _ σ bufs kids), A => ownBufAddrs σ bufs (t.events P) A ∨ Tree.BufAddrsKids kids A
  | .phantom .., _ => False

/-- `Tree.BufAddrs` of some callee. -/
def Tree.BufAddrsKids : List Tree → K → Prop
  | [], _ => False
  | k :: ks, A => k.BufAddrs A ∨ Tree.BufAddrsKids ks A
end

/-- The addresses the reads of `L` read. -/
def readAddrs (L : List TokAcc) : List K := (L.filter fun a => a.1 = false).map Prod.snd

/-- **An owner**: its token loads stay in its `HeapBuf`s, agree, and read each cell at most once. -/
def Tree.TokOwn (t : Tree) : Prop :=
  (∀ a ∈ t.accs P tk, t.BufAddrs P a.2) ∧ AccsOk [] (t.accs P tk) ∧ (readAddrs (t.accs P tk)).Nodup

/-- An event that is no token load. -/
def NoTokLoad (tk : V → Bool) : Ev → Prop
  | .atom (.load d _ _) => tk d = false
  | _ => True

mutual
/-- **A tree covered by owners**: each node an owner, or loading no token itself with its callees covered. -/
def Tree.TokCover : Tree → Prop
  | t@(.node f _ _ kids) => t.TokOwn P tk ∨ ((∀ e ∈ t.events P, NoTokLoad (tk f) e) ∧ Tree.TokCoverKids kids)
  | .phantom .. => True

/-- `Tree.TokCover` of each. -/
def Tree.TokCoverKids : List Tree → Prop
  | [] => True
  | k :: ks => k.TokCover ∧ Tree.TokCoverKids ks
end

variable {P tk}

/-! ## Unfolding -/

theorem bufAddrs_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {A : K} :
    (Tree.node f σ bufs kids).BufAddrs P A ↔
      ownBufAddrs σ bufs ((Tree.node f σ bufs kids).events P) A ∨ Tree.BufAddrsKids P kids A := by
  rw [Tree.BufAddrs]

theorem not_bufAddrs_phantom {f : FnId} {σ : Val} {A : K} : ¬ (Tree.phantom f σ).BufAddrs P A := by
  rw [Tree.BufAddrs]; exact id

theorem bufAddrsKids_iff : ∀ {ks : List Tree} {A : K}, Tree.BufAddrsKids P ks A ↔ ∃ k ∈ ks, k.BufAddrs P A
  | [], A => by rw [Tree.BufAddrsKids]; simp
  | k :: ks, A => by rw [Tree.BufAddrsKids, bufAddrsKids_iff]; simp

theorem tokCover_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} :
    (Tree.node f σ bufs kids).TokCover P tk ↔ (Tree.node f σ bufs kids).TokOwn P tk ∨
      ((∀ e ∈ (Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e) ∧ Tree.TokCoverKids P tk kids) := by
  rw [Tree.TokCover]

theorem tokCoverKids_iff : ∀ {ks : List Tree}, Tree.TokCoverKids P tk ks ↔ ∀ k ∈ ks, k.TokCover P tk
  | [] => by rw [Tree.TokCoverKids]; simp
  | k :: ks => by rw [Tree.TokCoverKids, tokCoverKids_iff]; simp

theorem accsKids_eq_map : ∀ ks : List Tree, Tree.accsKids P tk ks = ks.map (Tree.accs P tk)
  | [] => by rw [Tree.accsKids]; rfl
  | k :: ks => by rw [accsKids_cons, accsKids_eq_map ks]; rfl

theorem accsOk_nil_iff {L : List TokAcc} : AccsOk [] L ↔ ∀ A, AccsOk [] (accsAt A L) := by
  rw [accsOk_iff_at]; simp [accsAt]

/-- An owner's accesses agree at every cell. -/
theorem Tree.TokOwn.accsOk {t : Tree} (h : t.TokOwn P tk) : ∀ A, AccsOk [] (accsAt A (t.accs P tk)) :=
  accsOk_nil_iff.mp h.2.1

/-- A subtree without token loads is an owner. -/
theorem tokOwn_of_nil {t : Tree} (h : t.accs P tk = []) : t.TokOwn P tk :=
  ⟨by simp [h], by rw [h]; trivial, by simp [h, readAddrs]⟩

theorem tokOwn_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).TokOwn P tk := tokOwn_of_nil accs_phantom

/-! ## A node loading no token -/

/-- A node's accesses, loading no token itself: its callees', in order. -/
theorem evAccs_noLoad {rd : Reader} {f : FnId} {σ : Val} : ∀ (es : List Ev) (D : List V) (ks : List Tree),
    (∀ e ∈ es, NoTokLoad (tk f) e) → Tree.KidsValid P rd σ (calls es) ks →
    evAccs tk f σ D es (Tree.accsKids P tk ks) = (Tree.accsKids P tk ks).flatten
  | [], _, ks, _, hk => by
      cases ks with
      | nil => rw [evAccs, Tree.accsKids]; rfl
      | cons _ _ => exact hk.elim
  | e :: es, D, ks, hn, hk => by
      have hn' := fun e' (h : e' ∈ es) => hn e' (List.mem_cons_of_mem _ h)
      rw [evAccs]
      cases e with
      | atom a =>
          rw [calls_atom] at hk
          have he : evAcc tk f σ D (.atom a) (Tree.accsKids P tk ks) = ([], Tree.accsKids P tk ks) := by
            cases a with
            | load d p off =>
                have : tk f d = false := hn _ List.mem_cons_self
                simp [evAcc, this]
            | _ => rfl
          simp only [he, List.nil_append]
          exact evAccs_noLoad es _ ks hn' hk
      | inK c =>
          rw [calls_inK] at hk
          have he : evAcc tk f σ D (.inK c) (Tree.accsKids P tk ks) = ([], Tree.accsKids P tk ks) := rfl
          simp only [he, List.nil_append]
          exact evAccs_noLoad es _ ks hn' hk
      | call g args rets =>
          rw [calls_call] at hk
          cases ks with
          | nil => exact hk.elim
          | cons k ks =>
              have ih := evAccs_noLoad es (D ++ evDefs (tk f) D (.call g args rets)) ks hn' hk.2.2
              have he : evAcc tk f σ D (.call g args rets) (k.accs P tk :: Tree.accsKids P tk ks) =
                  (k.accs P tk, Tree.accsKids P tk ks) := rfl
              simp only [accsKids_cons, he, ih, List.flatten_cons]
      | skip g args =>
          rw [calls_skip] at hk
          cases ks with
          | nil => exact hk.elim
          | cons k ks =>
              have ih := evAccs_noLoad es (D ++ evDefs (tk f) D (.skip g args)) ks hn' hk.2.2
              have he : evAcc tk f σ D (.skip g args) (k.accs P tk :: Tree.accsKids P tk ks) =
                  (k.accs P tk, Tree.accsKids P tk ks) := rfl
              simp only [accsKids_cons, he, ih, List.flatten_cons]

/-- **A valid node loading no token itself**: its accesses are its callees', in order. -/
theorem accs_noLoad {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {args rets : List E}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets)
    (hn : ∀ e ∈ (Tree.node f σ bufs kids).events P, NoTokLoad (tk f) e) :
    (Tree.node f σ bufs kids).accs P tk = (kids.map (Tree.accs P tk)).flatten := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  have hev : (Tree.node f σ bufs kids).events P = es := events_node hf hw
  rw [hev] at hn
  rw [Tree.accs, hev, evAccs_noLoad es _ kids hn hk, accsKids_eq_map]

/-- **Accesses of parts with cells apart**: a property of a cell's accesses that holds of none, each part's at the
cell, and a cell some part's accesses reach in no other part's cells, the whole's at the cell. -/
theorem accsAt_flatten {α : Type} {B : α → K → Prop} {g : α → List TokAcc} {A : K} {Q : List TokAcc → Prop}
    (h0 : Q []) : ∀ {xs : List α}, xs.Pairwise (fun x y => ∀ A, B x A → B y A → False) →
      (∀ x ∈ xs, ∀ a ∈ g x, B x a.2) → (∀ x ∈ xs, Q (accsAt A (g x))) → Q (accsAt A (xs.map g).flatten)
  | [], _, _, _ => by simpa [accsAt] using h0
  | x :: xs, hp, hl, ho => by
      rw [List.pairwise_cons] at hp
      rw [List.map_cons, List.flatten_cons, accsAt_append]
      by_cases hx : accsAt A (g x) = []
      · rw [hx, List.nil_append]
        exact accsAt_flatten h0 hp.2 (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          fun y hy => ho y (List.mem_cons_of_mem _ hy)
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hx
        obtain ⟨ha1, ha2⟩ := mem_accsAt.mp ha
        have hBx : B x A := ha2 ▸ hl x List.mem_cons_self a ha1
        have hr : accsAt A (xs.map g).flatten = [] := by
          refine List.filter_eq_nil_iff.mpr fun b hb => ?_
          obtain ⟨l, hl', hb⟩ := List.mem_flatten.mp hb
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
          have hBy := hl y (List.mem_cons_of_mem _ hy) b hb
          simp only [decide_eq_true_eq]
          rintro rfl
          exact hp.1 y hy _ hBx hBy
        rw [hr, List.append_nil]
        exact ho x List.mem_cons_self

/-- **Parts with cells apart read each cell at most once** when each part does. -/
theorem readAddrs_flatten {α : Type} {B : α → K → Prop} {g : α → List TokAcc} :
    ∀ {xs : List α}, xs.Pairwise (fun x y => ∀ A, B x A → B y A → False) → (∀ x ∈ xs, ∀ a ∈ g x, B x a.2) →
      (∀ x ∈ xs, (readAddrs (g x)).Nodup) → (readAddrs (xs.map g).flatten).Nodup
  | [], _, _, _ => by simp [readAddrs]
  | x :: xs, hp, hl, ho => by
      rw [List.pairwise_cons] at hp
      have hsub : ∀ {y : α}, (∀ a ∈ g y, B y a.2) → ∀ A ∈ readAddrs (g y), B y A := fun hy A hA => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA
        exact hy a (List.mem_filter.mp ha).1
      rw [List.map_cons, List.flatten_cons, readAddrs, List.filter_append, List.map_append, List.nodup_append]
      refine ⟨ho x List.mem_cons_self, readAddrs_flatten hp.2 (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (fun y hy => ho y (List.mem_cons_of_mem _ hy)), fun A hA A' hA' => ?_⟩
      rintro rfl
      have hBx := hsub (hl x List.mem_cons_self) A hA
      change A ∈ readAddrs (xs.map g).flatten at hA'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨l, hl', hal⟩ := List.mem_flatten.mp (List.mem_filter.mp ha).1
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
      exact hp.1 y hy _ hBx (hl y (List.mem_cons_of_mem _ hy) a hal)

/-! ## Where `HeapBuf`s lie -/

section Place

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The callees' cursors**: past the instance's `HeapBuf`s, each callee's words past its block within the
instance's other words. -/
theorem kidPos_cursor {lp : FnId → Bool} {p : ℕ × ℕ} {f : FnId} {bufs : List ℕ} {ns : List (ℕ × ℕ)}
    (hns : ∀ s ∈ ns, s.2 ≤ s.1) : ∀ q ∈ ns.zip (kidPos fs lp p f bufs ns), p.2 + bufs.sum ≤ q.2.2 ∧
      q.2.2 + q.1.1 + (if lp f then lastBlock ns else 0) ≤ p.2 + bufs.sum + (ns.map Prod.fst).sum + q.1.2 := by
  intro q hq
  by_cases hl : lp f = true ∧ ns ≠ []
  · obtain ⟨hl, hne⟩ := hl
    obtain ⟨l, b, rfl⟩ := (List.eq_nil_or_concat ns).resolve_left hne
    rw [List.concat_eq_append] at hq hns ⊢
    have hb := hns b (by simp)
    have hlb : lastBlock (l ++ [b]) = b.2 := by simp [lastBlock]
    rw [kidPos_loop hl, List.zip_append length_basesC.symm, List.mem_append] at hq
    simp only [hl, ↓reduceIte, hlb, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    rcases hq with hq | hq
    · obtain ⟨h1, h2, h3⟩ := basesC_zip hq
      omega
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
      subst hq
      simp only
      omega
  · have hl' : lp f = false ∨ ns = [] := by
      by_cases h : lp f = true
      · exact Or.inr (by simpa using fun h' => hl ⟨h, h'⟩)
      · exact Or.inl (by simpa using h)
    have hb : (if lp f = true then lastBlock ns else 0) = 0 := by
      rcases hl' with h | rfl
      · simp [h]
      · simp [lastBlock]
    rw [kidPos_not_loop' hl'] at hq
    rw [hb]
    obtain ⟨h1, h2, h3⟩ := basesC_zip hq
    omega

/-- Word `k` past `g^b`. -/
theorem addr_gpow (b k : ℕ) : (ofK (addressOfIndex b)).limb 0 * addressOfIndex k = addressOfIndex (b + k) := by
  rw [limb_ofK]; exact (pow_add _ _ _).symm

theorem exists_zip_of_mem {α β : Type} {l1 : List α} {l2 : List β} (hl : l1.length ≤ l2.length) {a : α}
    (h : a ∈ l1) : ∃ b, (a, b) ∈ l1.zip l2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨l2[i], List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩⟩

theorem placedKids_zip : ∀ {ps : List (ℕ × ℕ)} {ks : List Tree}, Tree.PlacedKids P fs cert ps ks →
    ∀ x ∈ ks.zip ps, x.1.Placed P fs cert x.2
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], _, x, hx => by simp at hx
  | p :: ps, k :: ks, h, x, hx => by
      rw [placedKids_cons] at h
      rw [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact placedKids_zip h.2 x hx

theorem bufsOkKids_mem : ∀ {ks : List Tree}, Tree.BufsOkKids P ks → ∀ k ∈ ks, k.BufsOk P
  | [], _, k, hk => by simp at hk
  | k :: ks, h, k', hk => by
      rw [Tree.BufsOkKids] at h
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h.1
      · exact bufsOkKids_mem h.2 k' hk

/-- **A subtree's `HeapBuf`s lie past its cursor, within its words**: word `i` with `p.2 ≤ i` and `i` plus its block
below `p.2` plus its words. -/
theorem bufAddrs_reg : ∀ (t : Tree) (p : ℕ × ℕ), t.Placed P fs cert p → t.BufsOk P → ∀ A, t.BufAddrs P A →
    ∃ i, A = addressOfIndex i ∧ p.2 ≤ i ∧ i + t.block fs P.loop < p.2 + t.total fs := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro p hp hb A hA
    rw [placed_node] at hp
    rw [Tree.BufsOk] at hb
    rw [bufAddrs_node] at hA
    rw [block_node, total_node, nodeBlock]
    have hlb := lastBlock_le_sum _ (sz_le (fs := fs) (lp := P.loop) kids)
    rw [sum_map_sz] at hlb
    rcases hA with ⟨q, hq, k, hk, rfl⟩ | hA
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
      rw [List.getElem?_zip_eq_some] at hj
      obtain ⟨hd, hn⟩ := hj
      have h1 := congrArg (·[j]?) hp.1.1
      simp only [List.getElem?_map, hd, Option.map_some] at h1
      obtain ⟨b, hbj, hσ⟩ : ∃ b, (bases p.2 bufs)[j]? = some b ∧ σ q.1 = ofK (addressOfIndex b) := by
        cases hbj : (bases p.2 bufs)[j]? with
        | none => rw [hbj] at h1; cases h1
        | some b => rw [hbj] at h1; exact ⟨b, rfl, Option.some.inj h1⟩
      have hz : (q.2, b) ∈ bufs.zip (bases p.2 bufs) :=
        List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hn, hbj⟩⟩
      have hbz := bases_zip hz
      refine ⟨b + k, by rw [hσ, addr_gpow], by omega, ?_⟩
      split <;> omega
    · obtain ⟨k, hk, hkA⟩ := bufAddrsKids_iff.mp hA
      have hl := length_kidPos (fs := fs) (lp := P.loop) p f bufs (kids.map (Tree.sz fs P.loop))
      rw [List.length_map] at hl
      obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)))
        (by omega) hk
      obtain ⟨i, rfl, hi1, hi2⟩ := ih k hk q (placedKids_zip hp.2 _ hx) (bufsOkKids_mem hb.2 k hk) A hkA
      have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip
          (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) := by
        rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
      obtain ⟨c1, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz
      have c1' : p.2 + bufs.sum ≤ q.2 := c1
      have c2' : q.2 + k.total fs + (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
          p.2 + bufs.sum + Tree.totalKids fs kids + k.block fs P.loop := by
        have := c2; rw [sum_map_sz] at this; exact this
      refine ⟨i, rfl, by omega, by omega⟩
  · intro p _ _ A hA
    exact (not_bufAddrs_phantom hA).elim

/-- **Distinct callees' `HeapBuf`s are apart**, on a placed node within the first `2^64 - 1` words. -/
theorem kids_bufAddrs_pairwise {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (hbd : p.2 + (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop) :
    kids.Pairwise fun k k' => ∀ A, k.BufAddrs P A → k'.BufAddrs P A → False := by
  rw [placed_node] at hp
  rw [Tree.BufsOk] at hb
  rw [block_node] at hpb
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hl : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
  have hpw := kidPos_pairwise (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb
  rw [← hps, List.zip_map_left, List.pairwise_map] at hpw
  -- each callee's cells are words of its region, below the bound
  have hreg : ∀ x ∈ kids.zip ps, ∀ A, x.1.BufAddrs P A →
      ∃ i, A = addressOfIndex i ∧ InReg (x.1.sz fs P.loop) x.2 i ∧ i < 2 ^ 64 - 1 := by
    intro x hx A hA
    obtain ⟨i, rfl, hi1, hi2⟩ := bufAddrs_reg x.1 x.2 (placedKids_zip hp.2 x hx)
      (bufsOkKids_mem hb.2 x.1 (List.of_mem_zip hx).1) A hA
    have hxz : (x.1.sz fs P.loop, x.2) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
      rw [List.zip_map_left]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have hin : InReg (x.1.sz fs P.loop) x.2 i := Or.inr ⟨hi1, by simpa [Tree.sz] using hi2⟩
    have hout := ((kidPos_regions (sz_le (fs := fs) (lp := P.loop) kids) hpb _ hxz).2 i hin).1
    have hbt := block_le_total (fs := fs) (lp := P.loop) (Tree.node f σ bufs kids)
    rw [total_node, block_node, ← sum_map_sz (lp := P.loop)] at hbt hbd
    unfold InReg at hout
    refine ⟨i, rfl, hin, ?_⟩
    generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢
    omega
  have hz : (kids.zip ps).Pairwise fun x y => ∀ A, x.1.BufAddrs P A → y.1.BufAddrs P A → False := by
    refine hpw.imp_of_mem fun {x y} hx hy hd A hAx hAy => ?_
    obtain ⟨i, rfl, hix, hib⟩ := hreg x hx A hAx
    obtain ⟨i', hii, hiy, hib'⟩ := hreg y hy _ hAy
    have : i = i' := gpow_injOn (by simpa using hib) (by simpa using hib') hii
    subst this
    exact hd i hix hiy
  have hm : (kids.zip ps).map Prod.fst = kids := List.map_fst_zip (by omega)
  rw [← hm, List.pairwise_map]
  exact hz

end Place

/-! ## Covered trees -/

section Cover

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader}

/-- **A covered tree is an owner**, placed within the first `2^64 - 1` words. -/
theorem tokOwn_of_cover : ∀ (t : Tree) (p : ℕ × ℕ) {args rets : List E}, t.Valid P rd args rets → t.BufsOk P →
    t.Placed P fs cert p → p.1 + t.block fs P.loop ≤ p.2 → p.2 + t.total fs ≤ 2 ^ 64 - 1 + t.block fs P.loop →
    t.TokCover P tk → t.TokOwn P tk := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro p args rets hv hb hp hpb hbd hc
    rw [tokCover_node] at hc
    rcases hc with hc | ⟨hn, hkc⟩
    · exact hc
    have hacc := accs_noLoad hv hn
    have hpw := kids_bufAddrs_pairwise hp hb hpb hbd
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    have hp' := hp
    rw [placed_node] at hp'
    have hb' := hb
    rw [Tree.BufsOk] at hb'
    rw [block_node] at hpb
    set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
    have hl : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
    have hreg := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb
    -- every callee is an owner
    have hown : ∀ k ∈ kids, k.TokOwn P tk := by
      intro k hk
      obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := ps) (by omega) hk
      rcases kidsValid_mem hkv hk with ⟨a, r, hkv'⟩ | ⟨g, σ', he⟩
      · have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
          rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
        have h1 : q.1 + k.block fs P.loop ≤ q.2 := (hreg _ hxz).1
        obtain ⟨-, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz
        have c2' : q.2 + k.total fs + (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
            p.2 + bufs.sum + Tree.totalKids fs kids + k.block fs P.loop := by
          have := c2; rw [sum_map_sz] at this; exact this
        refine ih _ hk _ hkv' (bufsOkKids_mem hb'.2 _ hk) (placedKids_zip hp'.2 _ hx) h1 ?_
          (tokCoverKids_iff.mp hkc _ hk)
        have hbd' : p.2 + (fs f + Tree.totalKids fs kids + bufs.sum) ≤ 2 ^ 64 - 1 +
            (fs f + if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) := by
          rw [total_node, block_node, nodeBlock] at hbd; exact hbd
        clear hbd
        dsimp only
        generalize (2 : ℕ) ^ 64 - 1 = B at hbd' ⊢
        omega
      · rw [he]; exact tokOwn_phantom
    refine ⟨fun a ha => ?_, ?_, ?_⟩
    · rw [hacc] at ha
      obtain ⟨l, hl', ha⟩ := List.mem_flatten.mp ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl'
      exact bufAddrs_node.mpr (Or.inr (bufAddrsKids_iff.mpr ⟨k, hk, (hown k hk).1 a ha⟩))
    · rw [hacc]
      exact accsOk_nil_iff.mpr fun A => accsAt_flatten (Q := AccsOk []) trivial hpw (fun k hk => (hown k hk).1)
        fun k hk => accsOk_nil_iff.mp (hown k hk).2.1 A
    · rw [hacc]
      exact readAddrs_flatten hpw (fun k hk => (hown k hk).1) fun k hk => (hown k hk).2.2
  · intro _ _ _ hv
    exact hv.elim

/-- **Covered callees' token cells are pairwise apart**, on a placed node within the first `2^64 - 1` words. -/
theorem accs_kids_pairwise {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (hbd : p.2 + (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hl : ∀ k ∈ kids, ∀ a ∈ k.accs P tk, k.BufAddrs P a.2) :
    (kids.map fun k (A : K) => ∃ b, (b, A) ∈ k.accs P tk).Pairwise fun o o' => ∀ A, o A → o' A → False := by
  rw [List.pairwise_map]
  refine (kids_bufAddrs_pairwise hp hb hpb hbd).imp_of_mem fun {k k'} hk hk' hd A ⟨b, hb⟩ ⟨b', hb'⟩ => ?_
  exact hd A (hl k hk _ hb) (hl k' hk' _ hb')

/-- **A covered root's token cells lie past its cursor.** -/
theorem accs_cursor {t : Tree} {p : ℕ × ℕ} {args rets : List E} (hv : t.Valid P rd args rets) (hb : t.BufsOk P)
    (hp : t.Placed P fs cert p) (hpb : p.1 + t.block fs P.loop ≤ p.2)
    (hbd : p.2 + t.total fs ≤ 2 ^ 64 - 1 + t.block fs P.loop)
    (hc : t.TokCover P tk) : ∀ a ∈ t.accs P tk, ∃ i, a.2 = addressOfIndex i ∧ p.2 ≤ i ∧ i < p.2 + t.total fs :=
  fun a ha => by
    obtain ⟨i, e, h1, h2⟩ := bufAddrs_reg t p hp hb a.2 ((tokOwn_of_cover t p hv hb hp hpb hbd hc).1 a ha)
    exact ⟨i, e, h1, by omega⟩

/-- **A covered root's heap token cells agree**, its other reads meeting no stored cell. -/
theorem tokHeapOk_of_cover {tr : FnId → ℕ → Bool} (hTT : TokTyped P tk tr) {t : Tree} {p : ℕ × ℕ}
    (hv : t.Valid P rd [] []) (hb : t.BufsOk P) (hp : t.Placed P fs cert p) (hpb : p.1 + t.block fs P.loop ≤ p.2)
    (hbd : p.2 + t.total fs ≤ 2 ^ 64 - 1 + t.block fs P.loop) (hc : t.TokCover P tk)
    (hpl : ∀ A ∈ t.plainAddrs P tk, (true, A) ∉ t.accs P tk) : t.TokHeapOk P tk :=
  tokHeapOk_of_at hTT hv (tokOwn_of_cover t p hv hb hp hpb hbd hc).accsOk hpl

end Cover

/-! ## A re-choice of temporaries -/

section Retemp

variable {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E} {rd0 : Reader} {σ σ' : Val}

theorem evAccs_congr {f : FnId} : ∀ (es : List Ev) (D : List V) (ks : List (List TokAcc)), EvAgree σ σ' es →
    evAccs tk f σ' D es ks = evAccs tk f σ D es ks
  | [], _, _, _ => by rw [evAccs, evAccs]
  | e :: es, D, ks, h => by
      have h' : EvAgree σ σ' es := fun e' he' => h e' (List.mem_cons_of_mem _ he')
      have he : evAcc tk f σ' D e ks = evAcc tk f σ D e ks := by
        cases e with
        | atom a =>
            cases a with
            | load d p off =>
                have hp := h _ List.mem_cons_self p (by simp [Ev.uses, atomUses])
                simp only [evAcc, ldAddr, hp]
            | _ => rfl
        | _ => cases ks <;> rfl
      rw [evAccs, evAccs, he, evAccs_congr es _ _ h']

theorem atomEqns_fst_congr : ∀ (a : Atom), (∀ v ∈ atomUses a, σ' v = σ v) →
    (atomEqns σ' a).map Prod.fst = (atomEqns σ a).map Prod.fst
  | .load d p off, h => by simp only [atomEqns, h p (by simp [atomUses]), List.map_cons, List.map_nil]
  | .rangeCheck x y t1 t2 k, h => by
      simp only [atomEqns, h x (by simp [atomUses]), h y (by simp [atomUses]), List.map_cons, List.map_nil]
  | .frameAddr p run, h => by
      simp only [atomEqns, h p (by simp [atomUses])]
      exact List.ext_getElem (by simp) fun k h1 h2 => by simp
  | .touch t p, h => by simp only [atomEqns, h p (by simp [atomUses]), List.map_cons, List.map_nil]
  | .const .., _ => rfl
  | .add .., _ => rfl
  | .mul .., _ => rfl
  | .copy .., _ => rfl
  | .assertEq .., _ => rfl
  | .assertNe .., _ => rfl
  | .assertInK .., _ => rfl
  | .keccak .., _ => rfl
  | .hint _, _ => rfl

theorem dest_heapAddrs_congr {d : Dest} (h : ∀ v ∈ destUses d, σ' v = σ v) : d.heapAddrs σ' = d.heapAddrs σ := by
  cases d with
  | heap p off len => simp only [Dest.heapAddrs, h p (by simp [destUses])]
  | stack _ => rfl

theorem hint_heapAddrs_congr {hh : Hint} (h : ∀ v ∈ hintUses hh, σ' v = σ v) :
    hh.heapAddrs σ' = hh.heapAddrs σ := by
  cases hh with
  | witness _ d => exact dest_heapAddrs_congr fun v hv => h v (by simpa [hintUses] using hv)
  | bits _ _ _ d => exact dest_heapAddrs_congr fun v hv => h v (by simp [hintUses, hv])
  | bitsExp _ _ d => exact dest_heapAddrs_congr fun v hv => h v (by simp [hintUses, hv])
  | digitsExp _ _ _ _ _ _ d => exact dest_heapAddrs_congr fun v hv => h v (by simp [hintUses, hv])
  | windowsExp _ _ _ _ d => exact dest_heapAddrs_congr fun v hv => h v (by simp [hintUses, hv])
  | log2Ceil b _ _ _ => exact dest_heapAddrs_congr fun v hv => h v (by simp [hintUses, hv])
  | _ => rfl

theorem ev_plainAddrs_congr {tkf : V → Bool} {e : Ev} (h : ∀ v ∈ e.uses, σ' v = σ v) :
    e.plainAddrs tkf σ' = e.plainAddrs tkf σ := by
  cases e with
  | atom a =>
      cases a with
      | load d p off => simp only [Ev.plainAddrs, ldAddr, h p (by simp [Ev.uses, atomUses])]
      | hint hh => exact hint_heapAddrs_congr fun v hv => h v (by simpa [Ev.uses, atomUses] using hv)
      | rangeCheck _ _ _ _ _ => rfl
      | touch _ _ => rfl
      | _ =>
          simp only [Ev.plainAddrs]
          exact atomEqns_fst_congr _ fun v hv => h v (by simpa [Ev.uses] using hv)
  | _ => rfl

mutual
/-- **A re-choice of temporaries keeps the token loads.** -/
theorem accs_retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ) {args rets : List E}, t.Valid P rd0 args rets →
    (t.retemp P fs ν pos).accs P tk = t.accs P tk
  | .node f σ bufs kids, pos, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hk⟩ => by
      have hag := evAgree_retemp (ν := ν) hF hf (fp := pos.1) hw
      rw [retemp_node, Tree.accs, Tree.accs, events_retemp hF, events_node hf hw (bufs := bufs) (kids := kids),
        evAccs_congr _ _ _ hag, accsKids_retemp hF kids σ (calls es) _ hk]
  | .phantom .., _, _, _, hv => hv.elim

/-- `accs_retemp` of the callees. -/
theorem accsKids_retemp (hF : P.Fresh) : ∀ (ks : List Tree) (σ : Val) (cs : List Call) (ps : List (ℕ × ℕ)),
    Tree.KidsValid P rd0 σ cs ks → Tree.accsKids P tk (Tree.retempKids P fs ν ps ks) = Tree.accsKids P tk ks
  | [], _, _, _, _ => by rw [retempKids_nil]
  | _ :: _, _, _, [], _ => by rw [Tree.retempKids]
  | k :: ks, σ, c :: cs, p :: ps, ⟨_, hc, hks⟩ => by
      rw [retempKids_cons, accsKids_cons, accsKids_cons, accsKids_retemp hF ks σ cs ps hks]
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        rw [accs_retemp hF k p hc]
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σk, rfl⟩, -⟩ := hc
        rw [retemp_phantom]
  | _ :: _, _, [], _ :: _, h => h.elim
end

mutual
/-- **A re-choice of temporaries keeps the other reads' addresses.** -/
theorem plainAddrs_retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ) {args rets : List E},
    t.Valid P rd0 args rets → (t.retemp P fs ν pos).plainAddrs P tk = t.plainAddrs P tk
  | .node f σ bufs kids, pos, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hk⟩ => by
      have hag := evAgree_retemp (ν := ν) hF hf (fp := pos.1) hw
      rw [retemp_node, Tree.plainAddrs, Tree.plainAddrs, events_retemp hF,
        events_node hf hw (bufs := bufs) (kids := kids), plainAddrsKids_retemp hF kids σ (calls es) _ hk]
      congr 1
      exact List.flatMap_congr fun e he => ev_plainAddrs_congr (hag e he)
  | .phantom .., _, _, _, hv => hv.elim

/-- `plainAddrs_retemp` of the callees. -/
theorem plainAddrsKids_retemp (hF : P.Fresh) : ∀ (ks : List Tree) (σ : Val) (cs : List Call)
    (ps : List (ℕ × ℕ)), Tree.KidsValid P rd0 σ cs ks →
      Tree.plainAddrsKids P tk (Tree.retempKids P fs ν ps ks) = Tree.plainAddrsKids P tk ks
  | [], _, _, _, _ => by rw [retempKids_nil]
  | _ :: _, _, _, [], _ => by rw [Tree.retempKids]
  | k :: ks, σ, c :: cs, p :: ps, ⟨_, hc, hks⟩ => by
      rw [retempKids_cons, Tree.plainAddrsKids, Tree.plainAddrsKids, plainAddrsKids_retemp hF ks σ cs ps hks]
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        rw [plainAddrs_retemp hF k p hc]
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σk, rfl⟩, -⟩ := hc
        rw [retemp_phantom]
  | _ :: _, _, [], _ :: _, h => h.elim
end

theorem allocDsts_mem_uses {es : List Ev} {d : V} (h : d ∈ allocDsts es) : ∃ e ∈ es, d ∈ e.uses := by
  obtain ⟨e, he, hd⟩ := List.mem_filterMap.mp h
  refine ⟨e, he, ?_⟩
  cases e with
  | atom a =>
      cases a with
      | hint hh =>
          cases hh <;> simp_all [Ev.allocDst?, Ev.uses, atomUses, hintUses]
      | _ => simp [Ev.allocDst?] at hd
  | _ => simp [Ev.allocDst?] at hd

mutual
/-- **A re-choice of temporaries keeps the `HeapBuf` cells.** -/
theorem bufAddrs_retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ) {args rets : List E},
    t.Valid P rd0 args rets → ∀ A, (t.retemp P fs ν pos).BufAddrs P A ↔ t.BufAddrs P A
  | .node f σ bufs kids, pos, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hk⟩, A => by
      have hag := evAgree_retemp (ν := ν) hF hf (fp := pos.1) hw
      rw [retemp_node, bufAddrs_node, bufAddrs_node, events_retemp hF, events_node hf hw (bufs := bufs) (kids := kids),
        bufAddrsKids_retemp hF kids σ (calls es) _ hk A]
      refine or_congr_left ?_
      unfold ownBufAddrs
      refine exists_congr fun q => and_congr_right fun hq => ?_
      obtain ⟨e, he, hd⟩ := allocDsts_mem_uses (List.of_mem_zip hq).1
      rw [hag e he q.1 hd]
  | .phantom .., _, _, _, hv, _ => hv.elim

/-- `bufAddrs_retemp` of the callees. -/
theorem bufAddrsKids_retemp (hF : P.Fresh) : ∀ (ks : List Tree) (σ : Val) (cs : List Call)
    (ps : List (ℕ × ℕ)), Tree.KidsValid P rd0 σ cs ks →
      ∀ A, Tree.BufAddrsKids P (Tree.retempKids P fs ν ps ks) A ↔ Tree.BufAddrsKids P ks A
  | [], _, _, _, _, _ => by rw [retempKids_nil]
  | _ :: _, _, _, [], _, _ => by rw [Tree.retempKids]
  | k :: ks, σ, c :: cs, p :: ps, ⟨_, hc, hks⟩, A => by
      rw [retempKids_cons, Tree.BufAddrsKids, Tree.BufAddrsKids, bufAddrsKids_retemp hF ks σ cs ps hks A]
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        rw [bufAddrs_retemp hF k p hc A]
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σk, rfl⟩, -⟩ := hc
        rw [retemp_phantom]
  | _ :: _, _, [], _ :: _, h, _ => h.elim
end

theorem tokOwn_retemp (hF : P.Fresh) {t : Tree} (pos : ℕ × ℕ) {args rets : List E} (hv : t.Valid P rd0 args rets)
    (h : t.TokOwn P tk) : (t.retemp P fs ν pos).TokOwn P tk := by
  unfold Tree.TokOwn
  rw [accs_retemp hF t pos hv]
  exact ⟨fun a ha => (bufAddrs_retemp hF t pos hv a.2).mpr (h.1 a ha), h.2⟩

mutual
/-- **A re-choice of temporaries keeps the cover.** -/
theorem tokCover_retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ) {args rets : List E},
    t.Valid P rd0 args rets → t.TokCover P tk → (t.retemp P fs ν pos).TokCover P tk
  | t@(.node f σ bufs kids), pos, _, _, hv@⟨fn, hf, _, es, vs, hw, _, _, hk⟩, hc => by
      rw [tokCover_node] at hc
      rcases hc with hc | ⟨hn, hks⟩
      · exact tokCover_node.mpr (Or.inl (tokOwn_retemp hF pos hv hc))
      · rw [retemp_node, tokCover_node]
        refine Or.inr ⟨?_, tokCoverKids_retemp hF kids σ (calls es) _ hk hks⟩
        rw [events_retemp hF, events_node hf hw (bufs := bufs) (kids := kids)]
        rw [events_node hf hw] at hn
        exact hn
  | .phantom .., _, _, _, hv, _ => hv.elim

/-- `tokCover_retemp` of the callees. -/
theorem tokCoverKids_retemp (hF : P.Fresh) : ∀ (ks : List Tree) (σ : Val) (cs : List Call)
    (ps : List (ℕ × ℕ)), Tree.KidsValid P rd0 σ cs ks → Tree.TokCoverKids P tk ks →
      Tree.TokCoverKids P tk (Tree.retempKids P fs ν ps ks)
  | [], _, _, _, _, _ => by rw [retempKids_nil, Tree.TokCoverKids]; trivial
  | _ :: _, _, _, [], _, h => by rw [Tree.retempKids]; exact h
  | k :: ks, σ, c :: cs, p :: ps, ⟨_, hc, hks⟩, h => by
      rw [Tree.TokCoverKids] at h
      rw [retempKids_cons, Tree.TokCoverKids]
      refine ⟨?_, tokCoverKids_retemp hF ks σ cs ps hks h.2⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        exact tokCover_retemp hF k p hc h.1
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨f, σk, rfl⟩, -⟩ := hc
        rw [retemp_phantom, Tree.TokCover]; trivial
  | _ :: _, _, [], _ :: _, h, _ => h.elim
end

end Retemp

end

end LeanVM.Guest.Memory
