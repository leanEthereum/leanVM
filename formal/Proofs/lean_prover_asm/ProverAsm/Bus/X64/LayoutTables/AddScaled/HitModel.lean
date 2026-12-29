module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Model

/-!
# `Form::add_scaled`'s model: the inserted key's value

After an insertion the tree holds `entryAdd E m 0`, the new key `m` with `E::ZERO` in a leaf below
some parents. Adding `c` to that key's value gives `entryAdd E m c` (`hit_entries`): on sorted
entries the key `m` sits at one place, the one `entryAdd` puts it (`entryAdd_set`).

The parents a split leaves above a subtree: `plug_append` and `pathShape_append` join paths, and `Hole`
is a child's place in a node, the node the same whatever the child put there. One level up the climb,
the parent with the split child's halves is `insP` (`ins_insP`), the key's leaf below it at the half's
edge (`insP_plug`), and in a split parent's halves at the edge's place in its half (`halves_hole`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open ProverAsm.Bus.X64.LayoutTables ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (entries_mk)
open LeanVM.Parameters (E)

/-! ## The key's value -/

/-- **`entryAdd`'s place for `m`**: one index `q` and a base value, the added value `base + v` there
whatever `v`. -/
theorem entryAdd_set : ∀ (ts : List (List Nat × E)) (m : List Nat), ∃ q base,
    (entryAdd ts m 0)[q]? = some (m, base + 0) ∧ ∀ v, entryAdd ts m v = (entryAdd ts m 0).set q (m, base + v)
  | [], m => ⟨0, 0, rfl, fun v => rfl⟩
  | (m', c) :: rest, m => by
    rcases h : monoCmp m m' with _ | _ | _
    · exact ⟨0, 0, by simp [entryAdd, h], fun v => by simp [entryAdd, h]⟩
    · obtain rfl := (monoCmp_eq_iff _ _).mp h
      exact ⟨0, c, by simp [entryAdd, h], fun v => by simp [entryAdd, h]⟩
    · obtain ⟨q, base, h1, h2⟩ := entryAdd_set rest m
      exact ⟨q + 1, base, by simpa [entryAdd, h] using h1, fun v => by simp [entryAdd, h, h2 v]⟩

/-- In sorted entries a key sits at one index. -/
theorem sorted_key_unique {ts : List (List Nat × E)} (h : TermsSorted ts) {p q : Nat} {x y : List Nat × E}
    (hp : ts[p]? = some x) (hq : ts[q]? = some y) (he : x.1 = y.1) : p = q := by
  obtain ⟨hp', rfl⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hq', rfl⟩ := List.getElem?_eq_some_iff.mp hq
  have hself : ∀ a : List Nat, monoCmp a a ≠ .lt := fun a h' => by
    have := (monoCmp_eq_iff a a).mpr rfl; rw [h'] at this; cases this
  rcases Nat.lt_trichotomy p q with hl | rfl | hl
  · have := List.pairwise_iff_getElem.mp h p q hp' hq' hl
    rw [he] at this; exact absurd this (hself _)
  · rfl
  · have := List.pairwise_iff_getElem.mp h q p hq' hp' hl
    rw [he] at this; exact absurd this (hself _)

/-- **A path's entries around its subtree's**: a prefix and a suffix that do not depend on the subtree. -/
theorem ctxEntries_split : ∀ (ctx : Path), PathOk ctx → ∃ L R, ∀ X, ctxEntries ctx X = L ++ X ++ R
  | [], _ => ⟨[], [], fun X => by simp [ctxEntries]⟩
  | (p, i) :: ctx, hok => by
    have hq := hok _ List.mem_cons_self
    obtain ⟨L1, R1, h1⟩ := weave_set_split (p.edges.map Node.entries) (p.keys.map (·.2)) i (by simpa using hq.2)
    obtain ⟨L, R, h⟩ := ctxEntries_split ctx fun q hq' => hok q (List.mem_cons_of_mem _ hq')
    exact ⟨L ++ L1, R1 ++ R, fun X => by simp [ctxEntries, h1, h]⟩

/-- **The inserted key's value plus `c`**: below parents holding `entryAdd E m 0`, the leaf's key `m`
with the value `0` and `c` added holds `entryAdd E m c`. -/
theorem hit_entries {ctx : Path} (hok : PathOk ctx) {a : BitVec 64} {ks : List KV} {j : Nat} (hj : j < ks.length)
    {ts : List (List Nat × E)} {m : List Nat} (hs : TermsSorted ts)
    (hT : (plug ctx (.mk a ks [])).entries = entryAdd ts m 0) (hm : ks[j].2.1 = m) (hv : ks[j].2.2 = 0)
    (c : E) : (plug ctx ((Node.mk a ks []).setKey j (ks[j].1, m, ks[j].2.2 + c))).entries = entryAdd ts m c := by
  obtain ⟨L, R, hLR⟩ := ctxEntries_split ctx hok
  have hleaf : ∀ ks' : List KV, (Node.mk a ks' []).entries = ks'.map (·.2) := fun ks' => by
    rw [entries_mk]; simp [Node.weave]
  rw [plug_entries, hLR, hleaf] at hT
  rw [Node.setKey, plug_entries, hLR, hleaf, List.map_set]
  obtain ⟨q, base, hq, hset⟩ := entryAdd_set ts m
  have hsort := entryAdd_sorted ts m 0 hs
  have hp : (entryAdd ts m 0)[L.length + j]? = some (m, 0) := by
    rw [← hT, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
    simp [← hm, ← hv]
  obtain rfl := sorted_key_unique hsort hp hq rfl
  have hb : base = 0 := by
    rw [hp, Option.some.injEq, Prod.mk.injEq, add_zero] at hq; exact hq.2.symm
  rw [hset c, ← hT, hb, hv]
  simp only [List.append_assoc]
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left, List.set_append_left _ _ (by simpa using hj)]

/-! ## Paths -/

theorem plug_append : ∀ (A B : Path) (n : Node), plug (A ++ B) n = plug B (plug A n)
  | [], _, _ => rfl
  | (p, i) :: A, B, n => plug_append A B (p.setEdge i n)

theorem pathShape_append : ∀ {h : Nat} (A B : Path), PathShape h A → PathShape (h + A.length) B →
    PathShape h (A ++ B)
  | _, [], _, _, hB => by simpa using hB
  | h, (p, i) :: A, B, ⟨hp, hi, hA⟩, hB =>
      ⟨hp, hi, pathShape_append A B hA (by simpa [Nat.add_assoc, Nat.add_comm 1] using hB)⟩

theorem setEdge_getElem {a : BitVec 64} {ks : List KV} {es : List Node} {i : Nat} (hi : i < es.length) :
    (Node.mk a ks es).setEdge i es[i] = .mk a ks es := by
  simp [Node.setEdge]

/-- **A child's place**: the node `p` as `p.setEdge i` of whatever child, `p`'s own child there. -/
def Hole (p : Node) (i : Nat) (n : Node) : Prop := i < p.edges.length ∧ p.edges[i]? = some n

theorem Hole.plug {p : Node} {i : Nat} {n : Node} (h : Hole p i n) : p.setEdge i n = p := by
  obtain ⟨a, ks, es⟩ := p
  obtain ⟨hi, he⟩ := h
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp he
  exact setEdge_getElem hi

/-! ## The key's leaf one level up -/

/-- **The parent `p` with the split child's halves** `l`, `kup`, `r` at its edge `i`: `ins`'s node before
it splits. -/
def insP (p : Node) (i : Nat) (l : Node) (kup : KV) (r : Node) : Node :=
  .mk p.addr (p.keys.insertIdx i kup) ((p.edges.set i l).insertIdx (i + 1) r)

/-- **`ins` into the parent** is `insP`: as it is with room, else its halves around key `splitIdx i`. -/
theorem ins_insP (p : Node) (i : Nat) (l : Node) (kup : KV) (r : Node) (a : BitVec 64) :
    ins (p.setEdge i l) i kup (some r) a =
      if p.keys.length < 11 then .fit (insP p i l kup r) else
        .split (.mk p.addr ((insP p i l kup r).keys.take (splitIdx i)) ((insP p i l kup r).edges.take (splitIdx i + 1)))
          ((insP p i l kup r).keys.getD (splitIdx i) kup)
          (.mk a ((insP p i l kup r).keys.drop (splitIdx i + 1)) ((insP p i l kup r).edges.drop (splitIdx i + 1))) := by
  obtain ⟨b, ks, es⟩ := p
  rfl

/-- `insP`'s edges `i` and `i + 1`: the halves. -/
theorem insP_edge {p : Node} {i : Nat} (hi : i < p.edges.length) (l : Node) (kup : KV) (r : Node) :
    (insP p i l kup r).edges[i]? = some l ∧ (insP p i l kup r).edges[i + 1]? = some r := by
  obtain ⟨b, ks, es⟩ := p
  simp only [insP, Node.edges] at hi ⊢
  have hl : i + 1 ≤ (es.set i l).length := by simp; omega
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_insertIdx_of_lt (by omega), List.getElem?_set_self hi]
  · rw [List.getElem?_insertIdx_self, ite_eq_left hl]

/-- `insP`'s edges: one more child than keys. -/
theorem insP_len {p : Node} {i : Nat} (hp : p.edges.length = p.keys.length + 1) (hi : i < p.edges.length)
    (l : Node) (kup : KV) (r : Node) :
    (insP p i l kup r).edges.length = (insP p i l kup r).keys.length + 1 ∧
      (insP p i l kup r).keys.length = p.keys.length + 1 := by
  obtain ⟨b, ks, es⟩ := p
  simp only [insP, Node.edges, Node.keys] at hp hi ⊢
  rw [List.length_insertIdx_of_le_length (by simp; omega), List.length_set,
    List.length_insertIdx_of_le_length (by omega)]
  omega

/-- **The key's leaf below `insP`**: the half `l` or `r` holding it at the path `pH` is `insP`'s child,
`insP` holds it at `pH` and the edge. -/
theorem insP_plug {p : Node} {i : Nat} (hi : i < p.edges.length) {l : Node} {kup : KV} {r : Node}
    {side : Bool} {pH : Path} {nd : Node} (h : (if side then l else r) = plug pH nd) :
    plug (pH ++ [(insP p i l kup r, if side then i else i + 1)]) nd = insP p i l kup r := by
  rw [plug_append, ← h]
  obtain ⟨h1, h2⟩ := insP_edge hi l kup r
  have hl : i + 1 < (insP p i l kup r).edges.length := (List.getElem?_eq_some_iff.mp h2).1
  cases side
  · exact Hole.plug ⟨hl, h2⟩
  · exact Hole.plug ⟨by omega, h1⟩

/-- **A child of a node's halves**: the edge `j` of the node, in its left half below `s + 1`, else in
its right half `s + 1` on. -/
theorem halves_hole {E : List Node} {s j : Nat} {c : Node} (h : E[j]? = some c) :
    (j < s + 1 ∧ (E.take (s + 1))[j]? = some c) ∨ (s + 1 ≤ j ∧ (E.drop (s + 1))[j - (s + 1)]? = some c) := by
  rcases Nat.lt_or_ge j (s + 1) with hj | hj
  · exact .inl ⟨hj, by rw [List.getElem?_take_of_lt hj]; exact h⟩
  · exact .inr ⟨hj, by rw [List.getElem?_drop, Nat.add_sub_cancel' hj]; exact h⟩

/-- **The key's leaf below a split parent's halves**: `insP`'s edges cut at `s + 1`, the half holding the
key's leaf holds it at `pH` and its edge `j`, one of its edges. -/
theorem insP_split_plug {p : Node} {i : Nat} (hi : i < p.edges.length) {l : Node} {kup : KV} {r : Node}
    {side : Bool} {pH : Path} {nd : Node} (h : (if side then l else r) = plug pH nd) (s : Nat)
    (aL aR : BitVec 64) (KL KR : List KV) :
    ∃ side' : Bool, ∃ j,
      j < (if side' then Node.mk aL KL ((insP p i l kup r).edges.take (s + 1))
        else Node.mk aR KR ((insP p i l kup r).edges.drop (s + 1))).edges.length ∧
      (if side' then Node.mk aL KL ((insP p i l kup r).edges.take (s + 1))
        else Node.mk aR KR ((insP p i l kup r).edges.drop (s + 1))) =
      plug (pH ++ [(if side' then Node.mk aL KL ((insP p i l kup r).edges.take (s + 1))
        else Node.mk aR KR ((insP p i l kup r).edges.drop (s + 1)), j)]) nd := by
  obtain ⟨h1, h2⟩ := insP_edge hi l kup r
  have hE : (insP p i l kup r).edges[if side then i else i + 1]? = some (if side then l else r) := by
    cases side
    · exact h2
    · exact h1
  rw [h] at hE
  rcases halves_hole (s := s) hE with ⟨-, hL⟩ | ⟨-, hR⟩
  · refine ⟨true, if side then i else i + 1, (List.getElem?_eq_some_iff.mp hL).1, ?_⟩
    simp only [ite_true]
    rw [plug_append]
    exact (Hole.plug ⟨(List.getElem?_eq_some_iff.mp hL).1, hL⟩).symm
  · refine ⟨false, (if side then i else i + 1) - (s + 1), (List.getElem?_eq_some_iff.mp hR).1, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [plug_append]
    exact (Hole.plug ⟨(List.getElem?_eq_some_iff.mp hR).1, hR⟩).symm

end ProverAsm.Bus.X64.LayoutTables.AddScaled

end
