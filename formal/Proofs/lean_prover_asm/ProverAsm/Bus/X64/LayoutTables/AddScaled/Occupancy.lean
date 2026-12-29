module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.HitModel
public import ProverAsm.Bus.X64.LayoutTables.Occupied

/-!
# `Form::add_scaled`: the insertion keeps the tree occupied

The tree `self` holds stays `Occupied` through each insertion cut. Below a root, a subtree is `Node.Full` and
any full subtree can take its place (`occupied_plug`). A node with as many keys and the same children keeps the
tree occupied (`occupied_plug_congr`: a leaf's insertion with room, a value's update). A split child's full
halves into a parent with room (`occupied_plug_insP`) or a new root over them (`occupied_root`) keep it
occupied; a full parent's halves are full (`SplitModel`'s `full_splitLeft`, `full_splitRight`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open ProverAsm.Bus.X64.LayoutTables

public section

/-- A member of a list with `l` at `i` is `l` or a member of the list with `o` there. -/
theorem mem_set_set {α : Type} {es : List α} {i : Nat} {l o c : α} (h : c ∈ es.set i l) :
    c = l ∨ c ∈ es.set i o := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  by_cases hji : i = j
  · subst hji
    exact .inl (List.getElem_set_self _)
  · refine .inr ?_
    rw [List.getElem_set_ne hji]
    have hj' : j < (es.set i o).length := by simpa using hj
    have := List.getElem_mem hj'
    rwa [List.getElem_set_ne hji] at this

/-- **Below a root, the subtree is full**, and any full subtree in its place keeps the tree occupied. -/
theorem occupied_plug : ∀ (ctx : Path), PathOk ctx → ctx ≠ [] → ∀ {n : Node}, Occupied (some (plug ctx n)) →
    n.Full ∧ ∀ n' : Node, n'.Full → Occupied (some (plug ctx n'))
  | [], _, h, _, _ => absurd rfl h
  | [(⟨a, ks, es⟩, i)], hok, _, n, ho => by
    have hi : i < es.length := (hok _ List.mem_cons_self).2
    simp only [plug, Node.setEdge] at ho ⊢
    obtain ⟨hne, hfull⟩ := occupied_some_mk.mp ho
    refine ⟨hfull n (List.mem_set hi n), fun n' hn' => occupied_some_mk.mpr ⟨fun h => hne ?_, fun c hc => ?_⟩⟩
    · intro h0
      exact h (by simpa using congrArg List.length h0)
    · exact (mem_set_set (o := n) hc).elim (fun e => e ▸ hn') (hfull c)
  | (⟨a, ks, es⟩, i) :: q :: cx, hok, _, n, ho => by
    have hi : i < es.length := (hok _ List.mem_cons_self).2
    have hok' : PathOk (q :: cx) := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    obtain ⟨hF, hrep⟩ := occupied_plug (q :: cx) hok' (List.cons_ne_nil _ _) (n := Node.setEdge ⟨a, ks, es⟩ i n) ho
    simp only [Node.setEdge, Node.full_mk] at hF
    refine ⟨hF.2 n (List.mem_set hi n), fun n' hn' => hrep _ ?_⟩
    simp only [Node.setEdge, Node.full_mk]
    exact ⟨hF.1, fun c hc => (mem_set_set (o := n) hc).elim (fun e => e ▸ hn') (hF.2 c)⟩

/-- **A node with as many keys and the same children** keeps the tree occupied. -/
theorem occupied_plug_congr {ctx : Path} (hok : PathOk ctx) {n n' : Node} (he : n'.edges = n.edges)
    (hk : n.keys.length ≤ n'.keys.length) (ho : Occupied (some (plug ctx n))) : Occupied (some (plug ctx n')) := by
  obtain ⟨a, ks, es⟩ := n
  obtain ⟨a', ks', es'⟩ := n'
  simp only [Node.edges, Node.keys] at he hk
  subst he
  cases ctx with
  | nil =>
    obtain ⟨hne, hfull⟩ := occupied_some_mk.mp ho
    refine occupied_some_mk.mpr ⟨fun h h0 => hne h ?_, hfull⟩
    subst h0
    rw [List.length_nil] at hk
    exact List.eq_nil_of_length_eq_zero (by omega)
  | cons q cx =>
    obtain ⟨hF, hrep⟩ := occupied_plug (q :: cx) hok (List.cons_ne_nil _ _) ho
    obtain ⟨h5, hc⟩ := Node.full_mk.mp hF
    exact hrep _ (Node.full_mk.mpr ⟨by omega, hc⟩)

/-- The children of the node `p` whose edge `i` holds `o`, in an occupied tree: full. -/
theorem edges_full {p : Node} {i : Nat} {cx : Path} (hok : PathOk ((p, i) :: cx)) {o : Node}
    (ho : Occupied (some (plug ((p, i) :: cx) o))) : ∀ c ∈ p.edges.set i o, c.Full := by
  obtain ⟨a, ks, es⟩ := p
  cases cx with
  | nil => exact (occupied_some_mk.mp ho).2
  | cons q cx =>
    have hok' : PathOk (q :: cx) := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    exact (Node.full_mk.mp (occupied_plug (q :: cx) hok' (List.cons_ne_nil _ _) ho).1).2

/-- **`insP`'s children are full**: the parent's, and the split child's full halves. -/
theorem insP_edges_full {p : Node} {i : Nat} (hi : i < p.edges.length) {o l r : Node} (kup : KV)
    (hes : ∀ c ∈ p.edges.set i o, c.Full) (hl : l.Full) (hr : r.Full) :
    ∀ c ∈ (insP p i l kup r).edges, c.Full := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.edges] at hi
  intro c hc
  simp only [insP, Node.edges] at hc
  rcases (List.mem_insertIdx (by simp; omega)).mp hc with rfl | hc
  · exact hr
  · exact (mem_set_set (o := o) hc).elim (fun e => e ▸ hl) (hes c)

/-- **The split child's full halves into its parent with room** keep the tree occupied. -/
theorem occupied_plug_insP {p : Node} {i : Nat} {cx : Path} (hok : PathOk ((p, i) :: cx)) {o l r : Node}
    (kup : KV) (ho : Occupied (some (plug ((p, i) :: cx) o))) (hl : l.Full) (hr : r.Full) :
    Occupied (some (plug cx (insP p i l kup r))) := by
  obtain ⟨hel, hi⟩ := hok _ List.mem_cons_self
  have hes := insP_edges_full hi kup (edges_full hok ho) hl hr
  have hok' : PathOk cx := fun x hx => hok x (List.mem_cons_of_mem _ hx)
  have hk : (insP p i l kup r).keys.length = p.keys.length + 1 := (insP_len hel hi l kup r).2
  generalize hP : insP p i l kup r = P at hes hk
  cases cx with
  | nil =>
    obtain ⟨b, K, E⟩ := P
    refine occupied_some_mk.mpr ⟨fun _ h0 => ?_, hes⟩
    subst h0
    simp only [Node.keys, List.length_nil] at hk
    omega
  | cons q cx =>
    have hF := (occupied_plug (q :: cx) hok' (List.cons_ne_nil _ _) (n := p.setEdge i o) ho).1
    obtain ⟨a, ks, es⟩ := p
    simp only [Node.setEdge, Node.full_mk] at hF
    refine (occupied_plug (q :: cx) hok' (List.cons_ne_nil _ _) ho).2 _ ?_
    obtain ⟨b, K, E⟩ := P
    simp only [Node.keys] at hk
    exact Node.full_mk.mpr ⟨by omega, hes⟩

/-- **A new root over the split root's full halves** is occupied. -/
theorem occupied_root (a : BitVec 64) (kup : KV) {l r : Node} (hl : l.Full) (hr : r.Full) :
    Occupied (some (.mk a [kup] [l, r])) :=
  occupied_some_mk.mpr ⟨fun _ h => List.cons_ne_nil _ _ h, fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [hl, hr]⟩

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
