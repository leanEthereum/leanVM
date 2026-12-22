module

public import ProverAsm.Model.Gkr.Products.Fused

/-!
# A radix-four layer's rounds

The trees' state between rounds represents the specification's folded tables (`TreeOk`): the
rows the tree holds (`LayerState.rows`, its row table or the rows of its groups) are a prefix of
the table. Each round's fold, vertical, scalar or fused with the next message, keeps it
(`next_ok`), and the batched message on the wire is the specification's round polynomial, so the
rounds make the moves of the specification's sumcheck (`rounds_eq`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-! ## Scripts -/

theorem script_bind_assoc {α β γ : Type} (p : Script α) (f : α → Script β) (g : β → Script γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

theorem script_ret_bind {α β : Type} (a : α) (f : α → Script β) : (Script.ret a).bind f = f a := rfl

theorem script_sampleE_bind {β : Type} (f : E → Script β) : Script.sampleE.bind f = Script.sample f :=
  rfl

/-! ## The trees' state -/

variable {V : VerticalKernels}

/-- The rows a tree holds: its row table, or the rows of the groups the vertical fold wrote. -/
def LayerState.rows (st : LayerState V) : Array E :=
  if st.groups.isEmpty then st.values else V.toRows st.groups st.ones

theorem leaveGroups_eq (st : LayerState V) :
    st.leaveGroups = ⟨st.rows, st.logicalRows, #[], st.ones⟩ := by
  obtain ⟨v, n, g, o⟩ := st
  simp only [LayerState.leaveGroups, LayerState.rows]
  split
  · rename_i h
    rw [Array.isEmpty_iff] at h
    subst h
    rfl
  · rfl

theorem leaveGroups_fields (st : LayerState V) :
    st.leaveGroups.values = st.rows ∧ st.leaveGroups.logicalRows = st.logicalRows ∧
      st.leaveGroups.groups = #[] ∧ st.leaveGroups.ones = st.ones := by
  rw [leaveGroups_eq]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A tree in a layer's sumcheck with `k` coordinates left: its rows represent the table `T` of
`2^k` rows, its runs of identity rows sorted. -/
structure TreeOk (st : LayerState V) (T : Array E) (k : Nat) : Prop where
  rep : Rep st.rows st.ones st.logicalRows
  sorted : Sorted st.ones
  rows : st.logicalRows = 2 ^ k
  table : fullT st.rows st.logicalRows = T

/-- The specification's three tables. -/
def tbl (st : GkrFold) : Fin 3 → Array E := ![st.t₀, st.t₁, st.t₂]

theorem tbl_gkrFold (st : GkrFold) (r : E) (t : Fin 3) :
    tbl (gkrFold 2 st r) t = foldStride 2 r (tbl st t) := by
  fin_cases t <;> rfl

theorem treeRound_tail (T : Array E) (l : List E) (x : E) : treeRound T l = treeRound T (x :: l.tail) :=
  rfl

theorem le_of_verticalRows {k : Nat} (h : verticalRows ≤ 2 ^ k) : 10 ≤ k :=
  (Nat.pow_le_pow_iff_right (by omega)).mp h

theorem foldAndMessage_vertical (trees : Fin 3 → LayerState V) (r : E) (eq : SplitEq)
    (h : verticalRows ≤ (trees 0).logicalRows) :
    foldAndMessage V trees r eq =
      (fun t ↦ ⟨#[], (trees t).logicalRows / 2, (V.fold (verticalInputs trees) r eq).2 t,
        coarsen (trees t).ones 1⟩, (V.fold (verticalInputs trees) r eq).1) := by
  simp only [foldAndMessage, h, ite_true]

theorem foldAndMessage_scalar (trees : Fin 3 → LayerState V) (r : E) (eq : SplitEq)
    (h : ¬ verticalRows ≤ (trees 0).logicalRows) :
    foldAndMessage V trees r eq =
      (fun t ↦ ((trees t).leaveGroups.foldAndMessageScalar r eq).1,
        fun t ↦ ((trees t).leaveGroups.foldAndMessageScalar r eq).2) := by
  simp only [foldAndMessage, h, ite_false]

theorem rowsOf_verticalInputs (trees : Fin 3 → LayerState V) (t : Fin 3) :
    V.rowsOf (verticalInputs trees t).1 (verticalInputs trees t).2 = (trees t).rows := by
  simp only [verticalInputs, LayerState.rows]
  split <;> rfl

/-- The fields `fold_and_message_scalar` sets. -/
theorem foldAndMessageScalar_fields (r : E) (eq : SplitEq) (st : LayerState V) :
    (st.foldAndMessageScalar r eq).1.logicalRows = st.logicalRows / 2 ∧
      (st.foldAndMessageScalar r eq).1.groups = st.groups ∧
      (st.foldAndMessageScalar r eq).1.ones = coarsen st.ones 1 := by
  simp only [LayerState.foldAndMessageScalar, and_self]

/-- The fields `fold_scalar` sets. -/
theorem foldScalar_fields (threads : Nat) (r : E) (st : LayerState V) :
    (st.foldScalar threads r).logicalRows = st.logicalRows / 2 ∧
      (st.foldScalar threads r).groups = st.groups ∧
      (st.foldScalar threads r).ones = coarsen st.ones 1 := by
  simp only [LayerState.foldScalar, and_self]

/-- A tree with no groups holds its row table. -/
theorem rows_of_groups (st : LayerState V) (h : st.groups = #[]) : st.rows = st.values := by
  simp only [LayerState.rows, h, Array.isEmpty_empty, ite_true]

/-- A folded tree: its rows `R` represent the folded table. -/
theorem treeOk_of_fold {st' : LayerState V} {st : LayerState V} {T : Array E} {k : Nat}
    (ht : TreeOk st T (k + 1)) (r : E) (hlr : st'.logicalRows = st.logicalRows / 2)
    (hones : st'.ones = coarsen st.ones 1) (hR : Rep st'.rows (coarsen st.ones 1) (st.logicalRows / 2))
    (hT : fullT st'.rows (st.logicalRows / 2) = foldStride 2 r (fullT st.rows st.logicalRows)) :
    TreeOk st' (foldStride 2 r T) k := by
  have hk : st.logicalRows / 2 = 2 ^ k := by rw [ht.rows, Nat.pow_succ]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlr, hones]; exact hR
  · rw [hones]; exact sorted_coarsen ht.sorted 1
  · rw [hlr, hk]
  · rw [hlr, hT, ht.table]

/-- **A round's fold keeps the trees' state**: the vertical fold, the scalar one fused with the
next message, or the last round's fold alone. -/
theorem next_ok (hV : V.Sound) (threads : Nat) (trees : Fin 3 → LayerState V) (st : GkrFold)
    (x : E) (xs : List E) (ht : ∀ t, TreeOk (trees t) (tbl st t) (xs.length + 1))
    (r : E) (messages : Fin 3 → Msg) :
    let next := if 0 < xs.length then foldAndMessage V trees r (SplitEq.new xs.tail)
      else (fun t ↦ (trees t).fold threads r, messages)
    (∀ t, TreeOk (next.1 t) (tbl (gkrFold 2 st r) t) xs.length) ∧
      (xs.length = 0 → ∀ t, (next.1 t).groups = #[]) ∧
      (0 < xs.length → ∀ t, next.2 t = msg4 (treeRound (tbl (gkrFold 2 st r) t) xs)) := by
  intro next
  have hrowsN : ∀ t, (trees t).logicalRows = 2 ^ (xs.length + 1) := fun t ↦ (ht t).rows
  by_cases hl : 0 < xs.length
  · have hlen : xs.tail.length + 1 = xs.length := by rw [List.length_tail]; omega
    have hn4 : ∀ t, (trees t).logicalRows = 4 * 2 ^ xs.tail.length := fun t ↦ by
      rw [hrowsN, ← hlen, Nat.pow_succ, Nat.pow_succ]; omega
    have hhalf : ∀ t, (trees t).logicalRows / 2 = 2 * 2 ^ xs.tail.length := fun t ↦ by
      rw [hn4]; omega
    have hnext : next = foldAndMessage V trees r (SplitEq.new xs.tail) := by
      simp only [next, hl, ite_true]
    rw [hnext]
    refine ⟨fun t ↦ ?_, fun h ↦ absurd h (by omega), fun _ t ↦ ?_⟩ <;> rw [tbl_gkrFold]
    · by_cases hv : verticalRows ≤ (trees 0).logicalRows
      · have h10 := le_of_verticalRows (hrowsN 0 ▸ hv)
        have hf := hV.fold (verticalInputs trees) r xs.tail x (fun t ↦ by
          rw [rowsOf_verticalInputs, ← hn4]; exact ⟨(ht t).rep, (ht t).sorted⟩) (by omega) t
        rw [rowsOf_verticalInputs, ← hn4] at hf
        obtain ⟨hR, hT, -⟩ := hf
        rw [foldAndMessage_vertical trees r _ hv]
        have hrows : (LayerState.rows (V := V)
            ⟨#[], (trees t).logicalRows / 2, (V.fold (verticalInputs trees) r (SplitEq.new xs.tail)).2 t,
              coarsen (trees t).ones 1⟩) =
            V.toRows ((V.fold (verticalInputs trees) r (SplitEq.new xs.tail)).2 t)
              (coarsen (verticalInputs trees t).2 1) := by
          simp only [LayerState.rows]
          split
          · rename_i h
            rw [Array.isEmpty_iff] at h
            rw [h, hV.toRows_empty]
          · rfl
        exact treeOk_of_fold (ht t) r rfl rfl (by rw [hrows, hhalf]; exact hR)
          (by rw [hrows, hhalf]; exact hT)
      · rw [foldAndMessage_scalar trees r _ hv]
        dsimp only
        obtain ⟨hv1, hv2, hv3, hv4⟩ := leaveGroups_fields (trees t)
        obtain ⟨⟨hR, hT⟩, -⟩ := foldAndMessageScalar_eq r (trees t).leaveGroups xs.tail x
          (by rw [hv1, hv2, hv4]; exact (ht t).rep) (by rw [hv4]; exact (ht t).sorted)
          (by rw [hv2]; exact hn4 t)
        obtain ⟨hlr, hg, hones⟩ := foldAndMessageScalar_fields r (SplitEq.new xs.tail)
          (trees t).leaveGroups
        rw [hv2, hv4] at hR
        rw [hv1, hv2] at hT
        rw [hv2] at hlr
        rw [hv4] at hones
        rw [hv3] at hg
        have hrows := rows_of_groups _ hg
        exact treeOk_of_fold (ht t) r hlr hones (by rw [hrows]; exact hR) (by rw [hrows]; exact hT)
    · by_cases hv : verticalRows ≤ (trees 0).logicalRows
      · have h10 := le_of_verticalRows (hrowsN 0 ▸ hv)
        have hf := hV.fold (verticalInputs trees) r xs.tail x (fun t ↦ by
          rw [rowsOf_verticalInputs, ← hn4]; exact ⟨(ht t).rep, (ht t).sorted⟩) (by omega) t
        rw [rowsOf_verticalInputs, ← hn4, (ht t).table] at hf
        rw [foldAndMessage_vertical trees r _ hv]
        dsimp only
        rw [hf.2.2, ← treeRound_tail]
      · rw [foldAndMessage_scalar trees r _ hv]
        dsimp only
        obtain ⟨hv1, hv2, hv3, hv4⟩ := leaveGroups_fields (trees t)
        obtain ⟨-, hm⟩ := foldAndMessageScalar_eq r (trees t).leaveGroups xs.tail x
          (by rw [hv1, hv2, hv4]; exact (ht t).rep) (by rw [hv4]; exact (ht t).sorted)
          (by rw [hv2]; exact hn4 t)
        rw [hv1, hv2] at hm
        rw [hm, (ht t).table, ← treeRound_tail]
  · have hx0 : xs.length = 0 := by omega
    have hnext : next = (fun t ↦ (trees t).fold threads r, messages) := by
      simp only [next, hl, ite_false]
    rw [hnext]
    have hg : ∀ t, ((trees t).fold threads r).groups = #[] := fun t ↦ by
      show (LayerState.foldScalar threads r (trees t).leaveGroups).groups = #[]
      rw [(foldScalar_fields threads r _).2.1, (leaveGroups_fields (trees t)).2.2.1]
    refine ⟨fun t ↦ ?_, fun _ t ↦ hg t, fun h ↦ absurd h hl⟩
    obtain ⟨hv1, hv2, hv3, hv4⟩ := leaveGroups_fields (trees t)
    obtain ⟨hR, hT⟩ := foldScalar_rep threads r (trees t).leaveGroups
      (by rw [hv1, hv2, hv4]; exact (ht t).rep) (by rw [hv4]; exact (ht t).sorted)
      (by rw [hv2, hrowsN]; simp [Nat.pow_succ])
    obtain ⟨hlr, -, hones⟩ := foldScalar_fields threads r (trees t).leaveGroups
    rw [hv2, hv4] at hR
    rw [hv1, hv2] at hT
    rw [hv2] at hlr
    rw [hv4] at hones
    have hrows := rows_of_groups _ (hg t)
    rw [tbl_gkrFold]
    exact treeOk_of_fold (hx0 ▸ ht t) r hlr hones (by rw [hrows]; exact hR) (by rw [hrows]; exact hT)

/-- **The rounds make the moves of the specification's sumcheck**, to the same challenges, and
trees that represent its last tables: continuations that agree on such trees, the
specification's last state and challenges as many as the rounds give the same script. -/
theorem rounds_eq (hV : V.Sound) (threads : Nat) (point : List E) (lambda : E) (roundCount : Nat)
    {β : Type} : ∀ (left : Nat) (K₁ : (Fin 3 → LayerState V) × List E → Script β)
      (K₂ : List E × GkrFold → Script β) (trees : Fin 3 → LayerState V) (messages : Fin 3 → Msg)
      (st : GkrFold),
      (∀ trees st, (∀ t, TreeOk (trees t) (tbl st t) 0 ∧ (trees t).groups = #[]) →
        ∀ l : List E, l.length = left → K₁ (trees, l) = K₂ (l, st)) →
      left ≤ roundCount → st.rest = point.drop (roundCount - left) → st.rest.length = left →
      (∀ t, TreeOk (trees t) (tbl st t) left) → (left = 0 → ∀ t, (trees t).groups = #[]) →
      (0 < left → ∀ t, messages t = msg4 (treeRound (tbl st t) st.rest)) →
      (rounds V threads point lambda roundCount left trees messages).bind K₁ =
        (sumcheckBy (gkrRound 2 lambda) (gkrFold 2) (st.rest.map some) st).bind K₂
  | 0, K₁, K₂, trees, messages, st, hK, _, _, hlen, ht, hg, _ => by
    rw [List.length_eq_zero_iff] at hlen
    rw [hlen, List.map_nil]
    simp only [rounds, sumcheckBy, script_ret_bind]
    exact hK trees st (fun t ↦ ⟨ht t, hg rfl t⟩) [] rfl
  | left + 1, K₁, K₂, trees, messages, st, hK, hle, hrest, hlen, ht, _, hm => by
    obtain ⟨x, xs, hx⟩ : ∃ x xs, st.rest = x :: xs := by
      cases h : st.rest with
      | nil => rw [h] at hlen; simp at hlen
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hxs : xs.length = left := by rw [hx] at hlen; simpa using hlen
    have hmsg : messages = ![msg4 (treeRound st.t₀ st.rest), msg4 (treeRound st.t₁ st.rest),
        msg4 (treeRound st.t₂ st.rest)] := by
      funext t
      rw [hm (by omega) t]
      fin_cases t <;> rfl
    have hwire : [batch messages lambda 0 + batch messages lambda 1 + batch messages lambda 2 +
        batch messages lambda 3, batch messages lambda 1, batch messages lambda 2,
        batch messages lambda 3] = wire (some x) (gkrRound 2 lambda st) := by
      rw [hmsg]; exact wire_gkrRound lambda x st
    rw [hx, List.map_cons]
    simp only [rounds, sumcheckBy, script_bind_assoc, script_ret_bind]
    rw [← hwire]
    congr 1
    funext _
    rw [script_sampleE_bind, script_sampleE_bind]
    congr 1
    funext r
    have hround : roundCount - (left + 1) + 1 < roundCount ↔ 0 < xs.length := by omega
    have hdrop : point.drop (2 + (roundCount - (left + 1))) = xs.tail := by
      rw [Nat.add_comm, ← List.drop_drop, ← hrest, hx]
      cases xs <;> rfl
    simp only [hround, hdrop]
    obtain ⟨hok, hgr, hmn⟩ := next_ok hV threads trees st x xs (fun t ↦ hxs ▸ ht t) r messages
    have hrest' : (gkrFold 2 st r).rest = xs := by simp only [gkrFold, hx, List.tail_cons]
    have := rounds_eq hV threads point lambda roundCount left (fun res ↦ K₁ (res.1, r :: res.2))
      (fun q ↦ K₂ (r :: q.1, q.2))
      (if 0 < xs.length then foldAndMessage V trees r (SplitEq.new xs.tail)
        else (fun t ↦ (trees t).fold threads r, messages)).1
      (if 0 < xs.length then foldAndMessage V trees r (SplitEq.new xs.tail)
        else (fun t ↦ (trees t).fold threads r, messages)).2
      (gkrFold 2 st r) (fun trees' st' h l hl ↦ hK trees' st' h (r :: l) (by simp [hl])) (by omega)
      (by rw [hrest', show roundCount - left = roundCount - (left + 1) + 1 by omega,
        ← List.drop_drop, ← hrest, hx]; rfl)
      (by rw [hrest']; exact hxs) (hxs ▸ hok) (hxs ▸ hgr) (fun h t ↦ by rw [hrest']; exact hmn (hxs ▸ h) t)
    rw [hrest'] at this
    exact this

end ProverAsm.Model.Gkr

end
