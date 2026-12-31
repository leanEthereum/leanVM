/-
  LeanVM.Protocol.LeanIsa.Relation

  The clauses of the M3 relation against leanISA's conjuncts, on a stack and a witness that
  agree: the bus, with the constraints, and the read counts.
-/

module

public import LeanVM.Protocol.LeanIsa.Bus

/-!
# The relations, clause by clause

On a stack `q` and a witness `w` that agree (`Agrees`: the opcode tables are the stack's rows
within their widths, the memory and bytecode blocks the stack's), the bus and count clauses of
the M3 relation are leanISA's Clean constraints on the opcode tables, its three channel pairs'
balances and its nonzero read counts:

* `opcode_constraints_iff`: an opcode table's Clean constraints hold on every row exactly when
  they hold on the stack's executed rows of that table: Clean reads a row only within the
  component's width, and the table has no lookups.
* `opcode_constraints_of_balanced`: **the constraints** (§sec:omc, `sec:constraints`). If the instance's
  bus balances, every opcode table's Clean constraints hold: its `assert` expressions are pushed
  under the constraints' separator, which no channel has (`sideTuples_ne_consSep`), so each push is
  a constraint pull, zero past the separator (`constraintsHold_of_slotTuple`).
* `balanced_iff_pairs`: given those constraints, each constraint push is its pull
  (`allConstraints_push_eq_pull`), the pairs cancel, and the instance's bus balances exactly when
  leanISA's three channel pairs do.
* `countsNonzero_iff`: every read count of the six opcode tables is nonzero exactly when every
  executed cell of the instance's count columns is: a count column is the coordinate-`1` variable
  of a memory or bytecode pull, and every such pull has one.
-/

namespace LeanVM.Protocol.LeanIsa

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open Air.Flat (Component EnsembleWitness Ensemble)

@[expose] public section

variable {prog : LeanIsaProgram} {s : Sizes} {q : Column (leanIsaμ prog s)}
  {κ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog κ)}

/-! ## Facts of the opcode components -/

/-- Every read count of an opcode table is a column. -/
theorem opcode_countsAreVariables : ∀ j : Fin 6,
    CountsAreVariables (opcodeComponent j) counted := fun j ↦ (opcodeOk j).2.2.2.2.2.2.2

/-- Coordinate `1` of a counted interaction, evaluated on any row, is the row's cell at its count
column, `0` when missing. -/
private theorem msg_one_of_countVar' {n : ℕ} {i : AbstractInteraction K} {k : Fin n}
    (h : countVar n i = some k) (row : Array K) (data : ProverData K) :
    (i.eval (Environment.fromArray row data)).msg[1]? = some (row[(k : ℕ)]?.getD 0) := by
  unfold countVar at h
  simp only [AbstractInteraction.eval, Vector.toArray_map, Array.getElem?_map]
  split at h
  · next v hv =>
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    rw [hv]
    simp [Expression.eval, Environment.fromArray]
  · exact absurd h (by simp)

/-- A row of a table of known length, by its index. -/
private theorem forall_mem_table {t : Air.Flat.Table K} {n : ℕ} (hn : t.table.length = n)
    {P : Array K → Prop} :
    (∀ row ∈ t.table, P row) ↔ ∀ x : Fin n, P (t.table[x.val]'(by rw [hn]; exact x.isLt)) := by
  constructor
  · exact fun h x ↦ h _ (List.getElem_mem _)
  · intro h row hrow
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hrow
    exact h ⟨x, hn ▸ hx⟩

/-! ## The constraints and the bus -/

/-- Opcode table `j`'s Clean constraints hold on every row exactly when they hold on every
executed row of the stack. -/
theorem opcode_constraints_iff (h : Agrees s q w) (j : Fin 6) :
    (opTable w j).Constraints ↔ ∀ x : Fin (s.rows j),
      (opcodeComponent j).operations.ConstraintsHold (Environment.fromArray (Array.ofFn
        ((leanIsaInstance prog s).row q (opIdx j) (Fin.castLE (s.rows_le j) x)))
          (opTable w j).data) := by
  rw [Air.Flat.Table.Constraints, forall_mem_table (h.length j)]
  refine forall_congr' fun x ↦ ?_
  rw [Air.Flat.Table.environment, opTable_component]
  refine opcode_constraintsHold_truncate j _ _ (fun i ↦ ?_) _
  rw [← h.cells j x i, cellOf, List.getElem?_eq_getElem]
  rfl

/-- A component with neither constraints nor lookups holds on every row. -/
theorem constraintsHold_of_nil (c : Component K) (h₁ : c.rowOperations.constraints = [])
    (h₂ : c.rowOperations.lookups = []) (env : Environment K) :
    c.operations.ConstraintsHold env := by
  rw [Air.Flat.Component.constraintsHold_iff, Operations.ConstraintsHold, h₁, h₂]
  simp

/-- Opcode table `j`'s constraint pushes on a row: none if it has no `assert` expression, otherwise
the push of their values. -/
private theorem constraintRow_push (j : Fin 6) (r : Fin (opcodeComponent j).width → K)
    (data : ProverData K) :
    (((opcodeComponent j).constraintFlushes consSep .push .pull).filter
        fun f ↦ decide (sideOf f.1 = .push)).map (fun f ↦ f.2.map (·.eval r)) =
      if (opcodeComponent j).rowOperations.constraints.isEmpty then []
      else [slotTuple consSep ((opcodeComponent j).rowOperations.constraints.map
        (·.eval (Environment.fromArray (Array.ofFn r) data)))] := by
  unfold Air.Flat.Component.constraintFlushes
  split_ifs
  · rfl
  · simp [sideOf, slotPolys_eval _ r data]

/-- Opcode table `j`'s constraint pulls on a row: none if it has no `assert` expression, otherwise
the pull of zeros. -/
private theorem constraintRow_pull (j : Fin 6) (r : Fin (opcodeComponent j).width → K)
    (data : ProverData K) :
    (((opcodeComponent j).constraintFlushes consSep .push .pull).filter
        fun f ↦ decide (sideOf f.1 = .pull)).map (fun f ↦ f.2.map (·.eval r)) =
      if (opcodeComponent j).rowOperations.constraints.isEmpty then []
      else [slotTuple consSep []] := by
  unfold Air.Flat.Component.constraintFlushes
  split_ifs
  · rfl
  · simp [sideOf, slotPolys_eval _ r data]

/-- Opcode table `j`'s constraint pushes, row by row. -/
private theorem constraintTuples_push (j : Fin 6) (data : ProverData K) :
    constraintTuples s q j .push = (List.finRange (s.rows j)).flatMap fun x ↦
      if (opcodeComponent j).rowOperations.constraints.isEmpty then []
      else [slotTuple consSep ((opcodeComponent j).rowOperations.constraints.map
        (·.eval (Environment.fromArray (Array.ofFn
          ((leanIsaInstance prog s).row q (opIdx j) (Fin.castLE (s.rows_le j) x))) data)))] :=
  List.flatMap_congr fun _ _ ↦ constraintRow_push j _ data

/-- Opcode table `j`'s constraint pulls, row by row. -/
private theorem constraintTuples_pull (j : Fin 6) (data : ProverData K) :
    constraintTuples s q j .pull = (List.finRange (s.rows j)).flatMap fun _ ↦
      if (opcodeComponent j).rowOperations.constraints.isEmpty then []
      else [slotTuple consSep []] :=
  List.flatMap_congr fun _ _ ↦ constraintRow_pull j _ data

/-- Every constraint pull is the separator's tuple of zeros. -/
private theorem eq_of_mem_allConstraints_pull (data : ProverData K) {v : Vector K 16}
    (hv : v ∈ allConstraints s q .pull) : v = slotTuple consSep [] := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hv
  rw [constraintTuples_pull j data] at hj
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hj
  split_ifs at hx
  · exact absurd hx List.not_mem_nil
  · exact List.mem_singleton.mp hx

/-- **The constraints.** If the instance's bus balances, every opcode table of an agreeing witness
satisfies its Clean constraints: on an executed row, the table's constraint push is a pushed tuple,
so a pulled one; no tuple of the witness has the constraints' separator, so it is a constraint pull,
zero past the separator, and the `assert` expressions it pushes vanish. -/
theorem opcode_constraints_of_balanced {input : PublicInput} (h : Agrees s q w)
    (hpi : w.publicInput = PublicIO.ofInput input)
    (hb : (leanIsaInstance prog s).Balanced input q) (j : Fin 6) : (opTable w j).Constraints := by
  rw [opcode_constraints_iff h]
  intro x
  obtain ⟨-, hfit⟩ := (opcodeOk j).2.2.2.1
  by_cases hnil : (opcodeComponent j).rowOperations.constraints.isEmpty
  · exact constraintsHold_of_nil _ (List.isEmpty_iff.mp hnil) (opcode_lookups j) _
  refine constraintsHold_of_slotTuple _ consSep (opcode_lookups j) hfit ?_
  have hv : slotTuple consSep ((opcodeComponent j).rowOperations.constraints.map
      (·.eval (Environment.fromArray (Array.ofFn
        ((leanIsaInstance prog s).row q (opIdx j) (Fin.castLE (s.rows_le j) x)))
          (opTable w j).data))) ∈ allConstraints s q .push := by
    refine List.mem_flatMap.mpr ⟨j, List.mem_finRange _, ?_⟩
    rw [constraintTuples_push j (opTable w j).data]
    exact List.mem_flatMap.mpr ⟨x, List.mem_finRange _, by simp [hnil]⟩
  have hpull := (tuples_perm input h hpi .pull).subset
    (hb.subset ((tuples_perm input h hpi .push).symm.subset (List.mem_append_right _ hv)))
  rcases List.mem_append.mp hpull with hw | hc
  · exact absurd (by simp [slotTuple]) (sideTuples_ne_consSep hw)
  · exact eq_of_mem_allConstraints_pull (opTable w j).data hc

/-- When the opcode tables satisfy their Clean constraints, every constraint push is the pull of
zeros: the two sides' constraint tuples are one list. -/
theorem allConstraints_push_eq_pull (h : Agrees s q w)
    (hc : ∀ j : Fin 6, (opTable w j).Constraints) :
    allConstraints s q .push = allConstraints s q .pull := by
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [constraintTuples_push j (opTable w j).data, constraintTuples_pull j (opTable w j).data]
  refine List.flatMap_congr fun x _ ↦ ?_
  split_ifs
  · rfl
  · refine congrArg (· :: []) (slotTuple_zeros consSep fun v hv ↦ ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact eval_eq_zero_of_constraintsHold _ ((opcode_constraints_iff h j).mp (hc j) x) e he

/-- The instance's bus balances exactly when leanISA's three channel pairs do, on a witness whose
opcode tables satisfy their Clean constraints: the constraint pairs cancel. -/
theorem balanced_iff_pairs {input : PublicInput} (h : Agrees s q w)
    (hpi : w.publicInput = PublicIO.ofInput input)
    (hc : ∀ j : Fin 6, (opTable w j).Constraints) :
    (leanIsaInstance prog s).Balanced input q ↔ ∀ k : Fin 3, BalancedPair w (pullOf k) (pushOf k) := by
  rw [← balanced_iff]
  have hp := tuples_perm input h hpi .push
  have hq := tuples_perm input h hpi .pull
  rw [allConstraints_push_eq_pull h hc] at hp
  exact ⟨fun hb ↦ (List.perm_append_right_iff _).mp (hp.symm.trans (hb.trans hq)),
    fun hb ↦ hp.trans ((hb.append_right _).trans hq.symm)⟩

/-! ## The read counts -/

/-- A counted interaction of an opcode table has at least two coordinates. -/
private theorem opcode_counted_arity :
    ∀ j : Fin 6, ∀ ai ∈ (opcodeComponent j).rowOperations.interactions,
    counted ai.channel → 1 < ai.channel.arity := by
  decide +kernel

/-- The first six tables of a witness are its opcode tables. -/
private theorem take_six_tables (w : EnsembleWitness (leanIsaEnsemble prog κ)) :
    w.tables.take 6 = (List.finRange 6).map (opTable w) := by
  rw [tables_eq, show List.finRange 8 = (List.finRange 6).map (fun j : Fin 6 ↦
      (⟨j, by omega⟩ : Fin 8)) ++ [6, 7] by decide, List.map_append, List.map_map,
    List.take_left' (by simp)]
  rfl

/-- The instance's count cells are nonzero exactly when, on every opcode table, every count column
is nonzero on the stack's rows. -/
private theorem m3_countsNonzero_iff :
    (leanIsaInstance prog s).CountsNonzero q ↔
      ∀ j : Fin 6, ∀ k ∈ (opcodeTable j).count, ∀ x : Fin (s.rows j),
        (leanIsaInstance prog s).row q (opIdx j) (Fin.castLE (s.rows_le j) x) k ≠ 0 := by
  constructor
  · exact fun hc j k hk x ↦ hc (opIdx j) k hk _ x.isLt
  · intro hc j'
    rcases j' with ⟨_ | _ | _ | j, hj⟩
    · exact fun i hi ↦ absurd hi List.not_mem_nil
    · exact fun i hi ↦ absurd hi List.not_mem_nil
    · exact fun i hi ↦ absurd hi List.not_mem_nil
    · have h9 : (leanIsaInstance prog s).ntab = 9 := rfl
      exact fun k hk x hx ↦ hc ⟨j, by omega⟩ k hk ⟨x.val, hx⟩

/-- An interaction of a table of known length: one of its component's, on one of its rows. -/
private theorem forall_mem_interactions {t : Air.Flat.Table K} {n : ℕ} (hn : t.table.length = n)
    {P : Interaction K → Prop} :
    (∀ i ∈ t.interactions, P i) ↔
      ∀ x : Fin n, ∀ ai ∈ t.component.rowOperations.interactions,
        P (ai.eval (t.environment (t.table[x.val]'(by rw [hn]; exact x.isLt)))) := by
  constructor
  · intro hP x ai hai
    refine hP _ ?_
    simp only [Air.Flat.Table.interactions, List.mem_flatMap, Operations.interactionValues,
      List.mem_map, Air.Flat.Component.interactions_eq]
    exact ⟨_, List.getElem_mem _, ai, hai, rfl⟩
  · intro hP i hi
    simp only [Air.Flat.Table.interactions, List.mem_flatMap, Operations.interactionValues,
      List.mem_map, Air.Flat.Component.interactions_eq] at hi
    obtain ⟨row, hrow, ai, hai, rfl⟩ := hi
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hrow
    exact hP ⟨x, hn ▸ hx⟩ ai hai

/-- A counted interaction's channel is the memory or bytecode pull. -/
private theorem name_of_counted {ch : RawChannel K} (h : counted ch = true) :
    ch.name = MemPull.name ∨ ch.name = BytecodePull.name := by
  simpa [counted] using h

/-- **The read counts.** Every read count of the six opcode tables is nonzero exactly when every
cell of the instance's count columns is. -/
theorem countsNonzero_iff (h : Agrees s q w) :
    CountsNonzero w ↔ (leanIsaInstance prog s).CountsNonzero q := by
  rw [m3_countsNonzero_iff, CountsNonzero, take_six_tables, List.forall_mem_map]
  refine forall_congr' fun j ↦ ?_
  simp only [List.mem_finRange, true_implies]
  rw [forall_mem_interactions (h.length j), opTable_component]
  have hcell : ∀ (x : Fin (s.rows j)) (k : Fin (opcodeComponent j).width),
      ((opTable w j).table[x.val]'(by rw [h.length j]; exact x.isLt))[k.val]?.getD 0 =
        (leanIsaInstance prog s).row q (opIdx j) (Fin.castLE (s.rows_le j) x) k := fun x k ↦ by
    rw [← h.cells j x k, cellOf, List.getElem?_eq_getElem]
    rfl
  constructor
  · intro hc k hk x
    obtain ⟨ai, hai, hcnt, hk'⟩ := (mem_toM3_count_iff _ _ _ _ _ _ _ k).mp hk
    have hm := msg_one_of_countVar' hk' ((opTable w j).table[x.val]'(by
      rw [h.length j]; exact x.isLt)) (opTable w j).data
    have hsize : 1 < (ai.eval (Environment.fromArray ((opTable w j).table[x.val]'(by
        rw [h.length j]; exact x.isLt)) (opTable w j).data)).msg.size := by
      rw [Interaction.same_size]
      exact opcode_counted_arity j ai hai hcnt
    have hne := hc x ai hai (name_of_counted hcnt) hsize
    rw [Array.getElem?_eq_getElem hsize] at hm
    rw [← (Option.some.inj hm).trans (hcell x k)]
    exact hne
  · intro hc x ai hai hname hsize
    change 1 < (ai.eval (Environment.fromArray _ (opTable w j).data)).msg.size at hsize
    change (ai.eval (Environment.fromArray _ (opTable w j).data)).msg[1] ≠ 0
    have hcnt : counted ai.channel = true := by
      simp only [counted, Bool.or_eq_true, decide_eq_true_eq]
      exact hname
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp (opcode_countsAreVariables j ai hai hcnt)
    have hm := msg_one_of_countVar' hk' ((opTable w j).table[x.val]'(by
      rw [h.length j]; exact x.isLt)) (opTable w j).data
    rw [Array.getElem?_eq_getElem hsize] at hm
    rw [(Option.some.inj hm).trans (hcell x k)]
    exact hc k ((mem_toM3_count_iff _ _ _ _ _ _ _ k).mpr ⟨ai, hai, hcnt, hk'⟩) x

end

end LeanVM.Protocol.LeanIsa
