module

public import LeanCircuitFormal.Sphincs.Vocab
public import LeanCircuitFormal.Xmss.Tables.Chains.Lemmas
public import LeanCircuitFormal.Xmss.Tables.SigPath.Basic

/-!
# Shared symbolic compilation lemmas for `buildSphincsCircuit 4`

- `eval_spreadExpr`: evaluates `spreadExpr arr pos` directly to `spreadK` without unrolling.
- `forIn_list_append`: splits `forIn` over `l1 ++ l2` on `StateM`.
- `forIn_booleans`, `forIn_committed`, `forIn_committedArray2`: symbolic `forIn` lemmas for
  `TB.boolean`, `TB.committed`, and `TB.committedArray · 2` loops so `256`-bit and `64`-bit loops
  never unroll via `simp`.
- `constraintsHoldFlat_boolLoop`, `filterMap_boolLoop`: decode the constraints and empty flushes of
  a boolean-allocation loop.
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs.Tables

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuitFormal.Xmss (gp chanId kch shared16 RowOk gated ind kin kout0 kout1 kout2 oneBlockLanes)
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath

/-! ## `spreadExpr` evaluation -/

theorem eval_spreadExpr (env : Environment K) (arr : Array (Expression K)) (pos : Nat → Nat) :
    Expression.eval env (spreadExpr arr pos) =
      spreadK (fun t ↦ Expression.eval env arr[t]!) pos arr.size := by
  unfold spreadExpr spreadK Id.run
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind]
  have hgen : ∀ (l : List Nat) (init : Expression K),
      Expression.eval env (l.foldl
        (fun acc t ↦ acc + arr[t]! * constWord ((1 : UInt64) <<< (pos t).toUInt64)) init) =
        Expression.eval env init +
          (l.map fun t ↦ Expression.eval env arr[t]! * word ((1 : UInt64) <<< (pos t).toUInt64)).sum := by
    intro l
    induction l with
    | nil =>
      intro init
      simp
    | cons t rest ih =>
      intro init
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, eval_add', eval_mul', eval_constWord,
        add_assoc]
  change Expression.eval env
    (List.foldl (fun acc t ↦ acc + arr[t]! * constWord ((1 : UInt64) <<< (pos t).toUInt64))
      (constWord 0) (List.range' 0 arr.size)) = _
  rw [hgen, eval_constWord, word_zero, zero_add, ← List.range_eq_range']

/-! ## `forIn` splitting on `StateM` -/

theorem forIn_list_append {α β σ : Type}
    {l1 l2 : List α} {f : α → β → StateM σ (ForInStep β)}
    {init : β} {s : σ} {r' : β} {s' : σ}
    (h1 : StateT.run (forIn (m := StateM σ) l1 init f) s = (r', s'))
    (hyield : ∀ a b s, ∃ b' s', StateT.run (f a b) s = (ForInStep.yield b', s')) :
    StateT.run (forIn (m := StateM σ) (l1 ++ l2) init f) s =
      StateT.run (forIn (m := StateM σ) l2 r' f) s' := by
  induction l1 generalizing init s with
  | nil =>
    simp only [List.nil_append, List.forIn_nil] at h1 ⊢
    change (init, s) = (r', s') at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.forIn_cons] at h1 ⊢
    obtain ⟨b', sb', hf⟩ := hyield a init s
    have hrun : ∀ {γ δ : Type} (x : StateM σ γ) (g : γ → StateM σ δ) (st : σ),
        StateT.run (x >>= g) st = StateT.run (g (StateT.run x st).1) (StateT.run x st).2 := fun _ _ _ ↦ rfl
    rw [hrun, hf] at h1 ⊢
    exact ih h1

/-! ## Symbolic `TB` loops -/

/-- The `Clean` circuit emitted by appending `n` calls to `TB.boolean` starting at column `base`
onto `body`. -/
def boolLoopBody (base : Nat) (body : Circuit K Unit) : Nat → Circuit K Unit
  | 0 => body
  | n + 1 =>
    boolLoopBody base body n >>= fun _ ↦
      Circuit.assertZero (colVar (base + n) * colVar (base + n) + colVar (base + n))

private theorem array_range_zero : Array.range 0 = #[] := Array.toList_inj.mp (by simp)

theorem forIn_booleans (nameFn : Nat → String) (n : Nat) :
    ∀ (base : Nat) (acc : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      cols.size = base →
      StateT.run (forIn (m := TB) [0:n] acc fun b a ↦ do
        let v ← TB.boolean (nameFn b)
        pure (ForInStep.yield (a.push v))) ⟨nm, rows, lh, cols, body⟩ =
      (acc ++ (Array.range n).map fun b ↦ colVar (base + b),
        ⟨nm, rows, lh,
          cols ++ (Array.range n).map (fun b ↦ ({ name := nameFn b, kind := .committed 0 } : Column)),
          boolLoopBody base body n⟩) := by
  induction n with
  | zero =>
    intro base acc nm rows lh cols body _
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.range'_zero, List.forIn_nil, run_pure, array_range_zero,
      Array.map_empty, Array.append_empty, boolLoopBody]
  | succ n ih =>
    intro base acc nm rows lh cols body hbase
    have hprev := ih base acc nm rows lh cols body hbase
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hprev ⊢
    have hsz' : ([0:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
    have hsz : ([0:n + 1] : Std.Legacy.Range).size = n + 1 := by simp [Std.Legacy.Range.size]
    rw [hsz', ← List.range_eq_range'] at hprev
    rw [hsz, ← List.range_eq_range', List.range_succ, forIn_list_append hprev
      (fun b a s ↦ by rw [run_bind, TB.boolean_run, run_pure]; exact ⟨_, _, rfl⟩)]
    simp only [List.forIn_cons, List.forIn_nil, run_bind, run_pure, TB.boolean_run,
      Array.size_append, Array.size_map, Array.size_range, hbase, boolLoopBody]
    congr 1
    · rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]; rfl
    · congr 1
      rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]; rfl

theorem forIn_committed (nameFn : Nat → String) (n : Nat) :
    ∀ (base : Nat) (acc : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      cols.size = base →
      StateT.run (forIn (m := TB) [0:n] acc fun b a ↦ do
        let v ← TB.committed (nameFn b)
        pure (ForInStep.yield (a.push v))) ⟨nm, rows, lh, cols, body⟩ =
      (acc ++ (Array.range n).map fun b ↦ colVar (base + b),
        ⟨nm, rows, lh,
          cols ++ (Array.range n).map (fun b ↦ ({ name := nameFn b, kind := .committed 0 } : Column)),
          body⟩) := by
  induction n with
  | zero =>
    intro base acc nm rows lh cols body _
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.range'_zero, List.forIn_nil, run_pure, array_range_zero,
      Array.map_empty, Array.append_empty]
  | succ n ih =>
    intro base acc nm rows lh cols body hbase
    have hprev := ih base acc nm rows lh cols body hbase
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hprev ⊢
    have hsz' : ([0:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
    have hsz : ([0:n + 1] : Std.Legacy.Range).size = n + 1 := by simp [Std.Legacy.Range.size]
    rw [hsz', ← List.range_eq_range'] at hprev
    rw [hsz, ← List.range_eq_range', List.range_succ, forIn_list_append hprev
      (fun b a s ↦ by rw [run_bind, TB.committed_run, run_pure]; exact ⟨_, _, rfl⟩)]
    simp only [List.forIn_cons, List.forIn_nil, run_bind, run_pure, TB.committed_run,
      Array.size_append, Array.size_map, Array.size_range, hbase]
    congr 1
    · rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]; rfl
    · congr 1
      rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]; rfl

theorem forIn_committedArray2 (nameFn : Nat → String) (n : Nat) :
    ∀ (base : Nat) (acc : Array (Array (Expression K))) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      cols.size = base →
      StateT.run (forIn (m := TB) [0:n] acc fun b a ↦ do
        let v ← TB.committedArray (nameFn b) 2
        pure (ForInStep.yield (a.push v))) ⟨nm, rows, lh, cols, body⟩ =
      (acc ++ (Array.range n).map fun b ↦ #[colVar (base + 2 * b), colVar (base + 2 * b + 1)],
        ⟨nm, rows, lh,
          cols ++ ((Array.range n).map fun b ↦
            #[({ name := s!"{nameFn b}_{0}", kind := .committed 0 } : Column),
              ({ name := s!"{nameFn b}_{1}", kind := .committed 0 } : Column)]).flatten,
          body⟩) := by
  induction n with
  | zero =>
    intro base acc nm rows lh cols body _
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.range'_zero, List.forIn_nil, run_pure, array_range_zero,
      Array.map_empty, Array.flatten_empty, Array.append_empty]
  | succ n ih =>
    intro base acc nm rows lh cols body hbase
    have hfl : (((Array.range n).map fun b ↦
        #[({ name := s!"{nameFn b}_{0}", kind := .committed 0 } : Column),
          ({ name := s!"{nameFn b}_{1}", kind := .committed 0 } : Column)]).flatten).size = 2 * n := by
      clear ih
      induction n with
      | zero => rw [array_range_zero]; simp
      | succ m ihm =>
        rw [Array.range_succ, Array.map_append, Array.flatten_append, Array.size_append, ihm]
        simp; omega
    have hr2 : Array.range 2 = #[0, 1] := by
      apply Array.toList_inj.mp; simp [List.range_succ]
    have hprev := ih base acc nm rows lh cols body hbase
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hprev ⊢
    have hsz' : ([0:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
    have hsz : ([0:n + 1] : Std.Legacy.Range).size = n + 1 := by simp [Std.Legacy.Range.size]
    rw [hsz', ← List.range_eq_range'] at hprev
    rw [hsz, ← List.range_eq_range', List.range_succ, forIn_list_append hprev
      (fun b a s ↦ by rw [run_bind, TB.committedArray_run, run_pure]; exact ⟨_, _, rfl⟩)]
    simp only [List.forIn_cons, List.forIn_nil, run_bind, run_pure, TB.committedArray_run,
      Array.size_append, hbase, hfl, hr2, List.map_toArray, List.map_cons, List.map_nil,
      Nat.add_zero]
    congr 1
    · rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]
      simp [Nat.add_assoc]
    · congr 1
      rw [Array.range_succ, Array.map_append, Array.map_singleton, Array.flatten_append,
        Array.flatten_singleton, Array.append_assoc]

/-! ## Constraints and flushes of `boolLoopBody` -/

theorem constraintsHoldFlat_boolLoop (r : Row) (data : ProverData K) (base : Nat)
    (body : Circuit K Unit) (n : Nat) :
    ∀ off, FlatOperation.ConstraintsHoldFlat ⟨r, data⟩
        (Operations.toFlat (boolLoopBody base body n off).2) ↔
      FlatOperation.ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (body off).2) ∧
        ∀ b < n, r (base + b) = 0 ∨ r (base + b) = 1 := by
  induction n with
  | zero =>
    intro off
    simp [boolLoopBody]
  | succ n ih =>
    intro off
    simp only [boolLoopBody, toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_assertZero,
      eval_mul', eval_add', eval_colVar, ih]
    constructor
    · rintro ⟨⟨hb, hprev⟩, hlast⟩
      refine ⟨hb, fun b hlt ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
      · exact hprev b hlt'
      · rw [heq]
        exact eq_zero_or_one_of_sq_add hlast
    · rintro ⟨hb, h⟩
      refine ⟨⟨hb, fun b hlt ↦ h b (by omega)⟩, ?_⟩
      rcases h n (by omega) with h0 | h1
      · simp [h0]
      · simp [h1, CharTwo.add_self_eq_zero]

theorem filterMap_boolLoop (cmap : ChannelMap) (dir : Direction) (r : Row) (data : ProverData K)
    (base : Nat) (body : Circuit K Unit) (n : Nat) :
    ∀ off, (Operations.toFlat (boolLoopBody base body n off).2).filterMap (flatTuple cmap dir ⟨r, data⟩) =
      (Operations.toFlat (body off).2).filterMap (flatTuple cmap dir ⟨r, data⟩) := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro off
    simp only [boolLoopBody, toFlat_seq, List.filterMap_append, ih, toFlat_assertZero,
      List.filterMap_cons, List.filterMap_nil, flatTuple_assert, List.append_nil]

/-! ## Column and tuple helpers -/

theorem kout16_eq (req v0 v1 : K) :
    kout16 req v0 v1 = tupleOf [word kch.out0, req, v0, v1] := by
  simp [kout16, kout0, List.range_succ]

theorem kout0_two (req v0 v1 : K) :
    tupleOf [word kch.out0, req, v0, v1] = kout16 req v0 v1 :=
  (kout16_eq req v0 v1).symm

theorem koutFull_eq (req : K) (O : Nat → K) :
    [tupleOf (word kch.out0 :: req :: (List.range 2).map O),
     tupleOf (word kch.out1 :: req :: (List.range 14).map fun i ↦ O (2 + i)),
     tupleOf (word kch.out2 :: req :: (List.range 9).map fun i ↦ O (16 + i))] =
      koutFull req O := rfl

theorem koutWide_eq (req : K) (O : Nat → K) :
    [tupleOf (word kch.out0 :: req :: (List.range 2).map O),
     tupleOf (word kch.out1 :: req :: (List.range 14).map fun i ↦ O (2 + i))] =
      koutWide req O := rfl

theorem log2Ceil_eq_of_bounds {n : UInt64} {k : Nat}
    (hlo : 2 ^ k < n.toNat) (hhi : n.toNat ≤ 2 ^ (k + 1)) :
    log2Ceil n = k + 1 := by
  have h1 : log2Ceil n ≤ k + 1 := log2Ceil_le_iff.mpr hhi
  have h2 : ¬ log2Ceil n ≤ k := fun h ↦ absurd (log2Ceil_le_iff.mp h) (by omega)
  omega

theorem word_gpow_nat' (n : Nat) (h : n < 2 ^ 64 - 1) :
    word (gpowWord n.toUInt64) = gp n := by
  rw [word_gpowWord, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem rowIds_eval_bits {base stride : UInt64} {bits z : Nat}
    (hb : stride.toNat * 2 ^ bits ≤ 2 ^ 64) (hz : z < 2 ^ bits)
    (_hbound : base.toNat + stride.toNat * z < 2 ^ 64 - 1) :
    structureEval (rowIds base stride bits) z = gp (base.toNat + stride.toNat * z) := by
  unfold rowIds
  rw [structureEval_gpowIndex hb hz, word_two_pow_mod]

theorem flatten_committed2_size (nameFn : Nat → String) (n : Nat) :
    (((Array.range n).map fun b ↦
      #[({ name := s!"{nameFn b}_{0}", kind := .committed 0 } : Column),
        ({ name := s!"{nameFn b}_{1}", kind := .committed 0 } : Column)]).flatten).size = 2 * n := by
  induction n with
  | zero => rw [array_range_zero]; simp
  | succ m ih =>
    rw [Array.range_succ, Array.map_append, Array.flatten_append, Array.size_append, ih]
    simp; omega

theorem structCol_at {t : Table} {cols : Array Column}
    (hp : cols.toList <+: t.columns.toList) {z : Nat} {r : Row} (hr : RowOk t z r)
    (i : Nat) (hi : i < cols.size) {s : Ir.Structure}
    (hk : cols[i].kind = .structure s) :
    r i = structureEval s z := by
  have hi_l : i < cols.toList.length := by simpa using hi
  have hi' : i < t.columns.size := by
    have := hp.length_le; simp only [Array.length_toList] at this ⊢; omega
  have hcol := hr.structureCols i hi' s
  have hget : t.columns[i]'hi' = cols[i] := by
    have h1 : t.columns.toList[i]'(by simpa using hi') = cols.toList[i]'hi_l :=
      (hp.getElem hi_l).symm
    simpa [Array.getElem_toList] using h1
  rw [hget] at hcol
  exact hcol hk

end LeanCircuitFormal.Sphincs.Tables

end
