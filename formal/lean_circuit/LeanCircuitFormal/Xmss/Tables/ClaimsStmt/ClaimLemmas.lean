module

public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.Common
public import LeanCircuitFormal.Xmss.Tables.ClaimsStmt.Values

/-!
# Helpers for `claim list`

Its claim gates (which claims a row pushes, and that the empty seventeenth claim has no column), its
claims' identifiers and lanes, and its Keccak call's input.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss.Claims

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile

theorem lessThan_eight : Structure.lessThan 8 3 = Structure.constant 1 := by decide

/-- A claim's gate: the indicator of its row. -/
theorem gate_eval (c : UInt64) {z : Nat} (hz : z < 8) (hc : c.toNat < 8) :
    structureEval ((Structure.pattern c 3).times (Structure.lessThan 8 3)) z =
      ind (z = c.toNat) := by
  rw [structureEval_times (by simp) (by simp), structureEval_pattern (by norm_num), lessThan_eight,
    structureEval_constant, word_one, mul_one, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt hc]
  rfl

/-- A claim's gate is a column: it is nonzero on the claim's row. -/
theorem gate_allZero (c : UInt64) (hc : c.toNat < 8) :
    ((Structure.pattern c 3).times (Structure.lessThan 8 3)).allZero 3 = false := by
  have hm : mulKWord 1 1 = 1 := word_injective (by rw [word_mulKWord, word_one, mul_one])
  have hst : (Structure.pattern c 3).times (Structure.lessThan 8 3) = .separable
      #[Separable.times { coeff := 1, factors := (Array.range 3).map fun k ↦
        if (c >>> k.toUInt64) &&& 1 == 0 then ((1 : UInt64), (0 : UInt64)) else (0, 1) }
        { coeff := 1, factors := #[] }] := by
    rw [lessThan_eight]
    simp [Structure.times, Structure.pattern, Structure.constant, Separable.times, hm]
  have hv : structureEval ((Structure.pattern c 3).times (Structure.lessThan 8 3)) c.toNat ≠ 0 := by
    rw [gate_eval c hc hc]
    simp [ind]
  rw [hst] at hv ⊢
  exact allZero_eq_false (by omega) (by norm_num) (by simp [Separable.times]) hv

/-- The seventeenth claim's gate, past the last claim, is not a column. -/
theorem gate_allZero_empty (c : UInt64) (b : Nat) :
    ((Structure.pattern c b).times (Structure.lessThan 0 3)).allZero 3 = true := by
  have : Structure.lessThan 0 3 = .separable #[] := by decide
  rw [this]
  exact allZero_empty 3

/-- A claim's identifier, `g^w`. -/
theorem id_eval (w : UInt64) (z : Nat) :
    structureEval (Structure.gpowAffine w ((Array.range 3).map fun i ↦
      if i < 3 then (0 : UInt64) else 17 <<< UInt64.ofNat (i - 3))) z = gp w.toNat := by
  rw [structureEval_gpowAffine, word_two_pow_mod]
  have : ∀ k ∈ List.range (((Array.range 3).map fun i ↦
      if i < 3 then (0 : UInt64) else 17 <<< UInt64.ofNat (i - 3)).size),
      (if z.testBit k then (((Array.range 3).map fun i ↦
        if i < 3 then (0 : UInt64) else 17 <<< UInt64.ofNat (i - 3))[k]!).toNat else 0) = 0 := by
    intro k hk
    have hk : k < 3 := by simpa using hk
    rw [getElem!_map_range _ hk]
    simp [hk]
  rw [List.map_congr_left this]
  simp

/-- The claims' lanes: eight consecutive columns of the message and the next block's lanes. -/
theorem extract_claim {o e : Nat} (ho : o ≤ 16) (he : e = o + 8) :
    ((Array.map (fun i ↦ colVar i) (Array.range 17) ++
      Array.map (fun i ↦ colVar (17 + i)) (Array.range 7)).extract o e).toList =
      (List.range 8).map fun i ↦ colVar (o + i) := by
  subst he
  have hA : (Array.map (fun i ↦ colVar i) (Array.range 17) ++
      Array.map (fun i ↦ colVar (17 + i)) (Array.range 7) : Array (Expression K)) =
      Array.map colVar (Array.range 24) := by
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.getElem_append, Array.size_map, Array.size_range, Array.getElem_map,
      Array.getElem_range]
    split
    · rfl
    · congr 1; omega
  rw [hA]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp

theorem toList_extract_map_range {α : Type} (f : Nat → α) {m o e : Nat} (h : e ≤ m) :
    ((Array.map f (Array.range m)).extract o e).toList =
      (List.range (e - o)).map fun i ↦ f (o + i) := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp

theorem add_eq_zero_iff_eq' {a b : K} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  · rintro rfl
    exact CharTwo.add_self_eq_zero a

/-- The block's Keccak input: the state XOR the message. -/
theorem eval_claimsInput (r : Row) (d : ProverData K) {l : Nat} (hl : l < 25) :
    Expression.eval { get := r, data := d } ((Array.map (fun l ↦ if l < 17 then
        (Array.map (fun i ↦ colVar (24 + i)) (Array.range 25))[l]! +
          (Array.map (fun i ↦ colVar i) (Array.range 17))[l]!
      else (Array.map (fun i ↦ colVar (24 + i)) (Array.range 25))[l]!) (Array.range 25))[l]!) =
      claimsIn r l := by
  rw [getElem!_map_range _ hl, claimsIn]
  split
  · rename_i h
    rw [getElem!_map_range _ hl, getElem!_map_range _ h]
    rfl
  · rw [getElem!_map_range _ hl]
    rfl

theorem map_claimsInput (r : Row) (d : ProverData K) {n k : Nat} (h : k + n ≤ 25) :
    (List.range n).map (fun i ↦ Expression.eval { get := r, data := d }
      ((Array.map (fun l ↦ if l < 17 then
        (Array.map (fun i ↦ colVar (24 + i)) (Array.range 25))[l]! +
          (Array.map (fun i ↦ colVar i) (Array.range 17))[l]!
      else (Array.map (fun i ↦ colVar (24 + i)) (Array.range 25))[l]!) (Array.range 25))[k + i]!)) =
      (List.range n).map fun i ↦ claimsIn r (k + i) :=
  List.map_congr_left fun i hi ↦ eval_claimsInput r d (by have := List.mem_range.mp hi; omega)

theorem map_claimsInput₀ (r : Row) (d : ProverData K) {n : Nat} (h : n ≤ 25) :
    (List.range n).map (fun i ↦ Expression.eval { get := r, data := d }
      ((Array.map (fun l ↦ if l < 17 then
        (Array.map (fun i ↦ colVar (24 + i)) (Array.range 25))[l]! +
          (Array.map (fun i ↦ colVar i) (Array.range 17))[l]!
      else (Array.map (fun i ↦ colVar (24 + i)) (Array.range 25))[l]!) (Array.range 25))[i]!)) =
      (List.range n).map (claimsIn r) := by
  simpa using map_claimsInput r d (k := 0) (by omega : 0 + n ≤ 25)

/-- A structure column past a table's first `n` columns, in three blocks, holds its value on a
checked row. -/
theorem structCol_append {t : Table} {A B C : Array Column} {L : List Column}
    (hpre : (A ++ (B ++ (C ++ L.toArray))).toList <+: t.columns.toList) {z : Nat} {r : Row}
    (hr : RowOk t z r) {n : Nat} (hA : A.size + B.size + C.size = n) (i c : Nat) (hc : n + i = c)
    (hi : i < L.length) (s : Ir.Structure) (hk : L[i].kind = .structure s) :
    r c = structureEval s z := by
  subst hc
  rw [← Array.append_assoc, ← Array.append_assoc] at hpre
  refine Chains.structCol hpre hr (n + i) (by simp; omega) s ?_
  rw [Array.getElem_append_right (by simp; omega)]
  have e : n + i - (A ++ B ++ C).size = i := by simp; omega
  simp only [List.getElem_toArray, e, hk]

end LeanCircuitFormal.Xmss.Claims

end
