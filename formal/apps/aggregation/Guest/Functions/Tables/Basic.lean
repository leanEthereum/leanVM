/-
  Guest.Functions.Tables.Basic

  The proof machinery of the function-level lemmas of the bus, the tables, the selectors and the placement:
  a function's relation unfolded to its body, bodies read by position, memory runs, and
  `mul_range` loops.
-/

module

public import Guest.Functions.Tables.Base
public import Guest.BytecodeLevel.KernelList
import Guest.StmtsAppend

/-!
# The function level of the bus and the tables: machinery

Ported from the BLAKE2s-era `B1/Basic` and `B1/Tables/GkrBase` (branch `mumbai`), beside
`Functions/Common/Basic` (words, loads, `stmtsEqb`, `setv`):

* `tb_rel_pre`: a function's relation is its body's;
* `tb_holds_slice`, `tb_holds_atom`, `tb_holds_callIf`: a run of a `ret`-free body's statements
  holds, compared with a template at its position;
* `tbReadsAt_append`, `tbReadsAt_unique`: memory runs;
* `tb_loop_sound`: `mul_range` loops.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters

@[expose] public section

/-! ## Unfolding a function -/

/-- A function whose body is `pre ++ [ret vs]`, `pre` without `ret`: its relation is some
valuation of its parameters satisfying `pre` and returning `vs`. -/
theorem tb_rel_pre {P : Core.Program} {rd : Reader} {f : FnId} {fn : Fn} (hf : P.find? f = some fn)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hnr : Stmt.noRetList pre = true) (args rets : List E) :
    P.Rel rd f args rets ↔
    ∃ σ : Val, fn.params.map σ = args ∧
      Stmt.HoldsList (P.Rel rd) rd σ pre True (fun rs => rs = rets) ∧
      vs.map σ = rets := by
  rw [rel_iff_sem hf, hb]
  refine exists_congr fun σ => and_congr Iff.rfl ?_
  rw [holdsList_append, holdsList_noRet _ hnr]
  rfl

/-! ## Memory -/

/-- Words read at `p·g^a` are words read at `p` from offset `a`. -/
theorem tbReadsAt_gen_pow_mul {rd : Reader} {p : E} {a : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ a) xs ↔ ∀ k (hk : k < xs.length), LoadHolds rd p (a + k) xs[k] := by
  simp only [ReadsAt, loadHolds_mul_gen_pow]

/-- Two runs of words, one after the other. -/
theorem tbReadsAt_append {rd : Reader} {p : E} {xs ys : List E} :
    ReadsAt rd p (xs ++ ys) ↔ ReadsAt rd p xs ∧ ReadsAt rd (p * gen ^ xs.length) ys := by
  rw [tbReadsAt_gen_pow_mul]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by simp; omega)
      rwa [List.getElem_append_left hk] at this
    · have := h (xs.length + k) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa using this
  · rintro ⟨hx, hy⟩ k hk
    by_cases h : k < xs.length
    · rw [List.getElem_append_left h]; exact hx k h
    · rw [List.getElem_append_right (by omega)]
      have := hy (k - xs.length) (by simp at hk; omega)
      rwa [show xs.length + (k - xs.length) = k by omega] at this

/-- A run of one word. -/
theorem tbReadsAt_singleton {rd : Reader} {p w : E} : ReadsAt rd p [w] ↔ LoadHolds rd p 0 w := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h k hk
    obtain rfl : k = 0 := by simpa using hk
    exact h

/-- A run of words, cons. -/
theorem tbReadsAt_cons {rd : Reader} {p w : E} {ws : List E} :
    ReadsAt rd p (w :: ws) ↔ LoadHolds rd p 0 w ∧ ReadsAt rd (p * gen) ws := by
  rw [show w :: ws = [w] ++ ws from rfl, tbReadsAt_append, tbReadsAt_singleton]
  simp

/-! ## Dropping from a flattened list -/

/-- `ls.flatten.drop n` with the lists' lengths `lens` given (`dropFlatL_eq`): the kernel passes a
list by comparing `n` with its length, a number, instead of dropping its elements one by one, and
drops within a list by the recursor (`dropR`). -/
noncomputable def dropFlatL {α : Type} : List ℕ → List (List α) → ℕ → List α
  | len :: lens, l :: ls, n =>
    bif Nat.blt n len then BytecodeLevel.dropR l n ++ ls.flatten else dropFlatL lens ls (n - len)
  | _, _, _ => []

theorem dropFlatL_eq {α : Type} :
    ∀ (ls : List (List α)) (n : ℕ), dropFlatL (ls.map List.length) ls n = ls.flatten.drop n
  | [], _ => by simp [dropFlatL]
  | l :: ls, n => by
    simp only [List.map_cons, dropFlatL, BytecodeLevel.dropR_eq, List.flatten_cons, List.drop_append]
    by_cases h : n < l.length
    · simp [Nat.blt_eq.mpr h, Nat.sub_eq_zero_of_le h.le]
    · rw [Nat.not_lt] at h
      simp [Nat.blt_eq, Nat.not_lt.mpr h, dropFlatL_eq ls, List.drop_eq_nil_of_le h]

/-- `(gs.map List.flatten).flatten.drop n` with each group's length and its lists' lengths given
(`dropFlat2_eq`): the kernel passes whole groups, then whole lists, by their lengths. -/
noncomputable def dropFlat2 {α : Type} : List ℕ → List (List ℕ) → List (List (List α)) → ℕ → List α
  | len :: lens, bl :: bls, g :: gs, n =>
    bif Nat.blt n len then dropFlatL bl g n ++ (gs.map List.flatten).flatten else dropFlat2 lens bls gs (n - len)
  | _, _, _, _ => []

theorem dropFlat2_eq {α : Type} : ∀ (gs : List (List (List α))) (n : ℕ),
    dropFlat2 (gs.map fun g ↦ g.flatten.length) (gs.map fun g ↦ g.map List.length) gs n =
      (gs.map List.flatten).flatten.drop n
  | [], _ => by simp [dropFlat2]
  | g :: gs, n => by
    show (bif Nat.blt n g.flatten.length then dropFlatL (g.map List.length) g n ++
      (gs.map List.flatten).flatten else dropFlat2 _ _ gs (n - g.flatten.length)) = _
    rw [dropFlatL_eq, List.map_cons, List.flatten_cons, List.drop_append]
    by_cases h : n < g.flatten.length
    · rw [Nat.blt_eq.mpr h, Bool.cond_true, Nat.sub_eq_zero_of_le h.le, List.drop_zero]
    · rw [show Nat.blt n g.flatten.length = false from
          Bool.eq_false_iff.mpr fun h' ↦ h (Nat.blt_eq.mp h'), Bool.cond_false, dropFlat2_eq gs,
        List.drop_eq_nil_of_le (Nat.le_of_not_lt h), List.nil_append]

/-! ## Reading a body by position -/

theorem tb_noRetList_append (a b : List Stmt) :
    Stmt.noRetList (a ++ b) = (Stmt.noRetList a && Stmt.noRetList b) := by
  induction a with
  | nil => simp [Stmt.noRetList]
  | cons s a ih => simp [Stmt.noRetList, ih, Bool.and_assoc]

theorem tb_noRetList_flatten_range (n : ℕ) (g : ℕ → List Stmt)
    (hg : ∀ i, Stmt.noRetList (g i) = true) : Stmt.noRetList ((List.range n).map g).flatten = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, tb_noRetList_append, ih,
      List.map_singleton, List.flatten_singleton, hg]; rfl

theorem tb_noRetList_mapAtoms (n : ℕ) (f : ℕ → Atom) :
    Stmt.noRetList ((List.range n).map fun e ↦ Stmt.atom (f e)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, tb_noRetList_append, ih]; rfl

section Slices

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

/-- **A run of statements of a body without `ret`** holds: `blk`, equal to the statements at
position `n`. -/
theorem tb_holds_slice {pre : List Stmt} (hnr : Stmt.noRetList pre = true)
    (h : Stmt.HoldsList C rd σ pre True kret) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((pre.drop n).take blk.length) = true) :
    Stmt.HoldsList C rd σ blk True kret := by
  have hsplit : pre = pre.take n ++ (((pre.drop n).take blk.length) ++
      (pre.drop n).drop blk.length) := by simp
  rw [hsplit] at h hnr
  rw [tb_noRetList_append, tb_noRetList_append, Bool.and_eq_true, Bool.and_eq_true] at hnr
  rw [holdsList_append, holdsList_noRet _ hnr.1, holdsList_append,
    holdsList_noRet _ hnr.2.1] at h
  rw [stmtsEqb_sound heq]
  exact h.2.1

/-- One atom of a body without `ret` holds. -/
theorem tb_holds_atom {pre : List Stmt} (hnr : Stmt.noRetList pre = true)
    (h : Stmt.HoldsList C rd σ pre True kret) (n : ℕ) (a : Atom)
    (heq : stmtsEqb [.atom a] ((pre.drop n).take 1) = true) : a.Holds rd σ := by
  have := tb_holds_slice hnr h n [.atom a] heq
  simpa [Stmt.HoldsList, Stmt.Holds] using this

/-- One call of a body without `ret` holds. -/
theorem tb_holds_call {pre : List Stmt} (hnr : Stmt.noRetList pre = true)
    (h : Stmt.HoldsList C rd σ pre True kret) (n : ℕ) (f : FnId) (args rets : List V)
    (heq : stmtsEqb [.call f args rets] ((pre.drop n).take 1) = true) :
    C f (args.map σ) (rets.map σ) := by
  have := tb_holds_slice hnr h n [.call f args rets] heq
  simpa [Stmt.HoldsList, Stmt.Holds] using this

/-- One conditional call of a body without `ret` holds. -/
theorem tb_holds_callIf {pre : List Stmt} (hnr : Stmt.noRetList pre = true)
    (h : Stmt.HoldsList C rd σ pre True kret) (n : ℕ) (c : V) (f : FnId) (args : List V)
    (heq : stmtsEqb [.callIf c f args] ((pre.drop n).take 1) = true) :
    IsInK (σ c) ∧ (σ c ≠ 0 → C f (args.map σ) []) := by
  have := tb_holds_slice hnr h n [.callIf c f args] heq
  simp only [Stmt.HoldsList, Stmt.Holds, and_true] at this
  exact this

/-- One fused `match` of calls of a body without `ret` holds. -/
theorem tb_holds_dispatch {pre : List Stmt} (hnr : Stmt.noRetList pre = true)
    (h : Stmt.HoldsList C rd σ pre True kret) (n : ℕ) (x : V) (fs : List FnId)
    (args rets : List V)
    (heq : stmtsEqb [.dispatch x fs args rets] ((pre.drop n).take 1) = true) :
    ∃ (j : ℕ) (h : j < fs.length), σ x = ofK (Common.Parameters.addressOfIndex j) ∧
      C fs[j] (args.map σ) (rets.map σ) := by
  have := tb_holds_slice hnr h n [.dispatch x fs args rets] heq
  simp only [Stmt.HoldsList, Stmt.Holds, and_true] at this
  exact this

end Slices

/-- A block of atoms holds exactly when each of its atoms does. -/
theorem tb_holdsList_atoms {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} :
    ∀ {l : List Stmt}, (∀ s ∈ l, ∃ a, s = .atom a) →
      (Stmt.HoldsList C rd σ l True kret ↔ ∀ a, Stmt.atom a ∈ l → a.Holds rd σ)
  | [], _ => by simp [Stmt.HoldsList]
  | s :: l, h => by
    obtain ⟨a, rfl⟩ := h s (by simp)
    rw [Stmt.HoldsList, Stmt.Holds, tb_holdsList_atoms (fun s hs => h s (by simp [hs]))]
    constructor
    · rintro ⟨ha, hl⟩ b hb
      rcases List.mem_cons.mp hb with e | hb
      · cases e; exact ha
      · exact hl b hb
    · intro hall
      exact ⟨hall a (by simp), fun b hb => hall b (by simp [hb])⟩

section Blocks

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

/-- Two `ret`-free blocks in sequence. -/
theorem tb_holdsList_append_noRet {A B : List Stmt} (ha : Stmt.noRetList A = true) :
    Stmt.HoldsList C rd σ (A ++ B) True kret ↔
      Stmt.HoldsList C rd σ A True kret ∧ Stmt.HoldsList C rd σ B True kret := by
  rw [holdsList_append, holdsList_noRet _ ha]

/-- A block of atoms indexed by `e < n`. -/
theorem tb_holdsList_mapAtoms (n : ℕ) (f : ℕ → Atom) :
    Stmt.HoldsList C rd σ ((List.range n).map fun e ↦ Stmt.atom (f e)) True kret ↔
      ∀ e < n, (f e).Holds rd σ := by
  rw [tb_holdsList_atoms (fun s hs => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩)]
  constructor
  · intro h e he
    exact h _ (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩)
  · intro h a ha
    obtain ⟨e, he, he'⟩ := List.mem_map.mp ha
    cases he'
    exact h e (List.mem_range.mp he)

/-- `ret`-free blocks indexed by `i < n`, in sequence. -/
theorem tb_holdsList_flatten_range (n : ℕ) (g : ℕ → List Stmt)
    (hg : ∀ i, Stmt.noRetList (g i) = true) :
    Stmt.HoldsList C rd σ ((List.range n).map g).flatten True kret ↔
      ∀ i < n, Stmt.HoldsList C rd σ (g i) True kret := by
  rw [holdsList_flatten _ (fun b hb => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb; exact hg i)]
  constructor
  · intro h i hi
    exact h.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro h
    refine ⟨fun b hb => ?_, trivial⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact h i (List.mem_range.mp hi)

/-- Blocks without a return, one per index below `n`, hold exactly when each does, then `next`. -/
theorem tb_holdsList_range_flatten (n : ℕ) (blk : ℕ → List Stmt)
    (h : ∀ i, Stmt.noRetList (blk i) = true) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ ((List.range n).map blk).flatten next kret ↔
      (∀ i < n, Stmt.HoldsList C rd σ (blk i) True kret) ∧ next := by
  rw [holdsList_flatten _ (fun b hb => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact h i)]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- A forward branch whose blocks have no `ret` holds, then its continuation. -/
theorem tb_holds_ite_noRet (c : V) (z n : List Stmt)
    (hz : Stmt.noRetList z = true) (hn : Stmt.noRetList n = true) (next : Prop) :
    Stmt.Holds C rd σ (.ite c z n) next kret ↔
      (IsInK (σ c) ∧ (σ c = 0 → Stmt.HoldsList C rd σ z True kret) ∧
        (σ c ≠ 0 → Stmt.HoldsList C rd σ n True kret)) ∧ next := by
  rw [holds_noRet (.ite c z n) (by simp [Stmt.noRet, hz, hn]) next kret]
  rfl

end Blocks

/-! ## `mul_range` loops -/

/-- **A `mul_range` loop, soundness**: if `f`'s relation at depth `d + 1` gives its body's meaning
`B x` and the next call, then `f` holding at `g^k` gives `N = g^m` for some `m > k` and `B` at every
`g^j`, `k ≤ j < m`. -/
theorem tb_loop_sound {P : Core.Program} {rd : Reader} {f : FnId} {ps : List E} {N : E}
    {B : E → Prop}
    (hstep : ∀ d x, P.relN rd (d + 1) f (x :: ps) [] →
      B x ∧ (x * gen + N ≠ 0 → P.relN rd d f (x * gen :: ps) []))
    (k : ℕ) (h : P.Rel rd f (gen ^ k :: ps) []) :
    ∃ m, k < m ∧ N = gen ^ m ∧ ∀ j, k ≤ j → j < m → B (gen ^ j) := by
  obtain ⟨d, hd⟩ := h
  induction d generalizing k with
  | zero => exact hd.elim
  | succ d ih =>
    obtain ⟨hB, hnext⟩ := hstep d _ hd
    by_cases h0 : gen ^ k * gen + N = 0
    · refine ⟨k + 1, by omega, (gen_pow_add_eq_zero_iff k).mp h0, fun j h1 h2 => ?_⟩
      rwa [show j = k by omega]
    · have := hnext h0
      rw [gen_pow_mul_gen] at this
      obtain ⟨m, hm, hN, hall⟩ := ih (k + 1) this
      refine ⟨m, by omega, hN, fun j h1 h2 => ?_⟩
      rcases Nat.lt_or_ge k j with h | h
      · exact hall j (by omega) h2
      · rwa [show j = k by omega]

/-- Two runs of words read at one pointer, of one length, are equal. -/
theorem tbReadsAt_unique {rd : Reader} {p : E} {l1 l2 : List E} (h1 : ReadsAt rd p l1)
    (h2 : ReadsAt rd p l2) (hl : l1.length = l2.length) : l1 = l2 :=
  List.ext_getElem hl fun k hk1 hk2 => loadHolds_unique (h1 k hk1) (h2 k hk2)

end
end LeanVM.Guest.Functions.Tables
