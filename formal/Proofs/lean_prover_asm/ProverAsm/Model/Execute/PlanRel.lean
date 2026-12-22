module

public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.Execute.GInj

/-!
# `Plan::new` builds a plan of the statement's program

`planNew_rel`: on a good compiled program (`Compiled.Good`) the statement program encodes
(`Compiled.Encodes`), with streams of distinct names, `planNew`'s plan and stream names satisfy
`PlanRel` and `StreamRel` against the statement's tabulated program, and `Ctx.of` succeeds
(`ctxOf_ok`). `executeOnce_planNew_eq` is then `executeOnce_eq'` on that plan.

The proof follows the plan's construction: the numbering of each task names each witness hint's
stream (`numberTask_inv`), the renumbering keeps that through the table of streams (`renumber_inv`),
the runs of lists cover the hints in order (`flatten_chunks`), and the hint table puts each list at
its `pc` with the index of its first hint (`listStep_inv`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## Lists -/

private theorem getElem?_snoc {α : Type} (l : List α) (a : α) (k : Nat) :
    (l ++ [a])[k]? = if k < l.length then l[k]? else if k = l.length then some a else none := by
  split_ifs with h1 h2
  · exact List.getElem?_append_left h1
  · subst h2; exact List.getElem?_concat_length
  · rw [List.getElem?_append_right (by omega)]
    exact List.getElem?_eq_none (by simp; omega)

private theorem map_modify {α β : Type} (f : α → α) (g : α → β) (hf : ∀ x, g (f x) = g x)
    (i : Nat) (l : List α) : (l.modify i f).map g = l.map g := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_modify]
  cases l[j]? with
  | none => rfl
  | some a => by_cases hij : i = j <;> simp [hij, hf]

/-- Within its bounds, a `getElem?`'s value is indexed. -/
private theorem lt_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h

/-! ## A task's numbering -/

/-- What a task's numbering of the hints `pre` has: a number for each, the names nodup and at most
as many as the hints, each witness hint's number naming its stream. -/
structure TInv (pre : List RHint) (st : List (String × Nat) × List Nat × Bool) : Prop where
  len : st.2.1.length = pre.length
  names : ∀ (k : Nat) (n : String), (pre[k]?.bind RHint.streamName) = some n →
    (st.2.1[k]?.bind fun i ↦ (st.1.map (·.1))[i]?) = some n
  nodup : (st.1.map (·.1)).Nodup
  count : st.1.length ≤ pre.length

private theorem tinv_step {pre : List RHint} {st : List (String × Nat) × List Nat × Bool}
    (h : TInv pre st) (x : RHint) : TInv (pre ++ [x]) (numberStep st x) := by
  obtain ⟨names, ids, printing⟩ := st
  obtain ⟨hlen, hnames, hnodup, hcount⟩ := h
  dsimp only at hlen hnames hnodup hcount
  unfold numberStep
  cases hx : x.streamName with
  | none =>
    refine ⟨by simp [hlen], fun k n hk ↦ ?_, hnodup, by simp; omega⟩
    rw [getElem?_snoc] at hk
    split_ifs at hk with h1 h2
    · rw [getElem?_snoc, ite_eq_left (hlen ▸ h1)]; exact hnames k n hk
    · simp [hx] at hk
    · cases hk
  | some n =>
    dsimp only
    set s := names.findIdx (·.1 == n) with hs
    -- The names after the step, as first components: the same, or `n` added.
    have hfst : ((if s < names.length then names else names ++ [(n, 0)]).modify s
        (fun p ↦ (p.1, p.2 + 1))).map (·.1) =
        if s < names.length then names.map (·.1) else names.map (·.1) ++ [n] := by
      rw [map_modify (fun p : String × Nat ↦ (p.1, p.2 + 1)) (·.1) (fun _ ↦ rfl)]
      split_ifs <;> simp
    have hs_n : (if s < names.length then names.map (·.1) else names.map (·.1) ++ [n])[s]? =
        some n := by
      split_ifs with hlt
      · rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
        have := List.findIdx_getElem (w := hlt)
        simpa using this
      · have hle : s = names.length := by
          have := List.findIdx_le_length (p := fun p : String × Nat ↦ p.1 == n) (xs := names); omega
        rw [hle]; simp
    refine ⟨by simp [hlen], fun k m hk ↦ ?_, ?_, ?_⟩
    · rw [hfst]
      rw [getElem?_snoc] at hk
      rw [getElem?_snoc]
      split_ifs at hk with h1 h2
      · rw [ite_eq_left (hlen ▸ h1)]
        have := hnames k m hk
        cases hi : ids[k]? with
        | none => rw [hi] at this; cases this
        | some i =>
          rw [hi] at this
          simp only [Option.bind_some] at this ⊢
          split_ifs
          · exact this
          · rw [List.getElem?_append_left (lt_of_getElem?_eq_some this)]; exact this
      · subst h2
        rw [ite_eq_right (by omega), ite_eq_left hlen.symm]
        simp only [hx, Option.bind_some, Option.some.injEq] at hk
        subst hk
        simpa using hs_n
      · cases hk
    · rw [hfst]
      split_ifs with hlt
      · exact hnodup
      · have hle : s = names.length := by
          have := List.findIdx_le_length (p := fun p : String × Nat ↦ p.1 == n) (xs := names); omega
        have hall := List.findIdx_eq_length.mp hle
        rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton n, fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_singleton] at hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        have := hall p hp
        simp [hab, hb] at this
    · simp only [List.length_modify]
      split_ifs <;> simp <;> omega

/-- **A task's numbering names each witness hint's stream.** -/
theorem numberTask_inv (hs : List RHint) : TInv hs (numberTask hs) := by
  unfold numberTask
  suffices ∀ (l pre : List RHint) (st : List (String × Nat) × List Nat × Bool), TInv pre st →
      TInv (pre ++ l) (l.foldl numberStep st) by
    simpa using this hs [] ([], [], false) ⟨rfl, fun k n h ↦ by simp at h, List.nodup_nil, le_rfl⟩
  intro l
  induction l with
  | nil => intro pre st h; simpa using h
  | cons x l ih =>
    intro pre st h
    rw [List.foldl_cons, show pre ++ x :: l = (pre ++ [x]) ++ l by simp]
    exact ih _ _ (tinv_step h x)

/-! ## The table of streams -/

/-- The streams against their names: one each, the witness's entries of that name, none popped. -/
def StreamsOK (witness : List (String × List (List E))) (snames : List String)
    (streams : List Stream) : Prop :=
  streams.length = snames.length ∧
    ∀ (i : Nat) (n : String), snames[i]? = some n → streams[i]? = some ⟨entriesOf witness n, 0⟩

private theorem streamsOK_push {witness : List (String × List (List E))} {snames : List String}
    {streams : List Stream} (h : StreamsOK witness snames streams) (n : String) :
    StreamsOK witness (snames ++ [n]) (streams ++ [⟨entriesOf witness n, 0⟩]) := by
  refine ⟨by simp [h.1], fun i m hi ↦ ?_⟩
  rw [getElem?_snoc] at hi
  rw [getElem?_snoc, h.1]
  split_ifs at hi ⊢ with h1 h2
  · exact h.2 i m hi
  · cases hi; rfl

/-- What renaming a task's names `pre` has: each its number in the table, the table grown. -/
structure RNInv (witness : List (String × List (List E))) (snames0 : List String)
    (pre : List (String × Nat)) (st : List String × List Stream × List Nat × List Nat) : Prop where
  len : st.2.2.2.length = pre.length
  names : ∀ i : Nat, (st.2.2.2[i]?.bind fun s ↦ st.1[s]?) = pre[i]?.map (·.1)
  ext : ∀ (i : Nat) (x : String), snames0[i]? = some x → st.1[i]? = some x
  nodup : st.1.Nodup
  streams : StreamsOK witness st.1 st.2.1

private theorem rninv_step {witness : List (String × List (List E))} {snames0 : List String}
    {pre : List (String × Nat)} {st : List String × List Stream × List Nat × List Nat}
    (h : RNInv witness snames0 pre st) (p : String × Nat) :
    RNInv witness snames0 (pre ++ [p]) (renameStep witness st p) := by
  obtain ⟨snames, streams, pops, global⟩ := st
  obtain ⟨name, n⟩ := p
  obtain ⟨hlen, hnames, hext, hnodup, hstr⟩ := h
  dsimp only at hlen hnames hext hnodup hstr
  unfold renameStep
  dsimp only
  set s := snames.findIdx (· == name) with hs
  by_cases hlt : s < snames.length
  · simp only [hlt, ↓reduceIte]
    have hsn : snames[s]? = some name := by
      rw [List.getElem?_eq_getElem hlt]
      have := List.findIdx_getElem (w := hlt)
      simpa using this
    refine ⟨by simp [hlen], fun i ↦ ?_, hext, hnodup, hstr⟩
    rw [getElem?_snoc, getElem?_snoc, hlen]
    split_ifs with h1 h2
    · exact hnames i
    · simpa using hsn
    · rfl
  · simp only [hlt, ↓reduceIte]
    have hle : s = snames.length := by
      have := List.findIdx_le_length (p := fun x : String ↦ x == name) (xs := snames); omega
    have hnot : name ∉ snames := fun hm ↦ by
      have := List.findIdx_eq_length.mp hle name hm; simp at this
    refine ⟨by simp [hlen], fun i ↦ ?_, fun i x hx ↦ ?_, ?_, streamsOK_push hstr name⟩
    · rw [getElem?_snoc, getElem?_snoc, hlen]
      split_ifs with h1 h2
      · have := hnames i
        cases hg : global[i]? with
        | none => rw [hg] at this; exact this
        | some j =>
          rw [hg] at this
          simp only [Option.bind_some] at this ⊢
          rw [List.getElem?_append_left]
          · exact this
          · cases hp : pre[i]? with
            | none =>
              exact absurd hp (by
                rw [List.getElem?_eq_getElem (hlen ▸ lt_of_getElem?_eq_some hg)]; simp)
            | some q => rw [hp] at this; exact lt_of_getElem?_eq_some this
      · simp only [Option.bind_some, Option.map_some]
        rw [hle]; exact List.getElem?_concat_length
      · rfl
    · have := hext i x hx
      rw [List.getElem?_append_left (lt_of_getElem?_eq_some this)]; exact this
    · rw [List.nodup_append]
      exact ⟨hnodup, List.nodup_singleton _, fun a ha b hb hab ↦ by
        simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnot ha⟩

private theorem rename_inv (witness : List (String × List (List E))) :
    ∀ (l pre : List (String × Nat)) (snames0 : List String)
      (st : List String × List Stream × List Nat × List Nat), RNInv witness snames0 pre st →
      RNInv witness snames0 (pre ++ l) (l.foldl (renameStep witness) st)
  | [], pre, _, st, h => by simpa using h
  | p :: l, pre, snames0, st, h => by
    rw [List.foldl_cons, show pre ++ p :: l = (pre ++ [p]) ++ l by simp]
    exact rename_inv witness l _ _ _ (rninv_step h p)

/-- What renumbering the hints `pre` has: each witness hint's number naming its stream. -/
structure RInv (witness : List (String × List (List E))) (pre : List RHint) (st : RenState) :
    Prop where
  len : st.2.2.2.1.length = pre.length
  names : ∀ (k : Nat) (n : String), (pre[k]?.bind RHint.streamName) = some n →
    (st.2.2.2.1[k]?.bind fun s ↦ st.1[s]?) = some n
  nodup : st.1.Nodup
  streams : StreamsOK witness st.1 st.2.1

private theorem rinv_step {witness : List (String × List (List E))} {pre : List RHint}
    {st : RenState} (h : RInv witness pre st) (c : List RHint) (hc : c.length < noMark) :
    RInv witness (pre ++ c) (renumberStep witness st (numberTask c)) := by
  obtain ⟨snames, streams, pops, hintStreams, printing⟩ := st
  obtain ⟨hlen, hnames, hnodup, hstr⟩ := h
  dsimp only at hlen hnames hnodup hstr
  have ht := numberTask_inv c
  generalize numberTask c = part at ht ⊢
  obtain ⟨names, ids, p⟩ := part
  obtain ⟨tlen, tnames, -, tcount⟩ := ht
  dsimp only at tlen tnames tcount
  have hr := rename_inv witness names [] snames (snames, streams, pops, [])
    ⟨rfl, fun i ↦ by simp, fun _ _ h ↦ h, hnodup, hstr⟩
  simp only [List.nil_append] at hr
  unfold renumberStep
  dsimp only
  generalize names.foldl (renameStep witness) (snames, streams, pops, []) = r at hr ⊢
  obtain ⟨snames', streams', pops', global⟩ := r
  obtain ⟨rlen, rnames, rext, rnodup, rstr⟩ := hr
  dsimp only at rlen rnames rext rnodup rstr ⊢
  refine ⟨by simp [hlen, tlen], fun k n hk ↦ ?_, rnodup, rstr⟩
  rw [List.getElem?_append] at hk ⊢
  rw [hlen]
  split_ifs at hk ⊢ with h1
  · have := hnames k n hk
    cases hi : hintStreams[k]? with
    | none => rw [hi] at this; cases this
    | some s => rw [hi] at this; exact rext s n this
  · have := tnames (k - pre.length) n hk
    cases hi : ids[k - pre.length]? with
    | none => rw [hi] at this; cases this
    | some i =>
      rw [hi] at this
      simp only [Option.bind_some] at this
      have hil : i < names.length := by simpa using lt_of_getElem?_eq_some this
      rw [List.getElem?_map, hi]
      simp only [Option.map_some, Option.bind_some]
      rw [ite_eq_right (by unfold noMark at hc ⊢; omega)]
      have hg := rnames i
      rw [List.getElem?_map] at this
      rw [this] at hg
      cases hgi : global[i]? with
      | none => rw [hgi] at hg; cases hg
      | some j =>
        rw [hgi] at hg
        rw [List.getD_eq_getElem?_getD, hgi, Option.getD_some]
        exact hg

/-- The runs of lists cover them in order. -/
theorem flatten_chunks {α : Type} (l : List α) : (chunks l).flatten = l := by
  unfold chunks
  have key : ∀ n, ((List.range n).map fun t ↦
      (l.drop (t * listsPerTask)).take listsPerTask).flatten = l.take (n * listsPerTask) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [Nat.succ_mul, List.take_add]
  rw [key, List.take_of_length_le]
  unfold listsPerTask
  have := Nat.div_add_mod (l.length + 2 ^ 10 - 1) (2 ^ 10)
  have := Nat.mod_lt (l.length + 2 ^ 10 - 1) (show 0 < 2 ^ 10 by decide)
  omega

/-- **The renumbering names each witness hint's stream**, over all the runs. -/
theorem renumber_inv (witness : List (String × List (List E))) (runs : List (List RHint))
    (hc : runs.flatten.length < noMark) :
    RInv witness runs.flatten ((runs.map numberTask).foldl (renumberStep witness)
      ([], [], [], [], false)) := by
  suffices ∀ (rs : List (List RHint)) (pre : List RHint) (st : RenState),
      (pre ++ rs.flatten).length < noMark →
      RInv witness pre st →
      RInv witness (pre ++ rs.flatten) ((rs.map numberTask).foldl (renumberStep witness) st) by
    simpa using this runs [] _ (by simpa using hc)
      ⟨rfl, fun k n h ↦ by simp at h, List.nodup_nil, rfl, fun i n h ↦ by simp at h⟩
  intro rs
  induction rs with
  | nil => intro pre st _ h; simpa using h
  | cons c rs ih =>
    intro pre st hlen h
    rw [List.map_cons, List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact ih _ _ (by simpa using hlen) (rinv_step h c (by simp at hlen; omega))

/-! ## The hint table -/

/-- The index of list `j`'s first hint among all. -/
def firstOf (hints : List (Nat × List RHint)) (j : Nat) : Nat :=
  ((hints.take j).map (·.2.length)).sum

/-- What the hint table has after the lists `pre`, of distinct `pc`s inside the program. -/
structure LInv (size : Nat) (pre : List (Nat × List RHint))
    (st : List Nat × List (List RHint × Nat) × Nat) : Prop where
  atLen : st.1.length = size
  lists : ∀ j : Nat, st.2.1[j]? = pre[j]?.map fun e ↦ (e.2, firstOf pre j)
  count : st.2.2 = (pre.map (·.2.length)).sum
  atSome : ∀ (j : Nat) (e : Nat × List RHint), pre[j]? = some e → st.1[e.1]? = some (j + 1)
  atNone : ∀ pc < size, (∀ e ∈ pre, e.1 ≠ pc) → st.1[pc]? = some 0

private theorem firstOf_append (pre : List (Nat × List RHint)) (e : Nat × List RHint) (j : Nat)
    (hj : j ≤ pre.length) : firstOf (pre ++ [e]) j = firstOf pre j := by
  unfold firstOf; rw [List.take_append_of_le_length hj]

private theorem linv_step {size : Nat} {pre : List (Nat × List RHint)}
    {st : List Nat × List (List RHint × Nat) × Nat} (h : LInv size pre st) (e : Nat × List RHint)
    (he : e.1 < size) (hnew : ∀ e' ∈ pre, e'.1 ≠ e.1) :
    LInv size (pre ++ [e]) (listStep st e) := by
  obtain ⟨atPc, lists, k⟩ := st
  obtain ⟨hat, hlists, hcount, hsome, hnone⟩ := h
  dsimp only at hat hlists hcount hsome hnone
  have hll : lists.length = pre.length := by
    apply Nat.le_antisymm
    · by_contra hc
      have := hlists pre.length
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega)] at this
      cases this
    · by_contra hc
      have := hlists lists.length
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega)] at this
      cases this
  unfold listStep
  refine ⟨by simp [hat], fun j ↦ ?_, by simp [hcount], fun j e' hj ↦ ?_, fun pc hpc hpre ↦ ?_⟩
  · rw [getElem?_snoc, getElem?_snoc, hll]
    split_ifs with h1 h2
    · rw [hlists j, firstOf_append _ _ _ (by omega)]
    · subst h2
      simp only [Option.map_some]
      unfold firstOf
      rw [List.take_append_of_le_length le_rfl, List.take_length, hcount]
    · rfl
  · dsimp only
    rw [List.getElem?_set]
    rw [getElem?_snoc] at hj
    split_ifs at hj with h1 h2
    · have := hnew e' (List.mem_of_getElem? hj)
      rw [ite_eq_right (Ne.symm this)]; exact hsome j e' hj
    · cases hj; subst h2
      rw [ite_eq_left rfl, ite_eq_left (by rw [hat]; exact he)]; simp [hll]
  · dsimp only
    rw [List.getElem?_set, ite_eq_right (fun h ↦ hpre e (by simp) h)]
    exact hnone pc hpc fun e' he' ↦ hpre e' (by simp [he'])

/-- **The hint table puts each list at its `pc`, with its first hint's index.** -/
theorem listStep_inv (size : Nat) (hints : List (Nat × List RHint)) (hpcs : (hints.map (·.1)).Nodup)
    (hlt : ∀ e ∈ hints, e.1 < size) :
    LInv size hints (hints.foldl listStep (List.replicate size 0, [], 0)) := by
  suffices ∀ (l pre : List (Nat × List RHint)) (st : List Nat × List (List RHint × Nat) × Nat),
      ((pre ++ l).map (·.1)).Nodup →
      (∀ e ∈ l, e.1 < size) → LInv size pre st → LInv size (pre ++ l) (l.foldl listStep st) by
    simpa using this hints [] _ (by simpa using hpcs) hlt
      ⟨by simp, fun j ↦ by simp, rfl, fun j e h ↦ by simp at h,
        fun pc hpc _ ↦ by simp [hpc]⟩
  intro l
  induction l with
  | nil => intro pre st _ _ h; simpa using h
  | cons e l ih =>
    intro pre st hnd hl h
    rw [List.foldl_cons, show pre ++ e :: l = (pre ++ [e]) ++ l by simp]
    refine ih _ _ (by simpa using hnd) (fun e' he' ↦ hl e' (by simp [he'])) (linv_step h e
      (hl e (by simp)) fun e' he' hee ↦ ?_)
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 e'.1 (List.mem_map_of_mem he') e.1 (by simp) hee

/-! ## The flat list of hints -/

/-- List `j`'s hint `k` is the hint `firstOf j + k` of all. -/
theorem getElem?_flatMap_firstOf : ∀ (hints : List (Nat × List RHint)) (j : Nat)
    (e : Nat × List RHint), hints[j]? = some e → ∀ k,
      (hints.flatMap (·.2))[firstOf hints j + k]? = if k < e.2.length then e.2[k]? else
        (hints.flatMap (·.2))[firstOf hints j + k]?
  | [], j, e, h, _ => by simp at h
  | e' :: hints, 0, e, h, k => by
    cases h
    unfold firstOf
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons]
    split_ifs with hk
    · rw [List.getElem?_append_left hk]
    · rfl
  | e' :: hints, j + 1, e, h, k => by
    have := getElem?_flatMap_firstOf hints j e (by simpa using h) k
    unfold firstOf at this ⊢
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
    rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    split_ifs with hk
    · rw [this, ite_eq_left hk]
    · rfl

/-- The first hint of list `j` and its hints lie among all. -/
theorem firstOf_add_le (hints : List (Nat × List RHint)) (j : Nat) (e : Nat × List RHint)
    (h : hints[j]? = some e) : firstOf hints j + e.2.length ≤ (hints.flatMap (·.2)).length := by
  unfold firstOf
  have hj := lt_of_getElem?_eq_some h
  rw [List.length_flatMap]
  conv_rhs => rw [← List.take_append_drop (j + 1) hints]
  rw [List.map_append, List.sum_append, List.take_add_one, List.map_append, List.sum_append, h]
  simp

/-! ## The hints at a `pc` -/

/-- A hint the statement has, related to the Rust's by `HintRel`, when its stream's number names
it. -/
theorem hintRel_toExec {names : Array String} {x : RHint} {sid : Nat} (hp : x.isPrint = false)
    (hn : ∀ n, x.streamName = some n → names[sid]? = some n) :
    ∃ h', x.toExec = some h' ∧ HintRel names x sid h' := by
  cases x with
  | frameAddress o => exact ⟨_, rfl, .frameAddress _ _⟩
  | allocFrames ptr size stop si tail => exact ⟨_, rfl, .allocFrames _ _ _ _ _ _⟩
  | alloc ptr size => exact ⟨_, rfl, .alloc _ _ _⟩
  | allocDyn ptr size => exact ⟨_, rfl, .allocDyn _ _ _⟩
  | allocArm ptr sel sizes => exact ⟨_, rfl, .allocArm _ _ _ _⟩
  | cellAddress ptr cell => exact ⟨_, rfl, .cellAddress _ _ _⟩
  | witnessStack n base len => exact ⟨_, rfl, .witnessStack _ _ _ _ (hn n rfl)⟩
  | witnessHeap n ptr lo len => exact ⟨_, rfl, .witnessHeap _ _ _ _ _ (hn n rfl)⟩
  | log2Ceil bits dst nbits floor => exact ⟨_, rfl, .log2Ceil _ _ _ _ _⟩
  | bitDecompose value bits nbits => exact ⟨_, rfl, .bitDecompose _ _ _ _⟩
  | bitDecomposeExp value bits nbits => exact ⟨_, rfl, .bitDecomposeExp _ _ _ _⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    exact ⟨_, rfl, .digitDecomposeExp _ _ _ _ _ _ _ _⟩
  | windowsExp value dest pos start width count => exact ⟨_, rfl, .windowsExp _ _ _ _ _ _ _⟩
  | fieldLimbs value base len => exact ⟨_, rfl, .fieldLimbs _ _ _ _⟩
  | inverse value dst => exact ⟨_, rfl, .inverse _ _ _⟩
  | print cell => simp [RHint.isPrint] at hp

/-- `Forall₂` of the hints, paired with their streams' numbers, against the statement's. -/
theorem forall₂_zip_filterMap {names : Array String} :
    ∀ (hs : List RHint) (sids : List Nat), sids.length = hs.length →
      (∀ (k : Nat) (x : RHint) (sid : Nat), hs[k]? = some x → sids[k]? = some sid →
        x.isPrint = false ∧ ∀ n, x.streamName = some n → names[sid]? = some n) →
      List.Forall₂ (fun (p : RHint × Nat) h' ↦ HintRel names p.1 p.2 h') (hs.zip sids)
        (hs.filterMap RHint.toExec)
  | [], _, _, _ => by simp
  | x :: hs, [], h, _ => by simp at h
  | x :: hs, sid :: sids, hlen, h => by
    obtain ⟨hp, hn⟩ := h 0 x sid rfl rfl
    obtain ⟨h', hx, hrel⟩ := hintRel_toExec hp hn
    rw [List.zip_cons_cons, List.filterMap_cons, hx]
    exact List.Forall₂.cons hrel (forall₂_zip_filterMap hs sids (by simpa using hlen)
      fun k x' sid' h1 h2 ↦ h (k + 1) x' sid' (by simpa using h1) (by simpa using h2))

/-- The advice's list at `pc` is the compiled program's, its prints dropped. -/
theorem lookup_advice (hints : List (Nat × List RHint)) (pc : Nat) :
    (hints.map fun e ↦ (e.1, e.2.filterMap RHint.toExec)).lookup pc =
      (hints.lookup pc).map (·.filterMap RHint.toExec) := by
  induction hints with
  | nil => rfl
  | cons e hints ih =>
    obtain ⟨q, hs⟩ := e
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases pc == q <;> simp [ih]

/-- With distinct `pc`s, the list `j` is the lookup at its `pc`. -/
theorem lookup_of_getElem? {hints : List (Nat × List RHint)} (hpcs : (hints.map (·.1)).Nodup)
    {j : Nat} {e : Nat × List RHint} (h : hints[j]? = some e) : hints.lookup e.1 = some e.2 := by
  induction hints generalizing j with
  | nil => simp at h
  | cons e' hints ih =>
    obtain ⟨q, hs⟩ := e'
    rw [List.map_cons, List.nodup_cons] at hpcs
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    | succ j =>
      have h' : hints[j]? = some e := by simpa using h
      have hm : e.1 ∈ hints.map (·.1) := List.mem_map.mpr ⟨e, List.mem_of_getElem? h', rfl⟩
      have hne : e.1 ≠ q := fun hee ↦ hpcs.1 (hee ▸ hm)
      have : (e.1 == q) = false := by simpa using hne
      rw [List.lookup_cons, this]
      exact ih hpcs.2 h'

/-- A `pc` no list has looks up nothing. -/
theorem lookup_eq_none {hints : List (Nat × List RHint)} {pc : Nat} (h : ∀ e ∈ hints, e.1 ≠ pc) :
    hints.lookup pc = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  simpa using Ne.symm (h p hp)

/-! ## The streams -/

/-- `find?` by name, its entries, is `lookup`. -/
theorem find?_map_snd (witness : List (String × List (List E))) (n : String) :
    (witness.find? (·.1 == n)).map (·.2) = witness.lookup n := by
  induction witness with
  | nil => rfl
  | cons w witness ih =>
    obtain ⟨q, es⟩ := w
    rw [List.find?_cons, List.lookup_cons]
    by_cases h : q = n
    · subst h; simp
    · have h1 : (q == n) = false := by simpa using h
      have h2 : (n == q) = false := by simpa using Ne.symm h
      simp only [h1, h2]
      exact ih

/-! ## The plan against the statement -/

/-- Concatenating each run's lists' hints is concatenating all. -/
private theorem flatten_map_flatMap {α β : Type} (g : α → List β) :
    ∀ L : List (List α), (L.map fun r ↦ r.flatMap g).flatten = L.flatten.flatMap g
  | [] => rfl
  | r :: L => by simp [flatten_map_flatMap g L]

/-- `mapM` in `Except` succeeds where its function does. -/
private theorem mapM_except_ok {ε α β : Type} {f : α → Except ε β} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ r, l.mapM f = .ok r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨r, hr⟩ := mapM_except_ok l fun a' ha' ↦ h a' (by simp [ha'])
    exact ⟨b :: r, by rw [List.mapM_cons, hb, hr]; rfl⟩

/-- **The statement tabulates a compiled program it encodes**: `Ctx.of` succeeds. -/
theorem ctxOf_ok (hg : GInj) {cp : Compiled} (hcp : cp.Good) {prog : LeanIsaProgram}
    (henc : cp.Encodes prog) (witness : List (String × List (List E))) :
    ∃ C, Exec.Ctx.of prog (cp.advice witness) = .ok C := by
  obtain ⟨ops, hops⟩ := mapM_except_ok (ε := Nat × Exec.Fault) (β := Exec.Op) (f := fun i : Fin (2 ^ prog.logSize) ↦
      (Exec.decode (prog.instructions i)).elim (throw (i.val, Exec.Fault.badInstruction)) pure)
    (List.finRange (2 ^ prog.logSize)) fun i _ ↦ by
      have hi : i.val < cp.prog.size := by rw [henc.size]; exact i.isLt
      obtain ⟨op', hd, -⟩ := decode_toIsa hg (hcp.fits _ (Array.getElem_mem hi))
      refine ⟨op', ?_⟩
      rw [show prog.instructions i = (cp.prog[i.val]'hi).toIsa from henc.ops i.val i.isLt, hd]
      rfl
  exact ⟨_, by unfold Exec.Ctx.of; simp only [bind, Except.bind, hops]; rfl⟩

/-- **`Plan::new` builds a plan of the statement's program**: on a good compiled program the
statement program encodes, with streams of distinct names, its plan and stream names are related
to the statement's tabulated program (`PlanRel`), its streams to the statement's before any pop
(`StreamRel`), its `main` frame the advice's. -/
theorem planNew_rel (hg : GInj) {cp : Compiled} (hcp : cp.Good) {prog : LeanIsaProgram}
    (henc : cp.Encodes prog) {witness : List (String × List (List E))}
    (hw : (witness.map (·.1)).Nodup) {C : Exec.Ctx}
    (hC : Exec.Ctx.of prog (cp.advice witness) = .ok C) :
    PlanRel (planNew cp witness).2 (planNew cp witness).1 C ∧
      StreamRel (planNew cp witness).2 C (planNew cp witness).1.streams ∅ ∧
      (planNew cp witness).1.mainFrame = (cp.advice witness).mainFrame := by
  have hsize : cp.prog.size = C.ops.size := henc.size.trans (Ctx.of_size hC).symm
  -- The statement's tables.
  have hCh := ProverAsm.Model.Hints.ctxOf_hints hC
  have hCs := ProverAsm.Model.Hints.ctxOf_streams hC
  have hpw : witness.Pairwise (fun a b ↦ a.1 ≠ b.1) := List.pairwise_map.mp hw
  -- The hint table.
  have hL := listStep_inv cp.prog.size cp.hints hcp.pcs hcp.pcLt
  unfold planNew
  generalize cp.hints.foldl listStep (List.replicate cp.prog.size 0, [], 0) = F at hL
  obtain ⟨atPc, lists, k⟩ := F
  obtain ⟨-, hlists, -, hsome, hnone⟩ := hL
  dsimp only at hlists hsome hnone ⊢
  -- The renumbering, over the runs' hints, which are all the hints in order.
  have hfirsts : lists.map (·.1) = cp.hints.map (·.2) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map, List.getElem?_map, hlists j]
    cases cp.hints[j]? <;> rfl
  have hruns : ((chunks lists).map fun run ↦ run.flatMap (·.1)).flatten =
      cp.hints.flatMap (·.2) := by
    rw [flatten_map_flatMap, flatten_chunks, List.flatMap_def, hfirsts, ← List.flatMap_def]
  have hR : RInv witness (cp.hints.flatMap (·.2))
      (((chunks lists).map fun run ↦ numberTask (run.flatMap (·.1))).foldl (renumberStep witness)
        ([], [], [], [], false)) := by
    have := renumber_inv witness ((chunks lists).map fun run ↦ run.flatMap (·.1))
      (by rw [hruns]; exact hcp.count)
    rw [hruns, List.map_map] at this
    exact this
  generalize ((chunks lists).map fun run ↦ numberTask (run.flatMap (·.1))).foldl
    (renumberStep witness) ([], [], [], [], false) = R at hR ⊢
  obtain ⟨snames, streams, pops, hintStreams, printing⟩ := R
  obtain ⟨rlen, rnames, rnodup, rstr⟩ := hR
  dsimp only at rlen rnames rnodup rstr ⊢
  refine ⟨⟨hsize, fun i hi ↦ ?_, fun pc hpc ↦ ?_, by simpa using rnodup⟩, fun sid n hn ↦ ?_, rfl⟩
  · -- the instructions: the statement decodes the Rust's encoding
    obtain ⟨hi', hd⟩ := Ctx.of_ops hC i (by rw [← hsize]; exact hi)
    rw [henc.ops i hi'] at hd
    obtain ⟨op', hd', hrel⟩ := decode_toIsa hg (hcp.fits _ (Array.getElem_mem hi))
    rw [hd'] at hd
    rw [Option.some.inj hd] at hrel
    exact hrel
  · -- the hints at `pc`: its list's hints, each with its stream's number, or none
    have hpc' : pc < 2 ^ prog.logSize := by rw [← henc.size]; exact hpc
    have hpairs : (cp.advice witness).hints.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
      apply List.pairwise_map.mp
      have := hcp.pcs
      simp only [Compiled.advice, List.map_map, Function.comp_def]
      exact this
    rw [hCh, ProverAsm.Model.Hints.hintTable_getElem? hpairs, ite_eq_left hpc', Option.getD_some]
    simp only [Compiled.advice]
    rw [lookup_advice]
    unfold Plan.hintsAt
    by_cases hex : ∃ (j : Nat) (e : Nat × List RHint), cp.hints[j]? = some e ∧ e.1 = pc
    · obtain ⟨j, e, hj, rfl⟩ := hex
      simp only [hsome j e hj, hlists j, hj, Option.map_some, lookup_of_getElem? hcp.pcs hj,
        Option.getD_some]
      have hle := firstOf_add_le cp.hints j e hj
      apply forall₂_zip_filterMap
      · simp only [List.length_take, List.length_drop, rlen]; omega
      · intro kk x sid hx hsid
        have hmem : e ∈ cp.hints := List.mem_of_getElem? hj
        refine ⟨hcp.noPrint e hmem x (List.mem_of_getElem? hx), fun n hn ↦ ?_⟩
        have hk : kk < e.2.length := lt_of_getElem?_eq_some hx
        have hH := getElem?_flatMap_firstOf cp.hints j e hj kk
        rw [ite_eq_left hk, hx] at hH
        have := rnames (firstOf cp.hints j + kk) n (by rw [hH]; simpa using hn)
        rw [List.getElem?_take_of_lt hk, List.getElem?_drop] at hsid
        rw [hsid] at this
        simpa using this
    · have hno : ∀ e ∈ cp.hints, e.1 ≠ pc := fun e he heq ↦ by
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
        exact hex ⟨j, e, hj, heq⟩
      simp only [hnone pc hpc hno, lookup_eq_none hno, Option.map_none, Option.getD_none]
      exact List.Forall₂.nil
  · -- the streams: each the witness's of its name, none popped
    rw [List.getElem?_toArray] at hn
    rw [List.getElem?_toArray, rstr.2 sid n hn, hCs]
    rw [show (cp.advice witness).streams = witness from rfl,
      ProverAsm.Model.Hints.streamTable_getElem? hpw n, Std.HashMap.getD_empty]
    unfold entriesOf
    rw [← find?_map_snd, Option.map_map]
    rfl

/-- **`execute_once` on the plan `Plan::new` builds computes `Exec.execute`**, on a good compiled
program of fewer than `2^30` instructions that the statement program encodes, with streams of
distinct names: `executeOnce_eq'`, its plan hypotheses discharged by `planNew_rel` and `ctxOf_ok`. -/
theorem executeOnce_planNew_eq {T : Type} [GPowTable T] [LawfulGPowTable T] (A : Arms T)
    {cp : Compiled} (hcp : cp.Good) {prog : LeanIsaProgram} (henc : cp.Encodes prog)
    (hlog : prog.logSize < 30) {pi : PublicInput} {witness : List (String × List (List E))}
    (hw : (witness.map (·.1)).Nodup) :
    Outcome (fun x e ↦ x.unconstrainedReads = #[] ∧ x.cycles = e.stepCount ∧
        x.mem.len = 2 ^ e.logMemorySize ∧ ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
      (fun x ↦ x.unconstrainedReads ≠ #[])
      (executeOnce T (planNew cp witness).1 witness (pi.word0, pi.word1))
      (Exec.execute prog pi (cp.advice witness)) := by
  obtain ⟨C, hC⟩ := ctxOf_ok gInj hcp henc witness
  obtain ⟨hP, hS, hmf⟩ := planNew_rel gInj hcp henc hw hC
  exact executeOnce_eq' gInj A hlog hC hP hS hmf hw

end

end ProverAsm.Model.Execute
