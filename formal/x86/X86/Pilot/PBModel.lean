module

public import X86.Pilot.CovFacts

/-!
# `coverage::Region::plan`, as the Rust computes it

`Region::plan(scheme, raw, children, None)` (`crates/aggregation/src/coverage.rs`; the binary's only call passes no
`declare`, so the link-time optimizer dropped it): `raw_order = sorted_firsts(raw)`; `all` the raw claims in that
order, then each child's claims of the scheme; `slots = vec![usize::MAX; all.len()]`; for each index `i` of
`sorted_firsts(all)`, `slots[i] = signers.len()` and `all[i]` pushed on `signers`; then for each slot still
`usize::MAX`, in order, `signers.len() + dups.len()` and `all[i]` pushed on `dups`. Claims are their 64 bytes
(`[[u8; 32]; 2]`), compared as `CovModel.sortedFirsts` compares them. The loops are stated as they run (`slotsF`,
`dupsL`: the state after a number of turns).
-/

namespace X86.Pilot.PBModel

open X86.Pilot.CovModel

@[expose] public section

/-- `usize::MAX`. -/
def umax : Nat := 2 ^ 64 - 1

/-- Claim `i`, empty past the end. -/
def cl (cs : List (List UInt8)) (i : Nat) : List UInt8 := cs.getD i []

/-- `sorted_firsts(cs)`. -/
def firsts (cs : List (List UInt8)) : List Nat := sortedFirsts (cl cs) cs.length

/-- `all`: the raw claims in `raw_order`'s order, then the children's. -/
def allOf (raw : List (List UInt8)) (children : List (List (List UInt8))) : List (List UInt8) :=
  (firsts raw).map (cl raw) ++ children.flatten

/-- The slots after `k` turns of the loop over `sorted_firsts(all)`. -/
def slotsF (F : List Nat) (s0 : List Nat) : Nat → List Nat
  | 0 => s0
  | k + 1 => (slotsF F s0 k).set (F.getD k 0) k

/-- The slots and the duplicates' indices after `i` turns of the loop over the slots, the signers' count `base`. -/
def dupsL (base : Nat) (s0 : List Nat) : Nat → List Nat × List Nat
  | 0 => (s0, [])
  | i + 1 =>
    if (dupsL base s0 i).1.getD i 0 = umax then
      ((dupsL base s0 i).1.set i (base + (dupsL base s0 i).2.length), (dupsL base s0 i).2 ++ [i])
    else dupsL base s0 i

/-- A scheme's region (`Region`). -/
structure Region where
  signers : List (List UInt8)
  dups : List (List UInt8)
  rawOrder : List Nat
  slots : List Nat

/-- The slots after the first loop. -/
def slots1 (all : List (List UInt8)) : List Nat :=
  slotsF (firsts all) (List.replicate all.length umax) (firsts all).length

/-- **`Region::plan(scheme, raw, children, None)`**, `children` each child's claims of the scheme. -/
def plan (raw : List (List UInt8)) (children : List (List (List UInt8))) : Region :=
  let all := allOf raw children
  ⟨(firsts all).map (cl all), ((dupsL (firsts all).length (slots1 all) all.length).2).map (cl all), firsts raw,
    (dupsL (firsts all).length (slots1 all) all.length).1⟩

/-! ## Facts the binary's checks use -/

theorem dedupFrom_sub (eq : Nat → Nat → Bool) : ∀ (last : Nat) (l : List Nat), (dedupFrom eq last l).Sublist l
  | _, [] => List.Sublist.slnil
  | last, b :: t => by
    unfold dedupFrom
    split
    · exact (dedupFrom_sub eq last t).cons b
    · exact (dedupFrom_sub eq b t).cons_cons b

theorem dedup_sub (eq : Nat → Nat → Bool) : ∀ l : List Nat, (dedup eq l).Sublist l
  | [] => List.Sublist.slnil
  | a :: t => (dedupFrom_sub eq a t).cons_cons a

/-- `sorted_firsts`' indices are claims'. -/
theorem firsts_lt (cs : List (List UInt8)) {x : Nat} (h : x ∈ firsts cs) : x < cs.length :=
  orderByKey_lt _ _ ((dedup_sub _ _).subset h)

theorem firsts_length (cs : List (List UInt8)) : (firsts cs).length ≤ cs.length := by
  have := (dedup_sub (fun a b => cl cs a == cl cs b) (orderByKey (fun a b => lexLe (cl cs a) (cl cs b))
    cs.length)).length_le
  rw [orderByKey_length] at this
  exact this

theorem firsts_getD_lt (cs : List (List UInt8)) {k : Nat} (hk : k < (firsts cs).length) :
    (firsts cs).getD k 0 < cs.length := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact firsts_lt cs (List.getElem_mem hk)

theorem slotsF_length (F s0 : List Nat) : ∀ k, (slotsF F s0 k).length = s0.length
  | 0 => rfl
  | k + 1 => by rw [slotsF, List.length_set, slotsF_length F s0 k]

theorem getD_set_self {l : List Nat} {i a : Nat} (h : i < l.length) : (l.set i a).getD i 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem getD_set_ne {l : List Nat} {i j a : Nat} (h : j ≠ i) : (l.set j a).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

/-- Every slot is `usize::MAX` or below the turns run. -/
theorem slotsF_val (F : List Nat) (n : Nat) : ∀ k, ∀ i < n, (slotsF F (List.replicate n umax) k).getD i 0 = umax ∨
    (slotsF F (List.replicate n umax) k).getD i 0 < k
  | 0, i, hi => .inl (by rw [slotsF, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hi])
  | k + 1, i, hi => by
    have hl : i < (slotsF F (List.replicate n umax) k).length := by
      rw [slotsF_length, List.length_replicate]; exact hi
    rw [show slotsF F (List.replicate n umax) (k + 1) = (slotsF F (List.replicate n umax) k).set (F.getD k 0) k
      from rfl]
    by_cases h : F.getD k 0 = i
    · rw [h, getD_set_self hl]; exact .inr (Nat.lt_succ_self k)
    · rw [getD_set_ne h]
      rcases slotsF_val F n k i hi with h1 | h1
      · exact .inl h1
      · exact .inr (by omega)

theorem dupsL_length (base : Nat) (s0 : List Nat) : ∀ i, (dupsL base s0 i).1.length = s0.length
  | 0 => rfl
  | i + 1 => by
    unfold dupsL
    split
    · rw [List.length_set, dupsL_length base s0 i]
    · exact dupsL_length base s0 i

theorem dupsL_count (base : Nat) (s0 : List Nat) : ∀ i, (dupsL base s0 i).2.length ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by
    unfold dupsL
    split
    · rw [List.length_append, List.length_singleton]; have := dupsL_count base s0 i; omega
    · have := dupsL_count base s0 i; omega

/-- A turn: the slot `i` tested, set and the index pushed when it is `usize::MAX`. -/
theorem dupsL_succ (base : Nat) (s0 : List Nat) (i : Nat) :
    dupsL base s0 (i + 1) = if (dupsL base s0 i).1.getD i 0 = umax then
      ((dupsL base s0 i).1.set i (base + (dupsL base s0 i).2.length), (dupsL base s0 i).2 ++ [i])
    else dupsL base s0 i := rfl

/-- Seven claims, two repeats: the signers in order, the repeats' slots after them. -/
example : (plan [[3], [1], [4], [1]] [[[5], [9]], [[1]]]).slots = [0, 1, 2, 3, 4, 5] := by decide +kernel

end

end X86.Pilot.PBModel
