module

public import X86.Pilot.LeafBalanceModel
public import X86.Pilot.PushKit

/-!
# `leaf::Formula::add`, the model

`Formula::add(c, w, public, terms, constant)` (`crates/stable_prover/lean_vm_core/src/leaf.rs`) as `fA g`: the Rust's
`Formula::add` (`LeafBalanceModel.fAdd`) with `g_pow` a parameter, `fAdd` at `g = gPow` (`fA_gPow`); the binary's
`g_pow` reads its tables, so its contract states `fA` at the tables' function.

A term is 40 bytes: the kind word at 0 (0 `Col`, 1 `Prod`, 2 `Index`), `i` at 8, `j` at 16, the weight's low and high
words at 24 and 32. The binary writes `j` only for a `Prod` and `i` not for an `Index` (those words hold whatever its
stack held), so the decoder `entAt` reads a word only where the kind gives it a meaning (`KindsOk`: every kind below
3). `Grown` is what a caller sees of the terms' block across pushes, and composes (`Grown.trans`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LeafBalanceModel (Tm pushT mulBase fAdd fAddL)

@[expose] public section

/-! ## The Rust -/

mutual
/-- `Formula::add` with `g_pow` as `g`. -/
def fA (g : Nat → BitVec 64) (pub : Nat) (w : V) : Coord → List (Tm × V) × V → List (Tm × V) × V
  | .const v, (ts, c) => (ts, c ^^^ mulBase w v)
  | .col i, (ts, c) => (pushT (.col i.toNat) (mulBase w (g 0)) ts, c)
  | .gcol i k, (ts, c) => (pushT (.col i.toNat) (mulBase w (g k.toNat)) ts, c)
  | .prod i j k, (ts, c) => (pushT (.prod i.toNat j.toNat) (mulBase w (g k.toNat)) ts, c)
  | .index, (ts, c) => (pushT .index (mulBase w (g 0)) ts, c)
  | .pub s, (ts, c) => (pushT (.col (pub + s.toNat)) (mulBase w (g 0)) ts, c)
  | .sum cs, acc => fAL g pub w cs acc
def fAL (g : Nat → BitVec 64) (pub : Nat) (w : V) : List Coord → List (Tm × V) × V → List (Tm × V) × V
  | [], acc => acc
  | c :: cs, acc => fAL g pub w cs (fA g pub w c acc)
end

mutual
theorem fA_gPow (pub : Nat) (w : V) : ∀ (c : Coord) (acc : List (Tm × V) × V),
    fA LeafBalanceModel.gPow pub w c acc = fAdd pub w c acc
  | .const _, (_, _) => rfl
  | .col _, (_, _) => rfl
  | .gcol _ _, (_, _) => rfl
  | .prod _ _ _, (_, _) => rfl
  | .index, (_, _) => rfl
  | .pub _, (_, _) => rfl
  | .sum cs, acc => by rw [fA, fAdd]; exact fAL_gPow pub w cs acc
theorem fAL_gPow (pub : Nat) (w : V) : ∀ (cs : List Coord) (acc : List (Tm × V) × V),
    fAL LeafBalanceModel.gPow pub w cs acc = fAddL pub w cs acc
  | [], _ => rfl
  | c :: cs, acc => by rw [fAL, fAddL, fA_gPow pub w c acc]; exact fAL_gPow pub w cs _
end

theorem fAL_take (g : Nat → BitVec 64) (pub : Nat) (w : V) (acc : List (Tm × V) × V) :
    ∀ (cs : List Coord) (j : Nat) (h : j < cs.length),
      fAL g pub w (cs.take (j + 1)) acc = fA g pub w cs[j] (fAL g pub w (cs.take j) acc) := by
  intro cs
  induction cs generalizing acc with
  | nil => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | cons c cs ih =>
    intro j h
    cases j with
    | zero => simp [fAL]
    | succ j =>
      simp only [List.take_succ_cons, fAL, List.getElem_cons_succ]
      exact ih _ j (by simp at h; omega)

/-! ## Bounds on a tree -/

mutual
/-- How many terms the tree may push. -/
def cnt : Coord → Nat
  | .const _ => 0
  | .sum cs => cntL cs
  | _ => 1
def cntL : List Coord → Nat
  | [] => 0
  | c :: cs => cnt c + cntL cs
end

theorem cntL_take : ∀ (cs : List Coord) (j : Nat) (h : j < cs.length),
    cntL (cs.take (j + 1)) = cntL (cs.take j) + cnt cs[j]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: cs, 0, _ => by simp [cntL]
  | c :: cs, j + 1, h => by
    simp only [List.take_succ_cons, cntL, List.getElem_cons_succ]
    rw [cntL_take cs j (by simp at h; omega)]
    omega

theorem cntL_le : ∀ (cs : List Coord) (j : Nat), cntL (cs.take j) ≤ cntL cs
  | [], _ => by simp [cntL]
  | c :: cs, 0 => by simp [cntL]
  | c :: cs, j + 1 => by simp only [List.take_succ_cons, cntL]; have := cntL_le cs j; omega

/-- `public + s` does not wrap for any `Public(s)` in the tree. -/
inductive PubOk (pub : Nat) : Coord → Prop
  | const (v : BitVec 64) : PubOk pub (.const v)
  | col (i : BitVec 64) : PubOk pub (.col i)
  | gcol (i k : BitVec 64) : PubOk pub (.gcol i k)
  | prod (i j k : BitVec 64) : PubOk pub (.prod i j k)
  | index : PubOk pub .index
  | pub {s : BitVec 64} : pub + s.toNat < 2 ^ 64 → PubOk pub (.pub s)
  | sum {cs : List Coord} : (∀ i (h : i < cs.length), PubOk pub cs[i]) → PubOk pub (.sum cs)

/-! ## Terms in memory -/

/-- A term from its words. -/
def tmOf (k i j : BitVec 64) : Tm := if k = 0 then .col i.toNat else if k = 1 then .prod i.toNat j.toNat else .index

/-- The term at `e`. -/
def entAt (d : DataMem) (e : BitVec 64) : Tm × V :=
  (tmOf (word d e) (word d (e + 8#64)) (word d (e + 16#64)), pair (word d (e + 32#64)) (word d (e + 24#64)))

/-- Term `t`'s address. -/
def eA (p : BitVec 64) (t : Nat) : BitVec 64 := p + BitVec.ofNat 64 (40 * t)

/-- The `n` terms at `p`. -/
def ents (d : DataMem) (p : BitVec 64) (n : Nat) : List (Tm × V) := (List.range n).map fun t => entAt d (eA p t)

/-- Every kind below 3. -/
def KindsOk (d : DataMem) (p : BitVec 64) (n : Nat) : Prop := ∀ t < n, (word d (eA p t)).toNat < 3

theorem ents_length (d : DataMem) (p : BitVec 64) (n : Nat) : (ents d p n).length = n := by simp [ents]

theorem ents_succ (d : DataMem) (p : BitVec 64) (n : Nat) : ents d p (n + 1) = ents d p n ++ [entAt d (eA p n)] := by
  simp [ents, List.range_succ]

/-- **Terms kept** by a change outside their bytes. -/
theorem ents_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ t < n, ∀ o, o + 8 ≤ 40 →
      word d' (eA p t + BitVec.ofNat 64 o) = word d (eA p t + BitVec.ofNat 64 o)) :
    ents d' p n = ents d p n := by
  unfold ents
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.mp ht
  have w0 := h t ht 0 (by decide)
  rw [BitVec.add_zero] at w0
  unfold entAt
  rw [w0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
    h t ht 8 (by decide), h t ht 16 (by decide), h t ht 24 (by decide), h t ht 32 (by decide)]

theorem pair_xor (a b c d : BitVec 64) : pair a b ^^^ pair c d = pair (a ^^^ c) (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  split <;> rfl

theorem lo_pair' (a b : BitVec 64) : FieldPowers.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hi_pair' (a b : BitVec 64) : FieldPowers.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

/-! ## The block across pushes -/

section
variable [AllocModel]

/-- The terms' block moved from `(p0, n0)` to `(p, n)`: the new block's bytes outside the old were not data memory, the
old block left the registry if it moved, every other entry kept or gone. -/
def Grown (d d' : DataMem) (p0 : BitVec 64) (n0 : Nat) (p : BitVec 64) (n : Nat) : Prop :=
  (∀ i < n, ¬InRange p0 n0 (p + BitVec.ofNat 64 i) → d.get? (p + BitVec.ofNat 64 i) = none) ∧
    (n0 ≠ 0 → p0 ≠ p → live d' p0 = none) ∧
    (∀ q, (n ≠ 0 → q ≠ p) → (n0 ≠ 0 → q ≠ p0) → live d' q = live d q ∨ live d' q = none)

theorem Grown.of_realloc {d d' : DataMem} {p0 p : BitVec 64} {n0 n : Nat} (h : Realloc d d' p0 n0 p n) (hn : n ≠ 0) :
    Grown d d' p0 n0 p n :=
  ⟨h.1, h.2.1, fun q hq hq0 => .inl (h.2.2 q hq0 (hq hn))⟩

theorem Grown.refl {d d' : DataMem} {p : BitVec 64} {n : Nat} (hn : NoWrap p n) (hl : ∀ q, live d' q = live d q) :
    Grown d d' p n p n := by
  refine ⟨fun i hi h => absurd ?_ h, fun _ h => absurd rfl h, fun q _ _ => .inl (hl q)⟩
  unfold NoWrap at hn
  rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Composition**: the first move's old block the second's only loss of data memory. -/
theorem Grown.trans {d d1 d2 : DataMem} {p0 p1 p2 : BitVec 64} {n0 n1 n2 : Nat} (h1 : Grown d d1 p0 n0 p1 n1)
    (h2 : Grown d1 d2 p1 n1 p2 n2) (hk : KeptOut d d1 (InRange p0 n0)) (hn : n0 ≠ 0 → n1 ≠ 0)
    (hn' : n1 ≠ 0 → n2 ≠ 0) : Grown d d2 p0 n0 p2 n2 := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨fun i hi h0 => ?_, fun h0 hp => ?_, fun q hq hq0 => ?_⟩
  · by_cases h1r : InRange p1 n1 (p2 + BitVec.ofNat 64 i)
    · have e : p2 + BitVec.ofNat 64 i = p1 + BitVec.ofNat 64 (p2 + BitVec.ofNat 64 i - p1).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p1, BitVec.sub_add_cancel]
      have hl : (p2 + BitVec.ofNat 64 i - p1).toNat < n1 := h1r
      rw [e] at h0 ⊢
      exact a1 _ hl h0
    · have e := a2 i hi h1r
      cases hd : d.get? (p2 + BitVec.ofNat 64 i) with
      | none => rfl
      | some _ =>
        have := hk _ h0 (by rw [hd]; rfl)
        rw [e] at this
        exact absurd this (by decide)
  · by_cases e : p0 = p1
    · subst e; exact b2 (hn h0) hp
    · rcases c2 p0 (fun _ => hp) (fun _ => e) with h | h
      · rw [h]; exact b1 h0 e
      · exact h
  · by_cases e : n1 ≠ 0 ∧ q = p1
    · obtain ⟨h1n, rfl⟩ := e
      by_cases e2 : q = p2
      · exact absurd e2 (hq (hn' h1n))
      · exact .inr (b2 h1n e2)
    · have hq1 : n1 ≠ 0 → q ≠ p1 := fun h hq => e ⟨h, hq⟩
      rcases c2 q hq hq1 with h | h
      · rcases c1 q hq1 hq0 with h' | h'
        · exact .inl (h.trans h')
        · exact .inr (h.trans h')
      · exact .inr h

end

end

end X86.Pilot.FmAdd
