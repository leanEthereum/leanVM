module

public import LeanVM.FvEntry.Input
public import Kraken.ToBytes

/-!
# `fv_entry`'s `Reader`: the Rust's steps are `formal/`'s

A Rust-shaped, word-level model of `Reader` (`crates/fv_entry/src/lib.rs`), the reader `decode` reads the input with:
`take` is `split_at_checked` (`takeW`), `len` a little-endian `u32` (`lenW`), `items::<N>` a count and `count * N`
bytes at once cut into chunks (`itemsW`), a loop `for _ in 0..n` pushing what a step reads (`loopW`), `scalar` the
`u128` of 16 bytes split into its words (`scalarW`). Words are `BitVec 64`, numbers of bytes `Nat.ofBytes` (Kraken's).

Each step is `formal/`'s (`LeanVM.FvEntry.Input`): `takeW` is `take`, `lenW` is `readU32`, a counted run of
fixed-size reads is `itemsW` (`readCounted_items`), a counted loop of any read is `loopW` over a related step, with a
filter for a check `formal/` makes inside the step (`readMany_loop`, `readMany_loop_map`).
-/

@[expose] public section

namespace X86Bridge.Decode

open LeanVM.Parameters LeanVM.FvEntry
open LeanVM.Protocol.Verifier (laneOfBytes kOfBytes eOfBytes)

/-! ## The model -/

/-- A step of `Reader`: the value and the bytes left, or `None`. -/
abbrev RdW (α : Type) : Type := StateT (List UInt8) Option α

/-- `take(n)`: `split_at_checked`. -/
def takeW (n : ℕ) : RdW (List UInt8) := fun r ↦ if n ≤ r.length then some (r.take n, r.drop n) else none

/-- `len()`: a little-endian `u32`. -/
def lenW : RdW ℕ := do return Nat.ofBytes (← takeW 4)

/-- `bytes()`: a length, then that many bytes. -/
def bytesW : RdW (List UInt8) := do takeW (← lenW)

/-- `word()`: a little-endian `u64`. -/
def wordW : RdW (BitVec 64) := do return BitVec.ofNat 64 (Nat.ofBytes (← takeW 8))

/-- `as_chunks::<N>().0` of `n * N` bytes: `n` chunks of `N` bytes. -/
def chunksW (N : ℕ) : ℕ → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, bs => bs.take N :: chunksW N n (bs.drop N)

/-- `items::<N>()`: a count `n`, then `n * N` bytes at once as `n` chunks (`checked_mul` cannot overflow: `n < 2^32`
and `N ≤ 32`). -/
def itemsW (N : ℕ) : RdW (List (List UInt8)) := do
  let n ← lenW
  return chunksW N n (← takeW (n * N))

/-- `for _ in 0..n { v.push(f()?) }` on a vector holding `acc`. -/
def loopW {α : Type} (f : RdW α) : ℕ → List α → RdW (List α)
  | 0, acc => pure acc
  | n + 1, acc => do loopW f n (acc ++ [← f])

/-- `scalar`: the `u128` of 16 little-endian bytes, its low word, then its high word. -/
def scalarW (b : List UInt8) : BitVec 64 × BitVec 64 :=
  (BitVec.ofNat 64 (Nat.ofBytes b), BitVec.ofNat 64 (Nat.ofBytes b >>> 64))

/-- A word as `formal/`'s `K`. -/
def toK (w : BitVec 64) : K := K.ofLane (UInt64.ofBitVec w)

/-- Two words, the low one first, as `formal/`'s `E`. -/
def toE (x : BitVec 64 × BitVec 64) : E := E.ofLimbs (toK x.1) (toK x.2)

/-! ## Numbers of bytes -/

theorem leNat_eq (bs : List UInt8) : leNat bs = Nat.ofBytes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show b.toNat + 256 * leNat bs = Nat.ofBytes bs * 256 + b.toNat
    rw [ih]
    omega

theorem ofBytes_append (l₁ l₂ : List UInt8) :
    Nat.ofBytes (l₁ ++ l₂) = Nat.ofBytes l₁ + 256 ^ l₁.length * Nat.ofBytes l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofBytes]
  | cons b l ih =>
    show Nat.ofBytes (l ++ l₂) * 256 + b.toNat =
      Nat.ofBytes l * 256 + b.toNat + 256 ^ (l.length + 1) * Nat.ofBytes l₂
    rw [ih, Nat.pow_succ]
    ring

theorem ofBytes_lt (l : List UInt8) : Nat.ofBytes l < 256 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofBytes]
  | cons b l ih =>
    show Nat.ofBytes l * 256 + b.toNat < 256 ^ (l.length + 1)
    have h1 := Nat.mul_le_mul_right 256 ih
    have h2 := b.toNat_lt
    rw [Nat.pow_succ]
    omega

theorem getD_succ (b : List UInt8) (i : ℕ) : b.getD (i + 1) 0 = b.tail.getD i 0 := by
  cases b <;> simp

/-- `laneOfBytes` reads the first eight bytes. -/
theorem foldr_range_getD : ∀ (k : ℕ) (b : List UInt8),
    (List.range k).foldr (fun i acc ↦ (b.getD i 0).toNat + 256 * acc) 0 = Nat.ofBytes (b.take k)
  | 0, b => by simp [Nat.ofBytes]
  | k + 1, b => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    simp only [getD_succ]
    rw [foldr_range_getD k b.tail]
    cases b with
    | nil => simp [Nat.ofBytes]
    | cons c t =>
      show c.toNat + 256 * Nat.ofBytes (t.take k) = Nat.ofBytes (t.take k) * 256 + c.toNat
      omega

theorem laneOfBytes_eq (b : List UInt8) : laneOfBytes b = UInt64.ofNat (Nat.ofBytes (b.take 8)) := by
  unfold laneOfBytes
  rw [foldr_range_getD]

/-- **A word of eight bytes** is `formal/`'s. -/
theorem kOfBytes_eq (b : List UInt8) (hb : b.length = 8) : kOfBytes b = toK (BitVec.ofNat 64 (Nat.ofBytes b)) := by
  unfold kOfBytes toK
  rw [laneOfBytes_eq, List.take_of_length_le (by omega)]
  rfl

/-- **A scalar of sixteen bytes** is `formal/`'s. -/
theorem eOfBytes_eq (b : List UInt8) (hb : b.length = 16) : eOfBytes b = toE (scalarW b) := by
  have h1 : (b.take 8).length = 8 := by simp [hb]
  have h2 : (b.drop 8).length = 8 := by simp [hb]
  have hx : Nat.ofBytes b = Nat.ofBytes (b.take 8) + 18446744073709551616 * Nat.ofBytes (b.drop 8) := by
    conv_lhs => rw [← List.take_append_drop 8 b]
    rw [ofBytes_append, h1]
    rfl
  have hlo : Nat.ofBytes (b.take 8) < 18446744073709551616 := by
    have := ofBytes_lt (b.take 8)
    rw [h1] at this
    exact this
  unfold eOfBytes kOfBytes toE toK scalarW
  rw [laneOfBytes_eq, laneOfBytes_eq, List.take_of_length_le (l := b.drop 8) (by omega)]
  have e1 : UInt64.ofNat (Nat.ofBytes (b.take 8)) = UInt64.ofBitVec (BitVec.ofNat 64 (Nat.ofBytes b)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofBitVec, BitVec.toNat_ofNat, hx]
    omega
  have e2 : UInt64.ofNat (Nat.ofBytes (b.drop 8)) =
      UInt64.ofBitVec (BitVec.ofNat 64 (Nat.ofBytes b >>> 64)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofBitVec, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hx]
    omega
  rw [e1, e2]

/-! ## The steps -/

theorem takeW_eq (n : ℕ) : takeW n = take n := by
  funext r
  unfold takeW take
  by_cases h : n ≤ r.length
  · simp [h]
  · have : (r.take n).length ≠ n := by simp; omega
    simp [h]

theorem lenW_eq : lenW = readU32 := by
  unfold lenW readU32
  simp only [takeW_eq, leNat_eq]

theorem take_run (n : ℕ) (r : List UInt8) :
    (take n).run r = if n ≤ r.length then some (r.take n, r.drop n) else none := by
  rw [← takeW_eq]
  rfl

/-- A loop's vector keeps what it held. -/
theorem loopW_prefix {α : Type} (f : RdW α) :
    ∀ (n : ℕ) (acc : List α) (r : List UInt8) (cs : List α) (r' : List UInt8),
      (loopW f n acc).run r = some (cs, r') → ∃ t, cs = acc ++ t
  | 0, acc, r, cs, r', h => by
    simp only [loopW, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [← h.1, List.append_nil]⟩
  | n + 1, acc, r, cs, r', h => by
    simp only [loopW, StateT.run_bind, Option.bind_eq_bind] at h
    cases hf : f.run r with
    | none => rw [hf] at h; simp at h
    | some p =>
      rw [hf, Option.bind_some] at h
      obtain ⟨t, ht⟩ := loopW_prefix f n (acc ++ [p.1]) p.2 cs r' h
      exact ⟨p.1 :: t, by rw [ht]; simp⟩

/-- **A loop of steps related to `formal/`'s**, each kept by `formal/` only where `ok` holds: `formal/`'s loop
(`readMany`, the values reversed) is the model's, failing unless all are `ok`. -/
theorem readMany_loop {α β : Type} (fF : Read β) (fW : RdW α) (toX : α → β) (ok : α → Bool)
    (hrel : ∀ r, fF.run r = (fW.run r).bind fun p ↦ if ok p.1 then some (toX p.1, p.2) else none) :
    ∀ (n : ℕ) (acc : List α) (r : List UInt8), acc.all ok = true →
      (LeanVM.FvEntry.readMany fF n (acc.map toX).reverse).run r =
        ((loopW fW n acc).run r).bind fun p ↦ if p.1.all ok then some (p.1.map toX, p.2) else none
  | 0, acc, r, hacc => by
    simp [LeanVM.FvEntry.readMany, loopW]
    exact List.all_eq_true.mp hacc
  | n + 1, acc, r, hacc => by
    simp only [LeanVM.FvEntry.readMany, loopW, StateT.run_bind, Option.bind_eq_bind, hrel]
    cases hf : fW.run r with
    | none => simp
    | some p =>
      simp only [Option.bind_some]
      by_cases hc : ok p.1 = true
      · rw [ite_eq_left hc, Option.bind_some]
        have := readMany_loop fF fW toX ok hrel n (acc ++ [p.1]) p.2 (by simp [hacc, hc])
        rw [List.map_append, List.reverse_append] at this
        simpa using this
      · rw [ite_eq_right hc, Option.bind_none]
        cases hl : (loopW fW n (acc ++ [p.1])).run p.2 with
        | none => simp
        | some q =>
          obtain ⟨t, ht⟩ := loopW_prefix fW n _ _ _ _ hl
          have hq : q.1.all ok = false := by
            rw [ht]
            simp only [List.all_append, List.all_cons, List.all_nil]
            simp [hc]
          simp only [Option.bind_some, hq, Bool.false_eq_true, ↓reduceIte]

/-- **A loop of steps related to `formal/`'s**, every value kept. -/
theorem readMany_loop_map {α β : Type} (fF : Read β) (fW : RdW α) (toX : α → β)
    (hrel : ∀ r, fF.run r = (fW.run r).map fun p ↦ (toX p.1, p.2)) :
    ∀ (n : ℕ) (acc : List α) (r : List UInt8),
      (LeanVM.FvEntry.readMany fF n (acc.map toX).reverse).run r =
        ((loopW fW n acc).run r).map fun p ↦ (p.1.map toX, p.2)
  | 0, acc, r => by
    simp [LeanVM.FvEntry.readMany, loopW]
  | n + 1, acc, r => by
    simp only [LeanVM.FvEntry.readMany, loopW, StateT.run_bind, Option.bind_eq_bind, hrel]
    cases hf : fW.run r with
    | none => simp
    | some p =>
      simp only [Option.map_some, Option.bind_some]
      have := readMany_loop_map fF fW toX hrel n (acc ++ [p.1]) p.2
      rw [List.map_append, List.reverse_append] at this
      simpa using this

/-- **A counted loop** is the model's. -/
theorem readCounted_loop_map {α β : Type} (fF : Read β) (fW : RdW α) (toX : α → β)
    (hrel : ∀ r, fF.run r = (fW.run r).map fun p ↦ (toX p.1, p.2)) (r : List UInt8) :
    (readCounted fF).run r = ((do loopW fW (← lenW) [] : RdW (List α)).run r).map fun p ↦ (p.1.map toX, p.2) := by
  simp only [readCounted, lenW_eq, StateT.run_bind, Option.bind_eq_bind]
  cases (readU32.run r) with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    exact readMany_loop_map fF fW toX hrel p.1 [] p.2

/-- `n` reads of `N` bytes each, `g` of each. -/
theorem readMany_take {β : Type} (N : ℕ) (g : List UInt8 → β) (f : Read β)
    (hf : ∀ r, f.run r = ((take N).run r).map fun p ↦ (g p.1, p.2)) :
    ∀ (n : ℕ) (acc : List β) (r : List UInt8),
      (LeanVM.FvEntry.readMany f n acc).run r =
        if n * N ≤ r.length then some (acc.reverse ++ (chunksW N n (r.take (n * N))).map g, r.drop (n * N))
        else none
  | 0, acc, r => by simp [LeanVM.FvEntry.readMany, chunksW]
  | n + 1, acc, r => by
    simp only [LeanVM.FvEntry.readMany, StateT.run_bind, Option.bind_eq_bind, hf, take_run]
    by_cases h : N ≤ r.length
    · rw [ite_eq_left h, Option.map_some, Option.bind_some, readMany_take N g f hf n]
      simp only [List.length_drop, Nat.succ_mul]
      by_cases h2 : n * N ≤ r.length - N
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        simp only [chunksW, List.take_take, List.drop_take, List.drop_drop, List.reverse_cons, List.map_cons,
          List.append_assoc, List.singleton_append, Nat.min_eq_left (Nat.le_add_left N (n * N)),
          Nat.add_sub_cancel]
        rw [Nat.add_comm N (n * N)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · rw [ite_eq_right h, Option.map_none, Option.bind_none, ite_eq_right]
      rw [Nat.succ_mul]
      omega

/-- Each of `n` chunks of `n * N` bytes holds `N`. -/
theorem chunksW_length (N : ℕ) :
    ∀ (n : ℕ) (bs : List UInt8), bs.length = n * N → ∀ c ∈ chunksW N n bs, c.length = N
  | 0, _, _, c, hc => by simp [chunksW] at hc
  | n + 1, bs, hb, c, hc => by
    simp only [chunksW, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [hb, Nat.succ_mul]
    · exact chunksW_length N n (bs.drop N) (by simp [hb, Nat.succ_mul]) c hc

/-- **A counted run of `N`-byte reads** is `items::<N>()`, `g'` of each item, `g'` agreeing with `formal/`'s `g` on
`N` bytes. -/
theorem readCounted_items {β : Type} (N : ℕ) (g g' : List UInt8 → β) (f : Read β)
    (hf : ∀ r, f.run r = ((take N).run r).map fun p ↦ (g p.1, p.2)) (hg : ∀ b, b.length = N → g b = g' b)
    (r : List UInt8) :
    (readCounted f).run r = ((itemsW N).run r).map fun p ↦ (p.1.map g', p.2) := by
  simp only [readCounted, itemsW, lenW_eq, takeW_eq, StateT.run_bind, Option.bind_eq_bind, StateT.run_pure]
  cases (readU32.run r) with
  | none => rfl
  | some p =>
    simp only [Option.bind_some, readMany_take N g f hf, take_run]
    by_cases h : p.1 * N ≤ p.2.length
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [List.reverse_nil, List.nil_append, Option.bind_some, Option.pure_def, Option.map_some]
      congr 2
      apply List.map_congr_left
      intro c hc
      exact hg c (chunksW_length N p.1 _ (by simp [h]) c hc)
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

end X86Bridge.Decode

end
