/-
  LeanVM.Wire.Stream

  The stream's encoding (`streamBytes`, `readStream`, `LeanVM.Wire.Encoding`): its reader reads
  back what its writer wrote, and accepts nothing but the writer's bytes of what it returns.
-/

module

public import LeanVM.Wire.ReadWrite
import LeanVM.Parameters.Field

/-!
# The stream's encoding

The stream travels in chunks of `wireStreamChunk` elements, each a flag byte then its elements: one
in `K` as its low word in unsigned LEB128, any other as its two words. `readStream` reads back
`streamBytes` (`readStream_streamBytes`), and what it accepts is `streamBytes` of what it returns
(`readStream_eq_some`): the one encoding of a stream. The same holds of each layer below it, a LEB128
word (`readLeb128_leb128Bytes`, `readLeb128_eq_some`), an element (`readStreamElement_bytes`,
`readStreamElement_eq_some`) and a chunk (`readChunkElements_bytes`, `readChunkElements_eq_some`).
-/

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Prover

public section

/-! ## LEB128 -/

private theorem guard_of {p : Prop} [Decidable p] (hp : p) : (guard p : Option Unit) = some () := by
  simp [guard, hp]

private theorem toNat_ofNat_small {v : ℕ} (h : v < 256) : (UInt8.ofNat v).toNat = v := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq h (by norm_num))

theorem leb128Bytes_of_lt {v : ℕ} (h : v < 128) : leb128Bytes v = [UInt8.ofNat v] := by
  rw [leb128Bytes]
  simp [h]

theorem leb128Bytes_of_not_lt {v : ℕ} (h : ¬ v < 128) :
    leb128Bytes v = UInt8.ofNat (v % 128 + 128) :: leb128Bytes (v / 128) := by
  rw [leb128Bytes]
  simp [h]

/-- The number `leb128Bytes v` spells is `v`. -/
theorem leb128Value_leb128Bytes (v : ℕ) : leb128Value (leb128Bytes v) = v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h : v < 128
    · rw [leb128Bytes_of_lt h]
      simp only [leb128Value, toNat_ofNat_small (show v < 256 by omega)]
      omega
    · rw [leb128Bytes_of_not_lt h]
      simp only [leb128Value, toNat_ofNat_small (show v % 128 + 128 < 256 by omega),
        ih (v / 128) (by omega)]
      omega

/-- The LEB128 bytes of a number below `128 ^ (fuel + 1)` are taken whole, through their last byte. -/
theorem takeLeb128_leb128Bytes (rest : Bytes) :
    ∀ (fuel v : ℕ), v < 128 ^ (fuel + 1) →
      takeLeb128 (fuel + 1) (leb128Bytes v ++ rest) = some (leb128Bytes v, rest)
  | 0, v, hv => by
    have h : v < 128 := by simpa using hv
    rw [leb128Bytes_of_lt h]
    simp [takeLeb128, toNat_ofNat_small (show v < 256 by omega), h]
  | fuel + 1, v, hv => by
    by_cases h : v < 128
    · rw [leb128Bytes_of_lt h]
      simp [takeLeb128, toNat_ofNat_small (show v < 256 by omega), h]
    · have hnext : v / 128 < 128 ^ (fuel + 1) := by
        rw [pow_succ] at hv; omega
      rw [leb128Bytes_of_not_lt h, List.cons_append]
      simp only [takeLeb128, toNat_ofNat_small (show v % 128 + 128 < 256 by omega),
        show ¬ v % 128 + 128 < 128 by omega, ite_false,
        takeLeb128_leb128Bytes rest fuel (v / 128) hnext, Option.map_some]

/-- What `takeLeb128` takes is a prefix of its input. -/
theorem takeLeb128_eq_some :
    ∀ {fuel : ℕ} {input bytes rest : Bytes},
      takeLeb128 fuel input = some (bytes, rest) → input = bytes ++ rest
  | 0, _, _, _, h => by simp [takeLeb128] at h
  | _ + 1, [], _, _, h => by simp [takeLeb128] at h
  | fuel + 1, byte :: input, bytes, rest, h => by
    simp only [takeLeb128] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨bytes', rest'⟩, htake, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [takeLeb128_eq_some htake]
      rfl

/-- **`readLeb128` reads back a `u64`'s LEB128 bytes.** -/
theorem readLeb128_leb128Bytes {v : ℕ} (hv : v < 2 ^ 64) (rest : Bytes) :
    readLeb128 (leb128Bytes v ++ rest) = some (v, rest) := by
  have htake := takeLeb128_leb128Bytes rest 9 v (by
    calc v < 2 ^ 64 := hv
      _ ≤ 128 ^ (9 + 1) := by norm_num)
  simp only [readLeb128, htake, Option.bind_eq_bind, Option.bind_some, leb128Value_leb128Bytes]
  rw [guard_of (p := v < 2 ^ 64 ∧ True) ⟨hv, trivial⟩]
  rfl

/-- **What `readLeb128` accepts is the LEB128 bytes of a `u64`**: the one encoding of a word. -/
theorem readLeb128_eq_some {input rest : Bytes} {v : ℕ} (h : readLeb128 input = some (v, rest)) :
    v < 2 ^ 64 ∧ input = leb128Bytes v ++ rest := by
  unfold readLeb128 at h
  cases htake : takeLeb128 10 input with
  | none => simp [htake] at h
  | some p =>
    obtain ⟨bytes, rest'⟩ := p
    simp only [htake, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨u, hg, hu⟩ := Option.bind_eq_some_iff.mp h
    have hc : leb128Value bytes < 2 ^ 64 ∧ leb128Bytes (leb128Value bytes) = bytes := by
      simpa [Option.guard_eq_some'] using hg
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact ⟨hc.1, by rw [takeLeb128_eq_some htake, hc.2]⟩

/-! ## One element -/

private theorem toNat_lane_lt (a : K) : a.lane.toNat < 2 ^ 64 := a.lane.toNat_lt

private theorem ofLane_ofNat_toNat (a : K) : K.ofLane (UInt64.ofNat a.lane.toNat) = a := by
  rw [UInt64.ofNat_toNat]; rfl

private theorem toBytes_eq_flatMap (x : E) :
    E.toBytes x = [x.limb 0, x.limb 1].flatMap K.toBytes := by
  simp [E.toBytes]

/-- **An element's bytes read back**, by its own flag bit. -/
theorem readStreamElement_bytes (x : E) (rest : Bytes) :
    readStreamElement (decide (x.limb 1 = 0)) (streamElementBytes x ++ rest) = some (x, rest) := by
  by_cases h : x.limb 1 = 0
  · simp only [streamElementBytes, h, ite_true, decide_true, readStreamElement,
      readLeb128_leb128Bytes (toNat_lane_lt (x.limb 0)), Option.map_some, ofLane_ofNat_toNat]
    congr 2
    conv_rhs => rw [← ofLimbs_limb x]
    rw [h]
  · simp only [streamElementBytes, h, ite_false, decide_false, readStreamElement, Bool.false_eq_true]
    have hread := readWords_toBytes [x.limb 0, x.limb 1] rest
    simp only [List.length_cons, List.length_nil] at hread
    have hguard : (guard (x.limb 1 ≠ 0) : Option Unit) = some () := guard_of h
    simp only [toBytes_eq_flatMap, hread, Option.bind_eq_bind, Option.bind_some, List.getD_cons_zero,
      List.getD_cons_succ, ofLimbs_limb, hguard]

/-- **What `readStreamElement` accepts is an element's bytes**, read by its own flag bit. -/
theorem readStreamElement_eq_some {inK : Bool} {input rest : Bytes} {x : E}
    (h : readStreamElement inK input = some (x, rest)) :
    decide (x.limb 1 = 0) = inK ∧ input = streamElementBytes x ++ rest := by
  cases inK with
  | true =>
    simp only [readStreamElement, ite_true, Option.map_eq_some_iff, Prod.exists,
      Prod.mk.injEq] at h
    obtain ⟨v, rest', hread, rfl, rfl⟩ := h
    obtain ⟨hv, rfl⟩ := readLeb128_eq_some hread
    have hlane : (K.ofLane (UInt64.ofNat v)).lane.toNat = v := by
      show (UInt64.ofNat v).toNat = v
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt hv
    refine ⟨by simp, ?_⟩
    simp [streamElementBytes, hlane]
  | false =>
    simp only [readStreamElement, Bool.false_eq_true, ite_false] at h
    cases hread : readWords 2 input with
    | none => simp [hread] at h
    | some p =>
      obtain ⟨ws, rest'⟩ := p
      simp only [hread, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨u, hg, hu⟩ := Option.bind_eq_some_iff.mp h
      have hne : (E.ofLimbs (ws.getD 0 0) (ws.getD 1 0)).limb 1 ≠ 0 := by
        simpa [Option.guard_eq_some'] using hg
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨hlength, rfl⟩ := readWords_eq_some_iff.1 hread
      match ws, hlength with
      | [c0, c1], _ =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, limb_ofLimbs, Matrix.cons_val_one,
          Matrix.cons_val_zero, ne_eq] at hne ⊢
        refine ⟨by simpa using hne, ?_⟩
        simp only [streamElementBytes, limb_ofLimbs, Matrix.cons_val_one, Matrix.cons_val_zero, hne,
          ite_false, E.toBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.append_assoc]

/-! ## One chunk -/

/-- A chunk's flags are below `2 ^ length`. -/
theorem streamFlags_lt : ∀ xs : List E, streamFlags xs < 2 ^ xs.length
  | [] => by simp [streamFlags]
  | x :: xs => by
    have := streamFlags_lt xs
    simp only [streamFlags, List.length_cons, pow_succ]
    split <;> omega

/-- A chunk's first flag bit is its first element's, and the rest its other elements'. -/
private theorem streamFlags_cons (x : E) (xs : List E) :
    (streamFlags (x :: xs) % 2 == 1) = decide (x.limb 1 = 0) ∧
      streamFlags (x :: xs) / 2 = streamFlags xs := by
  by_cases h : x.limb 1 = 0
  · simp only [streamFlags, h, ite_true, decide_true]
    constructor
    · simp [Nat.add_mul_mod_self_left]
    · omega
  · simp only [streamFlags, h, ite_false, decide_false]
    constructor
    · simp [Nat.mul_mod_right]
    · omega

/-- **A chunk's elements read back** under its flags. -/
theorem readChunkElements_bytes (rest : Bytes) :
    ∀ xs : List E,
      readChunkElements xs.length (streamFlags xs) (xs.flatMap streamElementBytes ++ rest) =
        some (xs, rest)
  | [] => by simp [readChunkElements, streamFlags]
  | x :: xs => by
    obtain ⟨hmod, hdiv⟩ := streamFlags_cons x xs
    simp only [readChunkElements, List.length_cons, List.flatMap_cons, List.append_assoc, hmod,
      readStreamElement_bytes, Option.bind_eq_bind, Option.bind_some, hdiv,
      readChunkElements_bytes rest xs]

/-- **What `readChunkElements` accepts is a chunk's elements under its flags.** -/
theorem readChunkElements_eq_some :
    ∀ {count flags : ℕ} {input rest : Bytes} {xs : List E},
      readChunkElements count flags input = some (xs, rest) →
        xs.length = count ∧ flags = streamFlags xs ∧ input = xs.flatMap streamElementBytes ++ rest
  | 0, flags, input, rest, xs, h => by
    simp only [readChunkElements] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simpa [streamFlags], rfl⟩
    · simp at h
  | count + 1, flags, input, rest, xs, h => by
    simp only [readChunkElements, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨x, input₁, hx, ys, input₂, hys, rfl, rfl⟩ := h
    obtain ⟨hflag, rfl⟩ := readStreamElement_eq_some hx
    obtain ⟨hlength, hflags, rfl⟩ := readChunkElements_eq_some hys
    refine ⟨by simp [hlength], ?_, by simp⟩
    have hsplit : flags = flags % 2 + 2 * (flags / 2) := (Nat.mod_add_div flags 2).symm
    have hbit : flags % 2 = if x.limb 1 = 0 then 1 else 0 := by
      by_cases h : x.limb 1 = 0
      · simp only [h, decide_true, ite_true] at hflag ⊢
        exact (beq_iff_eq.1 hflag.symm)
      · simp only [h, decide_false, ite_false] at hflag ⊢
        have := Nat.mod_lt flags (show 0 < 2 by norm_num)
        have hne : flags % 2 ≠ 1 := fun h1 ↦ by simp [h1] at hflag
        omega
    rw [streamFlags, ← hbit, ← hflags]
    exact hsplit

/-! ## The stream -/

private theorem streamBytes_nil : streamBytes [] = [] := by
  rw [streamBytes]; simp

private theorem streamBytes_ne_nil {s : List E} (hs : s ≠ []) :
    streamBytes s = UInt8.ofNat (streamFlags (s.take wireStreamChunk)) ::
      ((s.take wireStreamChunk).flatMap streamElementBytes ++ streamBytes (s.drop wireStreamChunk)) := by
  rw [streamBytes, dite_eq_right_of_eq_false (eq_false hs)]

private theorem toNat_flagByte (xs : List E) (hxs : xs.length ≤ 8) :
    (UInt8.ofNat (streamFlags xs)).toNat = streamFlags xs := by
  apply toNat_ofNat_small
  calc streamFlags xs < 2 ^ xs.length := streamFlags_lt xs
    _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hxs
    _ = 256 := by norm_num

/-- **`readStream` reads back a stream's bytes.** -/
theorem readStream_streamBytes (rest : Bytes) (s : List E) :
    readStream s.length (streamBytes s ++ rest) = some (s, rest) := by
  by_cases hs : s = []
  · subst hs
    rw [streamBytes_nil, readStream.eq_def]
    simp
  · have hlen : 0 < s.length := List.length_pos_iff.mpr hs
    have hchunk : min wireStreamChunk s.length = (s.take wireStreamChunk).length := by
      simp [List.length_take]
    have hrest : s.length - (s.take wireStreamChunk).length = (s.drop wireStreamChunk).length := by
      simp [List.length_take, List.length_drop]; omega
    rw [streamBytes_ne_nil hs, readStream.eq_def,
      dite_eq_right_of_eq_false (eq_false (show ¬ s.length = 0 by omega))]
    simp only [List.cons_append, List.append_assoc]
    rw [toNat_flagByte _ (by simp [wireStreamChunk]), hchunk, readChunkElements_bytes]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hrest, readStream_streamBytes rest (s.drop wireStreamChunk)]
    simp
termination_by s.length
decreasing_by simp only [List.length_drop, wireStreamChunk]; omega

/-- **What `readStream` accepts is a stream's bytes**: the one encoding of a stream. -/
theorem readStream_eq_some (length : ℕ) {input rest : Bytes} {s : List E}
    (h : readStream length input = some (s, rest)) :
    s.length = length ∧ input = streamBytes s ++ rest := by
  by_cases hlength : length = 0
  · subst hlength
    rw [readStream.eq_def] at h
    simp only [dite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by rw [streamBytes_nil]; rfl⟩
  · rw [readStream.eq_def, dite_eq_right_of_eq_false (eq_false hlength)] at h
    match input, h with
    | [], h => simp at h
    | flag :: input, h =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨c, input₁, hc, d, input₂, hd, rfl, rfl⟩ := h
      obtain ⟨hclen, hflag, rfl⟩ := readChunkElements_eq_some hc
      obtain ⟨hdlen, rfl⟩ := readStream_eq_some (length - min wireStreamChunk length) hd
      have hcd : c ++ d ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [hclen, wireStreamChunk] at this
        omega
      -- The first chunk is `c`, the rest `d`: `c` is whole (`8` elements) or `d` empty.
      have hshape : c.length = wireStreamChunk ∨ d = [] := by
        by_cases h8 : wireStreamChunk ≤ length
        · left; simp [hclen, Nat.min_eq_left h8]
        · right; apply List.eq_nil_of_length_eq_zero; rw [hdlen]; omega
      have hcle : c.length ≤ wireStreamChunk := by rw [hclen]; exact Nat.min_le_left _ _
      have htake : (c ++ d).take wireStreamChunk = c := by
        rw [List.take_append, List.take_of_length_le hcle]
        rcases hshape with h8 | rfl
        · simp [h8]
        · simp
      have hdrop : (c ++ d).drop wireStreamChunk = d := by
        rw [List.drop_append, List.drop_eq_nil_of_le hcle]
        rcases hshape with h8 | rfl
        · simp [h8]
        · simp
      refine ⟨by simp only [List.length_append, hclen, hdlen]; omega, ?_⟩
      rw [streamBytes_ne_nil hcd, htake, hdrop, ← hflag, UInt8.ofNat_toNat]
      simp
termination_by length
decreasing_by simp only [wireStreamChunk]; omega

end

end LeanVM.Wire
