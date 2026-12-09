/-
  LeanVM.Guest.B1.Fs.MessageComplete

  B1 for `opening_message`: stream words absorbed by blocks of four, a grinding nonce, the last
  permutation.
-/

module

public import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Vc

/-!
# `opening_message`

`opening_message__L{n}_L1(fs0, cursor, out)` (`guests/lean_ethereum.py`) reads the `n` stream
words at the cursor, stores each at `out`, absorbs them (`fs_next`), permuting each full block of
four before the next word (`fs_perm(sp, rate, 4)`), then absorbs the nonce after them with its own
tag, a full block permuted first, and returns the last permutation's challenge cell, second cell
and token, and the cursor past the nonce.

`vc` computes each deployed function's condition: word by word, the two loads, each block's
permutation (`PermV`), then the nonce's. `OmW` is that condition from word `p`, the block `blk`
waiting and `rem` words left, which the kernel compares with the computed one (`kernel_rfl`), and
`omW_iff` its meaning (`MsgR` over `omPairs`), by induction on `rem`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The nonce at word `p`, absorbed after the block `blk` on the token `t`, then the last
permutation, and what the function returns. -/
def OmNonce (rd : Reader) (cur : E) (rets : List E) (p : ℕ) (blk : List E) (t : E) : Prop :=
  ∃ nn, LoadHolds rd.read cur p nn ∧ 3 ≤ 3 ∧ ∃ c d t1,
    PermV rd (tagMsgs (blk.map (·, dsObserve) ++ [(nn, dsPowNonce)])) t c d t1 ∧
      [c, d, t1, cur * word (2 ^ (p + 1)) 0] = rets

/-- `opening_message`'s condition from word `p`, the block `blk` waiting on the token `t`, `rem`
words left: a full block is permuted before the next word or the nonce. -/
def OmW (rd : Reader) (cur out : E) (rets : List E) : ℕ → List E → ℕ → E → Prop
  | p, blk, 0, t =>
    if blk.length = 4 then
      3 ≤ 3 ∧ ∃ c d t1, PermV rd (tagMsgs (blk.map (·, dsObserve))) t c d t1 ∧
        OmNonce rd cur rets p [] t1
    else OmNonce rd cur rets p blk t
  | p, blk, rem + 1, t =>
    if blk.length = 4 then
      3 ≤ 3 ∧ ∃ c d t1, PermV rd (tagMsgs (blk.map (·, dsObserve))) t c d t1 ∧
        ∃ x, LoadHolds rd.read cur p x ∧ LoadHolds rd.read out p x ∧ OmW rd cur out rets (p + 1) [x] rem t1
    else ∃ x, LoadHolds rd.read cur p x ∧ LoadHolds rd.read out p x ∧
      OmW rd cur out rets (p + 1) (blk ++ [x]) rem t

theorem tagMsgs_length {ps : List (E × ℕ)} (h : ps.length ≤ 4) : (tagMsgs ps).length = 9 := by
  simp only [tagMsgs, List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
    List.length_replicate]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- A message of at most four scalars is one permutation. -/
theorem msgR_short {rd : Reader} {ps : List (E × ℕ)} (h : ps.length ≤ 4) {t c d t' : E} :
    MsgR rd ps t c d t' ↔ PermR rd t (tagMsgs ps) c d t' := by
  match ps, h with
  | [], _ => exact Iff.rfl
  | [_], _ => exact Iff.rfl
  | [_, _], _ => exact Iff.rfl
  | [_, _, _], _ => exact Iff.rfl
  | [_, _, _, _], _ => exact Iff.rfl

/-- A full block, with more after it, is permuted first. -/
theorem msgR_block {rd : Reader} {ps rest : List (E × ℕ)} (h : ps.length = 4) (hr : rest ≠ [])
    {t c d t' : E} :
    MsgR rd (ps ++ rest) t c d t' ↔
      ∃ c1 d1 t1, PermR rd t (tagMsgs ps) c1 d1 t1 ∧ MsgR rd rest t1 c d t' := by
  match ps, h, rest, hr with
  | [_, _, _, _], _, _ :: _, _ => exact Iff.rfl

private theorem permV_tag {rd : Reader} {ps : List (E × ℕ)} (h : ps.length ≤ 4) (t c d t' : E) :
    PermV rd (tagMsgs ps) t c d t' ↔ PermR rd t (tagMsgs ps) c d t' :=
  permV_iff (tagMsgs_length h) t c d t'

private theorem omPairs_some (xs : List E) (nn : E) :
    omPairs xs (some nn) = xs.map (·, dsObserve) ++ [(nn, dsPowNonce)] := rfl

/-- The nonce's part is its meaning. -/
private theorem omNonce_iff (rd : Reader) (cur : E) (rets : List E) (p : ℕ) (blk : List E)
    (hb : blk.length < 4) (t : E) :
    OmNonce rd cur rets p blk t ↔ ∃ nn, LoadHolds rd cur p nn ∧ ∃ c d t',
      MsgR rd (blk.map (·, dsObserve) ++ [(nn, dsPowNonce)]) t c d t' ∧
        rets = [c, d, t', cur * word (2 ^ (p + 1)) 0] := by
  simp only [OmNonce, le_refl, true_and]
  refine exists_congr fun nn => and_congr_right fun _ => exists_congr fun c => exists_congr fun d =>
    exists_congr fun t1 => and_congr ?_ eq_comm
  rw [permV_tag (by simp; omega), msgR_short (by simp; omega)]

/-- **`OmW` is the message's meaning**: from word `p`, the block `blk` waiting, `rem` words
left. -/
theorem omW_iff (rd : Reader) (cur out : E) (rets : List E) :
    ∀ (rem p : ℕ) (blk : List E) (t : E), blk.length ≤ 4 →
      (OmW rd cur out rets p blk rem t ↔ ∃ xs : List E, xs.length = rem ∧
        ReadsAt rd (cur * gen ^ p) xs ∧ ReadsAt rd (out * gen ^ p) xs ∧ ∃ nn,
          LoadHolds rd cur (p + rem) nn ∧ ∃ c d t',
            MsgR rd ((blk ++ xs).map (·, dsObserve) ++ [(nn, dsPowNonce)]) t c d t' ∧
              rets = [c, d, t', cur * word (2 ^ (p + rem + 1)) 0])
  | 0, p, blk, t, hb => by
    by_cases h4 : blk.length = 4
    · simp only [OmW, h4, ↓reduceIte, le_refl, true_and, Nat.add_zero]
      constructor
      · rintro ⟨c1, d1, t1, hp, hn⟩
        obtain ⟨nn, hl, c, d, t', hm, hr⟩ := (omNonce_iff rd cur rets p [] (by simp) t1).mp hn
        refine ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, nn, hl, c, d, t', ?_, hr⟩
        rw [List.map_append, List.append_assoc, msgR_block (by simpa using h4) (by simp)]
        exact ⟨c1, d1, t1, (permV_tag (by simp [h4]) _ _ _ _).mp hp, by simpa using hm⟩
      · rintro ⟨xs, hx, -, -, nn, hl, c, d, t', hm, hr⟩
        obtain rfl := List.length_eq_zero_iff.mp hx
        rw [List.append_nil, msgR_block (by simpa using h4) (by simp)] at hm
        obtain ⟨c1, d1, t1, hp, hm⟩ := hm
        exact ⟨c1, d1, t1, (permV_tag (by simp [h4]) _ _ _ _).mpr hp,
          (omNonce_iff rd cur rets p [] (by simp) t1).mpr ⟨nn, hl, c, d, t', by simpa using hm, hr⟩⟩
    · simp only [OmW, h4, ↓reduceIte, Nat.add_zero]
      rw [omNonce_iff rd cur rets p blk (by omega) t]
      constructor
      · rintro ⟨nn, hl, c, d, t', hm, hr⟩
        exact ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, nn, hl, c, d, t', by simpa using hm, hr⟩
      · rintro ⟨xs, hx, -, -, nn, hl, c, d, t', hm, hr⟩
        obtain rfl := List.length_eq_zero_iff.mp hx
        exact ⟨nn, hl, c, d, t', by simpa using hm, hr⟩
  | rem + 1, p, blk, t, hb => by
    have e1 : p + 1 + rem = p + (rem + 1) := by omega
    have e2 : p + 1 + rem + 1 = p + (rem + 1) + 1 := by omega
    by_cases h4 : blk.length = 4
    · simp only [OmW, h4, ↓reduceIte, le_refl, true_and]
      constructor
      · rintro ⟨c1, d1, t1, hp, x, hx1, hx2, h⟩
        obtain ⟨xs, hl, hr1, hr2, nn, hn, c, d, t', hm, hr⟩ := (omW_iff rd cur out rets rem (p + 1) [x] t1
          (by simp)).mp h
        refine ⟨x :: xs, by simp [hl], readsAt_cons_pow.mpr ⟨hx1, hr1⟩, readsAt_cons_pow.mpr ⟨hx2, hr2⟩,
          nn, e1 ▸ hn, c, d, t', ?_, e2 ▸ hr⟩
        rw [List.map_append, List.append_assoc, msgR_block (by simpa using h4) (by simp)]
        exact ⟨c1, d1, t1, (permV_tag (by simp [h4]) _ _ _ _).mp hp, by simpa using hm⟩
      · rintro ⟨_ | ⟨x, xs⟩, hl, hr1, hr2, nn, hn, c, d, t', hm, hr⟩
        · simp at hl
        obtain ⟨hx1, hr1⟩ := readsAt_cons_pow.mp hr1
        obtain ⟨hx2, hr2⟩ := readsAt_cons_pow.mp hr2
        rw [List.map_append, List.append_assoc, msgR_block (by simpa using h4) (by simp)] at hm
        obtain ⟨c1, d1, t1, hp, hm⟩ := hm
        exact ⟨c1, d1, t1, (permV_tag (by simp [h4]) _ _ _ _).mpr hp, x, hx1, hx2,
          (omW_iff rd cur out rets rem (p + 1) [x] t1 (by simp)).mpr
            ⟨xs, by simpa using hl, hr1, hr2, nn, e1 ▸ hn, c, d, t', by simpa using hm, e2 ▸ hr⟩⟩
    · simp only [OmW, h4, ↓reduceIte]
      constructor
      · rintro ⟨x, hx1, hx2, h⟩
        obtain ⟨xs, hl, hr1, hr2, nn, hn, c, d, t', hm, hr⟩ := (omW_iff rd cur out rets rem (p + 1)
          (blk ++ [x]) t (by simp; omega)).mp h
        exact ⟨x :: xs, by simp [hl], readsAt_cons_pow.mpr ⟨hx1, hr1⟩, readsAt_cons_pow.mpr ⟨hx2, hr2⟩,
          nn, e1 ▸ hn, c, d, t', by simpa using hm, e2 ▸ hr⟩
      · rintro ⟨_ | ⟨x, xs⟩, hl, hr1, hr2, nn, hn, c, d, t', hm, hr⟩
        · simp at hl
        obtain ⟨hx1, hr1⟩ := readsAt_cons_pow.mp hr1
        obtain ⟨hx2, hr2⟩ := readsAt_cons_pow.mp hr2
        exact ⟨x, hx1, hx2, (omW_iff rd cur out rets rem (p + 1) (blk ++ [x]) t (by simp; omega)).mpr
          ⟨xs, by simpa using hl, hr1, hr2, nn, e1 ▸ hn, c, d, t', by simpa using hm, e2 ▸ hr⟩⟩

/-- A deployed `opening_message__L{n}_L1`'s condition as `OmW` is its meaning. -/
theorem om_iff (n : ℕ) (hn : n + 1 < 64) (rd : Reader) (rets : List E) {fs0 cur out : E} {C : Prop}
    (h : C ↔ OmW rd cur out rets 0 [] n fs0) : C ↔ MeaningOpeningMessage n 1 rd [fs0, cur, out] rets := by
  rw [h, omW_iff rd cur out rets n 0 [] fs0 (by simp), MeaningOpeningMessage]
  simp only [pow_zero, mul_one, zero_add, List.nil_append, ↓reduceIte, true_implies,
    word_two_pow hn, omPairs_some]

private theorem om_holds_1 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (1, 1)) args rets ↔ MeaningOpeningMessage 1 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (1, 1)) (j := idx% «opening_message__L1_L1»)
    (f := Fn.«opening_message__L1_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact om_iff 1 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_6 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (6, 1)) args rets ↔ MeaningOpeningMessage 6 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (6, 1)) (j := idx% «opening_message__L6_L1»)
    (f := Fn.«opening_message__L6_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact om_iff 6 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_8 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (8, 1)) args rets ↔ MeaningOpeningMessage 8 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (8, 1)) (j := idx% «opening_message__L8_L1»)
    (f := Fn.«opening_message__L8_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact om_iff 8 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_12 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (12, 1)) args rets ↔ MeaningOpeningMessage 12 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (12, 1)) (j := idx% «opening_message__L12_L1»)
    (f := Fn.«opening_message__L12_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact om_iff 12 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_20 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (20, 1)) args rets ↔ MeaningOpeningMessage 20 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (20, 1)) (j := idx% «opening_message__L20_L1»)
    (f := Fn.«opening_message__L20_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact om_iff 20 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_36 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (36, 1)) args rets ↔ MeaningOpeningMessage 36 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (36, 1)) (j := idx% «opening_message__L36_L1»)
    (f := Fn.«opening_message__L36_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;> vc [word_zero, word_one] <;>
    first | exact om_iff 36 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

/-- `opening_message__L{n}_L{nonce}`'s core IR is its meaning, for every deployed message. -/
def opening_message_Spec : Prop := opening_message_SpecP coreProgram

/-- **`opening_message`'s core IR is its meaning**, for every deployed message. -/
theorem opening_message_holds : opening_message_Spec := by
  intro p hp
  simp only [omDeployed, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact om_holds_1
  · exact om_holds_6
  · exact om_holds_8
  · exact om_holds_12
  · exact om_holds_20
  · exact om_holds_36

end
end LeanVM.Guest.B1
