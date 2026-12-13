/-
  Guest.Functions.FiatShamir.MessageComplete

  The function level for `opening_message`: stream words absorbed by blocks of four, a grinding nonce, the last
  permutation.
-/

module

public import Guest.Functions.FiatShamir.SqueezePoint
import Guest.Functions.Common.Find
import Guest.Functions.Common.Vc
import Common.KernelRfl
import Guest.Vc

/-!
# `opening_message`

`opening_message__L{n}_L1(fs0, cursor, out)` (`guests/lean_ethereum.py`) reads the `n` stream
words at the cursor, stores each at `out`, absorbs them (`fs_next`), permuting each full block of
four before the next word (`fs_perm(sp, rate, 4)`), then absorbs the nonce after them with its own
tag, a full block permuted first, and returns the last permutation's challenge cell, second cell
and a pointer to its run, and the cursor past the nonce.

`vc` computes each deployed function's condition with each permutation's output run named
(`KeccakWrites`, as for `squeeze_point_from`): word by word, the two loads, each block's
permutation (`OmPerm`, the first over the five words loaded through `fs0`, the next over `runCap` of
the run before it), then the nonce's, then the returned run. `OmW` is that condition from word `p`,
the block `blk` waiting, `rem` words left and the source `src` (`none`, or the run before), which
the kernel compares with the computed one (`kernel_rfl`); `omPerm_iff` reads a permutation as
`Fs.perm` and `omW_iff` the condition as its meaning (`omState`), by induction on `rem`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript

@[expose] public section

/-- A permutation of the rate words `rate` from the source `src`, as `vc` writes it: from `none`,
over the five words loaded through `fs0`; from `some ys`, over `runCap ys`; `k` of its output run. -/
private def OmPerm (rd : Reader) (fs0 : E) (rate : List E) (src : Option (List E)) (k : List E → Prop) :
    Prop :=
  match src with
  | none => ∃ w0, LoadHolds rd fs0 8 w0 ∧ ∃ w1, LoadHolds rd fs0 9 w1 ∧ ∃ w2, LoadHolds rd fs0 10 w2 ∧
      ∃ w3, LoadHolds rd fs0 11 w3 ∧ ∃ w4, LoadHolds rd fs0 12 w4 ∧
      ∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12,
        KeccakWrites fsFlags (keccakF1600 (stateOfCells (cells13 (rate ++ [w0, w1, w2, w3, w4])) false))
          [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ∧
        k [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]
  | some ys => ∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12,
      KeccakWrites fsFlags (keccakF1600 (stateOfCells (cells13 (rate ++ runCap ys)) false))
        [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ∧
      k [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12]

/-- **A permutation of up to four scalars** from a source is `Fs.perm` of the sponge it continues
with them waiting, its run that state's cells. -/
private theorem omPerm_iff {rd : Reader} {fs0 : E} {pend : List (E × ℕ)} (hl : pend.length ≤ 4)
    {src : Option (List E)} (st : Option KeccakState) (hs : src = st.map cellsList) (k : List E → Prop) :
    OmPerm rd fs0 (tagRate pend) src k ↔ StartOf rd fs0 st fun S0 ↦ k (cellsList (⟨S0, pend⟩ : Fs).perm) := by
  subst hs
  rw [tagRate_eq pend hl]
  cases st with
  | none =>
    simp only [Option.map_none, OmPerm, StartOf, capAt_iff, kw_exists]
    constructor
    · rintro ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, hk⟩
      refine ⟨[w0, w1, w2, w3, w4], ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4⟩, ?_⟩
      rwa [← permOf_ofCap]
    · rintro ⟨_, ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4⟩, hk⟩
      rw [← permOf_ofCap] at hk
      exact ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, hk⟩
  | some S =>
    simp only [Option.map_some, OmPerm, StartOf, kw_exists]
    rw [← permOf_carried]
    rfl

/-- The returned words: the run's first two cells, the pointer `x`, the cursor past word `q - 1`. -/
private def omRetsW (ys : List E) (x cur : E) (q : ℕ) : List E :=
  [ys.getD 0 0, ys.getD 1 0, x, cur * word (2 ^ q) 0]

/-- The nonce at word `p`, absorbed after the block `blk` on the source `src`, then the last
permutation, and what the function returns. -/
private def OmNonce (rd : Reader) (fs0 cur : E) (rets : List E) (p : ℕ) (blk : List E)
    (src : Option (List E)) : Prop :=
  ∃ nn, LoadHolds rd cur p nn ∧
    OmPerm rd fs0 (tagRate (blk.map (·, dsObserve) ++ [(nn, dsPowNonce)])) src fun ys ↦
      ∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w → w = ys.getD j 0) ∧
        omRetsW ys x cur (p + 1) = rets

/-- `opening_message`'s condition from word `p`, the block `blk` waiting on the source `src`, `rem`
words left: a full block is permuted before the next word or the nonce. -/
private def OmW (rd : Reader) (fs0 cur out : E) (rets : List E) :
    ℕ → List E → ℕ → Option (List E) → Prop
  | p, blk, 0, src =>
    if blk.length = 4 then
      OmPerm rd fs0 (tagRate (blk.map (·, dsObserve))) src fun ys ↦ OmNonce rd fs0 cur rets p [] (some ys)
    else OmNonce rd fs0 cur rets p blk src
  | p, blk, rem + 1, src =>
    if blk.length = 4 then
      OmPerm rd fs0 (tagRate (blk.map (·, dsObserve))) src fun ys ↦
        ∃ x, LoadHolds rd cur p x ∧ LoadHolds rd out p x ∧ OmW rd fs0 cur out rets (p + 1) [x] rem (some ys)
    else ∃ x, LoadHolds rd cur p x ∧ LoadHolds rd out p x ∧
      OmW rd fs0 cur out rets (p + 1) (blk ++ [x]) rem src

/-- The message's last state from a sponge, `blk` waiting. -/
private def omFrom (S0 : KeccakState) (blk xs : List E) (nn : E) : KeccakState :=
  omState ⟨S0, blk.map (·, dsObserve)⟩ xs (some nn)

private theorem omFrom_full (S0 : KeccakState) (blk : List E) (h : blk.length = 4) (xs : List E) (nn : E) :
    omFrom S0 blk xs nn = omFrom (⟨S0, blk.map (·, dsObserve)⟩ : Fs).perm [] xs nn := by
  cases xs with
  | nil =>
    have h1 : (⟨S0, blk.map (·, dsObserve)⟩ : Fs).absorb nn dsPowNonce =
        ⟨(⟨S0, blk.map (·, dsObserve)⟩ : Fs).perm, [(nn, dsPowNonce)]⟩ := by
      simp only [Fs.absorb, List.length_map, h, rateScalars, ↓reduceIte]
    have h2 : (⟨(⟨S0, blk.map (·, dsObserve)⟩ : Fs).perm, []⟩ : Fs).absorb nn dsPowNonce =
        ⟨(⟨S0, blk.map (·, dsObserve)⟩ : Fs).perm, [(nn, dsPowNonce)]⟩ :=
      absorb_short _ [] (by simp) _ _
    simp only [omFrom, omState, Fs.absorbAll, List.foldl_nil, Fs.nonceState, List.map_nil, h1, h2]
  | cons x xs =>
    simp only [omFrom, omState, List.map_nil]
    rw [absorbAll_full_cons _ (by simpa using h)]

private theorem omFrom_cons (S0 : KeccakState) (blk : List E) (h : blk.length < 4) (x : E) (xs : List E) (nn : E) :
    omFrom S0 blk (x :: xs) nn = omFrom S0 (blk ++ [x]) xs nn := by
  simp only [omFrom, omState, Fs.absorbAll_cons]
  rw [absorb_short _ _ (by simpa using h), List.map_append, List.map_singleton]

private theorem omFrom_nil (S0 : KeccakState) (blk : List E) (h : blk.length < 4) (nn : E) :
    omFrom S0 blk [] nn = (⟨S0, blk.map (·, dsObserve) ++ [(nn, dsPowNonce)]⟩ : Fs).perm := by
  simp only [omFrom, omState, Fs.absorbAll, List.foldl_nil, Fs.nonceState]
  rw [absorb_short _ _ (by simpa using h)]

/-- The returned run's condition on a state's run is `RetRun`. -/
private theorem omRet_iff (rd : Reader) (cur : E) (rets : List E) (q : ℕ) (S : KeccakState) :
    (∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w →
      w = (cellsList S).getD j 0) ∧ omRetsW (cellsList S) x cur q = rets) ↔
      RetRun rd S fun x ↦ omRetsW (cellsList S) x cur q = rets :=
  Iff.rfl

/-- **`OmW` is the message's meaning**: from word `p`, the block `blk` waiting on the source `src`
of the state `st`, `rem` words left. -/
private theorem omW_iff (rd : Reader) (fs0 cur out : E) (rets : List E) :
    ∀ (rem p : ℕ) (blk : List E) (src : Option (List E)) (st : Option KeccakState),
      src = st.map cellsList → blk.length ≤ 4 →
      (OmW rd fs0 cur out rets p blk rem src ↔ ∃ xs : List E, xs.length = rem ∧
        ReadsAt rd (cur * gen ^ p) xs ∧ ReadsAt rd (out * gen ^ p) xs ∧ ∃ nn,
          LoadHolds rd cur (p + rem) nn ∧ StartOf rd fs0 st fun S0 ↦
            RetRun rd (omFrom S0 blk xs nn) fun x ↦
              omRetsW (cellsList (omFrom S0 blk xs nn)) x cur (p + rem + 1) = rets)
  | 0, p, blk, src, st, hs, hb => by
    have hnil : ∀ (P : List E → Prop), (∃ xs : List E, xs.length = 0 ∧ ReadsAt rd (cur * gen ^ p) xs ∧
        ReadsAt rd (out * gen ^ p) xs ∧ P xs) ↔ P [] := fun P ↦
      ⟨fun ⟨xs, hx, _, _, h⟩ ↦ by rwa [List.length_eq_zero_iff.mp hx] at h,
        fun h ↦ ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, h⟩⟩
    rw [hnil (fun xs ↦ ∃ nn, LoadHolds rd cur (p + 0) nn ∧ StartOf rd fs0 st fun S0 ↦
      RetRun rd (omFrom S0 blk xs nn) fun x ↦
        omRetsW (cellsList (omFrom S0 blk xs nn)) x cur (p + 0 + 1) = rets)]
    simp only [Nat.add_zero]
    by_cases h4 : blk.length = 4
    · simp only [OmW, h4, ↓reduceIte]
      rw [omPerm_iff (by simp [h4]) st hs]
      simp only [← startOf_and, ← startOf_exists]
      refine startOf_congr st fun S0 ↦ ?_
      simp only [OmNonce]
      refine exists_congr fun nn ↦ and_congr_right fun _ ↦ ?_
      rw [omFrom_full S0 blk h4, omFrom_nil _ _ (by simp)]
      simp only [List.map_nil, List.nil_append]
      rw [omPerm_iff (pend := [(nn, dsPowNonce)]) (src := some (cellsList _)) (by simp)
        (some (⟨S0, blk.map (·, dsObserve)⟩ : Fs).perm) rfl, startOf_some]
      exact omRet_iff rd cur rets _ _
    · simp only [OmW, h4, ↓reduceIte, OmNonce]
      refine exists_congr fun nn ↦ and_congr_right fun _ ↦ ?_
      rw [omPerm_iff (by simp; omega) st hs]
      refine startOf_congr st fun S0 ↦ ?_
      rw [omFrom_nil _ _ (by omega)]
      exact omRet_iff rd cur rets _ _
  | rem + 1, p, blk, src, st, hs, hb => by
    have e1 : p + 1 + rem = p + (rem + 1) := by omega
    have hcons : ∀ (P : List E → Prop), (∃ xs : List E, xs.length = rem + 1 ∧
        ReadsAt rd (cur * gen ^ p) xs ∧ ReadsAt rd (out * gen ^ p) xs ∧ P xs) ↔
        ∃ x, LoadHolds rd cur p x ∧ LoadHolds rd out p x ∧ ∃ xs : List E, xs.length = rem ∧
          ReadsAt rd (cur * gen ^ (p + 1)) xs ∧ ReadsAt rd (out * gen ^ (p + 1)) xs ∧ P (x :: xs) := by
      intro P
      constructor
      · rintro ⟨_ | ⟨x, xs⟩, hl, h1, h2, hP⟩
        · simp at hl
        obtain ⟨hx1, h1⟩ := readsAt_cons_pow.mp h1
        obtain ⟨hx2, h2⟩ := readsAt_cons_pow.mp h2
        exact ⟨x, hx1, hx2, xs, by simpa using hl, h1, h2, hP⟩
      · rintro ⟨x, hx1, hx2, xs, hl, h1, h2, hP⟩
        exact ⟨x :: xs, by simp [hl], readsAt_cons_pow.mpr ⟨hx1, h1⟩, readsAt_cons_pow.mpr ⟨hx2, h2⟩, hP⟩
    rw [hcons]
    by_cases h4 : blk.length = 4
    · simp only [OmW, h4, ↓reduceIte]
      rw [omPerm_iff (by simp [h4]) st hs]
      simp only [← startOf_exists, ← startOf_and]
      refine startOf_congr st fun S0 ↦ ?_
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [omW_iff rd fs0 cur out rets rem (p + 1) [x] (some (cellsList _))
        (some (⟨S0, blk.map (·, dsObserve)⟩ : Fs).perm) rfl (by simp)]
      simp only [startOf_some, e1]
      refine exists_congr fun xs ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ exists_congr fun nn ↦ and_congr_right fun _ ↦ ?_
      rw [omFrom_full S0 blk h4, omFrom_cons _ [] (by simp), List.nil_append]
    · simp only [OmW, h4, ↓reduceIte]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [omW_iff rd fs0 cur out rets rem (p + 1) (blk ++ [x]) src st hs (by simp; omega)]
      simp only [e1]
      refine exists_congr fun xs ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ exists_congr fun nn ↦ and_congr_right fun _ ↦ ?_
      refine startOf_congr st fun S0 ↦ ?_
      rw [omFrom_cons _ _ (by omega)]

/-- A deployed `opening_message__L{n}_L1`'s condition as `OmW` is its meaning. -/
private theorem om_iff (n : ℕ) (hn : n + 1 < 64) (rd : Reader) (rets : List E) {fs0 cur out : E} {C : Prop}
    (h : C ↔ OmW rd fs0 cur out rets 0 [] n none) : C ↔ MeaningOpeningMessage n 1 rd [fs0, cur, out] rets := by
  rw [h, omW_iff rd fs0 cur out rets n 0 [] none none rfl (by simp), MeaningOpeningMessage]
  simp only [StartOf, retRun_iff, pow_zero, mul_one, zero_add, ↓reduceIte, true_implies, omRetsW,
    word_two_pow hn, omFrom, List.map_nil, Fs.ofWords, cellsList, List.getD_cons_zero, List.getD_cons_succ,
    cellsOfState_zero, cellsOfState_one]
  constructor
  · rintro ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr⟩
    exact ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr.symm⟩
  · rintro ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr⟩
    exact ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr.symm⟩

private theorem om_holds_1 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (1, 1)) args rets ↔ MeaningOpeningMessage 1 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (1, 1)) (j := idx% «opening_message__L1_L1»)
    (f := Fn.«opening_message__L1_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, -keccakWrites_all] <;>
    first | exact om_iff 1 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_6 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (6, 1)) args rets ↔ MeaningOpeningMessage 6 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (6, 1)) (j := idx% «opening_message__L6_L1»)
    (f := Fn.«opening_message__L6_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, -keccakWrites_all] <;>
    first | exact om_iff 6 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_8 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (8, 1)) args rets ↔ MeaningOpeningMessage 8 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (8, 1)) (j := idx% «opening_message__L8_L1»)
    (f := Fn.«opening_message__L8_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, -keccakWrites_all] <;>
    first | exact om_iff 8 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_12 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (12, 1)) args rets ↔ MeaningOpeningMessage 12 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (12, 1)) (j := idx% «opening_message__L12_L1»)
    (f := Fn.«opening_message__L12_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, -keccakWrites_all] <;>
    first | exact om_iff 12 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_20 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (20, 1)) args rets ↔ MeaningOpeningMessage 20 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (20, 1)) (j := idx% «opening_message__L20_L1»)
    (f := Fn.«opening_message__L20_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, -keccakWrites_all] <;>
    first | exact om_iff 20 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_36 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (36, 1)) args rets ↔ MeaningOpeningMessage 36 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (n := omName (36, 1)) (j := idx% «opening_message__L36_L1»)
    (f := Fn.«opening_message__L36_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, -keccakWrites_all] <;>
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
end LeanVM.Guest.Functions
