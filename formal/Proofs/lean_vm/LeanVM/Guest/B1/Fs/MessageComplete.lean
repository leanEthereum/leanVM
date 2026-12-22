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
import LeanVM.Guest.Value.Tower

/-!
# `opening_message`

`opening_message__L{n}_L1(fs0, cursor, out)` (`guests/lean_ethereum.py`) reads the `n` stream
words at the cursor, stores each at `out`, absorbs them (`fs_next`, each word's top limb hinted),
permuting each full block of four before the next word (`fs_perm(sp, rate, 4)`), then absorbs the
nonce after them with its own tag, a full block permuted first, and returns the last permutation's
challenge and proof-of-work lane (`challenge_lanes`), a pointer to its run, and the cursor past the
nonce.

`vc` computes each deployed function's condition with each permutation's output run named
(`KeccakWrites`, as for `squeeze_point_from`): word by word, the load, the hinted top limb, the
store, each block's permutation (`OmPerm`, the first over the five words loaded through `fs0`, the
next over `runCap` of the run before it, its read cells `KECCAK` cells), then the nonce's, then
`challenge_lanes` and the returned run. `OmW` is that condition from word `p`, the block `blk`
waiting (words with their hints), `rem` words left and the source `src` (`none`, or the run
before), which the kernel compares with the computed one (`kernel_rfl`); `omPerm_iff` reads a
permutation as `Fs.perm`, its hints as the words' top limbs (`packCells_iff`), and `omW_iff` the
condition as its meaning (`omState`), by induction on `rem`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A permutation of the rate words `rate` from the source `src`, as `vc` writes it: from `none`,
over the five words loaded through `fs0`; from `some ys`, over `runCap ys`; its thirteen words
`KECCAK` cells; `k` of its output run. -/
private def OmPerm (rd : Reader) (fs0 : E) (rate : List E) (src : Option (List E)) (k : List E → Prop) :
    Prop :=
  match src with
  | none => ∃ w0, LoadHolds rd fs0 8 w0 ∧ ∃ w1, LoadHolds rd fs0 9 w1 ∧ ∃ w2, LoadHolds rd fs0 10 w2 ∧
      ∃ w3, LoadHolds rd fs0 11 w3 ∧ ∃ w4, LoadHolds rd fs0 12 w4 ∧
      topsZero (rate ++ [w0, w1, w2, w3, w4]) (∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12,
        KeccakWrites fsFlags (keccakF1600 (stateOfCells (cells13 (rate ++ [w0, w1, w2, w3, w4])) false))
          [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ∧
        k [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12])
  | some ys => topsZero (rate ++ runCap ys) (∃ y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12,
      KeccakWrites fsFlags (keccakF1600 (stateOfCells (cells13 (rate ++ runCap ys)) false))
        [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] ∧
      k [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12])

/-- **A permutation of up to four scalars packed on hinted top limbs** from a source: the hints are
the scalars' top limbs, and it is `Fs.perm` of the sponge it continues with them waiting, its run
that state's cells. -/
private theorem omPerm_iff {rd : Reader} {fs0 : E} {qs : List (E × E × ℕ)} (hl : qs.length ≤ 4)
    (hk : ∀ q ∈ qs, IsInK q.2.1) {m : ℕ} (hm : m = 8 - 2 * qs.length) {src : Option (List E)}
    (st : Option KeccakState) (hs : src = st.map cellsList) (k : List E → Prop) :
    OmPerm rd fs0 (packCells qs ++ List.replicate m 0) src k ↔
      (∀ q ∈ qs, q.2.1 = ofK (q.1.limb 2)) ∧
        StartOf rd fs0 st fun S0 ↦ k (cellsList (⟨S0, packPend qs⟩ : Fs).perm) := by
  subst hs hm
  have hz : ∀ w ∈ List.replicate (8 - 2 * qs.length) (0 : E), w.limb 2 = 0 := fun w hw ↦ by
    rw [List.eq_of_mem_replicate hw]; exact limb_zero 2
  have hrate : ∀ (ws : List E), (∀ w ∈ packCells qs ++ List.replicate (8 - 2 * qs.length) 0 ++ ws,
      w.limb 2 = 0) ↔ (∀ q ∈ qs, q.2.1 = ofK (q.1.limb 2)) ∧ ∀ w ∈ ws, w.limb 2 = 0 := fun ws ↦ by
    simp only [List.mem_append, or_imp, forall_and, packCells_iff hk]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hz⟩, h.2⟩⟩
  have hrt : (∀ q ∈ qs, q.2.1 = ofK (q.1.limb 2)) →
      packCells qs ++ List.replicate (8 - 2 * qs.length) 0 = rateOf (packPend qs) := fun h ↦ by
    rw [packCells_honest h, rateOf_eq_cells _ (by simpa [packPend] using hl), packPend, List.length_map]
  cases st with
  | none =>
    simp only [Option.map_none, OmPerm, StartOf, capAt_iff, kw_exists, topsZero_iff, hrate,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, ⟨hq, t0, t1, t2, t3, t4⟩, hk'⟩
      refine ⟨hq, [w0, w1, w2, w3, w4], ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4, t0, t1, t2, t3, t4⟩, ?_⟩
      rw [← permOf_ofCap, ← hrt hq]
      exact hk'
    · rintro ⟨hq, _, ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4, t0, t1, t2, t3, t4⟩, hk'⟩
      rw [← permOf_ofCap, ← hrt hq] at hk'
      exact ⟨w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, ⟨hq, t0, t1, t2, t3, t4⟩, hk'⟩
  | some S =>
    simp only [Option.map_some, OmPerm, StartOf, kw_exists, topsZero_iff, hrate]
    have hc : ∀ w ∈ runCap (cellsList S), w.limb 2 = 0 := by
      simp only [runCap, cellsList, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro w (rfl | rfl | rfl | rfl | rfl) <;> rfl
    constructor
    · rintro ⟨⟨hq, -⟩, hk'⟩
      refine ⟨hq, ?_⟩
      rw [← permOf_carried, ← hrt hq]
      exact hk'
    · rintro ⟨hq, hk'⟩
      refine ⟨⟨hq, hc⟩, ?_⟩
      rw [← permOf_carried, ← hrt hq] at hk'
      exact hk'

/-- The returned words: `challenge_lanes` on the run `ys` (its challenge, and the high limb derived
from the hinted `lo`), the pointer `x`, the cursor past word `q - 1`. -/
private def omRetsW (ys : List E) (lo x cur : E) (q : ℕ) : List E :=
  [ys.getD 0 0 + y * y * ys.getD 1 0, (ys.getD 1 0 + lo) * y⁻¹, x, cur * word (2 ^ q) 0]

/-- The words `blk` waiting with their hinted top limbs, as `fs_pack` triples with `DS_OBSERVE`. -/
private def obs (blk : List (E × E)) : List (E × E × ℕ) := blk.map fun q ↦ (q.1, q.2, 1)

/-- The nonce at word `p`, its top limb hinted, absorbed after the block `blk` on the source `src`,
then the last permutation, `challenge_lanes` and what the function returns. -/
private def OmNonce (rd : Reader) (fs0 cur : E) (rets : List E) (p : ℕ) (blk : List (E × E))
    (src : Option (List E)) : Prop :=
  ∃ nn, LoadHolds rd cur p nn ∧ ∃ ln, IsInK ln ∧ IsInK ln ∧
    OmPerm rd fs0 (packCells (obs blk ++ [(nn, ln, 4)]) ++ List.replicate (8 - 2 * (blk.length + 1)) 0)
      src fun ys ↦ ∃ lo, IsInK lo ∧ IsInK ((ys.getD 1 0 + lo) * y⁻¹) ∧
      ∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w → w = ys.getD j 0) ∧
        omRetsW ys lo x cur (p + 1) = rets

/-- `opening_message`'s condition from word `p`, the block `blk` waiting (words with their hinted
top limbs) on the source `src`, `rem` words left: a full block is permuted before the next word or
the nonce. -/
private def OmW (rd : Reader) (fs0 cur out : E) (rets : List E) :
    ℕ → List (E × E) → ℕ → Option (List E) → Prop
  | p, blk, 0, src =>
    if blk.length = 4 then
      OmPerm rd fs0 (packCells (obs blk) ++ List.replicate (8 - 2 * blk.length) 0) src fun ys ↦
        OmNonce rd fs0 cur rets p [] (some ys)
    else OmNonce rd fs0 cur rets p blk src
  | p, blk, rem + 1, src =>
    if blk.length = 4 then
      OmPerm rd fs0 (packCells (obs blk) ++ List.replicate (8 - 2 * blk.length) 0) src fun ys ↦
        ∃ x, LoadHolds rd cur p x ∧ ∃ l, IsInK l ∧ IsInK l ∧ LoadHolds rd out p x ∧
          OmW rd fs0 cur out rets (p + 1) [(x, l)] rem (some ys)
    else ∃ x, LoadHolds rd cur p x ∧ ∃ l, IsInK l ∧ IsInK l ∧ LoadHolds rd out p x ∧
      OmW rd fs0 cur out rets (p + 1) (blk ++ [(x, l)]) rem src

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

private theorem packPend_obs (blk : List (E × E)) : packPend (obs blk) = (blk.map Prod.fst).map (·, dsObserve) := by
  simp [packPend, obs, dsObserve]

private theorem obs_honest {blk : List (E × E)} :
    (∀ q ∈ obs blk, q.2.1 = ofK (q.1.limb 2)) ↔ ∀ q ∈ blk, q.2 = ofK (q.1.limb 2) := by
  simp only [obs, List.mem_map]
  exact ⟨fun h q hq ↦ h _ ⟨q, hq, rfl⟩, by rintro h _ ⟨q, hq, rfl⟩; exact h q hq⟩

private theorem obs_isInK {blk : List (E × E)} (hk : ∀ q ∈ blk, IsInK q.2) :
    ∀ q ∈ obs blk, IsInK q.2.1 := by
  simp only [obs, List.mem_map]
  rintro _ ⟨q, hq, rfl⟩
  exact hk q hq

/-- The returned values on a state's run are `challenge_lanes`' and the pointer's. -/
private theorem omRet_iff (rd : Reader) (cur : E) (rets : List E) (q : ℕ) (S : KeccakState) :
    (∃ lo, IsInK lo ∧ IsInK (((cellsList S).getD 1 0 + lo) * y⁻¹) ∧
      ∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E, rd (x.limb 0 * addressOfIndex j) = some w →
        w = (cellsList S).getD j 0) ∧ omRetsW (cellsList S) lo x cur q = rets) ↔
      RetRun rd S fun x ↦ [challengeOf S, powLane S, x, cur * word (2 ^ q) 0] = rets := by
  have hz : ((cellsList S).getD 1 0).limb 2 = 0 := cellsOfState_limb2 S false 1
  simp only [omRetsW]
  rw [challengeLanes_vc hz (fun hi ↦ ∃ x, IsInK x ∧ (∀ j < 13, ∀ w : E,
    rd (x.limb 0 * addressOfIndex j) = some w → w = (cellsList S).getD j 0) ∧
      [(cellsList S).getD 0 0 + y * y * (cellsList S).getD 1 0, hi, x, cur * word (2 ^ q) 0] = rets),
    RetRun, Keccak.challengeOf_cells, powLane_eq]
  rfl

/-- **`OmW` is the message's meaning**: from word `p`, the block `blk` waiting (their hints in `K`)
on the source `src` of the state `st`, `rem` words left; the block's hints are its words' top
limbs. -/
private theorem omW_iff (rd : Reader) (fs0 cur out : E) (rets : List E) :
    ∀ (rem p : ℕ) (blk : List (E × E)) (src : Option (List E)) (st : Option KeccakState),
      src = st.map cellsList → blk.length ≤ 4 → (∀ q ∈ blk, IsInK q.2) →
      (OmW rd fs0 cur out rets p blk rem src ↔ (∀ q ∈ blk, q.2 = ofK (q.1.limb 2)) ∧
        ∃ xs : List E, xs.length = rem ∧
        ReadsAt rd (cur * gen ^ p) xs ∧ ReadsAt rd (out * gen ^ p) xs ∧ ∃ nn,
          LoadHolds rd cur (p + rem) nn ∧ StartOf rd fs0 st fun S0 ↦
            RetRun rd (omFrom S0 (blk.map Prod.fst) xs nn) fun x ↦
              [challengeOf (omFrom S0 (blk.map Prod.fst) xs nn), powLane (omFrom S0 (blk.map Prod.fst) xs nn),
                x, cur * word (2 ^ (p + rem + 1)) 0] = rets)
  | 0, p, blk, src, st, hs, hb, hk => by
    have hnil : ∀ (P : List E → Prop), (∃ xs : List E, xs.length = 0 ∧ ReadsAt rd (cur * gen ^ p) xs ∧
        ReadsAt rd (out * gen ^ p) xs ∧ P xs) ↔ P [] := fun P ↦
      ⟨fun ⟨xs, hx, _, _, h⟩ ↦ by rwa [List.length_eq_zero_iff.mp hx] at h,
        fun h ↦ ⟨[], rfl, readsAt_nil _ _, readsAt_nil _ _, h⟩⟩
    rw [hnil (fun xs ↦ ∃ nn, LoadHolds rd cur (p + 0) nn ∧ StartOf rd fs0 st fun S0 ↦
      RetRun rd (omFrom S0 (blk.map Prod.fst) xs nn) fun x ↦
        [challengeOf (omFrom S0 (blk.map Prod.fst) xs nn), powLane (omFrom S0 (blk.map Prod.fst) xs nn),
          x, cur * word (2 ^ (p + 0 + 1)) 0] = rets)]
    simp only [Nat.add_zero]
    have hko : ∀ q ∈ obs blk, IsInK q.2.1 := obs_isInK hk
    by_cases h4 : blk.length = 4
    · simp only [OmW, h4, ↓reduceIte]
      rw [omPerm_iff (by simp [obs, h4]) hko (by simp [obs, h4]) st hs, obs_honest]
      refine and_congr_right fun hq ↦ ?_
      simp only [← startOf_and, ← startOf_exists]
      refine startOf_congr st fun S0 ↦ ?_
      simp only [OmNonce]
      refine exists_congr fun nn ↦ and_congr_right fun _ ↦ ?_
      rw [omFrom_full S0 _ (by simpa using h4), omFrom_nil _ _ (by simp)]
      simp only [List.map_nil, List.nil_append, obs, List.length_nil]
      constructor
      · rintro ⟨ln, hln, -, h⟩
        rw [omPerm_iff (qs := [(nn, ln, 4)]) (src := some (cellsList _)) (by simp) (by simpa using hln)
          (by simp) (some (⟨S0, (blk.map Prod.fst).map (·, dsObserve)⟩ : Fs).perm) (by rw [← packPend_obs]; rfl),
          startOf_some] at h
        obtain ⟨-, h⟩ := h
        exact (omRet_iff rd cur rets _ _).mp h
      · intro h
        refine ⟨_, ofK_isInK (nn.limb 2), ofK_isInK _, ?_⟩
        rw [omPerm_iff (qs := [(nn, ofK (nn.limb 2), 4)]) (src := some (cellsList _)) (by simp)
          (by simpa using ofK_isInK _) (by simp) (some (⟨S0, (blk.map Prod.fst).map (·, dsObserve)⟩ : Fs).perm)
          (by rw [← packPend_obs]; rfl), startOf_some]
        exact ⟨by simp, (omRet_iff rd cur rets _ _).mpr h⟩
    · simp only [OmW, h4, ↓reduceIte, OmNonce]
      constructor
      · rintro ⟨nn, hn, ln, hln, -, h⟩
        have hk2 : ∀ q ∈ obs blk ++ [(nn, ln, 4)], IsInK q.2.1 := by
          simp only [List.mem_append, List.mem_singleton]
          rintro q (hq | rfl)
          exacts [obs_isInK hk q hq, hln]
        rw [omPerm_iff (by simp [obs]; omega) hk2 (by simp [obs]) st hs] at h
        obtain ⟨hq, h⟩ := h
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at hq
        rw [obs_honest] at hq
        refine ⟨hq.1, nn, hn, startOf_congr st (fun S0 ↦ ?_) |>.mp h⟩
        rw [omFrom_nil _ _ (by simp; omega), show packPend (obs blk ++ [(nn, ln, 4)]) =
          (blk.map Prod.fst).map (·, dsObserve) ++ [(nn, dsPowNonce)] by
            simp [packPend, obs, dsObserve, dsPowNonce]]
        exact omRet_iff rd cur rets _ _
      · rintro ⟨hq, nn, hn, h⟩
        refine ⟨nn, hn, _, ofK_isInK (nn.limb 2), ofK_isInK _, ?_⟩
        have hk2 : ∀ q ∈ obs blk ++ [(nn, ofK (nn.limb 2), 4)], IsInK q.2.1 := by
          simp only [List.mem_append, List.mem_singleton]
          rintro q (hq | rfl)
          exacts [obs_isInK hk q hq, ofK_isInK _]
        have hq2 : ∀ q ∈ obs blk ++ [(nn, ofK (nn.limb 2), 4)], q.2.1 = ofK (q.1.limb 2) := by
          simp only [List.mem_append, List.mem_singleton]
          rintro q (hq' | rfl)
          exacts [obs_honest.mpr hq q hq', rfl]
        rw [omPerm_iff (by simp [obs]; omega) hk2 (by simp [obs]) st hs]
        refine ⟨hq2, startOf_congr st (fun S0 ↦ ?_) |>.mpr h⟩
        rw [omFrom_nil _ _ (by simp; omega), show packPend (obs blk ++ [(nn, ofK (nn.limb 2), 4)]) =
          (blk.map Prod.fst).map (·, dsObserve) ++ [(nn, dsPowNonce)] by
            simp [packPend, obs, dsObserve, dsPowNonce]]
        exact omRet_iff rd cur rets _ _
  | rem + 1, p, blk, src, st, hs, hb, hk => by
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
    have hko : ∀ q ∈ obs blk, IsInK q.2.1 := obs_isInK hk
    -- one word: its hint pinned by the rest
    have hword : ∀ (blk' : List (E × E)) (src' : Option (List E)) (st' : Option KeccakState),
        src' = st'.map cellsList → blk'.length < 4 → (∀ q ∈ blk', IsInK q.2) →
        ∀ x, ((∃ l, IsInK l ∧ IsInK l ∧ LoadHolds rd out p x ∧
          OmW rd fs0 cur out rets (p + 1) (blk' ++ [(x, l)]) rem src') ↔
          (∀ q ∈ blk', q.2 = ofK (q.1.limb 2)) ∧ LoadHolds rd out p x ∧
            ∃ xs : List E, xs.length = rem ∧ ReadsAt rd (cur * gen ^ (p + 1)) xs ∧
              ReadsAt rd (out * gen ^ (p + 1)) xs ∧ ∃ nn, LoadHolds rd cur (p + (rem + 1)) nn ∧
              StartOf rd fs0 st' fun S0 ↦ RetRun rd (omFrom S0 (blk'.map Prod.fst) (x :: xs) nn) fun z ↦
                [challengeOf (omFrom S0 (blk'.map Prod.fst) (x :: xs) nn),
                  powLane (omFrom S0 (blk'.map Prod.fst) (x :: xs) nn), z,
                  cur * word (2 ^ (p + (rem + 1) + 1)) 0] = rets) := by
      intro blk' src' st' hs' hb' hk' x
      have hstep : ∀ l, IsInK l → (OmW rd fs0 cur out rets (p + 1) (blk' ++ [(x, l)]) rem src' ↔
          ((∀ q ∈ blk', q.2 = ofK (q.1.limb 2)) ∧ l = ofK (x.limb 2)) ∧
            ∃ xs : List E, xs.length = rem ∧ ReadsAt rd (cur * gen ^ (p + 1)) xs ∧
              ReadsAt rd (out * gen ^ (p + 1)) xs ∧ ∃ nn, LoadHolds rd cur (p + (rem + 1)) nn ∧
              StartOf rd fs0 st' fun S0 ↦ RetRun rd (omFrom S0 (blk'.map Prod.fst) (x :: xs) nn) fun z ↦
                [challengeOf (omFrom S0 (blk'.map Prod.fst) (x :: xs) nn),
                  powLane (omFrom S0 (blk'.map Prod.fst) (x :: xs) nn), z,
                  cur * word (2 ^ (p + (rem + 1) + 1)) 0] = rets) := fun l hl ↦ by
        rw [omW_iff rd fs0 cur out rets rem (p + 1) (blk' ++ [(x, l)]) src' st' hs' (by simp; omega)
          (fun q hq ↦ by
            rcases List.mem_append.mp hq with hq | hq
            exacts [hk' q hq, by rw [List.mem_singleton.mp hq]; exact hl])]
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, e1,
          List.map_append, List.map_singleton]
        refine and_congr_right fun _ ↦ exists_congr fun xs ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun nn ↦ and_congr_right fun _ ↦ ?_
        refine startOf_congr st' fun S0 ↦ ?_
        rw [omFrom_cons _ _ (by simp; omega)]
      constructor
      · rintro ⟨l, hl, -, ho, h⟩
        obtain ⟨⟨hq, -⟩, h⟩ := (hstep l hl).mp h
        exact ⟨hq, ho, h⟩
      · rintro ⟨hq, ho, h⟩
        exact ⟨_, ofK_isInK _, ofK_isInK _, ho, (hstep _ (ofK_isInK _)).mpr ⟨⟨hq, rfl⟩, h⟩⟩
    by_cases h4 : blk.length = 4
    · simp only [OmW, h4, ↓reduceIte]
      rw [omPerm_iff (by simp [obs, h4]) hko (by simp [obs, h4]) st hs, obs_honest]
      refine and_congr_right fun hq ↦ ?_
      simp only [← startOf_exists, ← startOf_and]
      refine startOf_congr st fun S0 ↦ ?_
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      have := hword [] (some (cellsList (⟨S0, packPend (obs blk)⟩ : Fs).perm))
        (some (⟨S0, packPend (obs blk)⟩ : Fs).perm) rfl (by simp) (by simp) x
      simp only [List.nil_append] at this
      rw [this]
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, startOf_some,
        List.map_nil]
      refine and_congr_right fun _ ↦ exists_congr fun xs ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun nn ↦ and_congr_right fun _ ↦ ?_
      rw [omFrom_full S0 _ (by simpa using h4), packPend_obs]
    · simp only [OmW, h4, ↓reduceIte]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨hq, ho, h⟩ := (hword blk src st hs (by omega) hk x).mp h
        exact ⟨hq, x, hx, ho, h⟩
      · rintro ⟨hq, x, hx, ho, h⟩
        exact ⟨x, hx, (hword blk src st hs (by omega) hk x).mpr ⟨hq, ho, h⟩⟩

/-- A deployed `opening_message__L{n}_L1`'s condition as `OmW` is its meaning. -/
private theorem om_iff (n : ℕ) (hn : n + 1 < 64) (rd : Reader) (rets : List E) {fs0 cur out : E} {C : Prop}
    (h : C ↔ OmW rd fs0 cur out rets 0 [] n none) : C ↔ MeaningOpeningMessage n 1 rd [fs0, cur, out] rets := by
  rw [h, omW_iff rd fs0 cur out rets n 0 [] none none rfl (by simp) (by simp), MeaningOpeningMessage]
  simp only [StartOf, retRun_iff, pow_zero, mul_one, zero_add, ↓reduceIte, true_implies,
    word_two_pow hn, omFrom, List.map_nil, Fs.ofWords, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, true_and]
  constructor
  · rintro ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr⟩
    exact ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr.symm⟩
  · rintro ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr⟩
    exact ⟨xs, hl, h1, h2, nn, hn, ws, hw, p, hp, hr.symm⟩

private theorem om_holds_2 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (2, 1)) args rets ↔ MeaningOpeningMessage 2 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (n := omName (2, 1)) (j := idx% «opening_message__L2_L1»)
    (f := fn% «opening_message__L2_L1») (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, word_y_inv, -keccakWrites_all] <;>
    first | exact om_iff 2 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_4 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (4, 1)) args rets ↔ MeaningOpeningMessage 4 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (n := omName (4, 1)) (j := idx% «opening_message__L4_L1»)
    (f := Fn.«opening_message__L4_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, word_y_inv, -keccakWrites_all] <;>
    first | exact om_iff 4 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_8 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (8, 1)) args rets ↔ MeaningOpeningMessage 8 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (n := omName (8, 1)) (j := idx% «opening_message__L8_L1»)
    (f := Fn.«opening_message__L8_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, word_y_inv, -keccakWrites_all] <;>
    first | exact om_iff 8 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_16 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (16, 1)) args rets ↔ MeaningOpeningMessage 16 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (n := omName (16, 1)) (j := idx% «opening_message__L16_L1»)
    (f := Fn.«opening_message__L16_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, word_y_inv, -keccakWrites_all] <;>
    first | exact om_iff 16 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

private theorem om_holds_32 (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd (omName (32, 1)) args rets ↔ MeaningOpeningMessage 32 1 rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (n := omName (32, 1)) (j := idx% «opening_message__L32_L1»)
    (f := Fn.«opening_message__L32_L1».core) (by kernel_rfl) (by decide +kernel))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨out, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_y_sq, word_y_inv, -keccakWrites_all] <;>
    first | exact om_iff 32 (by decide) rd rets (by kernel_rfl) | exact Iff.rfl

/-- `opening_message__L{n}_L{nonce}`'s core IR is its meaning, for every deployed message. -/
def opening_message_Spec : Prop := opening_message_SpecP coreProgram

/-- **`opening_message`'s core IR is its meaning**, for every deployed message. -/
theorem opening_message_holds : opening_message_Spec := by
  intro p hp
  simp only [omDeployed, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact om_holds_2
  · exact om_holds_4
  · exact om_holds_8
  · exact om_holds_16
  · exact om_holds_32

end
end LeanVM.Guest.B1
