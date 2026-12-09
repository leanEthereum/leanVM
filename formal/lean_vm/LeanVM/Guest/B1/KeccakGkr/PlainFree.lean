/-
  LeanVM.Guest.B1.KeccakGkr.PlainFree

  `keccak_plain_rounds`, completely, on a free reader: the stream words at the cursor and any
  challenge words at the point make the relation hold, for every returned token.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.Plain
import Mathlib.Data.List.GetD

/-!
# `keccak_plain_rounds` on a free reader

On a free reader (`rd.free = true`) each permutation holds whatever words it writes (`PermR`), so
the rounds hold for any challenges stored at the point (`plainRunR_freeT`); the claim is then
`plainVal` of the rounds and the challenges, and on the challenges the specification squeezes it is
`plainRun`'s (`plainRun_eq_plainVal`). `keccak_plain_rounds_free`: both specializations, for every
returned token.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The claim after plain rounds on the challenges `chs`: each round `c₀ + c·((claim + c₂) + c·c₂)`. -/
def plainVal : List (E × E) → List E → E → E
  | (c0, c2) :: rest, r :: chs, v => plainVal rest chs (c0 + r * ((v + c2) + r * c2))
  | _, _, v => v

/-- On the challenges it squeezes, `plainRun`'s claim is `plainVal`'s. -/
theorem plainRun_eq_plainVal : ∀ (rounds : List (E × E)) (v : E) (s : Fs),
    (plainRun rounds v s).2.1 = plainVal rounds (plainRun rounds v s).1 v
  | [], _, _ => rfl
  | (c0, c2) :: rest, v, s => by
    simp only [plainRun, plainVal]
    exact plainRun_eq_plainVal rest _ _

/-- Pairs read in order from `p`, one at a time. -/
theorem pairs_of_readsAt {rd : K → Option E} {p : E} : ∀ (ms : List (E × E)) (o : ℕ),
    ReadsAt rd (p * gen ^ o) (ms.flatMap fun m ↦ [m.1, m.2]) →
    ∀ q < ms.length, LoadHolds rd p (o + 2 * q) (ms.getD q (0, 0)).1 ∧
      LoadHolds rd p (o + 2 * q + 1) (ms.getD q (0, 0)).2
  | [], _, _, q, hq => absurd hq (by simp)
  | (g1, g2) :: ms, o, h, q, hq => by
    rw [List.flatMap_cons, show [(g1, g2).1, (g1, g2).2] = [g1, g2] from rfl, List.cons_append,
      List.cons_append, List.nil_append] at h
    rcases q with _ | q
    · have h0 := h 0 (by simp)
      have h1 := h 1 (by simp)
      simp only [loadHolds_mul_gen_pow] at h0 h1
      exact ⟨by simpa using h0, by simpa using h1⟩
    · have ih := pairs_of_readsAt ms (o + 2) (fun k hk ↦ by
        have := h (k + 2) (by simpa using hk)
        rw [loadHolds_mul_gen_pow] at this ⊢
        simpa [show o + (k + 2) = o + 2 + k by omega] using this) q (by simpa using hq)
      simp only [List.getD_cons_succ]
      rw [show o + 2 * (q + 1) = o + 2 + 2 * q by omega]
      exact ih

/-- **Plain rounds on a free reader**: from round `i`, the stream words `rounds` at the cursor
and any challenges `chs` at the point; every permutation writes `t'` as its token. -/
theorem plainRunR_freeT {rd : Reader} (hf : rd.free = true) {cur point : E} {k : E → E → Prop}
    (t' : E) : ∀ (n : ℕ) (pre : List E) (i : ℕ) (t v : E) (rounds : List (E × E)) (chs : List E),
      rounds.length = n → chs.length = n →
      (∀ j < n, LoadHolds rd cur (2 * (i + j)) (rounds.getD j (0, 0)).1 ∧
        LoadHolds rd cur (2 * (i + j) + 1) (rounds.getD j (0, 0)).2 ∧
        LoadHolds rd point (i + j) (chs.getD j 0)) →
      k (if n = 0 then t else t') (plainVal rounds chs v) →
      PlainRunR rd cur point n pre i t v k
  | 0, _, _, t, v, rounds, chs, hr, _, _, hk => by
    rw [List.length_eq_zero_iff.mp hr] at hk
    exact hk
  | n + 1, pre, i, t, v, rounds, chs, hr, hc, hm, hk => by
    match rounds, chs, hr, hc with
    | (c0, c2) :: rounds, r :: chs, hr, hc =>
      obtain ⟨l0, l2, lr⟩ := hm 0 (by omega)
      simp only [Nat.add_zero, List.getD_cons_zero] at l0 l2 lr
      refine ⟨c0, c2, l0, l2, r, 0, t', Or.inl hf, lr, ?_⟩
      refine plainRunR_freeT hf t' n [] (i + 1) t' _ rounds chs (by simpa using hr)
        (by simpa using hc) (fun j hj ↦ ?_) ?_
      · have := hm (j + 1) (by omega)
        simp only [List.getD_cons_succ] at this
        rwa [show i + 1 + j = i + (j + 1) by omega]
      · simpa [plainVal] using hk

/-- **`keccak_plain_rounds`' meaning on a free reader**: `n > 0` rounds of stream words at the
cursor, any challenges at the point; it returns any token, the cursor `2n` words on and
`plainVal` of the rounds and the challenges. -/
theorem meaningPlainRounds_free {rd : Reader} (hf : rd.free = true) {n : ℕ} (hn : 0 < n)
    {fs0 cur value point tabs : E} (t' : E) {rounds : List (E × E)} {chs : List E}
    (hrl : rounds.length = n) (hcl : chs.length = n)
    (hcur : ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2])) (hpt : ReadsAt rd point chs) :
    MeaningPlainRounds n rd [fs0, cur, value, point, tabs]
      [t', cur * gen ^ (2 * n), plainVal rounds chs value] := by
  have hcur' := pairs_of_readsAt (p := cur) rounds 0 (by simpa using hcur)
  refine plainRunR_freeT hf t' n _ 0 fs0 value rounds chs hrl hcl (fun j hj ↦ ?_) ?_
  · obtain ⟨a, b⟩ := hcur' j (by omega)
    refine ⟨by simpa using a, by simpa using b, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa using hpt j (by omega)
  · simp [Nat.pos_iff_ne_zero.mp hn]

/-- **`keccak_plain_rounds` is complete on a free reader**: both specializations hold of the stream
words at the cursor and any challenges at the point, for every returned token. -/
theorem keccak_plain_rounds_free {n : ℕ} (hn : n ∈ [4, 6]) {rd : Reader} (hf : rd.free = true)
    {fs0 cur value point tabs : E} (t' : E) {rounds : List (E × E)} {chs : List E}
    (hrl : rounds.length = n) (hcl : chs.length = n)
    (hcur : ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2])) (hpt : ReadsAt rd point chs) :
    coreProgram.Rel rd (plainName n) [fs0, cur, value, point, tabs]
      [t', cur * gen ^ (2 * n), plainVal rounds chs value] :=
  (keccak_plain_rounds_holds n hn rd _ _).mpr
    (meaningPlainRounds_free hf (by simp at hn; omega) t' hrl hcl hcur hpt)

end
end LeanVM.Guest.B1.VerifySub
