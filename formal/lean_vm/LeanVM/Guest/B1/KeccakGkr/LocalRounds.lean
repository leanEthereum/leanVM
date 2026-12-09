/-
  LeanVM.Guest.B1.KeccakGkr.LocalRounds

  The eleven rounds over the bit position in `keccak_layer`: a uniform template, and
  that it computes `localRunF` on the carried sponge.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerSpec
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The rounds over the bit position

Round `i` from the value `a`: `c₀`, `c₂`, `c₃` read at `cur + 3i ..` (`fs_next` into `a`, `a + 3`,
`a + 6`), one `KECCAK` atom on the three rate pairs and the zero cells `z`, `z + 1` of the padding
run, continuing the token `tok`: the challenge, its output `a + 9`, stored at `local[i]`, the next
token `a + 11`, and the claim `c₀ + c·(v + (1 + c)(c₂ + (1 + c)c₃))` at `a + 19`, which is
`polyEval [c₀, v + c₂ + c₃, c₂, c₃] c` in characteristic two (`localRoundT`, `localRoundsT`: round
`i` at `a₀ + 20i`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- Round `i` of the bit-position sumcheck, from the value `a`. -/
def localRoundT (cur loc vIn tok : V) (z i a : ℕ) : List Stmt :=
  fsNextT cur (3 * i) a ⧺ fsNextT cur (3 * i + 1) (a + 3) ⧺ fsNextT cur (3 * i + 2) (a + 6) ⧺
    [permA (permIns 3 [.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7), .n (a + 8)] z)
      tok [.n (a + 9), .n (a + 10), .n (a + 11)]] ⧺
    [.atom (.load (.n (a + 9)) loc i), .atom (.const (.n (a + 12)) (word 1 0)),
      .atom (.add (.n (a + 13)) (.n (a + 12)) (.n (a + 9))),
      .atom (.mul (.n (a + 14)) (.n (a + 13)) (.n (a + 6))),
      .atom (.add (.n (a + 15)) (.n (a + 3)) (.n (a + 14))),
      .atom (.mul (.n (a + 16)) (.n (a + 13)) (.n (a + 15))),
      .atom (.add (.n (a + 17)) vIn (.n (a + 16))),
      .atom (.mul (.n (a + 18)) (.n (a + 9)) (.n (a + 17))),
      .atom (.add (.n (a + 19)) (.n a) (.n (a + 18)))]

/-- The `n` rounds from `a₀`: round `0` on the record's claim `vIn` and token `tok`, round `i + 1`
on round `i`'s. -/
def localRoundsT (cur loc vIn tok : V) (z a0 : ℕ) (n : ℕ) : List Stmt :=
  ((List.range n).map fun i ↦
    localRoundT cur loc (if i = 0 then vIn else .n (a0 + 20 * (i - 1) + 19))
      (if i = 0 then tok else .n (a0 + 20 * (i - 1) + 11)) z i (a0 + 20 * i)).flatten

/-- What a round's statements ask of a valuation. -/
structure LocalRoundOk (rd : Reader) (σ : Val) (cur loc vIn tok : V) (z i a : ℕ) : Prop where
  ld0 : LoadHolds rd (σ cur) (3 * i) (σ (.n a))
  pk0 : FsPackOk σ (.n a) (a + 1) dsObserve
  ld2 : LoadHolds rd (σ cur) (3 * i + 1) (σ (.n (a + 3)))
  pk2 : FsPackOk σ (.n (a + 3)) (a + 3 + 1) dsObserve
  ld3 : LoadHolds rd (σ cur) (3 * i + 2) (σ (.n (a + 6)))
  pk3 : FsPackOk σ (.n (a + 6)) (a + 6 + 1) dsObserve
  kc : PermR rd (σ tok) [σ (.n (a + 1)), σ (.n (a + 2)), σ (.n (a + 4)), σ (.n (a + 5)),
    σ (.n (a + 7)), σ (.n (a + 8)), σ (.n z), σ (.n (z + 1)), σ (.n z)] (σ (.n (a + 9)))
    (σ (.n (a + 10))) (σ (.n (a + 11)))
  st : LoadHolds rd (σ loc) i (σ (.n (a + 9)))
  v : σ (.n (a + 19)) = σ (.n a) + σ (.n (a + 9)) * (σ vIn + (1 + σ (.n (a + 9))) *
    (σ (.n (a + 3)) + (1 + σ (.n (a + 9))) * σ (.n (a + 6))))

theorem holds_localRoundT {cur loc vIn tok : V} {z i a : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (localRoundT cur loc vIn tok z i a) next kret) :
    LocalRoundOk rd σ cur loc vIn tok z i a ∧ next := by
  simp only [localRoundT, holdsList_append, holds_fsNextT] at h
  obtain ⟨⟨l0, p0⟩, ⟨l2, p2⟩, ⟨l3, p3⟩, h⟩ := h
  rw [holds_permA (by rfl)] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨kc, st, e25, e26, e27, e28, e29, e30, e31, e32, hn⟩ := h
  refine ⟨⟨l0, p0, l2, p2, l3, p3, kc, st, ?_⟩, hn⟩
  rw [e32, e31, e30, e29, e28, e27, e26, e25, word_one]

/-- The guest's claim update is the round polynomial's value (characteristic two). -/
theorem local_value (c0 c2 c3 v c : E) :
    c0 + c * (v + (1 + c) * (c2 + (1 + c) * c3)) = polyEval [c0, v + sumE [c2, c3], c2, c3] c := by
  have h2 : (2 : E) = 0 := by rw [show (2 : E) = 1 + 1 by norm_num]; exact e_add_self 1
  simp only [polyEval, sumE, List.foldl, List.foldr]
  linear_combination (c * c * c3) * h2

/-- **A squeeze of three read words** on the zero cells: the challenge and the next token. -/
theorem sq3_perm (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {a z : ℕ} {t c d t' : E}
    {S : KeccakState} (p1 : FsPackOk σ (.n a) (a + 1) dsObserve)
    (p2 : FsPackOk σ (.n (a + 3)) (a + 3 + 1) dsObserve)
    (p3 : FsPackOk σ (.n (a + 6)) (a + 6 + 1) dsObserve) (hz0 : σ (.n z) = 0)
    (hz1 : σ (.n (z + 1)) = 0)
    (hk : PermR rd t [σ (.n (a + 1)), σ (.n (a + 2)), σ (.n (a + 4)), σ (.n (a + 5)),
      σ (.n (a + 7)), σ (.n (a + 8)), σ (.n z), σ (.n (z + 1)), σ (.n z)] c d t')
    (ht : rd.TokenOf t S) :
    c = ((⟨S, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))] dsObserve).squeeze.1 ∧
      rd.TokenOf t' ((⟨S, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))]
        dsObserve).squeeze.2.state ∧
      ((⟨S, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))]
        dsObserve).squeeze.2.pend = [] := by
  have hm : [σ (.n (a + 1)), σ (.n (a + 2)), σ (.n (a + 4)), σ (.n (a + 5)), σ (.n (a + 7)),
      σ (.n (a + 8)), σ (.n z), σ (.n (z + 1)), σ (.n z)] =
      obsMsgs [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))] dsObserve := by
    rw [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, hz0, hz1]
    rfl
  rw [hm] at hk
  exact hk.absorbSqueeze hf hrows (by simp) ht

/-- `localRunF`'s first round. -/
theorem localRunF_cons (c0 c2 c3 v : E) (ms : List (E × E × E)) (s : Fs) :
    localRunF ((c0, c2, c3) :: ms) v s =
      (((s.absorbAll [c0, c2, c3] dsObserve).squeeze.1 :: (localRunF ms (polyEval
          [c0, v + sumE [c2, c3], c2, c3] (s.absorbAll [c0, c2, c3] dsObserve).squeeze.1)
          (s.absorbAll [c0, c2, c3] dsObserve).squeeze.2).1.1,
        (localRunF ms (polyEval [c0, v + sumE [c2, c3], c2, c3]
          (s.absorbAll [c0, c2, c3] dsObserve).squeeze.1)
          (s.absorbAll [c0, c2, c3] dsObserve).squeeze.2).1.2),
        (localRunF ms (polyEval [c0, v + sumE [c2, c3], c2, c3]
          (s.absorbAll [c0, c2, c3] dsObserve).squeeze.1)
          (s.absorbAll [c0, c2, c3] dsObserve).squeeze.2).2) := rfl

/-- `localRunF` of a prefix, then one more round. -/
theorem localRunF_snoc : ∀ (ms : List (E × E × E)) (m : E × E × E) (v : E) (s : Fs),
    localRunF (ms ++ [m]) v s =
      (((localRunF ms v s).1.1 ++ [((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2]
          dsObserve).squeeze.1],
        polyEval [m.1, (localRunF ms v s).1.2 + sumE [m.2.1, m.2.2], m.2.1, m.2.2]
          ((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2] dsObserve).squeeze.1),
        ((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2] dsObserve).squeeze.2)
  | [], (c0, c2, c3), v, s => rfl
  | (d0, d2, d3) :: ms, m, v, s => by
    rw [List.cons_append, localRunF_cons, localRunF_cons, localRunF_snoc ms m]
    simp only [List.cons_append]

theorem localRoundsT_succ (cur loc vIn tok : V) (z a0 n : ℕ) :
    localRoundsT cur loc vIn tok z a0 (n + 1) = localRoundsT cur loc vIn tok z a0 n ++
      localRoundT cur loc (if n = 0 then vIn else .n (a0 + 20 * (n - 1) + 19))
        (if n = 0 then tok else .n (a0 + 20 * (n - 1) + 11)) z n (a0 + 20 * n) := by
  simp [localRoundsT, List.range_succ, List.map_append, List.flatten_append]

theorem localRunF_length : ∀ (ms : List (E × E × E)) (v : E) (s : Fs),
    (localRunF ms v s).1.1.length = ms.length
  | [], _, _ => rfl
  | (c0, c2, c3) :: ms, v, s => by
    simp only [localRunF, List.length_cons, localRunF_length ms]

theorem flatMap_triples_length (ms : List (E × E × E)) :
    (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2]).length = 3 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [List.flatMap_cons, ih]; ring

/-- **The rounds compute `localRunF`**, on a table's reader from a token naming `S`: the messages
read from the cursor, the challenges stored at `local`, the last claim (`a₀ + 20(n-1) + 19`), and
the last token (`a₀ + 20(n-1) + 11`) naming the state after, nothing waiting. -/
theorem localRounds_run (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {cur loc vIn tok : V}
    {z a0 : ℕ} {S : KeccakState} (ht : rd.TokenOf (σ tok) S) (hz0 : σ (.n z) = 0)
    (hz1 : σ (.n (z + 1)) = 0) :
    ∀ (n : ℕ) {next : Prop} {kret : List E → Prop}, 1 ≤ n →
    Stmt.HoldsList C rd σ (localRoundsT cur loc vIn tok z a0 n) next kret →
    (∃ msgs : List (E × E × E), msgs.length = n ∧
      ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) ∧
      ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨S, []⟩).1.1 ∧
      (localRunF msgs (σ vIn) ⟨S, []⟩).1.2 = σ (.n (a0 + 20 * (n - 1) + 19)) ∧
      (localRunF msgs (σ vIn) ⟨S, []⟩).2.pend = [] ∧
      rd.TokenOf (σ (.n (a0 + 20 * (n - 1) + 11))) (localRunF msgs (σ vIn) ⟨S, []⟩).2.state) ∧
      next
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, next, kret, _, h => by
    rw [localRoundsT_succ, holdsList_append] at h
    -- the earlier rounds, then round `n`
    have step : ∀ (msgs : List (E × E × E)) (vI tI : V),
        msgs.length = n → ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) →
        ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨S, []⟩).1.1 →
        (localRunF msgs (σ vIn) ⟨S, []⟩).1.2 = σ vI →
        (localRunF msgs (σ vIn) ⟨S, []⟩).2.pend = [] →
        rd.TokenOf (σ tI) (localRunF msgs (σ vIn) ⟨S, []⟩).2.state →
        LocalRoundOk rd σ cur loc vI tI z n (a0 + 20 * n) →
        ∃ msgs' : List (E × E × E), msgs'.length = n + 1 ∧
          ReadsAt rd (σ cur) (msgs'.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) ∧
          ReadsAt rd (σ loc) (localRunF msgs' (σ vIn) ⟨S, []⟩).1.1 ∧
          (localRunF msgs' (σ vIn) ⟨S, []⟩).1.2 = σ (.n (a0 + 20 * (n + 1 - 1) + 19)) ∧
          (localRunF msgs' (σ vIn) ⟨S, []⟩).2.pend = [] ∧
          rd.TokenOf (σ (.n (a0 + 20 * (n + 1 - 1) + 11)))
            (localRunF msgs' (σ vIn) ⟨S, []⟩).2.state := by
      intro msgs vI tI hl hr hs hv hpe htk ok
      set a := a0 + 20 * n with ha
      have hsp := Fs.eq_of_pend hpe
      obtain ⟨q1, q2, q3⟩ := sq3_perm hf hrows ok.pk0 ok.pk2 ok.pk3 hz0 hz1 ok.kc htk
      refine ⟨msgs ++ [(σ (.n a), σ (.n (a + 3)), σ (.n (a + 6)))], by simp [hl], ?_, ?_, ?_, ?_,
        ?_⟩
      · rw [List.flatMap_append, readsAt_append, flatMap_triples_length, hl]
        refine ⟨hr, fun k hk => ?_⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
          List.length_nil] at hk
        rw [loadHolds_mul_gen_pow]
        interval_cases k
        · simpa using ok.ld0
        · simpa using ok.ld2
        · simpa using ok.ld3
      · rw [localRunF_snoc, hsp, readsAt_append, localRunF_length, hl]
        refine ⟨hs, fun k hk => ?_⟩
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        rw [loadHolds_mul_gen_pow, Nat.add_zero, ← q1]
        exact ok.st
      · rw [localRunF_snoc, hsp, hv, ← q1, ← local_value, ← ok.v]
        congr 3
      · rw [localRunF_snoc, hsp]
        exact q3
      · rw [localRunF_snoc, hsp]
        simpa using q2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [localRoundsT, List.range_zero, List.map_nil, List.flatten_nil, Stmt.HoldsList,
        ↓reduceIte] at h
      obtain ⟨ok, hnext⟩ := holds_localRoundT h
      exact ⟨step [] vIn tok rfl (readsAt_nil _ _) (readsAt_nil _ _) rfl rfl ht
        (by simpa using ok), hnext⟩
    · obtain ⟨⟨msgs, hl, hr, hs, hv, hpe, htk⟩, hround⟩ :=
        localRounds_run hf hrows ht hz0 hz1 n hn h
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte] at hround
      obtain ⟨ok, hnext⟩ := holds_localRoundT hround
      exact ⟨step msgs _ _ hl hr hs hv hpe htk ok, hnext⟩

end
end LeanVM.Guest.B1.VerifySub
