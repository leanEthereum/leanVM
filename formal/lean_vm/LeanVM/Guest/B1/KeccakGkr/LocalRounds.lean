/-
  LeanVM.Guest.B1.KeccakGkr.LocalRounds

  The eleven rounds over the bit position in `keccak_layer`: a uniform template, and
  that it computes `localRunF` on the carried sponge.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerSpec
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import LeanVM.Guest.B1.Tables.Perms

/-!
# The rounds over the bit position

Round `i` from the value `a`: `c₀`, `c₂`, `c₃` read at `cur + 3i ..` (`fs_next` into `a`, `a + 9`,
`a + 18`), `pre` (round `0`: the loads of the state's cells through the record's pointer), the
tail run `tail3T` from `c - 4` (the third word's cells, two zeros), one `KECCAK` atom on the two
first rate pairs, the tail run, the capacity values `cap` (the record's state's, then the run
before's cells `8..12`) and its value slots at the padding run's zeros `z`, `z + 1`, its output run
from `c`: the challenge `c + 15` (`challengeT`), stored at `local[i]`, and the claim
`c₀ + c·(v + (1 + c)(c₂ + (1 + c)c₃))` at `c + 23`, which is `polyEval [c₀, v + c₂ + c₃, c₂, c₃] c`
in characteristic two (`localRoundT`). Round `0` from `a₀`, its run from `c₀`; round `i + 1` from
`c₀ + 24 + 55i`, its run thirty-one values on (`lrA`, `lrC`, `localRoundsT`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The rate values of a squeeze of three read words from `a` (`fs_next` into `a`, `a + 9`,
`a + 18`), the third word's cells read from the tail run `t` (`tail3T`). -/
def rate3 (a t : ℕ) : List V :=
  rateIns 3 [.n (a + 6), .n (a + 8), .n (a + 15), .n (a + 17), .n (a + 24), .n (a + 26)] t

/-- Round `i` of the bit-position sumcheck, from the value `a`, its run from `c`. -/
def localRoundT (cur loc vIn : V) (pre : List Stmt) (cap : List V) (z i a c : ℕ) : List Stmt :=
  fsNextT cur (3 * i) a ⧺ fsNextT cur (3 * i + 1) (a + 9) ⧺ fsNextT cur (3 * i + 2) (a + 18) ⧺ pre ⧺
    tail3T (.n (a + 24)) (.n (a + 26)) (c - 4) ⧺ [permA (rate3 a (c - 4) ++ cap) (vRun c 13) z] ⧺
    challengeT (.n c) (.n (c + 1)) (c + 13) ⧺
    [.atom (.load (.n (c + 15)) loc i), .atom (.const (.n (c + 16)) (word 1 0)),
      .atom (.add (.n (c + 17)) (.n (c + 16)) (.n (c + 15))),
      .atom (.mul (.n (c + 18)) (.n (c + 17)) (.n (a + 18))),
      .atom (.add (.n (c + 19)) (.n (a + 9)) (.n (c + 18))),
      .atom (.mul (.n (c + 20)) (.n (c + 17)) (.n (c + 19))),
      .atom (.add (.n (c + 21)) vIn (.n (c + 20))),
      .atom (.mul (.n (c + 22)) (.n (c + 15)) (.n (c + 21))),
      .atom (.add (.n (c + 23)) (.n a) (.n (c + 22)))]

/-- Round `i`'s first value. -/
def lrA (a0 c0 i : ℕ) : ℕ := if i = 0 then a0 else c0 + 24 + 55 * (i - 1)

/-- Round `i`'s output run. -/
def lrC (a0 c0 i : ℕ) : ℕ := if i = 0 then c0 else lrA a0 c0 i + 31

/-- The `n` rounds from `a₀`: round `0` on the record's claim `vIn`, after `pre0`, on the capacity
`cap0`; round `i + 1` on round `i`'s claim and run. -/
def localRoundsT (cur loc vIn : V) (pre0 : List Stmt) (cap0 : List V) (z a0 c0 : ℕ) (n : ℕ) :
    List Stmt :=
  ((List.range n).map fun i ↦
    localRoundT cur loc (if i = 0 then vIn else .n (lrC a0 c0 (i - 1) + 23))
      (if i = 0 then pre0 else []) (if i = 0 then cap0 else vRun (lrC a0 c0 (i - 1) + 8) 5)
      z i (lrA a0 c0 i) (lrC a0 c0 i)).flatten

/-- What a round's statements ask of a valuation. -/
structure LocalRoundOk (rd : Reader) (σ : Val) (cur loc vIn : V) (pre : List Stmt) (cap : List V)
    (z i a c : ℕ) : Prop where
  ld0 : LoadHolds rd (σ cur) (3 * i) (σ (.n a))
  pk0 : FsPackOk σ (.n a) (a + 1) dsObserve
  ld2 : LoadHolds rd (σ cur) (3 * i + 1) (σ (.n (a + 9)))
  pk2 : FsPackOk σ (.n (a + 9)) (a + 9 + 1) dsObserve
  ld3 : LoadHolds rd (σ cur) (3 * i + 2) (σ (.n (a + 18)))
  pk3 : FsPackOk σ (.n (a + 18)) (a + 18 + 1) dsObserve
  pre : ∀ x, Stmt.atom x ∈ pre → x.Holds rd σ
  tl : Tail3Ok σ (.n (a + 24)) (.n (a + 26)) (c - 4)
  kc : (Atom.keccak (rate3 a (c - 4) ++ cap ++ zeroSlots z) (vRun c 13) fsFlags).Holds rd σ
  ch : ChallengeOk σ (.n c) (.n (c + 1)) (c + 13)
  st : LoadHolds rd (σ loc) i (σ (.n (c + 15)))
  v : σ (.n (c + 23)) = σ (.n a) + σ (.n (c + 15)) * (σ vIn + (1 + σ (.n (c + 15))) *
    (σ (.n (a + 9)) + (1 + σ (.n (c + 15))) * σ (.n (a + 18))))

theorem holds_localRoundT {cur loc vIn : V} {pre : List Stmt} (hpre : AllAtoms pre) {cap : List V}
    {z i a c : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (localRoundT cur loc vIn pre cap z i a c) next kret) :
    LocalRoundOk rd σ cur loc vIn pre cap z i a c ∧ next := by
  simp only [localRoundT, holdsList_append, holds_fsNextT] at h
  obtain ⟨⟨l0, p0⟩, ⟨l2, p2⟩, ⟨l3, p3⟩, h⟩ := h
  obtain ⟨hp, h⟩ := (holdsList_atoms hpre _ _).1 h
  rw [holds_tail3T] at h
  simp only [permA, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨tl, kc, h⟩ := h
  rw [holds_challengeT] at h
  simp only [Atom.Holds] at h
  obtain ⟨ch, st, e25, e26, e27, e28, e29, e30, e31, e32, hn⟩ := h
  refine ⟨⟨l0, p0, l2, p2, l3, p3, hp, tl, kc, ch, st, ?_⟩, hn⟩
  rw [e32, e31, e30, e29, e28, e27, e26, e25, word_one]

/-- The guest's claim update is the round polynomial's value (characteristic two). -/
theorem local_value (c0 c2 c3 v c : E) :
    c0 + c * (v + (1 + c) * (c2 + (1 + c) * c3)) = polyEval [c0, v + sumE [c2, c3], c2, c3] c := by
  have h2 : (2 : E) = 0 := by rw [show (2 : E) = 1 + 1 by norm_num]; exact e_add_self 1
  simp only [polyEval, sumE, List.foldl, List.foldr]
  linear_combination (c * c * c3) * h2

/-- **A squeeze of three read words** on the tail run `t`, the zero slots and the capacity of
`S`: the challenge (`challengeT` on the run, at `b + 2`) is the squeeze's, and the run is the
state after. -/
theorem sq3_run {a t z c b : ℕ} {cap : List V} {S : KeccakState}
    (p1 : FsPackOk σ (.n a) (a + 1) dsObserve) (p2 : FsPackOk σ (.n (a + 9)) (a + 9 + 1) dsObserve)
    (p3 : FsPackOk σ (.n (a + 18)) (a + 18 + 1) dsObserve)
    (ht : Tail3Ok σ (.n (a + 24)) (.n (a + 26)) t)
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) (hc : CapV σ cap S)
    (hk : (Atom.keccak (rate3 a t ++ cap ++ zeroSlots z) (vRun c 13) fsFlags).Holds rd σ)
    (hch : ChallengeOk σ (.n c) (.n (c + 1)) b) :
    σ (.n (b + 2)) = ((⟨S, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 9)), σ (.n (a + 18))]
        dsObserve).squeeze.1 ∧
      RunOf σ (vRun c 13) ((⟨S, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 9)), σ (.n (a + 18))]
        dsObserve).squeeze.2.state ∧
      ((⟨S, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 9)), σ (.n (a + 18))]
        dsObserve).squeeze.2.pend = [] := by
  have habs : (⟨S, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 9)), σ (.n (a + 18))] dsObserve =
      ⟨S, [(σ (.n a), dsObserve), (σ (.n (a + 9)), dsObserve), (σ (.n (a + 18)), dsObserve)]⟩ := by
    rw [absorbAll_short _ _ _ (by simp)]
    rfl
  have hcl := permV_cells (by simp [rate3, rateIns, hc.length]) hz hk
  have e1 := fsPackT_cells p1 (hcl _ (by simp [rate3, rateIns]))
  have e2 := fsPackT_cells p2 (hcl _ (by simp [rate3, rateIns]))
  have e3 := fsPackT_cells p3 (by
    have := hcl (.n t) (by simp [rate3, rateIns])
    rwa [ht.1] at this)
  simp only [Prod.ext_iff] at e1 e2 e3
  have hr : (rate3 a t).map σ = rateOf [(σ (.n a), dsObserve), (σ (.n (a + 9)), dsObserve),
      (σ (.n (a + 18)), dsObserve)] := by
    rw [rateOf_three]
    simp only [rate3, rateIns, List.take, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil]
    rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, ← e1.1, ← e1.2, ← e2.1, ← e2.2, ← e3.1, ← e3.2]
  have hrun := permV (s := ⟨S, _⟩) hr hc hz hk
  rw [habs]
  exact ⟨Tables.runOf_challenge hrun hch, hrun, rfl⟩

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

theorem localRoundsT_succ (cur loc vIn : V) (pre0 : List Stmt) (cap0 : List V) (z a0 c0 n : ℕ) :
    localRoundsT cur loc vIn pre0 cap0 z a0 c0 (n + 1) = localRoundsT cur loc vIn pre0 cap0 z a0 c0 n ++
      localRoundT cur loc (if n = 0 then vIn else .n (lrC a0 c0 (n - 1) + 23))
        (if n = 0 then pre0 else []) (if n = 0 then cap0 else vRun (lrC a0 c0 (n - 1) + 8) 5)
        z n (lrA a0 c0 n) (lrC a0 c0 n) := by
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

/-- **The rounds compute `localRunF`** from the state `S`, whose capacity `cap0` holds once `pre0`
does, with the padding run's zeros (the value slots): the messages read from the cursor, the challenges stored at
`local`, the last claim (`lrC (n - 1) + 23`), the last run's cells `8..12` holding the state after,
nothing waiting. -/
theorem localRounds_run {cur loc vIn : V} {pre0 : List Stmt} {cap0 : List V} {z a0 c0 : ℕ}
    {S : KeccakState} (hpre : AllAtoms pre0)
    (hcap : (∀ x, Stmt.atom x ∈ pre0 → x.Holds rd σ) →
      CapV σ cap0 S ∧ σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) :
    ∀ (n : ℕ) {next : Prop} {kret : List E → Prop}, 1 ≤ n →
    Stmt.HoldsList C rd σ (localRoundsT cur loc vIn pre0 cap0 z a0 c0 n) next kret →
    (∃ msgs : List (E × E × E), msgs.length = n ∧
      ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) ∧
      ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨S, []⟩).1.1 ∧
      (localRunF msgs (σ vIn) ⟨S, []⟩).1.2 = σ (.n (lrC a0 c0 (n - 1) + 23)) ∧
      (localRunF msgs (σ vIn) ⟨S, []⟩).2.pend = [] ∧
      CapV σ (vRun (lrC a0 c0 (n - 1) + 8) 5) (localRunF msgs (σ vIn) ⟨S, []⟩).2.state ∧
      σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) ∧ next
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, next, kret, _, h => by
    rw [localRoundsT_succ, holdsList_append] at h
    -- the earlier rounds, then round `n`
    have step : ∀ (msgs : List (E × E × E)) (vI : V) (cap : List V),
        msgs.length = n → ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) →
        ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨S, []⟩).1.1 →
        (localRunF msgs (σ vIn) ⟨S, []⟩).1.2 = σ vI →
        (localRunF msgs (σ vIn) ⟨S, []⟩).2.pend = [] →
        CapV σ cap (localRunF msgs (σ vIn) ⟨S, []⟩).2.state →
        σ (.n z) = 0 → σ (.n (z + 1)) = 0 →
        ∀ {pre : List Stmt}, LocalRoundOk rd σ cur loc vI pre cap z n (lrA a0 c0 n) (lrC a0 c0 n) →
        ∃ msgs' : List (E × E × E), msgs'.length = n + 1 ∧
          ReadsAt rd (σ cur) (msgs'.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) ∧
          ReadsAt rd (σ loc) (localRunF msgs' (σ vIn) ⟨S, []⟩).1.1 ∧
          (localRunF msgs' (σ vIn) ⟨S, []⟩).1.2 = σ (.n (lrC a0 c0 (n + 1 - 1) + 23)) ∧
          (localRunF msgs' (σ vIn) ⟨S, []⟩).2.pend = [] ∧
          CapV σ (vRun (lrC a0 c0 (n + 1 - 1) + 8) 5) (localRunF msgs' (σ vIn) ⟨S, []⟩).2.state ∧
          σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0 := by
      intro msgs vI cap hl hr hs hv hpe hcp hz0 hz1 pre ok
      set a := lrA a0 c0 n with ha
      set c := lrC a0 c0 n with hc
      have hsp := Fs.eq_of_pend hpe
      rw [hsp] at hcp
      obtain ⟨q1, q2, q3⟩ := sq3_run ok.pk0 ok.pk2 ok.pk3 ok.tl ⟨hz0, hz1⟩ hcp ok.kc ok.ch
      replace q1 : σ (.n (c + 15)) = _ := q1
      simp only [Nat.add_sub_cancel]
      refine ⟨msgs ++ [(σ (.n a), σ (.n (a + 9)), σ (.n (a + 18)))], by simp [hl], ?_, ?_, ?_, ?_,
        ?_, hz0, hz1⟩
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
      · rw [localRunF_snoc, hsp]
        exact q3
      · rw [localRunF_snoc, hsp]
        simpa using (runOf_vRun q2).2.2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [localRoundsT, List.range_zero, List.map_nil, List.flatten_nil, Stmt.HoldsList,
        ↓reduceIte] at h
      obtain ⟨ok, hnext⟩ := holds_localRoundT hpre h
      obtain ⟨hcp, hz0, hz1⟩ := hcap ok.pre
      exact ⟨step [] vIn cap0 rfl (readsAt_nil _ _) (readsAt_nil _ _) rfl rfl hcp hz0 hz1 ok,
        hnext⟩
    · obtain ⟨⟨msgs, hl, hr, hs, hv, hpe, hcp, hz0, hz1⟩, hround⟩ :=
        localRounds_run hpre hcap n hn h
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte] at hround
      obtain ⟨ok, hnext⟩ := holds_localRoundT (fun _ h ↦ absurd h (by simp)) hround
      exact ⟨step msgs _ _ hl hr hs hv hpe hcp hz0 hz1 ok, hnext⟩

end
end LeanVM.Guest.B1.VerifySub
