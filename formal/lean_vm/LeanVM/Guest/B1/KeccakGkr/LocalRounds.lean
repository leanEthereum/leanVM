/-
  LeanVM.Guest.B1.KeccakGkr.LocalRounds

  The eleven rounds over the bit position in `keccak_layer`: a uniform template, and
  that it computes `localRunF` on the carried sponge.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.PackRound
public import LeanVM.Guest.B1.KeccakGkr.LayerSpec

/-!
# The rounds over the bit position

Round `i` from the value `a`: `c₀`, `c₂`, `c₃` read at `cur + 4i ..` (`fs_next` into `a`, `a + 3`,
`a + 6`), the nonce at `cur + 4i + 3` (into `a + 9`), one `KECCAK` atom on the four rate pairs and
the capacity writing from `a + 12`, `grind_check` of `grindBits3 = 2` bits on its output
`a + 13`, the challenge, its output `a + 12`, stored at `local[i]`, and the claim
`c₀ + c·(v + (1 + c)(c₂ + (1 + c)c₃))` at `a + 96`, which is `polyEval [c₀, v + c₂ + c₃, c₂, c₃] c`
in characteristic two (`localRoundT`, `localRoundsT`: round `i` at `a₀ + 97i`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- Round `i` of the bit-position sumcheck, from the value `a`. -/
def localRoundT (cur loc vIn tabs : V) (capV : List V) (i a : ℕ) : List Stmt :=
  fsNextT cur (4 * i) a ++ fsNextT cur (4 * i + 1) (a + 3) ++ fsNextT cur (4 * i + 2) (a + 6) ++
    fsNonceT cur (4 * i + 3) (a + 9) ++
    [keccakA ([.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7), .n (a + 8),
        .n (a + 10), .n (a + 11)] ++ capV) ((List.range 13).map fun k ↦ .n (a + 12 + k))] ++
    gcInlineT 2 (a + 25) (.n (a + 13)) tabs ++
    [.atom (.load (.n (a + 12)) loc i), .atom (.const (.n (a + 89)) (word 1 0)),
      .atom (.add (.n (a + 90)) (.n (a + 89)) (.n (a + 12))),
      .atom (.mul (.n (a + 91)) (.n (a + 90)) (.n (a + 6))),
      .atom (.add (.n (a + 92)) (.n (a + 3)) (.n (a + 91))),
      .atom (.mul (.n (a + 93)) (.n (a + 90)) (.n (a + 92))),
      .atom (.add (.n (a + 94)) vIn (.n (a + 93))),
      .atom (.mul (.n (a + 95)) (.n (a + 12)) (.n (a + 94))),
      .atom (.add (.n (a + 96)) (.n a) (.n (a + 95)))]

/-- The `n` rounds from `a₀`: round `0` on the record's claim `vIn` and capacity `capV`, round
`i + 1` on round `i`'s. -/
def localRoundsT (cur loc vIn tabs : V) (capV : List V) (a0 : ℕ) (n : ℕ) : List Stmt :=
  ((List.range n).map fun i ↦
    localRoundT cur loc (if i = 0 then vIn else .n (a0 + 97 * (i - 1) + 96)) tabs
      (if i = 0 then capV else capV' (a0 + 97 * (i - 1) + 20)) i (a0 + 97 * i)).flatten
where
  /-- The capacity cells from `b`. -/
  capV' (b : ℕ) : List V := [.n b, .n (b + 1), .n (b + 2), .n (b + 3), .n (b + 4)]

/-- What a round's statements ask of a valuation, where `grind_check` is sound. -/
structure LocalRoundOk (rd : Reader) (σ : Val) (cur loc vIn : V) (capV : List V) (i a : ℕ) :
    Prop where
  ld0 : LoadHolds rd (σ cur) (4 * i) (σ (.n a))
  pk0 : FsPackOk σ (.n a) (a + 1) dsObserve
  ld2 : LoadHolds rd (σ cur) (4 * i + 1) (σ (.n (a + 3)))
  pk2 : FsPackOk σ (.n (a + 3)) (a + 3 + 1) dsObserve
  ld3 : LoadHolds rd (σ cur) (4 * i + 2) (σ (.n (a + 6)))
  pk3 : FsPackOk σ (.n (a + 6)) (a + 6 + 1) dsObserve
  ldn : LoadHolds rd (σ cur) (4 * i + 3) (σ (.n (a + 9)))
  pkn : FsPackOk σ (.n (a + 9)) (a + 9 + 1) dsPowNonce
  kc : (Atom.keccak ([.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7), .n (a + 8),
    .n (a + 10), .n (a + 11)] ++ capV) ((List.range 13).map fun k ↦ .n (a + 12 + k)) false
      false).Holds rd σ
  pow : ((σ (.n (a + 13))).limb 0).lane.toNat % 2 ^ 2 = 0
  st : LoadHolds rd (σ loc) i (σ (.n (a + 12)))
  v : σ (.n (a + 96)) = σ (.n a) + σ (.n (a + 12)) * (σ vIn + (1 + σ (.n (a + 12))) *
    (σ (.n (a + 3)) + (1 + σ (.n (a + 12))) * σ (.n (a + 6))))

theorem holds_localRoundT {cur loc vIn tabs : V} {capV : List V} {i a : ℕ}
    (hG : GcSoundOn rd 2) (ht : WinTabs rd (σ tabs)) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (localRoundT cur loc vIn tabs capV i a) next kret) :
    LocalRoundOk rd σ cur loc vIn capV i a ∧ next := by
  simp only [localRoundT, holdsList_append, holds_fsNextT, holds_fsNonceT] at h
  obtain ⟨⟨l0, p0⟩, ⟨l2, p2⟩, ⟨l3, p3⟩, ⟨ln, pn⟩, h⟩ := h
  simp only [keccakA, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨kc, h⟩ := h
  obtain ⟨pow, h⟩ := hG ht h
  simp only [Atom.Holds] at h
  obtain ⟨st, e25, e26, e27, e28, e29, e30, e31, e32, hn⟩ := h
  refine ⟨⟨l0, p0, l2, p2, l3, p3, ln, pn, kc, pow, st, ?_⟩, hn⟩
  rw [e32, e31, e30, e29, e28, e27, e26, e25, word_one]

/-- The guest's claim update is the round polynomial's value (characteristic two). -/
theorem local_value (c0 c2 c3 v c : E) :
    c0 + c * (v + (1 + c) * (c2 + (1 + c) * c3)) = polyEval [c0, v + sumE [c2, c3], c2, c3] c := by
  have h2 : (2 : E) = 0 := by rw [show (2 : E) = 1 + 1 by norm_num]; exact e_add_self 1
  simp only [polyEval, sumE, List.foldl, List.foldr]
  linear_combination (c * c * c3) * h2

/-- **A grind after three read words**, the nonce's cells and the capacity: the grind passes
and its challenge and sponge are the outputs `o` and `o + 8 ..`. -/
theorem grind3_atoms {a o : ℕ} {capV : List V} {cap : List E}
    (p1 : FsPackOk σ (.n a) (a + 1) dsObserve) (p2 : FsPackOk σ (.n (a + 3)) (a + 3 + 1) dsObserve)
    (p3 : FsPackOk σ (.n (a + 6)) (a + 6 + 1) dsObserve)
    (pn : FsPackOk σ (.n (a + 9)) (a + 9 + 1) dsPowNonce)
    (hk : (Atom.keccak ([V.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7), .n (a + 8),
      .n (a + 10), .n (a + 11)] ++ capV) ((List.range 13).map fun k ↦ .n (o + k)) false false).Holds rd σ)
    (hpow : ((σ (.n (o + 1))).limb 0).lane.toNat % 2 ^ 2 = 0)
    (hc : capV.map σ = cap) :
    ((⟨cap, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))] dsObserve).GrindOk
        grindBits3 (σ (.n (a + 9))) ∧
      ((⟨cap, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))] dsObserve).grindSqueeze
        grindBits3 (σ (.n (a + 9))) = (σ (.n o),
          ⟨[σ (.n (o + 8)), σ (.n (o + 9)), σ (.n (o + 10)), σ (.n (o + 11)), σ (.n (o + 12))], []⟩) := by
  have s0 := fsNext_scalar p1
  have s2 := fsNext_scalar p2
  have s3 := fsNext_scalar p3
  have sn := fsNonce_scalar pn
  have habs : (⟨cap, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))] dsObserve =
      ⟨cap, [(σ (.n a), dsObserve), (σ (.n (a + 3)), dsObserve), (σ (.n (a + 6)), dsObserve)]⟩ :=
    rfl
  rw [habs]
  refine grind_atom (by rw [grindBits3_eq]; decide) (by simp [rateScalars]) hk ?_
    (by rw [grindBits3_eq]; exact hpow)
  dsimp only [List.cons_append, List.nil_append]
  rw [rateOf_four, ← s0, ← s2, ← s3, ← sn, ← hc]
  rfl

/-- `localRunF`'s first round. -/
theorem localRunF_cons (c0 c2 c3 n v : E) (ms : List (E × E × E × E)) (s : Fs) :
    localRunF ((c0, c2, c3, n) :: ms) v s =
      ((((s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n).1 :: (localRunF ms (polyEval
          [c0, v + sumE [c2, c3], c2, c3] ((s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n).1)
          ((s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n).2).1.1,
        (localRunF ms (polyEval [c0, v + sumE [c2, c3], c2, c3]
          ((s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n).1)
          ((s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n).2).1.2),
        (localRunF ms (polyEval [c0, v + sumE [c2, c3], c2, c3]
          ((s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n).1)
          ((s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n).2).2) := rfl

/-- `localRunF` of a prefix, then one more round. -/
theorem localRunF_snoc : ∀ (ms : List (E × E × E × E)) (m : E × E × E × E) (v : E) (s : Fs),
    localRunF (ms ++ [m]) v s =
      (((localRunF ms v s).1.1 ++ [(((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2.1]
          dsObserve).grindSqueeze grindBits3 m.2.2.2).1],
        polyEval [m.1, (localRunF ms v s).1.2 + sumE [m.2.1, m.2.2.1], m.2.1, m.2.2.1]
          (((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2.1] dsObserve).grindSqueeze
            grindBits3 m.2.2.2).1),
        (((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2.1] dsObserve).grindSqueeze
          grindBits3 m.2.2.2).2)
  | [], (c0, c2, c3, n), v, s => rfl
  | (d0, d2, d3, dn) :: ms, m, v, s => by
    rw [List.cons_append, localRunF_cons, localRunF_cons, localRunF_snoc ms m]
    simp only [List.cons_append]

/-- The grinds of a prefix of rounds, then of one more. -/
theorem grindsOk3_snoc : ∀ (ms : List (E × E × E × E)) (m : E × E × E × E) (v : E) (s : Fs),
    GrindsOk grindBits3 (grinds3 ms) s →
    ((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2.1] dsObserve).GrindOk grindBits3 m.2.2.2 →
    GrindsOk grindBits3 (grinds3 (ms ++ [m])) s
  | [], _, _, _, _, h => ⟨h, trivial⟩
  | (d0, d2, d3, dn) :: ms, m, v, s, ⟨h0, hr⟩, h =>
    ⟨h0, grindsOk3_snoc ms m (polyEval [d0, v + sumE [d2, d3], d2, d3]
      ((s.absorbAll [d0, d2, d3] dsObserve).grindSqueeze grindBits3 dn).1) _ hr h⟩

theorem localRoundsT_succ (cur loc vIn tabs : V) (capV : List V) (a0 n : ℕ) :
    localRoundsT cur loc vIn tabs capV a0 (n + 1) = localRoundsT cur loc vIn tabs capV a0 n ++
      localRoundT cur loc (if n = 0 then vIn else .n (a0 + 97 * (n - 1) + 96)) tabs
        (if n = 0 then capV else localRoundsT.capV' (a0 + 97 * (n - 1) + 20)) n (a0 + 97 * n) := by
  simp [localRoundsT, List.range_succ, List.map_append, List.flatten_append]

theorem localRunF_length : ∀ (ms : List (E × E × E × E)) (v : E) (s : Fs),
    (localRunF ms v s).1.1.length = ms.length
  | [], _, _ => rfl
  | (c0, c2, c3, n) :: ms, v, s => by
    simp only [localRunF, List.length_cons, localRunF_length ms]

theorem flatMap_quads_length (ms : List (E × E × E × E)) :
    (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]).length = 4 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [List.flatMap_cons, ih]; ring

/-- **The rounds compute `localRunF`**, where `grind_check` of two bits is sound: the messages
read from the cursor, their grinds passing, the challenges stored at `local`, the last claim
(`a₀ + 97(n-1) + 96`) and capacity (`a₀ + 97(n-1) + 20 ..`). -/
theorem localRounds_run {cur loc vIn tabs : V} {capV : List V} {a0 : ℕ} {cap : List E}
    (hG : GcSoundOn rd 2) (ht : WinTabs rd (σ tabs))
    (hc : capV.map σ = cap) : ∀ (n : ℕ) {next : Prop} {kret : List E → Prop}, 1 ≤ n →
    Stmt.HoldsList C rd σ (localRoundsT cur loc vIn tabs capV a0 n) next kret →
    (∃ msgs : List (E × E × E × E), msgs.length = n ∧
      ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) ∧
      GrindsOk grindBits3 (grinds3 msgs) ⟨cap, []⟩ ∧
      ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨cap, []⟩).1.1 ∧
      (localRunF msgs (σ vIn) ⟨cap, []⟩).1.2 = σ (.n (a0 + 97 * (n - 1) + 96)) ∧
      (localRunF msgs (σ vIn) ⟨cap, []⟩).2 =
        ⟨(localRoundsT.capV' (a0 + 97 * (n - 1) + 20)).map σ, []⟩) ∧ next
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, next, kret, _, h => by
    rw [localRoundsT_succ, holdsList_append] at h
    -- the earlier rounds, then round `n`
    have step : ∀ (msgs : List (E × E × E × E)) (vI : V) (cV : List V),
        msgs.length = n →
        ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) →
        GrindsOk grindBits3 (grinds3 msgs) ⟨cap, []⟩ →
        ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨cap, []⟩).1.1 →
        (localRunF msgs (σ vIn) ⟨cap, []⟩).1.2 = σ vI →
        (localRunF msgs (σ vIn) ⟨cap, []⟩).2 = ⟨cV.map σ, []⟩ →
        LocalRoundOk rd σ cur loc vI cV n (a0 + 97 * n) →
        ∃ msgs' : List (E × E × E × E), msgs'.length = n + 1 ∧
          ReadsAt rd (σ cur) (msgs'.flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) ∧
          GrindsOk grindBits3 (grinds3 msgs') ⟨cap, []⟩ ∧
          ReadsAt rd (σ loc) (localRunF msgs' (σ vIn) ⟨cap, []⟩).1.1 ∧
          (localRunF msgs' (σ vIn) ⟨cap, []⟩).1.2 = σ (.n (a0 + 97 * (n + 1 - 1) + 96)) ∧
          (localRunF msgs' (σ vIn) ⟨cap, []⟩).2 =
            ⟨(localRoundsT.capV' (a0 + 97 * (n + 1 - 1) + 20)).map σ, []⟩ := by
      intro msgs vI cV hl hr hg hs hv hcs ok
      set a := a0 + 97 * n with ha
      have q := grind3_atoms (rd := rd) (a := a) (o := a + 12) (capV := cV) (cap := cV.map σ)
        ok.pk0 ok.pk2 ok.pk3 ok.pkn ok.kc ok.pow rfl
      refine ⟨msgs ++ [(σ (.n a), σ (.n (a + 3)), σ (.n (a + 6)), σ (.n (a + 9)))], by simp [hl],
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_append, readsAt_append, flatMap_quads_length, hl]
        refine ⟨hr, fun k hk => ?_⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
          List.length_nil] at hk
        rw [loadHolds_mul_gen_pow]
        interval_cases k
        · simpa using ok.ld0
        · simpa using ok.ld2
        · simpa using ok.ld3
        · simpa using ok.ldn
      · refine grindsOk3_snoc _ _ (σ vIn) _ hg ?_
        rw [hcs]
        exact q.1
      · rw [localRunF_snoc, hcs, readsAt_append, localRunF_length, hl]
        refine ⟨hs, fun k hk => ?_⟩
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        rw [loadHolds_mul_gen_pow, Nat.add_zero]
        simp only
        rw [q.2]
        exact ok.st
      · rw [localRunF_snoc, hcs, hv]
        simp only
        rw [q.2, ← local_value, ← ok.v]
        simp only [Nat.add_sub_cancel, ha]
      · rw [localRunF_snoc, hcs]
        simp only
        rw [q.2]
        simp only [localRoundsT.capV', List.map_cons, List.map_nil, Nat.add_sub_cancel]
        rfl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [localRoundsT, List.range_zero, List.map_nil, List.flatten_nil, Stmt.HoldsList,
        ↓reduceIte] at h
      obtain ⟨ok, hnext⟩ := holds_localRoundT hG ht h
      exact ⟨step [] vIn capV rfl (readsAt_nil _ _) trivial (readsAt_nil _ _) rfl
        (by rw [hc]; rfl) (by simpa using ok), hnext⟩
    · obtain ⟨⟨msgs, hl, hr, hg, hs, hv, hcs⟩, hround⟩ := localRounds_run hG ht hc n hn h
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte] at hround
      obtain ⟨ok, hnext⟩ := holds_localRoundT hG ht hround
      exact ⟨step msgs _ _ hl hr hg hs hv hcs ok, hnext⟩

end
end LeanVM.Guest.B1.VerifySub
