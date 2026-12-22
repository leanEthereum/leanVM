/-
  LeanVM.Guest.B1.KeccakGkr.LayerCF

  `keccak_layer`'s position rounds, completely.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
public import LeanVM.Guest.B1.KeccakGkr.LayerCE
public import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import LeanVM.Guest.B1.KeccakGkr.LayerProof
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.EqFrame
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The position rounds, completely

`localRound_complete`: on an evaluated valuation, a round's three words read from memory, its
capacity values `T`'s and the value slots zero, the round's values are the words, its challenge
and output run the squeeze's (the tail run and the permutation computed), its claim the round
polynomial's value, and its statements hold once its `pre` does and the challenge's slot of the
local point holds the challenge. `localRounds_complete`: the `n` rounds compute `localRunF` of the
messages the memory holds, and hold once the local point holds `localRunF`'s challenges.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The squeeze after a round's three words from the state `T`. -/
def sq3 (T : KeccakState) (c0 c2 c3 : E) : E × Fs :=
  ((⟨T, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze

theorem mul_good {d x y : ℕ} (hx : x < d) (hy : y < d) (h : Good rd S w σ (.mul (.n d) (.n x) (.n y))) :
    σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

/-- **A position round, completely.** -/
theorem localRound_complete {cur loc vIn : V} {pre : List Stmt} {cap : List V} {z i a c : ℕ}
    (hac : a + 31 ≤ c) (hpA : AllAtoms pre)
    (hg : ∀ s ∈ localRoundT cur loc vIn pre cap z i a c, GoodS rd S w σ s)
    (hS : ∀ d off, Atom.load d cur off ∉ S) (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0)
    {T : KeccakState} (hcap : CapV σ cap T) {c0 c2 c3 : E}
    (h0 : LoadHolds rd (σ cur) (3 * i) c0) (h2 : LoadHolds rd (σ cur) (3 * i + 1) c2)
    (h3 : LoadHolds rd (σ cur) (3 * i + 2) c3) :
    σ (.n a) = c0 ∧ σ (.n (a + 9)) = c2 ∧ σ (.n (a + 18)) = c3 ∧
      σ (.n (c + 15)) = (sq3 T c0 c2 c3).1 ∧ RunOf σ (vRun c 13) (sq3 T c0 c2 c3).2.state ∧
      σ (.n (c + 23)) = polyEval [c0, σ vIn + sumE [c2, c3], c2, c3] (σ (.n (c + 15))) ∧
      ∀ {next : Prop} {kret : List E → Prop}, (∀ x, Stmt.atom x ∈ pre → x.Holds rd σ) →
        LoadHolds rd (σ loc) i (σ (.n (c + 15))) → next →
        Stmt.HoldsList C rd σ (localRoundT cur loc vIn pre cap z i a c) next kret := by
  have mem : ∀ s, s ∈ localRoundT cur loc vIn pre cap z i a c → GoodS rd S w σ s := hg
  have g0 : ∀ s ∈ fsNextT cur (3 * i) a, GoodS rd S w σ s :=
    fun s hs ↦ mem s (by simp [localRoundT, hs])
  have g2 : ∀ s ∈ fsNextT cur (3 * i + 1) (a + 9), GoodS rd S w σ s :=
    fun s hs ↦ mem s (by simp [localRoundT, hs])
  have g3 : ∀ s ∈ fsNextT cur (3 * i + 2) (a + 18), GoodS rd S w σ s :=
    fun s hs ↦ mem s (by simp [localRoundT, hs])
  have gt : ∀ s ∈ tail3T (.n (a + 24)) (.n (a + 26)) (c - 4), GoodS rd S w σ s :=
    fun s hs ↦ mem s (by simp [localRoundT, hs])
  have gk : Good rd S w σ (.keccak (rate3 a (c - 4) ++ cap ++ zeroSlots z) (vRun c 13) fsFlags) :=
    mem (.atom (.keccak (rate3 a (c - 4) ++ cap ++ zeroSlots z) (vRun c 13) fsFlags))
      (by simp [localRoundT, permA])
  have gc : ∀ s ∈ challengeT (.n c) (.n (c + 1)) (c + 13), GoodS rd S w σ s :=
    fun s hs ↦ mem s (by simp [localRoundT, hs])
  have gr : ∀ s ∈ [Stmt.atom (.load (.n (c + 15)) loc i), .atom (.const (.n (c + 16)) (word 1 0)),
      .atom (.add (.n (c + 17)) (.n (c + 16)) (.n (c + 15))),
      .atom (.mul (.n (c + 18)) (.n (c + 17)) (.n (a + 18))),
      .atom (.add (.n (c + 19)) (.n (a + 9)) (.n (c + 18))),
      .atom (.mul (.n (c + 20)) (.n (c + 17)) (.n (c + 19))),
      .atom (.add (.n (c + 21)) vIn (.n (c + 20))),
      .atom (.mul (.n (c + 22)) (.n (c + 15)) (.n (c + 21))),
      .atom (.add (.n (c + 23)) (.n a) (.n (c + 22)))], GoodS rd S w σ s :=
    fun s hs ↦ mem s (by simp only [localRoundT, List.mem_append]; exact Or.inr hs)
  simp only [tail3T, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GoodS, Good] at gt
  simp only [challengeT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GoodS] at gc
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GoodS] at gr
  obtain ⟨t0, t1, t2, t3⟩ := gt
  obtain ⟨c13, c14, c15⟩ := gc
  obtain ⟨-, g16, g17, g18, g19, g20, g21, g22, g23⟩ := gr
  simp only [Good] at c13 c15 g16 g17 g19 g21 g23
  have htl : Tail3Ok σ (.n (a + 24)) (.n (a + 26)) (c - 4) :=
    ⟨t0, by rw [show c - 4 + 1 = c - 3 by omega]; simpa [show c - 3 = c - 4 + 1 by omega] using t1,
      t2, t3⟩
  have e14 := mul_good (by omega) (by omega) c14
  have hch : ChallengeOk σ (.n c) (.n (c + 1)) (c + 13) := ⟨c13, e14, c15⟩
  obtain ⟨e0, -, f0⟩ := fsNext_complete (C := C) g0 (hS _ _) h0
  obtain ⟨e2, -, f2⟩ := fsNext_complete (C := C) g2 (hS _ _) h2
  obtain ⟨e3, -, f3⟩ := fsNext_complete (C := C) g3 (hS _ _) h3
  have pg0 : ∀ s ∈ fsPackT (.n a) (a + 1) dsObserve, GoodS rd S w σ s :=
    fun s hs ↦ g0 s (List.mem_cons_of_mem _ hs)
  have pg2 : ∀ s ∈ fsPackT (.n (a + 9)) (a + 9 + 1) dsObserve, GoodS rd S w σ s :=
    fun s hs ↦ g2 s (List.mem_cons_of_mem _ hs)
  have pg3 : ∀ s ∈ fsPackT (.n (a + 18)) (a + 18 + 1) dsObserve, GoodS rd S w σ s :=
    fun s hs ↦ g3 s (List.mem_cons_of_mem _ hs)
  have pk0 := (fsPack_vals_of_good (by simp) pg0).1
  have pk2 := (fsPack_vals_of_good (by simp) pg2).1
  have pk3 := (fsPack_vals_of_good (by simp) pg3).1
  have l0 := fsPack_cells_limb2 (by simp) pg0
  have l2 := fsPack_cells_limb2 (by simp) pg2
  have l3 := fsPack_cells_limb2 (by simp) pg3
  have hcl : cap.length = 5 := hcap.length
  have hk : ∀ v ∈ rate3 a (c - 4) ++ cap, (σ v).limb 2 = 0 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · simp only [rate3, rateIns, List.take, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact l0.1
      · exact l0.2
      · exact l2.1
      · exact l2.2
      · rw [t0]; exact l3.1
      · rw [show c - 4 + 1 = c - 3 by omega] at t1 ⊢; rw [t1]; exact l3.2
      · rw [t2]; rfl
      · rw [t3]; rfl
    · exact capV_limb2 hcap v hv
  have kc := keccakA_complete (by simp [rate3, rateIns, hcl]) (by simp) gk hz hk
  obtain ⟨q1, q2, -⟩ := sq3_run pk0 pk2 pk3 htl hz hcap kc hch
  rw [e0, e2, e3] at q1 q2
  have e18 := mul_good (by omega) (by omega) g18
  have e20 := mul_good (by omega) (by omega) g20
  have e22 := mul_good (by omega) (by omega) g22
  have ev : σ (.n (c + 23)) = σ (.n a) + σ (.n (c + 15)) * (σ vIn + (1 + σ (.n (c + 15))) *
      (σ (.n (a + 9)) + (1 + σ (.n (c + 15))) * σ (.n (a + 18)))) := by
    rw [g23, e22, g21, e20, g19, e18, g17, g16, word_one]
  refine ⟨e0, e2, e3, q1, q2, ?_, ?_⟩
  · rw [ev, e0, e2, e3, local_value]
  · intro next kret hpre hst hn
    simp only [localRoundT, holdsList_append]
    refine f0 (f2 (f3 ((holdsList_atoms hpA _ _).2 ⟨hpre, ?_⟩)))
    rw [holds_tail3T]
    refine ⟨htl, ?_⟩
    simp only [permA, Stmt.HoldsList, Stmt.Holds]
    refine ⟨kc, ?_⟩
    rw [holds_challengeT]
    simp only [Atom.Holds]
    exact ⟨hch, hst, g16, g17, e18, g19, e20, g21, e22, g23, hn⟩

theorem readsAt_triple_flat {p : E} {ms : List (E × E × E)} {m : E × E × E}
    (h : ReadsAt rd p ((ms ++ [m]).flatMap fun m ↦ [m.1, m.2.1, m.2.2])) :
    ReadsAt rd p (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) ∧
      LoadHolds rd p (3 * ms.length) m.1 ∧ LoadHolds rd p (3 * ms.length + 1) m.2.1 ∧
      LoadHolds rd p (3 * ms.length + 2) m.2.2 := by
  rw [List.flatMap_append, readsAt_append, flatMap_triples_length] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_, ?_, ?_⟩
  · have := h2 0 (by simp)
    rwa [loadHolds_mul_gen_pow, Nat.add_zero] at this
  · have := h2 1 (by simp)
    rwa [loadHolds_mul_gen_pow] at this
  · have := h2 2 (by simp)
    rwa [loadHolds_mul_gen_pow] at this

theorem lrA_lrC {a0 c0 : ℕ} (h0c : a0 + 31 ≤ c0) (i : ℕ) : lrA a0 c0 i + 31 ≤ lrC a0 c0 i := by
  unfold lrC; split
  · subst_vars; simpa [lrA] using h0c
  · omega

/-- **The position rounds, completely**: from the state `T` whose capacity `cap0` holds, with the
messages in memory at the cursor, the rounds compute `localRunF`: the last claim, nothing waiting,
the last run the state after; and they hold once `pre0`'s atoms hold and the local point holds
the challenges. -/
theorem localRounds_complete {cur loc vIn : V} {pre0 : List Stmt} {cap0 : List V} {z a0 c0 : ℕ}
    (h0c : a0 + 31 ≤ c0) (hpA : AllAtoms pre0) (hS : ∀ d off, Atom.load d cur off ∉ S)
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) {T : KeccakState} (hcap : CapV σ cap0 T) :
    ∀ (n : ℕ) (msgs : List (E × E × E)), msgs.length = n → 1 ≤ n →
      (∀ s ∈ localRoundsT cur loc vIn pre0 cap0 z a0 c0 n, GoodS rd S w σ s) →
      ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) →
      (localRunF msgs (σ vIn) ⟨T, []⟩).1.2 = σ (.n (lrC a0 c0 (n - 1) + 23)) ∧
      (localRunF msgs (σ vIn) ⟨T, []⟩).2.pend = [] ∧
      RunOf σ (vRun (lrC a0 c0 (n - 1)) 13) (localRunF msgs (σ vIn) ⟨T, []⟩).2.state ∧
      ∀ {next : Prop} {kret : List E → Prop}, (∀ x, Stmt.atom x ∈ pre0 → x.Holds rd σ) →
        ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨T, []⟩).1.1 → next →
        Stmt.HoldsList C rd σ (localRoundsT cur loc vIn pre0 cap0 z a0 c0 n) next kret
  | 0, _, _, h, _, _ => absurd h (by omega)
  | n + 1, msgs, hl, _, hg, hr => by
    obtain ⟨ms, m, rfl⟩ : ∃ ms m, msgs = ms ++ [m] := by
      refine ⟨msgs.dropLast, msgs.getLast (by rintro rfl; simp at hl), ?_⟩
      exact (List.dropLast_append_getLast _).symm
    have hl' : ms.length = n := by simpa using hl
    obtain ⟨hr0, l0, l2, l3⟩ := readsAt_triple_flat hr
    rw [hl'] at l0 l2 l3
    rw [localRoundsT_succ] at hg
    have hgP := fun s hs ↦ hg s (List.mem_append_left _ hs)
    have hgR := fun s hs ↦ hg s (List.mem_append_right _ hs)
    -- the earlier rounds' run, as the round's input
    have pre : ∃ (vI : V) (cV : List V),
        (localRunF ms (σ vIn) ⟨T, []⟩).1.2 = σ vI ∧
        (localRunF ms (σ vIn) ⟨T, []⟩).2 = ⟨(localRunF ms (σ vIn) ⟨T, []⟩).2.state, []⟩ ∧
        CapV σ cV (localRunF ms (σ vIn) ⟨T, []⟩).2.state ∧
        (if n = 0 then vIn else .n (lrC a0 c0 (n - 1) + 23)) = vI ∧
        (if n = 0 then cap0 else vRun (lrC a0 c0 (n - 1) + 8) 5) = cV ∧
        ∀ {next : Prop} {kret : List E → Prop}, (∀ x, Stmt.atom x ∈ pre0 → x.Holds rd σ) →
          ReadsAt rd (σ loc) (localRunF ms (σ vIn) ⟨T, []⟩).1.1 → next →
          Stmt.HoldsList C rd σ (localRoundsT cur loc vIn pre0 cap0 z a0 c0 n) next kret := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : ms = [] := List.eq_nil_of_length_eq_zero hl'
        refine ⟨vIn, cap0, rfl, rfl, hcap, rfl, rfl, fun _ _ hn ↦ ?_⟩
        simp only [localRoundsT, List.range_zero, List.map_nil, List.flatten_nil, Stmt.HoldsList]
        exact hn
      · obtain ⟨hv, hpe, hrun, hh⟩ := localRounds_complete h0c hpA hS hz hcap n ms hl' hn hgP hr0
        have hn0 : n ≠ 0 := by omega
        exact ⟨_, _, hv, Fs.eq_of_pend hpe, (runOf_vRun hrun).2.2, by simp [hn0], by simp [hn0],
          hh⟩
    obtain ⟨vI, cV, hv, hpe, hc, evI, ecV, hh⟩ := pre
    rw [evI, ecV] at hgR
    have hpA' : AllAtoms (if n = 0 then pre0 else []) := by
      split
      · exact hpA
      · exact allAtoms_nil
    obtain ⟨e0, e2, e3, ech, erun, ecl, hround⟩ :=
      localRound_complete (C := C) (lrA_lrC h0c n) hpA' hgR hS hz hc l0 l2 l3
    have hsnoc := localRunF_snoc ms m (σ vIn) ⟨T, []⟩
    rw [hpe] at hsnoc
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, ?_, ?_, fun {next kret} hpre hloc hn ↦ ?_⟩
    · rw [hsnoc, hv, ecl, ech, sq3]
    · rw [hsnoc]
      rfl
    · rw [hsnoc]
      exact erun
    · rw [hsnoc, readsAt_append, localRunF_length, hl'] at hloc
      obtain ⟨hloc0, hloc1⟩ := hloc
      rw [localRoundsT_succ, evI, ecV, holdsList_append]
      refine hh hpre hloc0 (hround (fun x hx ↦ ?_) ?_ hn)
      · split at hx
        · exact hpre x hx
        · simp at hx
      · have := hloc1 0 (by simp)
        rw [loadHolds_mul_gen_pow, Nat.add_zero] at this
        simp only [List.getElem_cons_zero] at this
        rw [ech]
        exact this

end
end LeanVM.Guest.B1.VerifySub

/-!
# The tail, completely

`layer_tail_complete`: on an evaluated valuation, with `t`'s packed cells, the padding run's zeros,
the last position round's capacity values `T`'s, the lane weights of the local point (at `loc`, in
memory) and the honest final check, `β` and the run from `W + 9` are the squeeze's; and with the
next claim's record (its value, its pointers, its lanes and its flips) in memory, an oracle giving
`β`'s run's address `tB` where the memory holds the state after, the tail holds and returns `tB`
and the cursor past `t`. The flips (`layerFlipT`) are computed from the stored lanes, the slice
weights and the top coordinate (`lflipT_holds`), and are the next claim's weights at the positions
`ι` can flip (`laterWeights_flip`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The final check. -/
def tailChk (o W wv : ℕ) : List Stmt :=
  [.atom (.mul (.n W) (.n (o + 915)) (.n (o + 1644))),
    .atom (.add (.n (W + 1)) (.n (o + 915)) (.n (o + 1653))),
    .atom (.mul (.n (W + 2)) (.n (W + 1)) (.n (o + 1662))),
    .atom (.add (.n (W + 3)) (.n W) (.n (W + 2))),
    .atom (.mul (.n (W + 4)) (.n wv) (.n (W + 3))),
    .atom (.assertEq (.n (W + 4)) (.n (o + 1643)))]

/-- The squeeze of `β`, the next claim's value and pointers. -/
def tailP2 (o W z : ℕ) : List Stmt :=
  [permA (rate3 (o + 1644) (W + 5) ++ vRun (o + 1628) 5) (vRun (W + 9) 13) z] ⧺
  challengeT (.n (W + 9)) (.n (W + 10)) (W + 22) ⧺
  [.atom (.mul (.n (W + 25)) (.n (W + 24)) (.n (o + 1662))),
    .atom (.add (.n (W + 26)) (.n (o + 1653)) (.n (W + 25))),
    .atom (.mul (.n (W + 27)) (.n (W + 24)) (.n (W + 26))),
    .atom (.add (.n (W + 28)) (.n (o + 1644)) (.n (W + 27))),
    .atom (.load (.n (W + 28)) (.n (valf% «keccak_layer» "out")) 0),
    .atom (.load (.n (o + 1009)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 1033)) (.n (valf% «keccak_layer» "out")) 4),
    .atom (.hint (.alloc (.n (W + 29)) 25))]

/-- The local point's slice weights (its first five coordinates). -/
def tailEqf (o W : ℕ) : List Stmt := eqfT (.n (o + 1033)) 0 5 32 (sliceB (W + 17))

/-- The top coordinate, `1 + top`, the flips' buffer. -/
def tailTop (o W : ℕ) : List Stmt :=
  [.atom (.load (.n (topV (W + 17))) (.n (o + 1033)) 5),
    .atom (.const (.n (topV (W + 17) + 1)) (word 1 0)),
    .atom (.add (.n (topV (W + 17) + 2)) (.n (topV (W + 17) + 1)) (.n (topV (W + 17)))),
    .atom (.hint (.alloc (.n (topV (W + 17) + 3)) 7))]

/-- The tail before its flips. -/
def tailA1 (o W wv z : ℕ) : List Stmt :=
  tailChk o W wv ⧺ tail3T (.n (o + 1668)) (.n (o + 1670)) (W + 5) ⧺ tailP2 o W z ⧺
    lanesOutT (W + 24) (laneW o) (W + 29) (W + 30) ⧺
    [.atom (.load (.n (W + 29)) (.n (valf% «keccak_layer» "out")) 3)] ⧺ tailEqf o W ⧺ tailTop o W

/-- The tail after its flips, but its return. -/
def tailA3 (o W : ℕ) : List Stmt :=
  [.atom (.load (.n (topV (W + 17) + 3)) (.n (valf% «keccak_layer» "out")) 5),
    addrT (topV (W + 17) + 305) (vRun (W + 9) 13),
    .atom (.copy (.n (topV (W + 17) + 306)) (.n (topV (W + 17) + 305))),
    .atom (.const (.n (topV (W + 17) + 307)) (word 68719476736 0)),
    .atom (.mul (.n (topV (W + 17) + 308)) (.n (o + 1031)) (.n (topV (W + 17) + 307))),
    .atom (.copy (.n (topV (W + 17) + 309)) (.n (topV (W + 17) + 308)))]

/-- The tail but its return. -/
def tailPre (o W wv z : ℕ) : List Stmt := tailA1 o W wv z ⧺ lflipsT (W + 17) ⧺ tailA3 o W

theorem tailT_split (o W wv z : ℕ) : tailT o W wv z = tailPre o W wv z ⧺
    [.ret [.n (topV (W + 17) + 306), .n (topV (W + 17) + 309)]] := by
  simp [tailT, tailPre, tailA1, tailA3, tailChk, tailP2, tailEqf, tailTop, addrT, List.append_assoc]

/-- The residual atoms of the tail before the slices' weights. -/
def tailR1 (o W z : ℕ) : List Atom :=
  [Atom.assertEq (.n (W + 4)) (.n (o + 1643)),
    .keccak (rate3 (o + 1644) (W + 5) ++ vRun (o + 1628) 5 ++ zeroSlots z) (vRun (W + 9) 13) fsFlags,
    .load (.n (W + 28)) (.n (valf% «keccak_layer» "out")) 0,
    .load (.n (o + 1009)) (.n (valf% «keccak_layer» "out")) 2,
    .load (.n (o + 1033)) (.n (valf% «keccak_layer» "out")) 4] ++
  (List.range 25).map (fun i ↦ Atom.load (.n (W + 33 + 4 * i)) (.n (W + 29)) i) ++
  [Atom.load (.n (W + 29)) (.n (valf% «keccak_layer» "out")) 3]

/-- Flip `i`'s first value. -/
def lflipB (W i : ℕ) : ℕ := topV W + 4 + 43 * i

/-- Flip `i`'s block. -/
def layerFlipT (W i : ℕ) : List Stmt :=
  lflipT (.n (W + 12)) (eqfVal (sliceB W) 5 32 4) (topV W) (topV W + 2) i (lflipB W i)

theorem lflipsT_eq (W : ℕ) : lflipsT W = ((List.range 7).map fun i ↦
    layerFlipT W i ⧺ [.atom (.load (.n (lflipB W i + 42)) (.n (topV W + 3)) i)]).flatten := rfl

/-- The tail's first value. -/
abbrev tW (first : ℕ) : ℕ := weightEnd first (layOff first)

/-- The weight's value. -/
abbrev tV (first : ℕ) : ℕ := weightVal first (layOff first)

theorem tail_kernel {first : ℕ} (hf : first < 2) :
    (tailA1 (layOff first) (tW first) (tV first) (zeroV first)).all isAtom = true ∧
    resid (atomsL (tailA1 (layOff first) (tW first) (tV first) (zeroV first))) =
      tailR1 (layOff first) (tW first) (zeroV first) ++
        resid (atomsL (tailEqf (layOff first) (tW first))) ++
        [.load (.n (topV (tW first + 17))) (.n (layOff first + 1033)) 5] ∧
    (tailEqf (layOff first) (tW first)).all isAtom = true ∧
    (resid (atomsL (tailEqf (layOff first) (tW first)))).all
      (ldIn [(.n (layOff first + 1033), 5)]) = true ∧
    (∀ i < 7, (layerFlipT (tW first + 17) i).all isAtom = true ∧
      (resid (atomsL (layerFlipT (tW first + 17) i))).all
        (ldIn [(.n (tW first + 17 + 12), 25)]) = true) ∧
    (tailA3 (layOff first) (tW first)).all isAtom = true ∧
    resid (atomsL (tailA3 (layOff first) (tW first))) =
      [.load (.n (topV (tW first + 17) + 3)) (.n (valf% «keccak_layer» "out")) 5,
        .frameAddr (.n (topV (tW first + 17) + 305)) (vRun (tW first + 9) 13)] ∧
    tV first < tW first ∧ layOff first + 1670 < tW first ∧ tW first + 29 < topV (tW first + 17) ∧
    (List.range 25).all (fun j ↦ decide (laneW (layOff first) j < tW first)) = true := by
  interval_cases first
  all_goals native_decide

/-- The squeeze of `β`: after the last position round's state `T`, `t`'s three words. -/
def tailSq (o : ℕ) (σ : Val) (T : KeccakState) : E × Fs :=
  sq3 T (σ (.n (o + 1644))) (σ (.n (o + 1653))) (σ (.n (o + 1662)))

set_option maxRecDepth 20000 in
/-- **The tail, completely.** -/
theorem layer_tail_complete {first : ℕ} (hf : first < 2)
    (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ tailPre (layOff first) (tW first) (tV first) (zeroV first), GoodS rd S w σ s)
    (hSe : ∀ a ∈ resid (atomsL (tailEqf (layOff first) (tW first))), a ∉ S)
    (hSt : Atom.load (.n (topV (tW first + 17))) (.n (layOff first + 1033)) 5 ∉ S)
    (hSf : ∀ i < 7, ∀ a ∈ resid (atomsL (layerFlipT (tW first + 17) i)), a ∉ S)
    (hSfl : ∀ i < 7, Atom.load (.n (lflipB (tW first + 17) i + 42))
      (.n (topV (tW first + 17) + 3)) i ∈ S)
    (p1 : FsPackOk σ (.n (layOff first + 1644)) (layOff first + 1644 + 1) dsObserve)
    (p2 : FsPackOk σ (.n (layOff first + 1653)) (layOff first + 1653 + 1) dsObserve)
    (p3 : FsPackOk σ (.n (layOff first + 1662)) (layOff first + 1662 + 1) dsObserve)
    (hcl : ∀ k ∈ [1650, 1652, 1659, 1661, 1668, 1670], (σ (.n (layOff first + k))).limb 2 = 0)
    (hz : σ (.n (zeroV first)) = 0 ∧ σ (.n (zeroV first + 1)) = 0)
    {T : KeccakState} (hcap : CapV σ (vRun (layOff first + 1628) 5) T)
    {locPt : List E} (hlocL : locPt.length = 11)
    (hloc : ReadsAt rd (σ (.n (layOff first + 1033))) locPt)
    (hfw : ∀ i < 25, σ (.n (laneW (layOff first) i)) = eqAt (locPt.drop 6) i)
    (hfin : σ (.n (tV first)) * (σ (.n (layOff first + 915)) * σ (.n (layOff first + 1644)) +
      (σ (.n (layOff first + 915)) + σ (.n (layOff first + 1653))) *
        σ (.n (layOff first + 1662))) = σ (.n (layOff first + 1643))) :
    σ (.n (tW first + 24)) = (tailSq (layOff first) σ T).1 ∧
      RunOf σ (vRun (tW first + 9) 13) (tailSq (layOff first) σ T).2.state ∧
      ∀ {next : Prop} {kret : List E → Prop} {tB : E},
        w (topV (tW first + 17) + 305) = tB → StateAt rd tB (tailSq (layOff first) σ T).2.state →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 0 (σ (.n (layOff first + 1644)) +
          (tailSq (layOff first) σ T).1 * (σ (.n (layOff first + 1653)) +
            (tailSq (layOff first) σ T).1 * σ (.n (layOff first + 1662)))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 2 (σ (.n (layOff first + 1009))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 4 (σ (.n (layOff first + 1033))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 3 (σ (.n (tW first + 29))) →
        ReadsAt rd (σ (.n (tW first + 29))) (lanesOut locPt (tailSq (layOff first) σ T).1) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 5 (σ (.n (topV (tW first + 17) + 3))) →
        ReadsAt rd (σ (.n (topV (tW first + 17) + 3)))
          (flipsOf (laterWeights (lanesOut locPt (tailSq (layOff first) σ T).1)
            (eqKernel (locPt.take 6)))) →
        kret [tB, σ (.n (layOff first + 1031)) * gen ^ 36] →
        Stmt.HoldsList C rd σ (tailT (layOff first) (tW first) (tV first) (zeroV first)) next
          kret := by
  obtain ⟨hall, hr, halle, hre, hflk, hall3, hr3, hwv, hoW, hWt, hlw0⟩ := tail_kernel hf
  have hw25 : ∀ j < 25, laneW (layOff first) j < tW first := fun j hj ↦ by
    simpa using List.all_eq_true.mp hlw0 j (List.mem_range.mpr hj)
  generalize tW first = W at *
  generalize tV first = wv at *
  generalize zeroV first = z at *
  generalize layOff first = o at *
  have mem : ∀ s, s ∈ tailPre o W wv z → GoodS rd S w σ s := hg
  have mA1 : ∀ s ∈ tailA1 o W wv z, GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_left _ hs))
  have mF : ∀ s ∈ lflipsT (W + 17), GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_right _ hs))
  have mA3 : ∀ s ∈ tailA3 o W, GoodS rd S w σ s := fun s hs ↦ mem s (List.mem_append_right _ hs)
  have mA1u := mA1
  unfold tailA1 at mA1u
  have g1 : ∀ s ∈ tailChk o W wv, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  have gT : ∀ s ∈ tail3T (.n (o + 1668)) (.n (o + 1670)) (W + 5), GoodS rd S w σ s :=
    fun s hs ↦ mA1u s (by simp [hs])
  have g2 : ∀ s ∈ tailP2 o W z, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  have gl : ∀ s ∈ lanesOutT (W + 24) (laneW o) (W + 29) (W + 30), GoodS rd S w σ s :=
    fun s hs ↦ mA1u s (by simp [hs])
  have ge : ∀ s ∈ tailEqf o W, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  have gt : ∀ s ∈ tailTop o W, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  -- the final check's values
  have g1' := g1
  simp only [tailChk, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at g1'
  obtain ⟨e0, e1, e2, e3, e4, -⟩ := g1'
  simp only [GoodS, Good] at e1 e3
  simp only [GoodS] at e0 e2 e4
  have e0' := mul_good (h := e0) (by omega) (by omega)
  have e2' := mul_good (h := e2) (by omega) (by omega)
  have e4' := mul_good (h := e4) (by omega) (by omega)
  -- the tail run and the squeeze of `β`
  have gT' := gT
  simp only [tail3T, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GoodS, Good] at gT'
  obtain ⟨t0, t1, t2, t3⟩ := gT'
  have htl : Tail3Ok σ (.n (o + 1668)) (.n (o + 1670)) (W + 5) :=
    ⟨t0, by simpa using t1, by simpa using t2, by simpa using t3⟩
  have g2' := g2
  simp only [tailP2, challengeT, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at g2'
  obtain ⟨gk, c22, c23, c24, f22, f23, f24, f25, -, -, -, -⟩ := g2'
  simp only [permA, GoodS] at gk
  simp only [GoodS, Good] at c22 c24 f23 f25
  simp only [GoodS] at c23 f22 f24
  have f22' := mul_good (h := f22) (by omega) (by omega)
  have f24' := mul_good (h := f24) (by omega) (by omega)
  have hch : ChallengeOk σ (.n (W + 9)) (.n (W + 10)) (W + 22) :=
    ⟨c22, mul_good (h := c23) (by omega) (by omega), c24⟩
  have hk : ∀ v ∈ rate3 (o + 1644) (W + 5) ++ vRun (o + 1628) 5, (σ v).limb 2 = 0 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · simp only [rate3, rateIns, List.take, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcl
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcl.1
      · exact hcl.2.1
      · exact hcl.2.2.1
      · exact hcl.2.2.2.1
      · rw [t0]; exact hcl.2.2.2.2.1
      · rw [htl.2.1]; exact hcl.2.2.2.2.2
      · rw [htl.2.2.1]; rfl
      · rw [htl.2.2.2]; rfl
    · exact capV_limb2 hcap v hv
  have kc := keccakA_complete (by simp [rate3, rateIns]) (by simp) gk hz hk
  obtain ⟨q1, q2, -⟩ := sq3_run (a := o + 1644) p1 (by simpa [Nat.add_assoc] using p2)
    (by simpa [Nat.add_assoc] using p3) htl hz hcap kc hch
  simp only [Nat.add_assoc, Nat.reduceAdd] at q1 q2
  have eβ : σ (.n (W + 24)) = (tailSq o σ T).1 := by
    rw [tailSq, sq3]; simpa [Nat.add_assoc] using q1
  have eR : RunOf σ (vRun (W + 9) 13) (tailSq o σ T).2.state := by
    rw [tailSq, sq3]; simpa [Nat.add_assoc] using q2
  refine ⟨eβ, eR, fun {next kret tB} hwB hB ho0 ho2 ho4 ho3 hlan ho5 hfl hret ↦ ?_⟩
  -- the next claim's value
  have ev : σ (.n (W + 28)) = σ (.n (o + 1644)) + (tailSq o σ T).1 *
      (σ (.n (o + 1653)) + (tailSq o σ T).1 * σ (.n (o + 1662))) := by
    rw [f25, f24', f23, f22', eβ]
  -- the lanes' values
  have hlv : ∀ i < 25, σ (.n (W + 33 + 4 * i)) = (lanesOut locPt (tailSq o σ T).1).getD i 0 := by
    intro i hi
    have gi := fun s hs ↦ gl s (List.mem_flatten.mpr ⟨_, List.mem_map.mpr
      ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩)
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at gi
    obtain ⟨a0, a1, a2, a3, -⟩ := gi
    simp only [GoodS, Good] at a1 a3
    simp only [GoodS] at a0 a2
    have hl3 := hw25 ((i % 5 + 3) % 5 + 5 * (i / 5)) (by omega)
    have a0' := mul_good (h := a0) (by omega) (by omega)
    have a2' := mul_good (h := a2) (by omega) (by omega)
    rw [show W + 30 + 4 * i + 3 = W + 33 + 4 * i by omega] at a3
    rw [a3, a2', a1, a0', eβ, hfw i hi, hfw _ (by omega), hfw _ (by omega)]
    simp only [lanesOut, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  -- the slices' values
  have hEq : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (tailEqf o W) next kret :=
    block_holds halle hσ ge
      (resid_ldIn hre hSe fun q hq ↦ by
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨locPt, hloc, by omega⟩)
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, -⟩ := eqfT_holds (pt := .n (o + 1033)) (off := 0) (n := 5)
    (count := 32) (b := sliceB (W + 17)) (by norm_num) (by norm_num) (by native_decide) (by native_decide)
    (hEq (kret := fun _ ↦ True) trivial)
  have hrs5 : rs = locPt.take 5 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    have := hloc k (by omega)
    have h' := hrs k h1
    rw [Nat.zero_add] at h'
    rw [List.getElem_take]
    exact loadHolds_unique h' this
  -- the top coordinate
  have gt' := gt
  simp only [tailTop, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at gt'
  obtain ⟨u0, u1, u2, -⟩ := gt'
  simp only [GoodS, Good] at u1 u2
  have htop : σ (.n (topV (W + 17))) = locPt.getD 5 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact load_val (w := w) u0 hSt (hloc 5 (by omega))
  -- the flips
  have hlan' : ReadsAt rd (σ (.n (W + 17 + 12))) (lanesOut locPt (tailSq o σ T).1) := by
    rw [show W + 17 + 12 = W + 29 by omega]; exact hlan
  have hflips : ∀ {nx : Prop}, nx → Stmt.HoldsList C rd σ (lflipsT (W + 17)) nx kret := by
    intro nx hnx
    rw [lflipsT_eq, holdsList_range_flatten _ _ (fun i ↦ by
      show Stmt.noRetList (lflipT _ _ _ _ i _ ++ _) = true
      rw [lflipBlk_noRet]; rfl)]
    refine ⟨fun i hi ↦ ?_, hnx⟩
    obtain ⟨hai, hri⟩ := hflk i hi
    have mi : ∀ s ∈ layerFlipT (W + 17) i ⧺
        [.atom (.load (.n (lflipB (W + 17) i + 42)) (.n (topV (W + 17) + 3)) i)],
        GoodS rd S w σ s := fun s hs ↦ mF s (by
      rw [lflipsT_eq]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩)
    have hFi : ∀ {nx' : Prop} {kr : List E → Prop}, nx' →
        Stmt.HoldsList C rd σ (layerFlipT (W + 17) i) nx' kr :=
      block_holds hai hσ (fun s hs ↦ mi s (List.mem_append_left _ hs))
        (resid_ldIn hri (hSf i hi) fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨_, hlan', by simp [lanesOut]⟩)
    obtain ⟨hv, -⟩ := lflipT_holds (lanesOut_length _ _) hlan' (hFi (kr := fun _ ↦ True) trivial)
    rw [holdsList_append]
    refine hFi ?_
    simp only [Stmt.HoldsList, Stmt.Holds]
    refine ⟨?_, trivial⟩
    have gs := mi (.atom (.load (.n (lflipB (W + 17) i + 42)) (.n (topV (W + 17) + 3)) i))
      (by simp)
    refine holds_of_good (w := w) gs ?_
    simp only [Side]
    split
    · show LoadHolds rd _ _ _
      have hfi := hfl i (by simp [flipsOf]; omega)
      simp only [flipsOf, List.getElem_map, List.getElem_range] at hfi
      rw [laterWeights_flip _ _ (by simp [hlocL]) hi] at hfi
      convert hfi using 1
      rw [hv]
      refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
      rw [hent _ (Nat.mod_lt _ (by norm_num)), hrs5, List.take_take, show min 5 6 = 5 from rfl]
      congr 2
      simp only [topOf]
      rw [List.getD_eq_getElem _ _ (by simp [hlocL]), List.getElem_take,
        ← List.getD_eq_getElem _ 0 (by omega), ← htop]
      split
      · rfl
      · rw [u2, u1, word_one]
    · rename_i hnS
      exact absurd (hSfl i hi) hnS
  -- the return
  have g3' := mA3
  simp only [tailA3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at g3'
  obtain ⟨-, gA, c6, c7, c8, c9⟩ := g3'
  simp only [GoodS, Good, addrT] at gA c6 c7 c9
  simp only [GoodS] at c8
  have c8' := mul_good (h := c8) (by omega) (by omega)
  -- the blocks
  rw [tailT_split, tailPre, holdsList_append, holdsList_append, holdsList_append]
  refine block_holds hall hσ mA1 ?_ (hflips ?_)
  · rw [hr]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · simp only [tailR1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at ha
        rcases ha with ((rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
        · left
          show σ (.n (W + 4)) + σ (.n (o + 1643)) = 0
          rw [e4', e3, e0', e2', e1, hfin]
          exact e_add_self _
        · exact Or.inl kc
        · left
          show LoadHolds rd _ _ _
          rw [ev]; exact ho0
        · exact Or.inl ho2
        · exact Or.inl ho4
        · left
          show LoadHolds rd _ _ _
          rw [hlv i hi]
          have := hlan i (by simp [lanesOut]; omega)
          rwa [List.getD_eq_getElem _ _ (by simp [lanesOut]; omega)]
        · exact Or.inl ho3
      · exact resid_ldIn hre hSe (fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨locPt, hloc, by omega⟩) a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      exact Or.inr (side_load hSt (hloc 5 (by omega)))
  · refine block_holds hall3 hσ mA3 ?_ ?_
    · rw [hr3]
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ho5
      · left
        exact frameAddr_of_stateAt (by simp) (by rw [gA, hwB]; exact hB) (runOf_cells eR)
    · simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
      convert hret using 1
      rw [c6, gA, hwB, c9, c8', c7, word_2p36]

end
end LeanVM.Guest.B1.VerifySub
