/-
  LeanVM.Guest.B1.KeccakGkr.LayerCF

  `keccak_layer`'s tail, completely: the final check, the squeeze of `β`, the next claim's record,
  the return.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCE
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
import LeanVM.Guest.B1.KeccakGkr.PlainRoundComplete
public import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.LayerProof
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The position rounds, completely

`localRound_complete`: on an evaluated valuation, a round's three words read from memory, the
round's values are the words, its challenge and capacity the squeeze's,
its claim the round polynomial's value, and its statements hold once the challenge's slot of the
local point holds it. `localRounds_complete`: the `n` rounds compute `localRunF` of the messages
the memory holds, and hold once the local point holds `localRunF`'s challenges.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The squeeze after a round's three words. -/
def sq3 (cap : List E) (c0 c2 c3 : E) : E × Fs :=
  ((⟨cap, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze

/-- **A position round, completely.** -/
theorem localRound_complete {cur loc vIn : V} {capV : List V} {i a : ℕ}
    (hg : ∀ s ∈ localRoundT cur loc vIn capV i a, GoodS rd S w σ s)
    (hS : ∀ d off, Atom.load d cur off ∉ S) {c0 c2 c3 : E}
    (h0 : LoadHolds rd (σ cur) (3 * i) c0) (h2 : LoadHolds rd (σ cur) (3 * i + 1) c2)
    (h3 : LoadHolds rd (σ cur) (3 * i + 2) c3) :
    σ (.n a) = c0 ∧ σ (.n (a + 3)) = c2 ∧ σ (.n (a + 6)) = c3 ∧
      σ (.n (a + 11)) = (sq3 (capV.map σ) c0 c2 c3).1 ∧
      [σ (.n (a + 19)), σ (.n (a + 20)), σ (.n (a + 21)), σ (.n (a + 22)), σ (.n (a + 23))] =
        (sq3 (capV.map σ) c0 c2 c3).2.cap ∧
      σ (.n (a + 31)) = polyEval [c0, σ vIn + sumE [c2, c3], c2, c3] (σ (.n (a + 11))) ∧
      ∀ {next : Prop} {kret : List E → Prop}, LoadHolds rd (σ loc) i (σ (.n (a + 11))) → next →
        Stmt.HoldsList C rd σ (localRoundT cur loc vIn capV i a) next kret := by
  have mem : ∀ s, s ∈ localRoundT cur loc vIn capV i a → GoodS rd S w σ s := hg
  unfold localRoundT at mem
  have g0 : ∀ s ∈ fsNextT cur (3 * i) a, GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hs))))
  have g2 : ∀ s ∈ fsNextT cur (3 * i + 1) (a + 3), GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hs))))
  have g3 : ∀ s ∈ fsNextT cur (3 * i + 2) (a + 6), GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
  have gm : ∀ s ∈ [Stmt.atom (.const (.n (a + 9)) (word 0 0)),
      .atom (.const (.n (a + 10)) (word 0 0)),
      keccakA ([.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7), .n (a + 8),
        .n (a + 9), .n (a + 10)] ++ capV) ((List.range 13).map fun k ↦ .n (a + 11 + k))],
      GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_right _ hs))
  have gt := fun s hs ↦ mem s (List.mem_append_right _ hs)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at gt gm
  obtain ⟨-, g25, g26, g27, g28, g29, g30, g31, g32⟩ := gt
  obtain ⟨z0, z1, gk⟩ := gm
  simp only [GoodS, Good] at z0 z1
  obtain ⟨e0, -, f0⟩ := fsNext_complete (C := C) g0 (hS _ _) h0
  obtain ⟨e2, -, f2⟩ := fsNext_complete (C := C) g2 (hS _ _) h2
  obtain ⟨e3, -, f3⟩ := fsNext_complete (C := C) g3 (hS _ _) h3
  have pk0 := fsPack_vals_of_good (fun s hs ↦ g0 s (List.mem_cons_of_mem _ hs))
  have pk2 := fsPack_vals_of_good (fun s hs ↦ g2 s (List.mem_cons_of_mem _ hs))
  have pk3 := fsPack_vals_of_good (fun s hs ↦ g3 s (List.mem_cons_of_mem _ hs))
  have kc := keccakA_complete (show Good rd S w σ (.keccak _ ((List.range 13).map fun k ↦
    .n (a + 11 + k)) false false) from gk)
  have q := sq3_atoms (rd := rd) (a := a) (o := a + 11) (z0 := .n (a + 9)) (z1 := .n (a + 10))
    (capV := capV) (cap := capV.map σ) pk0 pk2 pk3 kc (by rw [z0, word_zero])
    (by rw [z1, word_zero]) rfl
  simp only [GoodS, Good] at g25 g26 g28 g30 g32
  have e27 := mul_good (by omega) (by omega) g27
  have e29 := mul_good (by omega) (by omega) g29
  have e31 := mul_good (by omega) (by omega) g31
  have ev : σ (.n (a + 31)) = σ (.n a) + σ (.n (a + 11)) * (σ vIn + (1 + σ (.n (a + 11))) *
      (σ (.n (a + 3)) + (1 + σ (.n (a + 11))) * σ (.n (a + 6)))) := by
    rw [g32, e31, g30, e29, g28, e27, g26, g25, word_one]
  rw [e0, e2, e3] at q
  refine ⟨e0, e2, e3, q.1, ?_, ?_, ?_⟩
  · have := q.2
    simp only [show a + 11 + 8 = a + 19 by omega, show a + 11 + 9 = a + 20 by omega,
      show a + 11 + 10 = a + 21 by omega, show a + 11 + 11 = a + 22 by omega,
      show a + 11 + 12 = a + 23 by omega] at this
    exact this
  · rw [ev, e0, e2, e3, local_value]
  · intro next kret hst hn
    simp only [localRoundT, holdsList_append]
    refine f0 (f2 (f3 ?_))
    simp only [keccakA, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
    refine ⟨z0, z1, kc, ?_⟩
    exact ⟨hst, g25, g26, e27, g28, e29, g30, e31, g32, hn⟩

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

/-- **The position rounds, completely.** -/
theorem localRounds_complete {cur loc vIn : V} {capV : List V} {a0 : ℕ}
    (hS : ∀ d off, Atom.load d cur off ∉ S) :
    ∀ (n : ℕ) (msgs : List (E × E × E)), msgs.length = n → 1 ≤ n →
      (∀ s ∈ localRoundsT cur loc vIn capV a0 n, GoodS rd S w σ s) →
      ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) →
      (localRunF msgs (σ vIn) ⟨capV.map σ, []⟩).1.2 = σ (.n (a0 + 32 * (n - 1) + 31)) ∧
      (localRunF msgs (σ vIn) ⟨capV.map σ, []⟩).2 =
        ⟨(localRoundsT.capV' (a0 + 32 * (n - 1) + 19)).map σ, []⟩ ∧
      ∀ {next : Prop} {kret : List E → Prop},
        ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨capV.map σ, []⟩).1.1 → next →
        Stmt.HoldsList C rd σ (localRoundsT cur loc vIn capV a0 n) next kret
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
        (localRunF ms (σ vIn) ⟨capV.map σ, []⟩).1.2 = σ vI ∧
        (localRunF ms (σ vIn) ⟨capV.map σ, []⟩).2 = ⟨cV.map σ, []⟩ ∧
        (if n = 0 then vIn else .n (a0 + 32 * (n - 1) + 31)) = vI ∧
        (if n = 0 then capV else localRoundsT.capV' (a0 + 32 * (n - 1) + 19)) = cV ∧
        ∀ {next : Prop} {kret : List E → Prop},
          ReadsAt rd (σ loc) (localRunF ms (σ vIn) ⟨capV.map σ, []⟩).1.1 → next →
          Stmt.HoldsList C rd σ (localRoundsT cur loc vIn capV a0 n) next kret := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : ms = [] := List.eq_nil_of_length_eq_zero hl'
        refine ⟨vIn, capV, rfl, rfl, rfl, rfl, fun _ hn ↦ ?_⟩
        simp only [localRoundsT, List.range_zero, List.map_nil, List.flatten_nil, Stmt.HoldsList]
        exact hn
      · obtain ⟨hv, hc, hh⟩ := localRounds_complete hS n ms hl' hn hgP hr0
        have hn0 : n ≠ 0 := by omega
        exact ⟨_, _, hv, hc, by simp [hn0], by simp [hn0], hh⟩
    obtain ⟨vI, cV, hv, hc, evI, ecV, hh⟩ := pre
    rw [evI, ecV] at hgR
    obtain ⟨e0, e2, e3, e51, ecap, e59, hround⟩ :=
      localRound_complete (C := C) (cur := cur) (loc := loc) hgR hS l0 l2 l3
    refine ⟨?_, ?_, fun {next kret} hloc hn ↦ ?_⟩
    · rw [localRunF_snoc, hv, hc, show a0 + 32 * (n + 1 - 1) + 31 = a0 + 32 * n + 31 by omega, e59,
        e51]
      rfl
    · rw [localRunF_snoc, hc]
      simp only [show n + 1 - 1 = n by omega, localRoundsT.capV', List.map_cons, List.map_nil]
      rw [Fs.mk.injEq]
      refine ⟨?_, ?_⟩
      · show (sq3 (cV.map σ) m.1 m.2.1 m.2.2).2.cap = _
        rw [← ecap]
      · rfl
    · rw [localRunF_snoc, hc, readsAt_append, localRunF_length, hl'] at hloc
      obtain ⟨hloc0, hloc1⟩ := hloc
      rw [localRoundsT_succ, evI, ecV, holdsList_append]
      refine hh hloc0 (hround ?_ hn)
      have := hloc1 0 (by simp)
      rw [loadHolds_mul_gen_pow, Nat.add_zero] at this
      simp only [List.getElem_cons_zero] at this
      rw [e51]
      exact this

end
end LeanVM.Guest.B1.VerifySub

/-!
# The tail, completely

`layer_tail_complete`: on an evaluated valuation, with `t`'s packed cells and the capacity
canonical, the lane weights of the local point (at `loc`, in memory), and the honest final check,
`β` and the capacity are the squeeze's; and with the next claim's record (its value, its
pointers, its lanes and its flips) in memory, the tail holds and returns the capacity and the
cursor past `t`. The flips (`layerFlipT`) are computed from the stored lanes, the slice weights and the
top coordinate (`lflipT_holds`), and are the next claim's weights at the positions `ι` can flip
(`laterWeights_flip`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The final check and the squeeze of `β`, the weight at `W`. -/
def tailQ (o W : ℕ) : List Stmt :=
  [.atom (.mul (.n (W + 1)) (.n (o + 687)) (.n (o + 1161))),
    .atom (.add (.n (W + 2)) (.n (o + 687)) (.n (o + 1164))),
    .atom (.mul (.n (W + 3)) (.n (W + 2)) (.n (o + 1167))),
    .atom (.add (.n (W + 4)) (.n (W + 1)) (.n (W + 3))),
    .atom (.mul (.n (W + 5)) (.n W) (.n (W + 4))),
    .atom (.assertEq (.n (W + 5)) (.n (o + 1160))),
    .atom (.const (.n (W + 6)) (word 0 0)), .atom (.const (.n (W + 7)) (word 0 0)),
    keccakA ([V.n (o + 1162), .n (o + 1163), .n (o + 1165), .n (o + 1166), .n (o + 1168), .n (o + 1169), .n (W + 6), .n (W + 7)] ++
      cap5 (o + 1148)) ((List.range 13).map fun k ↦ .n (W + 8 + k))]

/-- The tail up to the squeeze of `β`: the weight copied into `W` (`copyIfT`), then `tailQ`. -/
def tailP1 (o W wv : ℕ) : List Stmt := copyIfT W wv ⧺ tailQ o W

/-- The next claim's value and pointers. -/
def tailP2 (o W : ℕ) : List Stmt :=
  [.atom (.mul (.n (W + 21)) (.n (W + 8)) (.n (o + 1167))),
    .atom (.add (.n (W + 22)) (.n (o + 1164)) (.n (W + 21))),
    .atom (.mul (.n (W + 23)) (.n (W + 8)) (.n (W + 22))),
    .atom (.add (.n (W + 24)) (.n (o + 1161)) (.n (W + 23))),
    .atom (.load (.n (W + 24)) (.n (valf% «keccak_layer» "out")) 0), .atom (.load (.n (o + 781)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 808)) (.n (valf% «keccak_layer» "out")) 4), .atom (.hint (.alloc (.n (W + 25)) 25))]

/-- The local point's slice weights (its first five coordinates). -/
def tailEqf (o W : ℕ) : List Stmt := eqfT (.n (o + 808)) 0 5 32 (sliceB W)

/-- The top coordinate, `1 + top`, the flips' buffer. -/
def tailTop (o W : ℕ) : List Stmt :=
  [.atom (.load (.n (topV W)) (.n (o + 808)) 5), .atom (.const (.n (topV W + 1)) (word 1 0)),
    .atom (.add (.n (topV W + 2)) (.n (topV W + 1)) (.n (topV W))),
    .atom (.hint (.alloc (.n (topV W + 3)) 7))]

/-- The return's copies. -/
def tailP3 (o W : ℕ) : List Stmt :=
  (List.range 5).map (fun j ↦ .atom (.copy (.n (topV W + 305 + j)) (.n (W + 16 + j)))) ⧺
  [.atom (.const (.n (topV W + 310)) (word 68719476736 0)),
    .atom (.mul (.n (topV W + 311)) (.n (o + 806)) (.n (topV W + 310))),
    .atom (.copy (.n (topV W + 312)) (.n (topV W + 311)))]

/-- The tail before its flips. -/
def tailA1 (o W wv : ℕ) : List Stmt :=
  tailP1 o W wv ⧺ tailP2 o W ⧺
    lanesOutT (W + 8) (laneW o) (W + 25) (W + 26) ⧺ [.atom (.load (.n (W + 25)) (.n (valf% «keccak_layer» "out")) 3)] ⧺
    tailEqf o W ⧺ tailTop o W

/-- The tail after its flips, but its return. -/
def tailA3 (o W : ℕ) : List Stmt := .atom (.load (.n (topV W + 3)) (.n (valf% «keccak_layer» "out")) 5) :: tailP3 o W

/-- The tail but its return. -/
def tailPre (o W wv : ℕ) : List Stmt := tailA1 o W wv ⧺ lflipsT W ⧺ tailA3 o W

theorem tailT_split (o W wv : ℕ) : tailT o W wv = tailPre o W wv ⧺
    [.ret [.n (topV W + 305), .n (topV W + 306), .n (topV W + 307), .n (topV W + 308),
      .n (topV W + 309), .n (topV W + 312)]] := by
  simp [tailT, tailPre, tailA1, tailA3, tailP1, tailQ, tailP2, tailP3, tailEqf, tailTop, keccakA,
    List.append_assoc]

/-- The residual atoms of the tail before the slices' weights. -/
def tailR1 (o W : ℕ) : List Atom :=
  [Atom.assertEq (.n (W + 5)) (.n (o + 1160)),
    .load (.n (W + 24)) (.n (valf% «keccak_layer» "out")) 0, .load (.n (o + 781)) (.n (valf% «keccak_layer» "out")) 2, .load (.n (o + 808)) (.n (valf% «keccak_layer» "out")) 4] ++
  (List.range 25).map (fun i ↦ Atom.load (.n (W + 29 + 4 * i)) (.n (W + 25)) i) ++
  [Atom.load (.n (W + 25)) (.n (valf% «keccak_layer» "out")) 3]

/-- Flip `i`'s first value. -/
def flipB (W i : ℕ) : ℕ := topV W + 4 + 43 * i

/-- Flip `i`'s block. -/
def layerFlipT (W i : ℕ) : List Stmt :=
  lflipT (.n (W + 25)) (eqfVal (sliceB W) 5 32 4) (topV W) (topV W + 2) i (flipB W i)

theorem lflipsT_eq (W : ℕ) : lflipsT W = ((List.range 7).map fun i ↦
    layerFlipT W i ⧺ [.atom (.load (.n (flipB W i + 42)) (.n (topV W + 3)) i)]).flatten := rfl

/-- The tail's first value. -/
abbrev tW (first : ℕ) : ℕ := weightEnd first (layOff first)

/-- The weight's value. -/
abbrev tV (first : ℕ) : ℕ := weightVal first (layOff first)

theorem tail_kernel {first : ℕ} (hf : first < 2) :
    (tailA1 (layOff first) (tW first) (tV first)).all isAtom = true ∧
    resid (atomsL (tailA1 (layOff first) (tW first) (tV first))) =
      tailR1 (layOff first) (tW first) ++ resid (atomsL (tailEqf (layOff first) (tW first))) ++
        [.load (.n (topV (tW first))) (.n (layOff first + 808)) 5] ∧
    (tailEqf (layOff first) (tW first)).all isAtom = true ∧
    (resid (atomsL (tailEqf (layOff first) (tW first)))).all
      (ldIn [(.n (layOff first + 808), 5)]) = true ∧
    (∀ i < 7, (layerFlipT (tW first) i).all isAtom = true ∧
      (resid (atomsL (layerFlipT (tW first) i))).all (ldIn [(.n (tW first + 25), 25)]) = true) ∧
    (tailA3 (layOff first) (tW first)).all isAtom = true ∧
    resid (atomsL (tailA3 (layOff first) (tW first))) =
      [.load (.n (topV (tW first) + 3)) (.n (valf% «keccak_layer» "out")) 5] ∧
    tV first ≤ tW first ∧ layOff first + 1167 < tW first ∧ tW first < topV (tW first) ∧
    (List.range 25).all (fun j ↦ decide (laneW (layOff first) j < tW first)) = true := by
  interval_cases first
  all_goals decide +kernel

/-- The squeeze of `β`: after the capacity of the last position round, `t`'s three words. -/
def tailSq (o : ℕ) (σ : Val) : E × Fs :=
  sq3 ((cap5 (o + 1148)).map σ) (σ (.n (o + 1161))) (σ (.n (o + 1164))) (σ (.n (o + 1167)))

set_option maxRecDepth 20000 in
/-- **The tail, completely.** -/
theorem layer_tail_complete {first : ℕ} (hf : first < 2)
    (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ tailPre (layOff first) (tW first) (tV first), GoodS rd S w σ s)
    (hSe : ∀ a ∈ resid (atomsL (tailEqf (layOff first) (tW first))), a ∉ S)
    (hSt : Atom.load (.n (topV (tW first))) (.n (layOff first + 808)) 5 ∉ S)
    (hSf : ∀ i < 7, ∀ a ∈ resid (atomsL (layerFlipT (tW first) i)), a ∉ S)
    (hSfl : ∀ i < 7, Atom.load (.n (flipB (tW first) i + 42))
      (.n (topV (tW first) + 3)) i ∈ S)
    (p1 : FsPackOk σ (.n (layOff first + 1161)) (layOff first + 1161 + 1) dsObserve)
    (p2 : FsPackOk σ (.n (layOff first + 1164)) (layOff first + 1164 + 1) dsObserve)
    (p3 : FsPackOk σ (.n (layOff first + 1167)) (layOff first + 1167 + 1) dsObserve)
    {locPt : List E} (hlocL : locPt.length = 11) (hloc : ReadsAt rd (σ (.n (layOff first + 808))) locPt)
    (hfw : ∀ i < 25, σ (.n (laneW (layOff first) i)) = eqAt (locPt.drop 6) i)
    (hfin : σ (.n (tV first)) * (σ (.n (layOff first + 687)) * σ (.n (layOff first + 1161)) +
      (σ (.n (layOff first + 687)) + σ (.n (layOff first + 1164))) * σ (.n (layOff first + 1167))) = σ (.n (layOff first + 1160))) :
    σ (.n (tW first + 8)) = (tailSq (layOff first) σ).1 ∧
      (cap5 (tW first + 16)).map σ = (tailSq (layOff first) σ).2.cap ∧
      ∀ {next : Prop} {kret : List E → Prop},
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 0 (σ (.n (layOff first + 1161)) + (tailSq (layOff first) σ).1 *
          (σ (.n (layOff first + 1164)) + (tailSq (layOff first) σ).1 * σ (.n (layOff first + 1167)))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 2 (σ (.n (layOff first + 781))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 4 (σ (.n (layOff first + 808))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 3 (σ (.n (tW first + 25))) →
        ReadsAt rd (σ (.n (tW first + 25))) (lanesOut locPt (tailSq (layOff first) σ).1) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 5 (σ (.n (topV (tW first) + 3))) →
        ReadsAt rd (σ (.n (topV (tW first) + 3)))
          (flipsOf (laterWeights (lanesOut locPt (tailSq (layOff first) σ).1) (eqKernel (locPt.take 6)))) →
        kret ((cap5 (tW first + 16)).map σ ++ [σ (.n (layOff first + 806)) * gen ^ 36]) →
        Stmt.HoldsList C rd σ (tailT (layOff first) (tW first) (tV first)) next kret := by
  obtain ⟨hall, hr, halle, hre, hflk, hall3, hr3, hwv, h1762, hWt, hlw0⟩ := tail_kernel hf
  generalize tW first = W at *
  generalize tV first = wv at *
  generalize layOff first = o at *
  have mem : ∀ s, s ∈ tailPre o W wv → GoodS rd S w σ s := hg
  have mA1 : ∀ s ∈ tailA1 o W wv, GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_left _ hs))
  have mF : ∀ s ∈ lflipsT W, GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_right _ hs))
  have mA3 : ∀ s ∈ tailA3 o W, GoodS rd S w σ s := fun s hs ↦ mem s (List.mem_append_right _ hs)
  have mA1u := mA1
  unfold tailA1 at mA1u
  have g1 : ∀ s ∈ tailP1 o W wv, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  have g2 : ∀ s ∈ tailP2 o W, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  have gl : ∀ s ∈ lanesOutT (W + 8) (laneW o) (W + 25) (W + 26), GoodS rd S w σ s :=
    fun s hs ↦ mA1u s (by simp [hs])
  have ge : ∀ s ∈ tailEqf o W, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  have gt : ∀ s ∈ tailTop o W, GoodS rd S w σ s := fun s hs ↦ mA1u s (by simp [hs])
  have g3 : ∀ s ∈ tailP3 o W, GoodS rd S w σ s := fun s hs ↦ mA3 s (List.mem_cons_of_mem _ hs)
  -- the final check's values
  have e0 : σ (.n W) = σ (.n wv) := by
    by_cases hW : W = wv
    · rw [hW]
    · have g0 := g1 (.atom (.copy (.n W) (.n wv))) (by simp [tailP1, copyIfT, hW])
      simpa only [GoodS, Good] using g0
  have g1' : ∀ s ∈ tailQ o W, GoodS rd S w σ s := fun s hs ↦ g1 s (by simp [tailP1, hs])
  simp only [tailQ, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at g1'
  obtain ⟨e2, e3, e4, e5, e6, -, z0, z1, gk⟩ := g1'
  simp only [GoodS, Good] at e3 e5 z0 z1
  have e2' := mul_good (by omega) (by omega) e2
  have e4' := mul_good (by omega) (by omega) e4
  have e6' := mul_good (by omega) (by omega) e6
  -- the squeeze of `β`
  have kc := keccakA_complete (show Good rd S w σ (.keccak _ ((List.range 13).map fun k ↦
    .n (W + 8 + k)) false false) from gk)
  have hsq := sq3_atoms (a := o + 1161) (o := W + 8) (cap := (cap5 (o + 1148)).map σ) p1
    (by simpa [Nat.add_assoc] using p2) (by simpa [Nat.add_assoc] using p3)
    (by simpa [cap5, Nat.add_assoc] using kc)
    (by rw [z0, word_zero]) (by rw [z1, word_zero]) rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at hsq
  have eβ : σ (.n (W + 8)) = (tailSq o σ).1 := by
    rw [tailSq, sq3]; simpa [Nat.add_assoc] using hsq.1
  have ecap : (cap5 (W + 16)).map σ = (tailSq o σ).2.cap := by
    rw [tailSq, sq3, ← hsq.2]
    simp [cap5, Nat.add_assoc]
  refine ⟨eβ, ecap, fun {next kret} ho0 ho2 ho4 ho3 hlan ho5 hfl hret ↦ ?_⟩
  -- the next claim's value
  have g2' := g2
  simp only [tailP2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at g2'
  obtain ⟨f29, f30, f31, f32, -, -, -, -⟩ := g2'
  simp only [GoodS, Good] at f30 f32
  have f29' := mul_good (by omega) (by omega) f29
  have f31' := mul_good (by omega) (by omega) f31
  have ev : σ (.n (W + 24)) = σ (.n (o + 1161)) + (tailSq o σ).1 *
      (σ (.n (o + 1164)) + (tailSq o σ).1 * σ (.n (o + 1167))) := by
    rw [f32, f31', f30, f29', eβ]
  -- the lanes' values
  have hlv : ∀ i < 25, σ (.n (W + 29 + 4 * i)) = (lanesOut locPt (tailSq o σ).1).getD i 0 := by
    intro i hi
    have gi := fun s hs ↦ gl s (List.mem_flatten.mpr ⟨_, List.mem_map.mpr
      ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩)
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at gi
    obtain ⟨a0, a1, a2, a3, -⟩ := gi
    simp only [GoodS, Good] at a1 a3
    have hlw : ∀ j < 25, laneW o j < W := fun j hj ↦ by
      have := List.all_eq_true.mp hlw0 j (List.mem_range.mpr hj)
      simpa using this
    have hl3 := hlw ((i % 5 + 3) % 5 + 5 * (i / 5)) (by omega)
    have a0' := mul_good (h := a0) (by omega) (by omega)
    have a2' := mul_good (h := a2) (by omega) (by omega)
    rw [show W + 26 + 4 * i + 3 = W + 29 + 4 * i by omega] at a3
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
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, -⟩ := eqfT_holds (pt := .n (o + 808)) (off := 0) (n := 5)
    (count := 32) (b := sliceB W) (by norm_num) (by norm_num) (by decide) (by decide)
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
  obtain ⟨t0, t1, t2, -⟩ := gt'
  simp only [GoodS, Good] at t1 t2
  have htop : σ (.n (topV W)) = locPt.getD 5 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact load_val (w := w) t0 hSt (hloc 5 (by omega))
  -- the flips
  have hflips : ∀ {nx : Prop}, nx → Stmt.HoldsList C rd σ (lflipsT W) nx kret := by
    intro nx hnx
    rw [lflipsT_eq, holdsList_range_flatten _ _ (fun i ↦ by
      show Stmt.noRetList (lflipT _ _ _ _ i _ ++ _) = true
      rw [lflipBlk_noRet]; rfl)]
    refine ⟨fun i hi ↦ ?_, hnx⟩
    obtain ⟨hai, hri⟩ := hflk i hi
    have mi : ∀ s ∈ layerFlipT W i ⧺ [.atom (.load (.n (flipB W i + 42)) (.n (topV W + 3)) i)],
        GoodS rd S w σ s := fun s hs ↦ mF s (by
      rw [lflipsT_eq]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩)
    have hFi : ∀ {nx' : Prop} {kr : List E → Prop}, nx' →
        Stmt.HoldsList C rd σ (layerFlipT W i) nx' kr :=
      block_holds hai hσ (fun s hs ↦ mi s (List.mem_append_left _ hs))
        (resid_ldIn hri (hSf i hi) fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨_, hlan, by simp [lanesOut]⟩)
    obtain ⟨hv, -⟩ := lflipT_holds (lanesOut_length _ _) hlan (hFi (kr := fun _ ↦ True) trivial)
    rw [holdsList_append]
    refine hFi ?_
    simp only [Stmt.HoldsList, Stmt.Holds]
    refine ⟨?_, trivial⟩
    have gs := mi (.atom (.load (.n (flipB W i + 42)) (.n (topV W + 3)) i)) (by simp)
    refine holds_of_good (w := w) gs ?_
    simp only [Side]
    split
    · show LoadHolds rd _ _ _
      have hfi := hfl i (by simp [flipsOf]; omega)
      simp only [flipsOf, List.getElem_map, List.getElem_range] at hfi
      rw [laterWeights_flip _ _ (by simp [hlocL]) hi] at hfi
      convert hfi using 1
      rw [hv]
      refine congrArg List.sum (List.map_congr_left fun o ho ↦ ?_)
      rw [hent _ (Nat.mod_lt _ (by norm_num)), hrs5, List.take_take, show min 5 6 = 5 from rfl]
      congr 2
      simp only [topOf]
      rw [List.getD_eq_getElem _ _ (by simp [hlocL]), List.getElem_take,
        ← List.getD_eq_getElem _ 0 (by omega), ← htop]
      split
      · rfl
      · rw [t2, t1, word_one]
    · rename_i hnS
      exact absurd (hSfl i hi) hnS
  -- the return
  have g3' := g3
  simp only [tailP3, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at g3'
  obtain ⟨hcp, c10', c11', c12'⟩ := g3'
  simp only [GoodS, Good] at c10' c12'
  have c11'' := mul_good (by omega) (by omega) c11'
  have hcp' : ∀ j < 5, σ (.n (topV W + 305 + j)) = σ (.n (W + 16 + j)) := fun j hj ↦ by
    have := hcp j hj
    simpa [GoodS, Good] using this
  -- the blocks
  rw [tailT_split, tailPre, holdsList_append, holdsList_append, holdsList_append]
  refine block_holds hall hσ mA1 ?_ (hflips ?_)
  · rw [hr]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · simp only [tailR1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at ha
        rcases ha with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
        · left
          show σ (.n (W + 5)) + σ (.n (o + 1160)) = 0
          rw [e6', e0, e5, e2', e4', e3, ← hfin]
          exact e_add_self _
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
      simp only [List.mem_singleton] at ha
      subst ha
      exact Or.inl ho5
    · simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
      convert hret using 1
      have h0 := hcp' 0 (by omega)
      have h1 := hcp' 1 (by omega)
      have h2 := hcp' 2 (by omega)
      have h3 := hcp' 3 (by omega)
      have h4 := hcp' 4 (by omega)
      simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4
      simp only [cap5, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, c12', c11'', c10', word_2p36]

end
end LeanVM.Guest.B1.VerifySub
