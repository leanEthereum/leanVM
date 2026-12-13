module

public import Zkvm.Extraction.AgreementSet.Fast.Sponge
public import Zkvm.Extraction.AgreementSet.Lite
public import Zkvm.Extraction.AgreementSet.Announced
public import Zkvm.EndToEnd.Sound.ReplayUpTo
import all Zkvm.Extraction.AgreementSet.Announced
import Snark.Sponge.KeccakHash

/-!
# The replay up to the stuck point, on the dictionary

The forms the compiled extractor runs of `EndToEnd/Sound/ReplayUpTo.lean`, on the dictionary's
permutation (`fwdD`) and the state without the record (`ReplayState`), events reduced to their
values (`EvP`):

* **`skelReplayUpToD`**: `skelReplayUpTo (fwdD d)`, the same match tree as `skelReplayD`
  (`skelReplayUpToD_eq`);
* **`skelBlindD`**: `skelBlind` (`skelBlindD_eq`);
* **`bodyKnownL`**: `bodyKnown` on the lite layout (`bodyKnown_built`), at most the events it
  counts (`bodyKnownL_le`); `bodyKnownS`, the same from the body skeleton's length
  (`bodyKnownS_eq`).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open Common Common.Parameters Common.Transcript Iop Cost.Ram Pcs.Parameters
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash Snark.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open Pcs.Whir.Sound LeanVM.Ram LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet
open Snark (skipOpening)
open Snark.Rom (positionsOf skipOpeningBytes skipOpeningBytes_eq)

@[expose] public section

/-! ## The replay up to the stuck point -/

/-- **`skelReplayUpTo` at `fwdD d`**, on the state without the record, its events reduced to their
values: the events performed, the operations left from the stuck one, the state before it. -/
def skelReplayUpToD (d : Dict) : List Op → List E → ReplayState → List EvP × List Op × ReplayState
  | [], _, s => ([], [], s)
  | .read :: sk, cs, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none =>
      match absorbD d s.sponge x dsObserve with
      | some sp =>
        let u := skelReplayUpToD d sk cs ⟨sp, rest, s.roots⟩
        ((some x, none) :: u.1, u.2)
      | none => ([], .read :: sk, s)
    | _, _ => ([], .read :: sk, s)
  | .sample :: sk, cs, s =>
    match squeezeD d s.sponge with
    | some c =>
      let u := skelReplayUpToD d sk (c.1 :: cs) ⟨c.2, s.proof, s.roots⟩
      ((none, some c.1) :: u.1, u.2)
    | none => ([], .sample :: sk, s)
  | .grind b :: sk, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none =>
      match absorbNonceD d s.sponge n with
      | some c =>
        let u := skelReplayUpToD d sk [] ⟨c.2, rest, s.roots⟩
        ((none, none) :: u.1, u.2)
      | none => ([], .grind b :: sk, s)
    | _, _ => ([], .grind b :: sk, s)
  | .commit height width row :: sk, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none =>
      match takeScalar rest0 with
      | some (x1, rest) =>
        match absorbD d s.sponge x0 dsObserve with
        | some sp0 =>
          match absorbD d sp0 x1 dsObserve with
          | some sp1 =>
            let roots := s.roots ++ [(Common.KeccakHash.digestFromHalves (x0, x1), height, width, row)]
            let u := skelReplayUpToD d sk [] ⟨sp1, rest, roots⟩
            ((none, none) :: u.1, u.2)
          | none => ([], .commit height width row :: sk, s)
        | none => ([], .commit height width row :: sk, s)
      | none => ([], .commit height width row :: sk, s)
    | _, _ => ([], .commit height width row :: sk, s)
  | .query i depth count :: sk, cs, s => match s.roots[i]? with
    | some (_, height, _, row) =>
      match skipOpeningBytes height row (positionsOf depth count count cs.reverse) s.proof with
      | some rest =>
        let u := skelReplayUpToD d sk [] ⟨s.sponge, rest, s.roots⟩
        ((none, none) :: u.1, u.2)
      | none => ([], .query i depth count :: sk, s)
    | none => ([], .query i depth count :: sk, s)

/-- The partial replay's result with its events reduced to their values and its state's record
dropped. -/
def upToD (u : List Ev × List Op × VerifierProgramState) : List EvP × List Op × ReplayState :=
  (u.1.map Ev.pair, u.2.1, .of u.2.2)

/-- **The partial replay on the dictionary is the partial replay's**: its events reduced to their
values, the same operations left, its state's sponge, bytes and roots. -/
theorem skelReplayUpToD_eq (d : Dict) : ∀ (sk : List Op) (cs : List E) (s : VerifierProgramState),
    skelReplayUpToD d sk cs (.of s) = upToD (skelReplayUpTo (fwdD d) sk cs s)
  | [], _, s => rfl
  | op :: sk, cs, s => by
    cases op with
    | read =>
      rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
        rcases hg : s.sponge.ground with _ | g <;>
        simp only [skelReplayUpToD, skelReplayUpTo, opStep, ReplayState.of, hs, hg, absorbD_eq] <;>
        try rfl
      rcases absorb (m := Option) (fwdD d) s.sponge x dsObserve with _ | sp
      · rfl
      · have ih := skelReplayUpToD_eq d sk cs { s with sponge := sp, proof := rest }
        simp only [ReplayState.of] at ih
        simp only [Option.map_some, ih, upToD, List.map_cons]
        rfl
    | sample =>
      simp only [skelReplayUpToD, skelReplayUpTo, opStep, ReplayState.of, squeezeD_eq]
      rcases squeeze (m := Option) (fwdD d) s.sponge with _ | c
      · rfl
      · have ih := skelReplayUpToD_eq d sk (c.1 :: cs) { s with sponge := c.2 }
        simp only [ReplayState.of] at ih
        simp only [Option.map_some, ih, upToD, List.map_cons]
        rfl
    | grind b =>
      rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
        rcases hg : s.sponge.ground with _ | g <;>
        simp only [skelReplayUpToD, skelReplayUpTo, opStep, ReplayState.of, hs, hg,
          absorbNonceD_eq] <;>
        try rfl
      rcases absorbNonce (m := Option) (fwdD d) s.sponge x with _ | c
      · rfl
      · have ih := skelReplayUpToD_eq d sk [] { s with sponge := c.2, proof := rest }
        simp only [ReplayState.of] at ih
        simp only [Option.map_some, ih, upToD, List.map_cons]
        rfl
    | commit ht w row =>
      rcases hs : takeScalar s.proof with _ | ⟨x0, rest0⟩ <;>
        rcases hg : s.sponge.ground with _ | g <;>
        simp only [skelReplayUpToD, skelReplayUpTo, opStep, ReplayState.of, hs, hg, absorbD_eq] <;>
        try rfl
      rcases takeScalar rest0 with _ | ⟨x1, rest⟩
      · rfl
      · dsimp only
        rcases absorb (m := Option) (fwdD d) s.sponge x0 dsObserve with _ | sp0
        · rfl
        · simp only [Option.bind_some]
          rcases absorb (m := Option) (fwdD d) sp0 x1 dsObserve with _ | sp1
          · rfl
          · have ih := skelReplayUpToD_eq d sk []
              { s with
                sponge := sp1, proof := rest,
                roots := s.roots ++ [(Common.KeccakHash.digestFromHalves (x0, x1), ht, w, row)] }
            simp only [ReplayState.of] at ih
            simp only [Option.map_some, ih, upToD, List.map_cons]
            rfl
    | query i depth count =>
      rcases hr : s.roots[i]? with _ | ⟨root, height, width, row⟩ <;>
        simp only [skelReplayUpToD, skelReplayUpTo, opStep, ReplayState.of, hr] <;> try rfl
      rw [skipOpeningBytes_eq height width row]
      rcases skipOpening height width row _ s.proof with _ | o
      · rfl
      · have ih := skelReplayUpToD_eq d sk [] { s with proof := o.2 }
        simp only [ReplayState.of] at ih
        simp only [Option.map_some, ih, upToD, List.map_cons]
        rfl

/-! ## The data past the stuck point -/

/-- **`skelBlind`, its events reduced to their values.** -/
def skelBlindD : List Op → Bytes → List (Digest256 × ℕ × ℕ × ℕ) →
    Option (List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ))
  | [], b, roots => some ([], b, roots)
  | .read :: sk, b, roots => match takeScalar b with
    | some (x, rest) => (skelBlindD sk rest roots).map fun r ↦ ((some x, none) :: r.1, r.2)
    | none => none
  | .sample :: sk, b, roots =>
    (skelBlindD sk b roots).map fun r ↦ ((none, some 0) :: r.1, r.2)
  | .grind _ :: sk, b, roots => match takeScalar b with
    | some (_, rest) => (skelBlindD sk rest roots).map fun r ↦ ((none, none) :: r.1, r.2)
    | none => none
  | .commit height width row :: sk, b, roots => match takeScalar b with
    | some (x0, rest0) => match takeScalar rest0 with
      | some (x1, rest) =>
        let roots' := roots ++ [(Common.KeccakHash.digestFromHalves (x0, x1), height, width, row)]
        (skelBlindD sk rest roots').map fun r ↦ ((none, none) :: r.1, r.2)
      | none => none
    | none => none
  | .query _ _ _ :: sk, b, roots =>
    (skelBlindD sk b roots).map fun r ↦ ((none, none) :: r.1, r.2)

/-- **The parse without the sponge, on values, is the parse's.** -/
theorem skelBlindD_eq : ∀ (sk : List Op) (b : Bytes) (roots : List (Digest256 × ℕ × ℕ × ℕ)),
    skelBlindD sk b roots = (skelBlind sk b roots).map fun x ↦ (x.1.map Ev.pair, x.2)
  | [], _, _ => rfl
  | .read :: sk, b, roots => by
    simp only [skelBlindD, skelBlind]
    rcases takeScalar b with _ | ⟨x, rest⟩
    · rfl
    · simp only [Option.bind_some, skelBlindD_eq sk rest roots, Option.map_map]
      rfl
  | .sample :: sk, b, roots => by
    simp only [skelBlindD, skelBlind, skelBlindD_eq sk b roots, Option.map_map]
    rfl
  | .grind _ :: sk, b, roots => by
    simp only [skelBlindD, skelBlind]
    rcases takeScalar b with _ | ⟨x, rest⟩
    · rfl
    · simp only [Option.bind_some, skelBlindD_eq sk rest _, Option.map_map]
      rfl
  | .commit height width row :: sk, b, roots => by
    simp only [skelBlindD, skelBlind]
    rcases takeScalar b with _ | ⟨x0, rest0⟩
    · rfl
    · simp only [Option.bind_some]
      rcases takeScalar rest0 with _ | ⟨x1, rest⟩
      · rfl
      · simp only [Option.bind_some, skelBlindD_eq sk rest _, Option.map_map]
        rfl
  | .query _ _ _ :: sk, b, roots => by
    simp only [skelBlindD, skelBlind, skelBlindD_eq sk b roots, Option.map_map]
    rfl

/-! ## Reads only -/

/-- **A parse of reads without the sponge reads the bytes' first scalars.** -/
theorem skelBlindD_reads : ∀ (n : ℕ) (b : Bytes) (roots : List (Digest256 × ℕ × ℕ × ℕ))
    {r : List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ)},
    skelBlindD (List.replicate n .read) b roots = some r →
      r.1.mapM (fun p : EvP ↦ p.1) = takeScalars n b
  | 0, b, roots, r, h => by
    simp only [List.replicate, skelBlindD, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, b, roots, r, h => by
    simp only [List.replicate, skelBlindD] at h
    rcases hx : takeScalar b with _ | ⟨x, rest⟩
    · simp [hx] at h
    · simp only [hx, Option.map_eq_some_iff] at h
      obtain ⟨r', h', rfl⟩ := h
      rw [takeScalars, hx, Option.bind_some, ← skelBlindD_reads n rest roots h', List.mapM_cons]
      rcases List.mapM (fun p : EvP ↦ p.1) r'.1 with _ | xs <;> rfl

/-- **The partial replay of reads, then the parse of their rest, reads the bytes' first
scalars.** -/
theorem skelReplayUpToD_reads (d : Dict) : ∀ (n : ℕ) (cs : List E) (s : ReplayState)
    {b : List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ)},
    skelBlindD (skelReplayUpToD d (List.replicate n .read) cs s).2.1
      (skelReplayUpToD d (List.replicate n .read) cs s).2.2.proof
      (skelReplayUpToD d (List.replicate n .read) cs s).2.2.roots = some b →
    ((skelReplayUpToD d (List.replicate n .read) cs s).1 ++ b.1).mapM (fun p : EvP ↦ p.1) =
      takeScalars n s.proof
  | 0, cs, s, b, h => by
    simp only [List.replicate, skelReplayUpToD, skelBlindD, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, cs, s, b, h => by
    have hstuck : ∀ {b : List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ)},
        skelBlindD (.read :: List.replicate n .read) s.proof s.roots = some b →
        b.1.mapM (fun p : EvP ↦ p.1) = takeScalars (n + 1) s.proof := fun hb ↦
      skelBlindD_reads (n + 1) s.proof s.roots hb
    rcases hx : takeScalar s.proof with _ | ⟨x, rest⟩
    · simp only [List.replicate, skelReplayUpToD, hx] at h ⊢
      simpa using hstuck h
    rcases hg : s.sponge.ground with _ | g
    · rcases hv : absorbD d s.sponge x dsObserve with _ | sp
      · simp only [List.replicate, skelReplayUpToD, hx, hg, hv] at h ⊢
        simpa using hstuck h
      · simp only [List.replicate, skelReplayUpToD, hx, hg, hv] at h ⊢
        have ih := skelReplayUpToD_reads d n cs ⟨sp, rest, s.roots⟩ h
        rw [takeScalars, hx, Option.bind_some, ← ih, List.cons_append, List.mapM_cons]
        rcases List.mapM (fun p : EvP ↦ p.1)
          ((skelReplayUpToD d (List.replicate n .read) cs ⟨sp, rest, s.roots⟩).1 ++ b.1)
          with _ | xs <;> rfl
    · simp only [List.replicate, skelReplayUpToD, hx, hg] at h ⊢
      simpa using hstuck h

/-! ## The rounds known -/

/-- **`bodyKnown` on the lite layout.** -/
def bodyKnownL (lay : LayoutLite) (ρ n : ℕ) : ℕ :=
  match Whir.ladder lay.stackLog ρ with
  | some config => levelsKnown lay.stackLog 0 0 config (n - (skBodyHeadL lay ρ).length)
  | none => 0

theorem bodyKnown_built {bytecode : List K} {lm : ℕ} {rows : List ℕ} {layout : Layout}
    (h : buildLayout bytecode lm rows = some layout) (ρ n : ℕ) :
    bodyKnown layout ρ n = bodyKnownL (layoutLite layout) ρ n := by
  unfold bodyKnown bodyKnownL skBodyHead skBodyHeadL
  rw [skFront_built h]
  rfl

theorem levelsKnown_le (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level) (n : ℕ),
    levelsKnown logN index A levels n ≤ n
  | _, _, [], _ => Nat.zero_le _
  | _, _, [_], n => Nat.div_le_self _ _
  | index, A, level :: next :: rest, n => by
    rw [levelsKnown]
    split
    · exact Nat.div_le_self _ _
    · rename_i hn
      have := levelsKnown_le logN (index + 1) (A + level.fold) (next :: rest)
        (n - (skFoldRounds level.fold).length -
          (skMidTail logN index (A + level.fold) level next).length)
      have hf : level.fold ≤ (skFoldRounds level.fold).length := by
        rw [length_skFoldRounds]
        exact Nat.le_mul_of_pos_right _ skFoldRound_length_pos
      omega

/-- **The rounds known are at most the events counted.** -/
theorem bodyKnownL_le (lay : LayoutLite) (ρ n : ℕ) : bodyKnownL lay ρ n ≤ n := by
  unfold bodyKnownL
  split
  · exact (levelsKnown_le _ _ _ _ _).trans (Nat.sub_le _ _)
  · exact Nat.zero_le _

/-- **`bodyKnownL` from the body skeleton's length `skLen`**: its head is all but the opening's
skeleton (`skWhir`), so the head need not be built. -/
def bodyKnownS (skLen stackLog ρ n : ℕ) : ℕ :=
  match Whir.ladder stackLog ρ with
  | some config => levelsKnown stackLog 0 0 config (n - (skLen - (skWhir stackLog ρ).length))
  | none => 0

theorem bodyKnownS_eq (lay : LayoutLite) (ρ n : ℕ) :
    bodyKnownS (skBodyL lay ρ).length lay.stackLog ρ n = bodyKnownL lay ρ n := by
  have hl : (skBodyL lay ρ).length - (skWhir lay.stackLog ρ).length = (skBodyHeadL lay ρ).length := by
    simp only [skBodyL, skBodyHeadL, List.length_append, List.length_cons, List.length_nil]
    omega
  unfold bodyKnownS bodyKnownL
  rw [hl]

end

end LeanVM.Extraction.AgreementSet.Direct
