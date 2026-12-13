/-
  Guest.Functions.Sumcheck.MeaningP

  The interface of the function level's sumcheck functions: what each computes on the carried sponge, and the
  statement that its function in a program computes it (`Meaning.lean`: at `coreProgram`).
-/

module

public import Guest.Functions.FiatShamir.Templates
public import Guest.GuestConst
public import Guest.Data.NameStrings

/-!
# Sumcheck rounds: meanings

For each function of the guest (`lean_ethereum.py`, G below) its meaning on its argument and
return words, the Fiat-Shamir sponge as the guest carries it (`Fs`, `Functions/Common/Sponge.lean`), and
`…_SpecP P`, the statement that its relation in the program `P` is that meaning (`…_Spec` at
`coreProgram`, `Meaning.lean`, proved as `…_holds`).

| function | meaning |
| --- | --- |
| `sumcheck_round4` | one plain round of `sumcheck _ 4 [none]` (`sumcheckRoundPoly 4 claim none`, a sample), a pointer to the sponge in a round record |
| `batch_sumcheck__L23` | `batchRounds`, 23 rounds |

Each round's `fs_grind_squeeze` grinds `ROUND3_GRIND_BITS`, `ROUND5_GRIND_BITS`,
`ROUND2_GRIND_BITS` bits, all zero as deployed (`grindingBits` of a degree at most `8`): its
challenge is a plain squeeze (`Fs.grindSqueeze`), and the window table `tabs` each takes is
not read.

A round record (`ROUND_FS = 0`, `ROUND_CURSOR = 1`, `ROUND_CLAIM = 2`, `ROUND_SLOTS = 3`) holds a
pointer to a sponge's state (`fs_load`, `fs_store` at stride `1`), a stream cursor and a claim in
consecutive words, the next record `3` words on.

A meaning states the function's relation exactly: its first permutation continues the sponge of
the five words it loads through its pointer (`CapAt`, `Fs.ofWords`), and a pointer it stores or
returns is a run of a state (`StateAt`); the `….sound` theorems give, through a pointer naming the
sponge `S` (`PtrOf`), the Spec's sponge run from `⟨S, []⟩` (`gkrRun`, `bsRun`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open Common

@[expose] public section

/-! ## `sumcheck_round4` -/

/-- **`sumcheck_round4(rd, msg_cursor, claim, tabs)`**: the record at `rd` holds the pointer `t`;
the three stream words at the cursor are the round polynomial's `c0, c2, c3`
(`sumcheckRoundPoly 4 claim none`: `c1 = claim + c2 + c3`), absorbed on the sponge of the five
words loaded through `t`, then the challenge `y` squeezed; the next record (`rd·g^3`) holds a
pointer to the squeeze's state; the function returns the cursor three words on, the polynomial at
`y` (`polyEval`) and `y`. -/
def MeaningSumcheckRound4 (rd : Reader) : List E → List E → Prop
  | [rec, cur, claim, _], rets =>
      ∃ (t c0 c2 c3 : E), LoadHolds rd rec 0 t ∧ ReadsAt rd cur [c0, c2, c3] ∧ ∃ ws, CapAt rd t ws ∧
        let q := ((Fs.ofWords ws).absorbAll [c0, c2, c3] dsObserve).squeeze
        ∃ p, StateAt rd p q.2.state ∧ LoadHolds rd rec 3 p ∧
          rets = [cur * gen ^ 3, polyEval [c0, claim + sumE [c2, c3], c2, c3] q.1, q.1]
  | _, _ => False

/-- **`sumcheck_round4` through a record's pointer naming `S`**: the round on `⟨S, []⟩`. -/
theorem MeaningSumcheckRound4.sound {rd : Reader} {rec cur claim tabs : E} {rets : List E}
    (h : MeaningSumcheckRound4 rd [rec, cur, claim, tabs] rets) :
    ∃ (t c0 c2 c3 : E), LoadHolds rd rec 0 t ∧ ReadsAt rd cur [c0, c2, c3] ∧
      ∀ S : KeccakState, PtrOf rd t S →
        let q := ((⟨S, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze
        ∃ p, StateAt rd p q.2.state ∧ LoadHolds rd rec 3 p ∧
          rets = [cur * gen ^ 3, polyEval [c0, claim + sumE [c2, c3], c2, c3] q.1, q.1] := by
  obtain ⟨t, c0, c2, c3, h0, hr, ws, hw, p, hp, h3, rfl⟩ := h
  refine ⟨t, c0, c2, c3, h0, hr, fun S hS ↦ ?_⟩
  rw [hw.eq_capOf hS, ((sim_ofWords S).absorbAll _ dsObserve).squeeze] at hp ⊢
  exact ⟨p, hp, h3, rfl⟩

/-! ## GKR rounds

`gkr_layer`'s equality-mode rounds of `sumcheck _ 5` (`sumcheckRoundPoly 5 claim (some e)`), as
in `gkrStep 2`: each `gkr_round`, inlined, so not a function of its own; runs of them between
round records are `Functions/Gkr/Rounds.lean`'s. -/

/-- The equality-mode rounds from the claim and the sponge, round `q` on its four coefficients
`c1 .. c4` (absorbed) and the previous point's coordinate `es[q]`: `c0 = claim + e·Σ c` (the
coefficient `sumcheckRoundPoly 5 claim (some e)` derives), the challenge squeezed, the claim the
polynomial there. The challenges, the final claim and the final sponge. -/
def gkrRun : List (List E) → List E → E → Fs → List E × E × Fs
  | cs :: rest, e :: es, claim, s =>
    let r := (s.absorbAll cs dsObserve).squeeze
    let res := gkrRun rest es (polyEval ((claim + e * sumE cs) :: cs) r.1) r.2
    (r.1 :: res.1, res.2)
  | _, _, claim, s => ([], claim, s)

theorem Fs.Sim.gkrRun_eq {s t : Fs} (h : s.Sim t) :
    ∀ (cs : List (List E)) (es : List E) (claim : E),
      (gkrRun cs es claim s).1 = (gkrRun cs es claim t).1 ∧
        (gkrRun cs es claim s).2.1 = (gkrRun cs es claim t).2.1 ∧
        (gkrRun cs es claim s).2.2.Sim (gkrRun cs es claim t).2.2
  | c :: rest, e :: es, claim => by
    simp only [gkrRun, (h.absorbAll c dsObserve).squeeze]
    exact ⟨trivial, trivial, Fs.Sim.refl _⟩
  | [], _, _ => ⟨rfl, rfl, h⟩
  | _ :: _, [], _ => ⟨rfl, rfl, h⟩

/-! ## `batch_sumcheck` -/

/-- `batchRounds` on the carried sponge: per round `g(1)`, `g(∞)` absorbed, the challenge
squeezed, the degree-2 round folded. The challenges, the final claim, the final sponge. -/
def bsRun : List (E × E) → E → Fs → (List E × E) × Fs
  | [], claim, s => (([], claim), s)
  | (g1, gInf) :: rest, claim, s =>
    let r := ((s.absorb g1 dsObserve).absorb gInf dsObserve).squeeze
    let g0 := claim + g1
    let res := bsRun rest ((gInf * r.1 + (g0 + g1 + gInf)) * r.1 + g0) r.2
    ((r.1 :: res.1.1, res.1.2), res.2)

theorem Fs.Sim.bsRun_eq {s t : Fs} (h : s.Sim t) :
    ∀ (rounds : List (E × E)) (claim : E),
      (bsRun rounds claim s).1 = (bsRun rounds claim t).1 ∧
        (bsRun rounds claim s).2.Sim (bsRun rounds claim t).2
  | [], _ => ⟨rfl, h⟩
  | (g1, gInf) :: rest, claim => by
    simp only [bsRun, ((h.absorb g1 dsObserve).absorb gInf dsObserve).squeeze]
    exact ⟨trivial, Fs.Sim.refl _⟩

/-- At least one round, the final sponge is the same. -/
theorem Fs.Sim.bsRun_cons {s t : Fs} (h : s.Sim t) (g : E × E) (rest : List (E × E)) (claim : E) :
    bsRun (g :: rest) claim s = bsRun (g :: rest) claim t := by
  obtain ⟨g1, gInf⟩ := g
  simp only [bsRun, ((h.absorb g1 dsObserve).absorb gInf dsObserve).squeeze]

/-- **`batch_sumcheck(fs0, msgs, running, point, tabs, n)`**, `n ≥ 1`: from the sponge of the five
words loaded through `fs0`, the `n` rounds' words at `msgs` (`g(1)`, `g(∞)` per round) are
`batchRounds running rounds` (`bsRun`), its challenges stored at `point`; the function returns a
pointer to the final state and the final claim. -/
def MeaningBatchSumcheck (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, msgs, running, point, _], rets =>
      ∃ rounds : List (E × E), rounds.length = n ∧
        ReadsAt rd msgs (rounds.flatMap fun g ↦ [g.1, g.2]) ∧ ∃ ws, CapAt rd fs0 ws ∧
          ReadsAt rd point (bsRun rounds running (Fs.ofWords ws)).1.1 ∧ ∃ p,
            StateAt rd p (bsRun rounds running (Fs.ofWords ws)).2.state ∧
            rets = [p, (bsRun rounds running (Fs.ofWords ws)).1.2]
  | _, _ => False

/-- **`batch_sumcheck` through a pointer naming `S`**, `n ≥ 1`: its rounds run on `⟨S, []⟩`. -/
theorem MeaningBatchSumcheck.sound {n : ℕ} (hn : 1 ≤ n) {rd : Reader} {fs0 msgs running point tabs : E}
    {rets : List E} {S : KeccakState} (h : MeaningBatchSumcheck n rd [fs0, msgs, running, point, tabs] rets)
    (ht : PtrOf rd fs0 S) :
    ∃ rounds : List (E × E), rounds.length = n ∧
      ReadsAt rd msgs (rounds.flatMap fun g ↦ [g.1, g.2]) ∧
      ReadsAt rd point (bsRun rounds running ⟨S, []⟩).1.1 ∧ ∃ p,
        StateAt rd p (bsRun rounds running ⟨S, []⟩).2.state ∧
        rets = [p, (bsRun rounds running ⟨S, []⟩).1.2] := by
  obtain ⟨rounds, hl, hm, ws, hw, hp, p, hs, rfl⟩ := h
  obtain ⟨g, rest, rfl⟩ : ∃ g rest, rounds = g :: rest :=
    match rounds, hl with
    | g :: rest, _ => ⟨g, rest, rfl⟩
    | [], h => absurd h (by simp at h; omega)
  rw [hw.eq_capOf ht, (sim_ofWords S).bsRun_cons] at hp hs ⊢
  exact ⟨g :: rest, hl, hm, hp, p, hs, rfl⟩

/-- `batch_sumcheck__L23`'s function in `P` is its meaning. -/
def batch_sumcheck_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «batch_sumcheck__L23» args rets ↔ MeaningBatchSumcheck 23 rd args rets

end
end LeanVM.Guest.Functions
