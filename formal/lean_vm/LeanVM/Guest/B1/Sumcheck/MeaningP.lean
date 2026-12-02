/-
  LeanVM.Guest.B1.Sumcheck.MeaningP

  The interface of B1's sumcheck functions: what each computes on the carried sponge, and the
  statement that its function in a program computes it (`Meaning.lean`: at `coreProgram`).
-/

module

public import LeanVM.Guest.B1.Common.Sponge
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.ExpTables

/-!
# Sumcheck rounds: meanings (TRIAGE G #30-32)

For each function of the guest (`lean_ethereum.py`, G below) its meaning on its argument and
return words, the Fiat-Shamir sponge as the guest carries it (`Fs`, `B1/Common/Sponge.lean`); that
its relation in `coreProgram` implies that meaning is proved in `Batch.lean`.

| function | meaning |
| --- | --- |
| `batch_sumcheck__L25` | `Node.batchRounds`, 25 rounds |

Each round's `fs_grind_squeeze` grinds `ROUND2_GRIND_BITS = grindingBits 2 = 1` bit: its nonce is
the round's third word, `grind_check` inlined reads the window table `tabs`, and the challenge is
the nonce's permutation's (`Fs.grindSqueeze`). Its soundness (`batch_sumcheck_sound`,
`Batch.lean`) reads the proof of work from `grind_check`'s soundness on a memory image
(`Link.GcSound1`).

A round record (`ROUND_FS = 0`, `ROUND_CURSOR = 5`, `ROUND_CLAIM = 6`, `ROUND_SLOTS = 7`) holds a
sponge's five capacity cells, a stream cursor and a claim in consecutive words (`fs_load`,
`fs_store` at stride `1`), the next record `7` words on.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A record's five capacity cells, its fields `stride` words apart from offset `off`. -/
def CapAt (rd : Reader) (rec : E) (off stride : ℕ) (cap : List E) : Prop :=
  cap.length = 5 ∧ ∀ j (hj : j < cap.length), LoadHolds rd rec (off + j * stride) cap[j]

/-! ## GKR rounds (TRIAGE #31)

`gkr_layer`'s equality-mode rounds of `sumcheck _ 5` (`sumcheckRoundPoly 5 claim (some e)`), as
in `gkrStep 2`: each `gkr_round`, inlined, so not a function of its own; runs of them between
round records are `B1/Gkr/Rounds.lean`'s. -/

/-- `MU_CAP + 2`: where the rounds' challenges go in the point buffer. -/
abbrev gkrChallengeAt : ℕ := 42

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

/-- **`n` GKR rounds between records**: the record at `rec` carries a sponge's capacity and a
claim; the `4n` stream words at the cursor `cur` are the rounds' coefficients `c1 .. c4`, the words
`pt[q]`, `q < n`, the previous point's coordinates; the rounds (`gkrRun`) store their challenges at
`pt[42 + q]` (and a zero at `pt[42 + n]` when `n` is odd), and the next record `rec·g^7` carries
the sponge, the cursor `4n` words on and the claim after them. -/
def GkrRoundsOut (n : ℕ) (rd : Reader) (rec pt cur : E) : Prop :=
  ∃ (cap : List E) (claim : E) (cs : List (List E)) (es : List E),
    CapAt rd rec 0 1 cap ∧ LoadHolds rd rec 6 claim ∧
    cs.length = n ∧ (∀ c ∈ cs, c.length = 4) ∧ ReadsAt rd cur cs.flatten ∧
    es.length = n ∧ ReadsAt rd pt es ∧
    let res := gkrRun cs es claim ⟨cap, []⟩
    ReadsAt rd (pt * gen ^ gkrChallengeAt) res.1 ∧
    (n % 2 = 1 → LoadHolds rd pt (gkrChallengeAt + n) 0) ∧
    CapAt rd rec 7 1 res.2.2.cap ∧
    LoadHolds rd rec 12 (cur * gen ^ (4 * n)) ∧
    LoadHolds rd rec 13 res.2.1

/-! ## `batch_sumcheck` (TRIAGE #32) -/

/-- `Node.batchRounds` on the carried sponge: per round `g(1)`, `g(∞)` absorbed, the round's proof
of work of `grindingBits 2` bits on its nonce and the challenge drawn (`Fs.grindSqueeze`), the
degree-2 round folded. The challenges, the final claim, the final sponge. -/
def bsRun : List (E × E × E) → E → Fs → (List E × E) × Fs
  | [], claim, s => (([], claim), s)
  | (g1, gInf, n) :: rest, claim, s =>
    let r := ((s.absorb g1 dsObserve).absorb gInf dsObserve).grindSqueeze (grindingBits 2) n
    let g0 := claim + g1
    let res := bsRun rest ((gInf * r.1 + (g0 + g1 + gInf)) * r.1 + g0) r.2
    ((r.1 :: res.1.1, res.1.2), res.2)

/-- Every round's proof of work in `bsRun` passes (`Fs.GrindOk`). -/
def bsOk : List (E × E × E) → E → Fs → Prop
  | [], _, _ => True
  | (g1, gInf, n) :: rest, claim, s =>
    let s1 := (s.absorb g1 dsObserve).absorb gInf dsObserve
    let r := s1.grindSqueeze (grindingBits 2) n
    let g0 := claim + g1
    s1.GrindOk (grindingBits 2) n ∧ bsOk rest ((gInf * r.1 + (g0 + g1 + gInf)) * r.1 + g0) r.2

/-- **`batch_sumcheck(fs0..fs4, msgs, running, point, tabs, n)`**: from the carried capacity
(nothing waiting), the `n` rounds' words at `msgs` (`g(1)`, `g(∞)` and the nonce per round) are
`Node.batchRounds running rounds` (`bsRun`), its challenges stored at `point`; the function
returns the final sponge's capacity and the final claim; with the window tables at `tabs`, every
round's proof of work passes (`bsOk`). -/
def MeaningBatchSumcheck (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [f0, f1, f2, f3, f4, msgs, running, point, tabs], rets =>
      ∃ rounds : List (E × E × E), rounds.length = n ∧
        ReadsAt rd msgs (rounds.flatMap fun g ↦ [g.1, g.2.1, g.2.2]) ∧
        let res := bsRun rounds running ⟨[f0, f1, f2, f3, f4], []⟩
        ReadsAt rd point res.1.1 ∧ rets = res.2.cap ++ [res.1.2] ∧
        (WinTabs rd tabs → bsOk rounds running ⟨[f0, f1, f2, f3, f4], []⟩)
  | _, _ => False

end
end LeanVM.Guest.B1
