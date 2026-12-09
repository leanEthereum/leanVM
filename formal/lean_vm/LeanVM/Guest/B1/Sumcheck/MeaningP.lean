/-
  LeanVM.Guest.B1.Sumcheck.MeaningP

  The interface of B1's sumcheck functions: what each computes on the carried sponge, and the
  statement that its function in a program computes it (`Meaning.lean`: at `coreProgram`).
-/

module

public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.Data.NameStrings

/-!
# Sumcheck rounds: meanings

For each function of the guest (`lean_ethereum.py`, G below) its meaning on its argument and
return words, the Fiat-Shamir sponge as the guest carries it (`Fs`, `B1/Common/Sponge.lean`), and
`…_SpecP P`, the statement that its relation in the program `P` is that meaning (`…_Spec` at
`coreProgram`, `Meaning.lean`, proved as `…_holds`).

| function | meaning |
| --- | --- |
| `sumcheck_round4` | one plain round of `sumcheck _ 4 [none]` (`sumcheckRoundPoly 4 claim none`, a sample), the sponge's token in a round record |
| `batch_sumcheck__L23` | `batchRounds`, 23 rounds |

Each round's `fs_grind_squeeze` grinds `ROUND3_GRIND_BITS`, `ROUND5_GRIND_BITS`,
`ROUND2_GRIND_BITS` bits, all zero as deployed (`grindingBits` of a degree at most `8`): its
challenge is a plain squeeze (`Fs.grindSqueeze`), and the window table `tabs` each takes is
not read.

A round record (`ROUND_FS = 0`, `ROUND_CURSOR = 1`, `ROUND_CLAIM = 2`, `ROUND_SLOTS = 3`) holds the
token of a sponge's state (`fs_load`, `fs_store` at stride `1`), a stream cursor and a claim in
consecutive words, the next record `3` words on.

A meaning holds of any reader, so it states each permutation as the `KECCAK` it is (`PermR`,
`B1/Fs/Templates.lean`), with its challenge and next token among the meaning's words; the
`…R_sound` theorems give, on a table's reader and a token naming the carried state, the Spec's
sponge run (`gkrRun`, `bsRun`) and the token naming its final state.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `sumcheck_round4` -/

/-- **`sumcheck_round4(rd, msg_cursor, claim, tabs)`**: the record at `rd` holds the sponge's
token `t`; the three stream words at the cursor are the round polynomial's `c0, c2, c3`
(`sumcheckRoundPoly 4 claim none`: `c1 = claim + c2 + c3`), absorbed, then the challenge `y`
squeezed (`PermR`); the next record (`rd·g^3`) holds the token `t'` of the state after it; the
function returns the cursor three words on, the polynomial at `y` (`polyEval`) and `y`. -/
def MeaningSumcheckRound4 (rd : Reader) : List E → List E → Prop
  | [rec, cur, claim, _], rets =>
      ∃ (t c0 c2 c3 : E), LoadHolds rd rec 0 t ∧ ReadsAt rd cur [c0, c2, c3] ∧
        ∃ y d t', PermR rd t (obsMsgs [c0, c2, c3] dsObserve) y d t' ∧ LoadHolds rd rec 3 t' ∧
          rets = [cur * gen ^ 3, polyEval [c0, claim + sumE [c2, c3], c2, c3] y, y]
  | _, _ => False

/-! ## GKR rounds

`gkr_layer`'s equality-mode rounds of `sumcheck _ 5` (`sumcheckRoundPoly 5 claim (some e)`), as
in `gkrStep 2`: each `gkr_round`, inlined, so not a function of its own; runs of them between
round records are `B1/Gkr/Rounds.lean`'s. -/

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

/-- `gkrRun` as the guest performs it from the token `t`: each round's permutation (`PermR`), its
challenge among `rs`, the final claim `fin` and the final token `t'`. -/
def GkrRunR (rd : Reader) : List (List E) → List E → E → E → List E → E → E → Prop
  | cs :: rest, e :: es, claim, t, rs, fin, t' =>
    ∃ r d t1 rs', PermR rd t (obsMsgs cs dsObserve) r d t1 ∧ rs = r :: rs' ∧
      GkrRunR rd rest es (polyEval ((claim + e * sumE cs) :: cs) r) t1 rs' fin t'
  | _, _, claim, t, rs, fin, t' => rs = [] ∧ fin = claim ∧ t' = t

/-- **`GkrRunR` is `gkrRun`** on a table's reader, from a token naming the state `S` with nothing
waiting. -/
theorem GkrRunR.sound {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) :
    ∀ {cs : List (List E)} {es : List E} {claim t : E} {rs : List E} {fin t' : E}
      {S : KeccakState}, (∀ c ∈ cs, c.length ≤ 4) → GkrRunR rd cs es claim t rs fin t' →
      rd.TokenOf t S →
      rs = (gkrRun cs es claim ⟨S, []⟩).1 ∧ fin = (gkrRun cs es claim ⟨S, []⟩).2.1 ∧
        rd.TokenOf t' (gkrRun cs es claim ⟨S, []⟩).2.2.state ∧
        (gkrRun cs es claim ⟨S, []⟩).2.2.pend = []
  | [], _, _, _, _, _, _, _, _, ⟨h1, h2, h3⟩, ht => by subst h1 h2 h3; exact ⟨rfl, rfl, ht, rfl⟩
  | _ :: _, [], _, _, _, _, _, _, _, ⟨h1, h2, h3⟩, ht => by subst h1 h2 h3; exact ⟨rfl, rfl, ht, rfl⟩
  | c :: cs, e :: es, claim, t, rs, fin, t', S, hc, ⟨r, d, t1, rs', hp, hrs, hrest⟩, ht => by
    obtain ⟨h1, h2, h3⟩ := hp.absorbSqueeze hf hrows (hc c (List.mem_cons_self ..)) ht
    have hs : (((⟨S, []⟩ : Fs).absorbAll c dsObserve).squeeze.2 : Fs) =
        ⟨((⟨S, []⟩ : Fs).absorbAll c dsObserve).squeeze.2.state, []⟩ := rfl
    obtain ⟨i1, i2, i3, i4⟩ := GkrRunR.sound hf hrows (fun c' hc' ↦ hc c' (List.mem_cons_of_mem _ hc'))
      hrest h2
    subst hrs h1
    simp only [gkrRun]
    rw [hs]
    exact ⟨by rw [i1], i2, i3, i4⟩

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

/-- `bsRun` as the guest performs it from the token `t`: each round's permutation (`PermR`), its
challenge among `rs`, the final claim `fin` and the final token `t'`. -/
def BsRunR (rd : Reader) : List (E × E) → E → E → List E → E → E → Prop
  | [], claim, t, rs, fin, t' => rs = [] ∧ fin = claim ∧ t' = t
  | (g1, gInf) :: rest, claim, t, rs, fin, t' =>
    ∃ r d t1 rs', PermR rd t (obsMsgs [g1, gInf] dsObserve) r d t1 ∧ rs = r :: rs' ∧
      BsRunR rd rest ((gInf * r + (claim + g1 + g1 + gInf)) * r + (claim + g1)) t1 rs' fin t'

/-- **`BsRunR` is `bsRun`** on a table's reader, from a token naming the state `S` with nothing
waiting. -/
theorem BsRunR.sound {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) :
    ∀ {rounds : List (E × E)} {claim t : E} {rs : List E} {fin t' : E} {S : KeccakState},
      BsRunR rd rounds claim t rs fin t' → rd.TokenOf t S →
      rs = (bsRun rounds claim ⟨S, []⟩).1.1 ∧ fin = (bsRun rounds claim ⟨S, []⟩).1.2 ∧
        rd.TokenOf t' (bsRun rounds claim ⟨S, []⟩).2.state ∧
        (bsRun rounds claim ⟨S, []⟩).2.pend = []
  | [], _, _, _, _, _, _, ⟨h1, h2, h3⟩, ht => by subst h1 h2 h3; exact ⟨rfl, rfl, ht, rfl⟩
  | (g1, gInf) :: rounds, claim, t, rs, fin, t', S, ⟨r, d, t1, rs', hp, hrs, hrest⟩, ht => by
    obtain ⟨h1, h2, h3⟩ := hp.absorbSqueeze hf hrows (by simp) ht
    have hs : (((⟨S, []⟩ : Fs).absorbAll [g1, gInf] dsObserve).squeeze.2 : Fs) =
        ⟨((⟨S, []⟩ : Fs).absorbAll [g1, gInf] dsObserve).squeeze.2.state, []⟩ := rfl
    obtain ⟨i1, i2, i3, i4⟩ := BsRunR.sound hf hrows hrest h2
    subst hrs h1
    simp only [bsRun]
    rw [show ((⟨S, []⟩ : Fs).absorb g1 dsObserve).absorb gInf dsObserve =
      (⟨S, []⟩ : Fs).absorbAll [g1, gInf] dsObserve from rfl, hs]
    exact ⟨by rw [i1], i2, i3, i4⟩

/-- **`batch_sumcheck(fs0, msgs, running, point, tabs, n)`**: from the token `fs0` (nothing
waiting), the `n` rounds' words at `msgs` (`g(1)`, `g(∞)` per round) are `batchRounds running
rounds` (`BsRunR`, `bsRun`), its challenges stored at `point`; the function returns the final
token and the final claim. -/
def MeaningBatchSumcheck (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, msgs, running, point, _], rets =>
      ∃ rounds : List (E × E), rounds.length = n ∧
        ReadsAt rd msgs (rounds.flatMap fun g ↦ [g.1, g.2]) ∧
        ∃ (rs : List E) (fin t' : E), BsRunR rd rounds running fs0 rs fin t' ∧
          ReadsAt rd point rs ∧ rets = [t', fin]
  | _, _ => False

/-- `batch_sumcheck__L23`'s function in `P` is its meaning. -/
def batch_sumcheck_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    P.Rel rd fn_idx% «batch_sumcheck__L23» args rets ↔ MeaningBatchSumcheck 23 rd args rets

end
end LeanVM.Guest.B1
