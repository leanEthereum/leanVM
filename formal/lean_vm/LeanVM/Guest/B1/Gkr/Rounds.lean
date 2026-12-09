/-
  LeanVM.Guest.B1.Gkr.Rounds

  Runs of GKR rounds between round records, and rounds chained.
-/

module

public import LeanVM.Guest.B1.Sumcheck.MeaningP
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.B1.Tables.Basic
import Mathlib.Tactic.Ring

/-!
# Rounds between records

A round record (`ROUND_FS = 0`, `ROUND_CURSOR = 1`, `ROUND_CLAIM = 2`, `ROUND_SLOTS = 3` words)
holds a sponge's token, a stream cursor and a claim. `GkRoundsOut n s rd rec pt npt`: from the
record at `rec`, `n` rounds (`GkrRunR`) read `4n` words at its cursor and their eq factors at
`pt[0 .. n]`, store their challenges at `npt[0 .. n]`, and the record `s` records on, at
`rec·g^(3s)`, holds the token, the cursor and the claim after them. An iteration of a radix-four
layer's loop moves one record (`s = 1`).

* `gkrRunR_append`: rounds run in sequence;
* `gkRoundsOut_append`: two runs of rounds, the second from the first's last record, are one.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`n` GKR rounds between records `s` apart**: the record at `rec` holds the token `t`, the
cursor and the claim; the rounds' words at the cursor, their eq factors at `pt`, their
challenges at `npt`; the record at `rec·g^(3s)` holds the final token, the cursor `4n` words on
and the final claim. -/
def GkRoundsOut (n s : ℕ) (rd : Reader) (rec pt npt : E) : Prop :=
  ∃ (t cur claim : E) (cs : List (List E)) (es : List E),
    LoadHolds rd rec 0 t ∧ LoadHolds rd rec 1 cur ∧ LoadHolds rd rec 2 claim ∧
    cs.length = n ∧ (∀ c ∈ cs, c.length = 4) ∧ ReadsAt rd cur cs.flatten ∧
    es.length = n ∧ ReadsAt rd pt es ∧
    ∃ (rs : List E) (fin t' : E), GkrRunR rd cs es claim t rs fin t' ∧ ReadsAt rd npt rs ∧
      LoadHolds rd rec (3 * s) t' ∧ LoadHolds rd rec (3 * s + 1) (cur * gen ^ (4 * n)) ∧
      LoadHolds rd rec (3 * s + 2) fin

/-! ## Rounds in sequence -/

theorem gkrRunR_length {rd : Reader} : ∀ {cs : List (List E)} {es : List E} {claim t : E}
    {rs : List E} {fin t' : E}, cs.length = es.length → GkrRunR rd cs es claim t rs fin t' →
    rs.length = cs.length
  | [], _, _, _, _, _, _, _, ⟨h, _, _⟩ => by simp [h]
  | _ :: _, [], _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, _, _, _, _, hl, ⟨_, _, _, _, _, hrs, h⟩ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [hrs, List.length_cons, gkrRunR_length hl h, List.length_cons]

/-- **Rounds in sequence**: a run of rounds, then one from its final claim and token, are one. -/
theorem gkrRunR_append {rd : Reader} : ∀ {cs1 : List (List E)} {es1 : List E} {claim t : E}
    {rs1 : List E} {fin1 t1 : E} {cs2 : List (List E)} {es2 rs2 : List E} {fin t' : E},
    cs1.length = es1.length → GkrRunR rd cs1 es1 claim t rs1 fin1 t1 →
    GkrRunR rd cs2 es2 fin1 t1 rs2 fin t' →
    GkrRunR rd (cs1 ++ cs2) (es1 ++ es2) claim t (rs1 ++ rs2) fin t'
  | [], [], _, _, _, _, _, _, _, _, _, _, _, ⟨h1, h2, h3⟩, h => by subst h1 h2 h3; exact h
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, _, _, _, _, _, _, _, _, _, _, hl, ⟨r, d, t2, rs', hp, hrs, h⟩, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    subst hrs
    exact ⟨r, d, t2, rs' ++ _, hp, rfl, gkrRunR_append hl h h2⟩

theorem flatten_length_four {cs : List (List E)} (h : ∀ c ∈ cs, c.length = 4) :
    cs.flatten.length = 4 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons, List.length_append, h c (by simp),
      ih fun c' hc' => h c' (by simp [hc']), List.length_cons]
    ring

/-- **Rounds in sequence**: `n1` rounds from `rec` to `s1` records on, then `n2` from there to
`s2` further, are `n1 + n2` rounds from `rec` to `s1 + s2` records on. -/
theorem gkRoundsOut_append {rd : Reader} {n1 n2 s1 s2 : ℕ} {rec pt npt : E}
    (h1 : GkRoundsOut n1 s1 rd rec pt npt)
    (h2 : GkRoundsOut n2 s2 rd (rec * gen ^ (3 * s1)) (pt * gen ^ n1) (npt * gen ^ n1)) :
    GkRoundsOut (n1 + n2) (s1 + s2) rd rec pt npt := by
  obtain ⟨t, cur, claim, cs1, es1, ht, hcur, hcl, hl1, h4, hr1, he1, hre1, rs1, fin1, t1, hrun1,
    hrs1, ht1, hu1, hf1⟩ := h1
  obtain ⟨t2, cur2, claim2, cs2, es2, ht2, hcur2, hcl2, hl2, h42, hr2, he2, hre2, rs2, fin, t',
    hrun2, hrs2, ht', hu2, hf2⟩ := h2
  rw [loadHolds_mul_gen_pow] at ht2 hcur2 hcl2 ht' hu2 hf2
  rw [Nat.add_zero] at ht2
  obtain rfl := loadHolds_unique ht2 ht1
  obtain rfl := loadHolds_unique hcur2 hu1
  obtain rfl := loadHolds_unique hcl2 hf1
  have hle : cs1.length = es1.length := hl1.trans he1.symm
  refine ⟨t, cur, claim, cs1 ++ cs2, es1 ++ es2, ht, hcur, hcl, by simp [hl1, hl2],
    fun c hc => ?_, ?_, by simp [he1, he2], ?_, rs1 ++ rs2, fin, t',
    gkrRunR_append hle hrun1 hrun2, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact h4 c h
    · exact h42 c h
  · rw [List.flatten_append, tbReadsAt_append, flatten_length_four h4, hl1]
    exact ⟨hr1, hr2⟩
  · rw [tbReadsAt_append, he1]
    exact ⟨hre1, hre2⟩
  · rw [tbReadsAt_append, gkrRunR_length hle hrun1, hl1]
    exact ⟨hrs1, hrs2⟩
  · rwa [show 3 * (s1 + s2) = 3 * s1 + 3 * s2 by ring]
  · rw [show 3 * (s1 + s2) + 1 = 3 * s1 + (3 * s2 + 1) by ring,
      show cur * gen ^ (4 * (n1 + n2)) = cur * gen ^ (4 * n1) * gen ^ (4 * n2) by ring]
    exact hu2
  · rwa [show 3 * (s1 + s2) + 2 = 3 * s1 + (3 * s2 + 2) by ring]

/-- No rounds: a record's facts. -/
theorem gkRoundsOut_zero {rd : Reader} {rec pt npt t cur claim : E}
    (ht : LoadHolds rd rec 0 t) (hcur : LoadHolds rd rec 1 cur) (hcl : LoadHolds rd rec 2 claim) :
    GkRoundsOut 0 0 rd rec pt npt :=
  ⟨t, cur, claim, [], [], ht, hcur, hcl, rfl, by simp, readsAt_nil _ _, rfl, readsAt_nil _ _, [],
    claim, t, ⟨rfl, rfl, rfl⟩, readsAt_nil _ _, ht, by simpa using hcur, hcl⟩

end
end LeanVM.Guest.B1.Tables
