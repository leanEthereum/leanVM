/-
  Guest.Functions.Gkr.Rounds

  Runs of GKR rounds between round records, and rounds chained.
-/

module

public import Guest.Functions.Sumcheck.MeaningP
public import Guest.GuestConst
import Guest.Functions.Tables.Basic
import Mathlib.Tactic.Ring

/-!
# Rounds between records

A round record (`ROUND_FS = 0`, `ROUND_CURSOR = 1`, `ROUND_CLAIM = 2`, `ROUND_SLOTS = 3` words)
holds a pointer to a sponge's state, a stream cursor and a claim. `GkRoundsOut n s rd rec pt npt`:
from the record at `rec`, `n` rounds read `4n` words at its cursor and their eq factors at
`pt[0 .. n]`; through any state `S` its pointer names, the rounds (`gkrRun` from `⟨S, []⟩`) store
their challenges at `npt[0 .. n]`, and the record `s` records on, at `rec·g^(3s)`, holds a pointer
naming the final state, the cursor `4n` words on and the final claim. An iteration of a radix-four
layer's loop moves one record (`s = 1`).

* `gkrRun_append`: rounds run in sequence;
* `gkRoundsOut_append`: two runs of rounds, the second from the first's last record, are one.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common

@[expose] public section

/-! ## Rounds in sequence -/

theorem gkrRun_length : ∀ (cs : List (List E)) (es : List E) (claim : E) (s : Fs),
    cs.length = es.length → (gkrRun cs es claim s).1.length = cs.length
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, h => by simp at h
  | _ :: cs, _ :: es, _, _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [gkrRun, List.length_cons, gkrRun_length cs es _ _ h]

/-- From nothing waiting, the rounds end with nothing waiting. -/
theorem gkrRun_pend : ∀ (cs : List (List E)) (es : List E) (claim : E) (s : Fs),
    s.pend = [] → (gkrRun cs es claim s).2.2.pend = []
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | _ :: cs, _ :: es, _, _, _ => gkrRun_pend cs es _ _ (Fs.squeeze_pend _)

/-- **Rounds in sequence**: the rounds `cs1`, then `cs2` from their final claim and sponge. -/
theorem gkrRun_append : ∀ (cs1 : List (List E)) (es1 : List E) (cs2 : List (List E)) (es2 : List E)
    (claim : E) (s : Fs), cs1.length = es1.length →
    gkrRun (cs1 ++ cs2) (es1 ++ es2) claim s =
      ((gkrRun cs1 es1 claim s).1 ++ (gkrRun cs2 es2 (gkrRun cs1 es1 claim s).2.1
        (gkrRun cs1 es1 claim s).2.2).1,
        (gkrRun cs2 es2 (gkrRun cs1 es1 claim s).2.1 (gkrRun cs1 es1 claim s).2.2).2)
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | c :: cs1, e :: es1, cs2, es2, claim, s, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, gkrRun, gkrRun_append cs1 es1 cs2 es2 _ _ h, List.cons_append]

/-- A sponge with nothing waiting is its state. -/
theorem fs_eta_nil {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s
  simp_all

/-- **`n` GKR rounds between records `s` apart**: the record at `rec` holds the pointer `t`, the
cursor and the claim; the rounds' words at the cursor, their eq factors at `pt`; the record at
`rec·g^(3s)` holds a pointer `t'` and the cursor `4n` words on; through any state `S` that `t`
names, the rounds from `⟨S, []⟩` store their challenges at `npt`, the record at `rec·g^(3s)`
holds their final claim and `t'` names their final state. -/
def GkRoundsOut (n s : ℕ) (rd : Reader) (rec pt npt : E) : Prop :=
  ∃ (t cur claim : E) (cs : List (List E)) (es : List E),
    LoadHolds rd rec 0 t ∧ LoadHolds rd rec 1 cur ∧ LoadHolds rd rec 2 claim ∧
    cs.length = n ∧ (∀ c ∈ cs, c.length = 4) ∧ ReadsAt rd cur cs.flatten ∧
    es.length = n ∧ ReadsAt rd pt es ∧
    ∃ t', LoadHolds rd rec (3 * s) t' ∧ LoadHolds rd rec (3 * s + 1) (cur * gen ^ (4 * n)) ∧
      ∀ S : KeccakState, PtrOf rd t S →
        ReadsAt rd npt (gkrRun cs es claim ⟨S, []⟩).1 ∧
        LoadHolds rd rec (3 * s + 2) (gkrRun cs es claim ⟨S, []⟩).2.1 ∧
        PtrOf rd t' (gkrRun cs es claim ⟨S, []⟩).2.2.state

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
  obtain ⟨t, cur, claim, cs1, es1, ht, hcur, hcl, hl1, h4, hr1, he1, hre1, t1, ht1, hu1, hrun1⟩ := h1
  obtain ⟨t2, cur2, claim2, cs2, es2, ht2, hcur2, hcl2, hl2, h42, hr2, he2, hre2, t', ht', hu2,
    hrun2⟩ := h2
  rw [loadHolds_mul_gen_pow] at ht2 hcur2 hcl2 ht' hu2
  rw [Nat.add_zero] at ht2
  obtain rfl := loadHolds_unique ht2 ht1
  obtain rfl := loadHolds_unique hcur2 hu1
  have hle : cs1.length = es1.length := hl1.trans he1.symm
  refine ⟨t, cur, claim, cs1 ++ cs2, es1 ++ es2, ht, hcur, hcl, by simp [hl1, hl2],
    fun c hc => ?_, ?_, by simp [he1, he2], ?_, t', ?_, ?_, fun S hS => ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact h4 c h
    · exact h42 c h
  · rw [List.flatten_append, tbReadsAt_append, flatten_length_four h4, hl1]
    exact ⟨hr1, hr2⟩
  · rw [tbReadsAt_append, he1]
    exact ⟨hre1, hre2⟩
  · rwa [show 3 * (s1 + s2) = 3 * s1 + 3 * s2 by ring]
  · rw [show 3 * (s1 + s2) + 1 = 3 * s1 + (3 * s2 + 1) by ring,
      show cur * gen ^ (4 * (n1 + n2)) = cur * gen ^ (4 * n1) * gen ^ (4 * n2) by ring]
    exact hu2
  obtain ⟨hrs1, hf1, hp1⟩ := hrun1 S hS
  have hpend := gkrRun_pend cs1 es1 claim ⟨S, []⟩ rfl
  have hlen := gkrRun_length cs1 es1 claim ⟨S, []⟩ hle
  rw [gkrRun_append cs1 es1 cs2 es2 claim _ hle]
  generalize gkrRun cs1 es1 claim ⟨S, []⟩ = X at hrs1 hf1 hp1 hpend hlen ⊢
  obtain ⟨r1, f1, S1, p1⟩ := X
  dsimp only at hrs1 hf1 hp1 hpend hlen ⊢
  subst hpend
  obtain rfl := loadHolds_unique hcl2 hf1
  obtain ⟨hrs2, hf2, hp2⟩ := hrun2 S1 hp1
  refine ⟨?_, ?_, hp2⟩
  · rw [tbReadsAt_append, hlen, hl1]
    exact ⟨hrs1, hrs2⟩
  · rw [show 3 * (s1 + s2) + 2 = 3 * s1 + (3 * s2 + 2) by ring, ← loadHolds_mul_gen_pow]
    exact hf2

/-- No rounds: a record's facts. -/
theorem gkRoundsOut_zero {rd : Reader} {rec pt npt t cur claim : E}
    (ht : LoadHolds rd rec 0 t) (hcur : LoadHolds rd rec 1 cur) (hcl : LoadHolds rd rec 2 claim) :
    GkRoundsOut 0 0 rd rec pt npt :=
  ⟨t, cur, claim, [], [], ht, hcur, hcl, rfl, by simp, readsAt_nil _ _, rfl, readsAt_nil _ _, t,
    ht, by simpa using hcur, fun _ hS => ⟨readsAt_nil _ _, hcl, hS⟩⟩

end
end LeanVM.Guest.Functions.Tables
