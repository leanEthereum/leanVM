/-
  Guest.Functions.Whir.QOpen

  A level's queries: the openings the witness names, one a sampled query, pass `openOneWithHash`
  against the level's root, agree where they meet, and leave each query's fold in its cell.
-/

module

public import Guest.Functions.Whir.Witness
public import Zkvm.FiatShamir.WithHash
public import Guest.Functions.Whir.LrpSound
import Guest.Functions.Opening.Level
import Guest.Functions.Opening.Marks
public import Guest.Functions.Merkle.Meaning
public import Zkvm.OpenDecode
import Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# The queries' openings

A level opens its distinct sampled positions in increasing order (`opening_queries`,
`MeaningOpeningQueries` at the paths `ws`) and names, for every other query, the opener of its
position (`level_repeats`, `MeaningLevelRepeats`). The witness gives every sampled query the
opened path at its position (`osOpenedAt`).

* `opened_le`: the opened paths are at most the level's queries.
* `queries_open`: over a checked cap and the positions `qs` the decodes wrote, the openings
  `toOpening … (osOpenedAt ws (osQPos rd queries s))`, `s < n`, are at the positions `qs`, each
  passes `openOneWithHash` against the root, they agree where they meet (`PhaseAgrees`), query
  `s`'s fold cell holds its row's fold, and at level 0 each row leads with the zeros `zeros`
  names.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile Common
  Common.KeccakHash Common.Transcript
open LeanVM.Protocol.Verifier Pcs.Verifier Common.Parameters

@[expose] public section

variable {rd : Reader}

/-- The opened path at `w`'s position is `w`, where the paths' positions are distinct. -/
theorem osOpenedAt_of {ws : List QW} (hnd : ws.Pairwise fun a b ↦ a.1 ≠ b.1) {w : QW}
    (hw : w ∈ ws) : osOpenedAt ws w.1 = w := by
  have h : ws.find? (fun x ↦ decide (x.1 = w.1)) = some w := by
    induction ws with
    | nil => simp at hw
    | cons a l ih =>
      rw [List.pairwise_cons] at hnd
      rcases List.mem_cons.mp hw with rfl | hl
      · simp
      · rw [List.find?_cons_of_neg (by simpa using hnd.1 w hl)]
        exact ih hnd.2 hl
  unfold osOpenedAt
  rw [h]
  rfl

/-- A sampled query's position, read back from its cell. -/
theorem osQPos_of_load {queries : E} {s q : ℕ} (hq : q < 2 ^ 64)
    (h : LoadHolds rd queries s (eOfNat q)) : osQPos rd queries s = q := by
  have e : (eOfNat q).limb 0 = K.ofBits q := by simp [eOfNat, limb_ofK]
  unfold osQPos
  rw [memRead_of_load h, e, kToNat_ofBits, Nat.mod_eq_of_lt hq]

/-- What a level's opened paths `ws` give, by `level_opened`: positions increasing strictly and
below `2^64`, and slots that are distinct queries. -/
private theorem opened_slots {sh : OqShape} {cd n : ℕ} {ws : List QW} {queries : E}
    {slots : List ℕ} (hd : sh.pd + cd ≤ 64) {cap : E}
    (hinc : ((ws.map (toOpening rd cap cd (sh.pd + cd))).map (·.leafIndex)).IsChain (· < ·))
    (hop : ∀ o ∈ ws.map (toOpening rd cap cd (sh.pd + cd)), o.leafIndex < 2 ^ (sh.pd + cd))
    (hsl : ∀ k < ws.length, slots.getD k 0 < n ∧
      LoadHolds rd queries (slots.getD k 0) (eOfNat (ws.getD k default).1)) :
    (ws.map (·.1)).Pairwise (· < ·) ∧ (∀ p ∈ ws.map (·.1), p < 2 ^ 64) ∧
      (∀ k < ws.length, (ws.map (·.1)).getD k 0 = (ws.getD k default).1) ∧
      ∀ j < ws.length, ∀ j' < ws.length, slots.getD j 0 = slots.getD j' 0 → j = j' := by
  have hmap : (ws.map (toOpening rd cap cd (sh.pd + cd))).map (·.leafIndex) = ws.map (·.1) := by
    rw [List.map_map]
    rfl
  rw [hmap] at hinc
  have hpw : (ws.map (·.1)).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hinc
  have h64 : ∀ p ∈ ws.map (·.1), p < 2 ^ 64 := fun p hp ↦ by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    exact lt_of_lt_of_le (hop _ (List.mem_map_of_mem hw))
      (Nat.pow_le_pow_right (by norm_num) hd)
  have hget : ∀ k < ws.length, (ws.map (·.1)).getD k 0 = (ws.getD k default).1 := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk]
  refine ⟨hpw, h64, hget, fun j hj j' hj' h ↦ ?_⟩
  have hmem : ∀ k < ws.length, (ws.map (·.1)).getD k 0 ∈ ws.map (·.1) := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk)]
    exact List.getElem_mem _
  have e : (ws.map (·.1)).getD j 0 = (ws.map (·.1)).getD j' 0 := by
    have h1 := (hsl j hj).2
    have h2 := (hsl j' hj').2
    rw [← hget j hj] at h1
    rw [← hget j' hj', ← h] at h2
    exact eOfNat_inj (h64 _ (hmem j hj)) (h64 _ (hmem j' hj')) (loadHolds_unique h1 h2)
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj')] at e
  have hnd : (ws.map (·.1)).Nodup := hpw.imp fun h ↦ Nat.ne_of_lt h
  exact hnd.getElem_inj_iff.mp e

/-- **The opened paths are at most the queries**: each is a query's, and no two one's. -/
theorem opened_le {sh : OqShape} {cd n N odd : ℕ} {ws : List QW}
    {cap flags capL flagsL coefs queries tabs nG oddG nLast zeros r0 r1 : E} {rets : List E}
    {root : Digest256}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, coefs, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hcapL : capL = cap * gen ^ 2 ^ (cd + 1)) (hflagsL : flagsL = flags * gen ^ 2 ^ cd)
    (hcap : MeaningVerifyMerkleCap cd rd [cap, flags] [r0, r1])
    (hroot : (r0, r1) = digestHalves root) (hcd : 2 ≤ cd) (hd : sh.pd + cd ≤ 64) :
    ws.length ≤ n := by
  obtain ⟨rounds, slots, -, -, -, hinc, -, hop, hsl, -⟩ :=
    level_opened hm hcapL hflagsL hcap hroot hcd
  obtain ⟨-, -, -, hinj⟩ := opened_slots hd hinc (fun o ho ↦ (hop o ho).2.1)
    (fun k hk ↦ ⟨(hsl k hk).1, (hsl k hk).2.1⟩)
  exact slots_le (o := fun j ↦ slots.getD j 0) (fun j hj ↦ (hsl j hj).1) hinj

/-- **A level's queries open**: under `opening_queries`' meaning at the paths `ws`, the cap's
check to the root and `level_repeats`' meaning on `g^n / g^D`, `D` the opened paths, at the
positions `qs` the queries' cells hold, the openings of the sampled queries (each the opened path
at its position, with the cap's siblings) are at `qs`, of path length `pd + cd`, pass
`openOneWithHash` against the root and agree where they meet; for some rounds read at `coefs`,
query `s`'s fold cell holds its row's fold at its position; at level 0 every row leads with the
zeros `zeros` names. -/
theorem queries_open {sh : OqShape} {cd n N odd : ℕ} {ws : List QW}
    {cap flags capL flagsL coefs queries tabs nG oddG nLast zeros r0 r1 repG : E}
    {rets : List E} {root : Digest256}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, coefs, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hcapL : capL = cap * gen ^ 2 ^ (cd + 1)) (hflagsL : flagsL = flags * gen ^ 2 ^ cd)
    (hcap : MeaningVerifyMerkleCap cd rd [cap, flags] [r0, r1])
    (hroot : (r0, r1) = digestHalves root) (hcd : 2 ≤ cd) (hd : sh.pd + cd ≤ 64)
    (hn0 : 0 < n) (hno : n < ordG) (hall : gen ^ n = repG * gen ^ ws.length)
    (hrep : MeaningLevelRepeats n rd [queries, repG, gen ^ (n - 1)] [])
    (qs : List ℕ) (hqs : qs.length = n) (hq64 : ∀ q ∈ qs, q < 2 ^ 64)
    (hq : ∀ s < n, LoadHolds rd queries s (eOfNat (qs.getD s 0))) :
    let os := (List.range n).map fun s ↦
      toOpening rd cap cd (sh.pd + cd) (osOpenedAt ws (osQPos rd queries s))
    ∃ rounds : List FoldRound, rounds.length = sh.folds ∧ RoundsAt rd coefs rounds ∧
      os.map (·.leafIndex) = qs ∧
      (∀ o ∈ os, o.path.length = sh.pd + cd ∧
        Id.run (Snark.openOneWithHash (m := Id) keccak256 root (sh.pd + cd)
          (rowLen sh.base sh.folds) o.leafIndex o) = true) ∧
      PhaseAgrees keccak256 os ∧
      (∀ s < n, LoadHolds rd queries (qFold + s)
        (foldRow (lanesOf sh.base ((os.map (·.leaf)).getD s [])) (K.ofBits (qs.getD s 0)) rounds)) ∧
      (sh.base = 1 → ∀ o ∈ os, ∃ z < l0Zeros, zeros = gen ^ z ∧
        o.leaf.take z = List.replicate z 0) := by
  intro os
  have hle := opened_le hm hcapL hflagsL hcap hroot hcd hd
  obtain ⟨rounds, slots, hrl, -, hRA, hinc, hchain, hop, hsl, hz⟩ :=
    level_opened hm hcapL hflagsL hcap hroot hcd
  obtain ⟨hpw, h64, hget, -⟩ := opened_slots hd hinc (fun o ho ↦ (hop o ho).2.1)
    (fun k hk ↦ ⟨(hsl k hk).1, (hsl k hk).2.1⟩)
  -- the repeats, `n - D` of them
  have hrg : repG = gen ^ (n - ws.length) := by
    refine mul_right_cancel₀ (gen_pow_ne_zero ws.length) ?_
    rw [← hall, ← pow_add, Nat.sub_add_cancel hle]
  have hR : n - ws.length < ordG := lt_of_le_of_lt (Nat.sub_le _ _) hno
  have hreps : ∀ d < n - ws.length, RepeatHolds rd queries n d := hrep rfl _ hR hrg
  -- every query's position is an opened one's, whose fold its cell holds
  obtain ⟨-, hfold⟩ := level_folds (slot := fun j ↦ slots.getD j 0)
    (F := fun j ↦ qwFold sh.base rounds (ws.getD j default)) hR hqs hq64 hq
    (List.length_map _) hpw h64
    (fun j hj ↦ ⟨(hsl j hj).1, (hsl j hj).2.2.1, by rw [hget j hj]; exact (hsl j hj).2.1,
      (hsl j hj).2.2.2⟩) hreps (by omega)
  have hnd : ws.Pairwise fun a b ↦ a.1 ≠ b.1 :=
    (List.pairwise_map.mp hpw).imp fun h ↦ Nat.ne_of_lt h
  have hqmem : ∀ s < n, qs.getD s 0 ∈ qs := fun s hs ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  -- query `s`'s opened path
  have hat : ∀ s < n, ∃ w ∈ ws, osOpenedAt ws (osQPos rd queries s) = w ∧ w.1 = qs.getD s 0 ∧
      LoadHolds rd queries (qFold + s) (qwFold sh.base rounds w) := fun s hs ↦ by
    obtain ⟨j, hj, hp, hf⟩ := hfold s hs
    rw [hget j hj] at hp
    have hmem : ws.getD j default ∈ ws := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    refine ⟨_, hmem, ?_, hp, hf⟩
    rw [osQPos_of_load (hq64 _ (hqmem s hs)) (hq s hs), ← hp]
    exact osOpenedAt_of hnd hmem
  have hos : ∀ o ∈ os, ∃ s < n, ∃ w ∈ ws, o = toOpening rd cap cd (sh.pd + cd) w ∧
      w.1 = qs.getD s 0 := fun o ho ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ho
    obtain ⟨w, hw, e, hp, -⟩ := hat s (List.mem_range.mp hs)
    exact ⟨s, List.mem_range.mp hs, w, hw, by rw [e], hp⟩
  have hin : ∀ o ∈ os, o ∈ ws.map (toOpening rd cap cd (sh.pd + cd)) := fun o ho ↦ by
    obtain ⟨-, -, w, hw, rfl, -⟩ := hos o ho
    exact List.mem_map_of_mem hw
  have hD : 0 < ws.length := by
    obtain ⟨w, hw, -⟩ := hat 0 hn0
    exact List.length_pos_of_mem hw
  refine ⟨rounds, hrl, hRA hD, ?_, fun o ho ↦ ⟨(hop o (hin o ho)).1, (hop o (hin o ho)).2.2⟩, ?_,
    fun s hs ↦ ?_, fun hb o ho ↦ ?_⟩
  · refine List.ext_getElem (by simp [os, hqs]) fun s h1 h2 ↦ ?_
    obtain ⟨w, -, e, hp, -⟩ := hat s (by omega)
    simp only [os, List.getElem_map, List.getElem_range, e]
    rw [← List.getD_eq_getElem _ 0 h2, ← hp]
    rfl
  · have hmap : (ws.map (toOpening rd cap cd (sh.pd + cd))).map (·.leafIndex) = ws.map (·.1) := by
      rw [List.map_map]
      rfl
    rw [← hmap] at hpw
    exact phaseAgrees_of_chain ((List.pairwise_map.mp hpw).imp fun h ↦ Nat.le_of_lt h) hchain hin
      fun o ho ↦ (hop o (hin o ho)).1
  · obtain ⟨w, -, e, hp, hf⟩ := hat s hs
    have hleaf : (os.map (·.leaf)).getD s [] = w.2.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [os]; exact hs)]
      simp only [os, List.getElem_map, List.getElem_range, e]
      rfl
    rw [hleaf, ← hp]
    exact hf
  · obtain ⟨-, -, w, hw, rfl, -⟩ := hos o ho
    exact hz hb w hw

end
end LeanVM.Guest.Functions.Whir
