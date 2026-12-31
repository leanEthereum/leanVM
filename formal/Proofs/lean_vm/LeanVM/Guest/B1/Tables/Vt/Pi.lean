/-
  LeanVM.Guest.B1.Tables.Vt.Pi

  `verify_tables`' table evaluations: the `N_COL_EVALS` words read after the table sumcheck and
  the sponge after them; from that sponge, its last squeeze and its return (the challenge of
  `keccak_claims`, the returned pointer, cursor, round count, bytecode value and challenge).
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.B1.Tables.Vt.Fresh
public import LeanVM.Guest.B1.Tables.InterfaceP
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Core.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.LitRef
import LeanVM.Core.Pow

/-!
# The table evaluations

`vt_eval`: evaluation `k`'s read at `col_eval_words` (the cursor `cursor@2`), packing and copy, on
the window `VtF` (`vtEval_inF`, `vtPerm_inF`: the evaluations and permutations lie in it).
`vt_evals`: from the state `S` whose cells `8 .. 12` the first permutation reads, the words
absorbed up to permutation `j` leave the state permutation `j` reads (`vt_evalFs`: after all of
them); `vt_ret`: from the table sumcheck's sponge pointer naming `S`, the challenge of
`keccak_claims` is the squeeze after them, and the returned pointer names the state after it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The evaluations' values. -/
def vtEvs (σ : Val) : List E := (List.range vtNEv).map fun k ↦ σ (.n (vtEvB k))

/-- Evaluations `4j .. 4j + 3`. -/
def vtEvChunk (σ : Val) (j : ℕ) : List E := ((vtEvs σ).drop (4 * j)).take 4

theorem vtEvs_length (σ : Val) : (vtEvs σ).length = vtNEv := by simp [vtEvs]

theorem vtEvs_getD (σ : Val) {k : ℕ} (hk : k < vtNEv) : (vtEvs σ).getD k 0 = σ (.n (vtEvB k)) := by
  simp [vtEvs, List.getD_eq_getElem?_getD, hk]

/-- The evaluations', the pointer's reads' and the permutations' statements lie in the window. -/
theorem vtEval_inF : ∀ k < vtNEv, vtFLo ≤ (vtEvalData.getD k (0, 0)).1 ∧
    (vtEvalData.getD k (0, 0)).1 + (vtEvalT (vtEvalData.getD k (0, 0)).2 k).length ≤ vtFHi := by
  decide +kernel

theorem vtCap_inF : vtFLo ≤ vtCapAt ∧ vtCapAt + vtCapT.length ≤ vtFHi := by
  decide +kernel

theorem vtPerm_inF : ∀ j < vtNPerm, vtFLo ≤ (vtPermData.getD j (0, 0)).1 ∧
    (vtPermData.getD j (0, 0)).1 + 1 ≤ vtFHi := by
  decide +kernel

/-- **Evaluation `k`.** -/
theorem vt_eval {rd : Reader} {σ : Val} (h : VtF rd σ) {k : ℕ} (hk : k < vtNEv) :
    LoadHolds rd (σ (.n (val% «verify_tables» "cursor@2"))) k (σ (.n (vtEvB k))) ∧
      FsPackOk σ (.n (vtEvB k)) (vtEvB k + 1) dsObserve ∧
      σ (.n (vtEvB k + 9)) = σ (.n (vtEvB k)) := by
  rw [vtEvB_eq]
  obtain ⟨_, hs⟩ := h.sliceAt _ _ (vtEval_check k hk) (vtEval_inF k hk)
  unfold vtEvalT at hs
  rw [tb_holdsList_append_noRet (by simp [fsNextT, fsPackT]; rfl), holds_fsNextT] at hs
  obtain ⟨⟨⟨hl, hp⟩, -⟩, hr⟩ := hs
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hr
  exact ⟨hl, hp, hr⟩

theorem vtNEv_eq : vtNEv = lit% vtNEv := rfl

theorem length_vtRate (k n : ℕ) : (vtRate k n).length = 2 * n := by simp [vtRate, length_vtCells]

theorem length_vtStateIn (j : ℕ) : (vtStateIn j).length = 5 := by simp [vtStateIn]

/-- A permutation's thirteen read values: the rate of at most four evaluations, the state's five. -/
theorem length_vtIns {k n z : ℕ} (hn : n ≤ 4) (j : ℕ) :
    (rateIns n (vtRate k n) z ++ vtStateIn j).length = 13 := by
  rw [List.length_append, length_rateIns hn (by rw [length_vtRate]) z, length_vtStateIn]

/-- The table sumcheck's sponge pointer's five reads. -/
theorem vt_cap {rd : Reader} {σ : Val} (h : VtF rd σ) : StLoadOk rd σ (.n vtSp) vtCap0 := by
  obtain ⟨_, hs⟩ := h.sliceAt _ _ vtCap_check vtCap_inF
  exact ((holds_stLoadT _ _ _ _).mp hs).1

/-- The evaluations' `fs_pack`s. -/
theorem vt_evalPacks {rd : Reader} {σ : Val} (h : VtF rd σ) {k n : ℕ} (hk : k + n ≤ vtNEv) :
    ∀ b ∈ (List.range n).map (fun i ↦ vtEvB (k + i)), FsPackOk σ (.n b) (b + 1) dsObserve :=
  fun b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact (vt_eval h (k := k + i) (by simp at hi; omega)).2.1

/-- The rate cells of `n` evaluations from `k`, each packed by `fs_pack`, past them the padding
run's zeros, `KECCAK` cells: the rate of the evaluations waiting. -/
theorem vt_rate {rd : Reader} {σ : Val} (h : VtF rd σ) (hz : σ (.n vtZ) = 0) {k n : ℕ}
    (hn : n ≤ 4) (hk : k + n ≤ vtNEv)
    (hl : ∀ v ∈ rateIns n (vtRate k n) vtZ, (σ v).limb 2 = 0) :
    (rateIns n (vtRate k n) vtZ).map σ =
      rateOf ((List.range n).map fun i ↦ (σ (.n (vtEvB (k + i))), dsObserve)) := by
  have e := vt_rate_words (bs := (List.range n).map fun i ↦ vtEvB (k + i)) (by simpa using hn)
    hz (vt_evalPacks h hk) (by simpa [vtRate] using hl)
  simpa [vtRate, List.map_map, Function.comp_def] using e

theorem vt_four_eq (σ : Val) {j : ℕ} (hj : j < vtNPerm) :
    vtEvChunk σ j = [σ (.n (vtEvB (4 * j))), σ (.n (vtEvB (4 * j + 1))),
      σ (.n (vtEvB (4 * j + 2))), σ (.n (vtEvB (4 * j + 3)))] := by
  have hj' : 4 * j + 4 ≤ vtNEv := by simp only [vtNPerm] at hj; omega
  apply List.ext_getElem (by simp [vtEvChunk, vtEvs]; omega)
  intro i h1 h2
  simp only [vtEvChunk, List.length_take, List.length_drop, vtEvs, List.length_map,
    List.length_range] at h1
  simp only [vtEvChunk, List.getElem_take, List.getElem_drop, vtEvs, List.getElem_map,
    List.getElem_range]
  have : i < 4 := by omega
  interval_cases i <;> rfl

/-- **Permutation `j`**: from the state `S` whose cells `8 .. 12` it reads, its output run is a run
of the permutation of `S` with evaluations `4j .. 4j + 3` waiting. -/
theorem vt_perm_step {rd : Reader} {σ : Val} (h : VtF rd σ) (hz : σ (.n vtZ) = 0) {j : ℕ}
    (hj : j < vtNPerm) {S : KeccakState} (hc : (vtStateIn j).map σ = capOf S) :
    RunOf σ (vRun (vtPermData.getD j (0, 0)).2 13)
      (⟨S, (vtEvChunk σ j).map (·, dsObserve)⟩ : Fs).perm := by
  have hj' : 4 * j + 4 ≤ vtNEv := by simp only [vtNPerm] at hj; omega
  obtain ⟨_, hs⟩ := h.sliceAt _ [vtPermT j] (vtPerm_check j hj) (vtPerm_inF j hj)
  rw [vtPermT] at hs
  have hl := permLimbs_of (length_vtIns (by omega) j) hs
  refine permA_carried (by simp) ?_ (permHolds_of (length_vtIns (by omega) j) hs).1
  rw [List.map_append, hc, vt_rate h hz (by omega) hj'
    (fun v hv ↦ hl v (List.mem_append_left _ hv)), vt_four_eq σ hj]
  rfl

/-- **The evaluations up to permutation `j`**: from the state `S` whose cells `8 .. 12` the first
permutation reads, the first `4(j + 1)` evaluations leave the state permutation `j` reads with the
last four waiting. -/
theorem vt_evals {rd : Reader} {σ : Val} (h : VtF rd σ) (hz : σ (.n vtZ) = 0)
    {S : KeccakState} (hc : (vtStateIn 0).map σ = capOf S) :
    ∀ j < vtNPerm, ∃ Sj : KeccakState, (vtStateIn j).map σ = capOf Sj ∧
      (⟨S, []⟩ : Fs).absorbAll ((vtEvs σ).take (4 * (j + 1))) dsObserve =
        ⟨Sj, (vtEvChunk σ j).map (·, dsObserve)⟩ := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨S, hc, ?_⟩
    rw [absorbAll_short _ _ _ (by simp [vtEvs])]
    simp [vtEvChunk]
  | succ j ih =>
    obtain ⟨Sj, hcj, hs⟩ := ih (by omega)
    have hr := vt_perm_step h hz (by omega) hcj
    refine ⟨(⟨Sj, (vtEvChunk σ j).map (·, dsObserve)⟩ : Fs).perm, ?_, ?_⟩
    · rw [vtStateIn, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel, ← vRun_drop8,
        hr.cap_eq (by simp)]
    · rw [show 4 * (j + 1 + 1) = 4 * (j + 1) + 4 by ring, List.take_add, fs_absorbAll_append, hs,
        show ((vtEvs σ).drop (4 * (j + 1))).take 4 = vtEvChunk σ (j + 1) from rfl,
        vt_four_eq σ hj]
      exact vt_absorb_full _ (by simp [vt_four_eq σ (show j < vtNPerm by omega)]) (by simp) (by simp) _

end
end LeanVM.Guest.B1.Tables

/-!
# The squeeze and the return

`vt_ret`: the challenge is the squeeze after the evaluations (`challenge_from_state`); the function
returns the pointer to the state after the squeeze, the cursor `N_COL_EVALS` words on, `g^n`, the
bytecode value, the challenge and the evaluations' cursor.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The sponge after the evaluations, from the state `S` the table sumcheck leaves. -/
def vtEvalFs (S : KeccakState) (σ : Val) : Fs := (⟨S, []⟩ : Fs).absorbAll (vtEvs σ) dsObserve

/-- The lane of `g^N_COL_EVALS`, the constant that moves the cursor past the evaluations
(`vtWNEv`). -/
abbrev vtGNEv : ℕ := lit% (mulN (mulN (Core.Pow.gwN 0 (vtNEv % 16)) (Core.Pow.gwN 1 (vtNEv / 16 % 16)))
  (Core.Pow.gwN 2 (vtNEv / 256 % 16)))

theorem vtWNEv : word vtGNEv 0 = gen ^ vtNEv := by
  rw [word_eOfNat, gen_pow_eq_ofK]
  exact congrArg ofK (by decide +kernel)

/-- The values of the evaluations past the last fourth. -/
def vtLastEvs (σ : Val) : List E := (List.range vtNLast).map fun i ↦ σ (.n (vtEvB (4 * vtNPerm + i)))

/-- **All the evaluations**: the state the last permutation reads, the evaluations past the last
fourth waiting. -/
theorem vt_evalFs {rd : Reader} {σ : Val} (h : VtF rd σ) (hz : σ (.n vtZ) = 0)
    {S : KeccakState} (hc : (vtStateIn 0).map σ = capOf S) :
    ∃ S' : KeccakState, (vtStateIn vtNPerm).map σ = capOf S' ∧
      vtEvalFs S σ = ⟨S', (vtLastEvs σ).map (·, dsObserve)⟩ := by
  obtain ⟨Sj, hcj, hs⟩ := vt_evals h hz hc (vtNPerm - 1) (by decide)
  have hr := vt_perm_step h hz (j := vtNPerm - 1) (by decide) hcj
  refine ⟨(⟨Sj, (vtEvChunk σ (vtNPerm - 1)).map (·, dsObserve)⟩ : Fs).perm, ?_, ?_⟩
  · rw [vtStateIn, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ← vRun_drop8,
      hr.cap_eq (by simp)]
  have e : vtEvs σ = (vtEvs σ).take (4 * vtNPerm) ++ vtLastEvs σ := by
    have hs : vtNEv = 4 * vtNPerm + vtNLast := by decide
    simp only [vtEvs, vtLastEvs, hs, List.range_add, List.map_append, List.map_map, Function.comp_def]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have h0 : vtLastEvs σ ≠ [] := by
    rw [vtLastEvs, Ne, List.map_eq_nil_iff, List.range_eq_nil]; decide
  have h4 : (vtLastEvs σ).length ≤ 4 := by
    rw [vtLastEvs, List.length_map, List.length_range]; decide
  rw [vtEvalFs, e, fs_absorbAll_append, show 4 * vtNPerm = 4 * (vtNPerm - 1 + 1) by decide, hs,
    vt_absorb_full _ (by simp [vt_four_eq σ (show vtNPerm - 1 < vtNPerm by decide)]) h0 h4]

/-- The last permutation's rate: that of the evaluations past the last fourth, `KECCAK` cells. -/
theorem vt_lastRate {rd : Reader} {σ : Val} (hF : VtF rd σ) (hz : σ (.n vtZ) = 0)
    (hl : ∀ v ∈ rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtZ, (σ v).limb 2 = 0) :
    (rateIns vtNLast (vtRate (4 * vtNPerm) vtNLast) vtZ).map σ =
      rateOf ((vtLastEvs σ).map (·, dsObserve)) := by
  have e := vt_rate hF hz (k := 4 * vtNPerm) (n := vtNLast) (by decide) (by decide) hl
  simpa [vtLastEvs, List.map_map, Function.comp_def] using e

/-- The first permutation's state cells, read through the table sumcheck's sponge pointer naming
`S`, are `capOf S`. -/
theorem vt_cap_capOf {rd : Reader} {σ : Val} (h : VtF rd σ) {S : KeccakState}
    (hp : PtrOf rd (σ (.n vtSp)) S) : (vtStateIn 0).map σ = capOf S := by
  exact stLoadT_capOf (vt_cap h) hp

/-- **The squeeze and the return**, from the state `S` the first permutation of the evaluations
reads. -/
theorem vt_ret {rd : Reader} {σ : Val} (h : VtH rd σ) {S : KeccakState}
    (hc : (vtStateIn 0).map σ = capOf S) :
    σ (.n (val% «verify_tables» "challenge@2")) = (vtEvalFs S σ).squeeze.1 ∧
      StateAt rd (σ (.n (val% «verify_tables» "s73#0"))) (vtEvalFs S σ).squeeze.2.state ∧
      σ (.n (val% «verify_tables» "s73#0[1]")) = σ (.n (val% «verify_tables» "cursor@2")) * gen ^ vtNEv ∧
      σ (.n (val% «verify_tables» "s73#0[2]")) = σ (.n (val% «verify_tables» "g_zc_n")) ∧
      σ (.n (val% «verify_tables» "s73#0[3]")) = σ (.n (val% «verify_tables» "x@6")) ∧
      σ (.n (val% «verify_tables» "s73#0[4]")) = σ (.n (val% «verify_tables» "challenge@2")) ∧
      σ (.n (val% «verify_tables» "s73#0[5]")) = σ (.n (val% «verify_tables» "cursor@2")) := by
  have hz : σ (.n vtZ) = 0 := (vt_padRun h).2.1
  obtain ⟨S', hc', he⟩ := vt_evalFs h.toF hz hc
  obtain ⟨_, hk⟩ := h.sliceAt vtLastAt [vtLastT] vtLast_check
  rw [vtLastT] at hk
  have hl := permLimbs_of (length_vtIns (by decide) _) hk
  have hr : RunOf σ (vRun vtLastOut 13) (⟨S', (vtLastEvs σ).map (·, dsObserve)⟩ : Fs).perm :=
    permA_carried (by simp) (by rw [List.map_append, vt_lastRate h.toF hz (fun v hv ↦
      hl v (List.mem_append_left _ hv)), hc'])
      (permHolds_of (length_vtIns (by decide) _) hk).1
  rw [← he] at hr
  obtain ⟨_, hch⟩ := h.sliceAt (pos% «verify_tables» "challenge@2~0")
    (challengeT (.n vtLastOut) (.n (vtLastOut + 1)) (val% «verify_tables» "challenge@2~0")) (by decide +kernel)
  rw [holds_challengeT] at hch
  have ha := h.atomAt vtPtrAt (.frameAddr (.n vtPtr) (vRun vtLastOut 13)) vtPtr_check
  have hst := addrT_stateAt (by simp) ha hr
  have r0 := h.atomAt (pos% «verify_tables» "s73#0") (.copy (.n (val% «verify_tables» "s73#0")) (.n vtPtr)) (by decide +kernel)
  have c1 := h.atomAt (pos% «verify_tables» "s73#2") (.const (.n (val% «verify_tables» "s73#2")) (word vtGNEv 0)) (by decide +kernel)
  have m1 := h.atomAt (pos% «verify_tables» "s73#3") (.mul (.n (val% «verify_tables» "s73#3")) (.n (val% «verify_tables» "cursor@2")) (.n (val% «verify_tables» "s73#2"))) (by decide +kernel)
  have r1 := h.atomAt (pos% «verify_tables» "s73#3" + 1) (.copy (.n (val% «verify_tables» "s73#0[1]")) (.n (val% «verify_tables» "s73#3"))) (by decide +kernel)
  have r2 := h.atomAt (pos% «verify_tables» "s73#3" + 2) (.copy (.n (val% «verify_tables» "s73#0[2]")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have r3 := h.atomAt (pos% «verify_tables» "s73#3" + 3) (.copy (.n (val% «verify_tables» "s73#0[3]")) (.n (val% «verify_tables» "x@6"))) (by decide +kernel)
  have r4 := h.atomAt (pos% «verify_tables» "s73#3" + 4) (.copy (.n (val% «verify_tables» "s73#0[4]")) (.n (val% «verify_tables» "challenge@2"))) (by decide +kernel)
  have r5 := h.atomAt (pos% «verify_tables» "s73#3" + 5) (.copy (.n (val% «verify_tables» "s73#0[5]")) (.n (val% «verify_tables» "cursor@2"))) (by decide +kernel)
  simp only [Atom.Holds] at r0 c1 m1 r1 r2 r3 r4 r5
  have hc0 : σ (.n (val% «verify_tables» "challenge@2")) = (vtEvalFs S σ).squeeze.1 := runOf_challenge hr hch.1
  exact ⟨hc0, by rw [r0]; exact hst, by rw [r1, m1, c1, vtWNEv], r2, r3, r4, r5⟩

end
end LeanVM.Guest.B1.Tables
