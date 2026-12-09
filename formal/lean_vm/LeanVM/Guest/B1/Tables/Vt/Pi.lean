/-
  LeanVM.Guest.B1.Tables.Vt.Pi

  `verify_tables`' table evaluations: the 219 words read after the table sumcheck and the sponge
  after them; from that sponge, its public input binding and its return (the challenge squeezed,
  the two memory limbs' claims, the returned token, cursor, round count, bytecode value and
  challenge).
-/

module

import LeanVM.Guest.B1.Bits.Templates
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.B1.Tables.Vt.Fresh
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The table evaluations

`vt_eval`: evaluation `k`'s read at `col_eval_words` (the cursor `cursor@5`), packing and copy, on
the window `VtF` (`vtEval_inF`, `vtPerm_inF`: the evaluations and permutations lie in it).
`vt_evals`: on a table's reader, from the token the table sumcheck returns, naming `S`, the words
absorbed up to permutation `j` leave `j`'s token naming the state before them (`vt_evalFs`: after
all of them); `vt_pi`: the public input's challenge `rm` is the squeeze after them, the returned
token names the state after it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The 219 evaluations' values. -/
def vtEvs (σ : Val) : List E := (List.range 219).map fun k ↦ σ (.n (vtEvB k))

/-- Evaluations `4j .. 4j + 3`. -/
def vtEvChunk (σ : Val) (j : ℕ) : List E := ((vtEvs σ).drop (4 * j)).take 4

theorem vtEvs_length (σ : Val) : (vtEvs σ).length = 219 := by simp [vtEvs]

theorem vtEvs_getD (σ : Val) {k : ℕ} (hk : k < 219) : (vtEvs σ).getD k 0 = σ (.n (vtEvB k)) := by
  simp [vtEvs, List.getD_eq_getElem?_getD, hk]

/-- The evaluations' and permutations' statements lie in the window. -/
theorem vtEval_inF : ∀ k < 219, vtFLo ≤ (vtEvalData.getD k (0, 0)).1 ∧
    (vtEvalData.getD k (0, 0)).1 + (vtEvalT (vtEvalData.getD k (0, 0)).2 k).length ≤ vtFHi := by
  decide +kernel

theorem vtPerm_inF : ∀ j < 54, vtFLo ≤ (vtPermData.getD j (0, 0)).1 ∧
    (vtPermData.getD j (0, 0)).1 + 1 ≤ vtFHi := by
  decide +kernel

/-- **Evaluation `k`.** -/
theorem vt_eval {rd : Reader} {σ : Val} (h : VtF rd σ) {k : ℕ} (hk : k < 219) :
    LoadHolds rd (σ (.n (val% «verify_tables» "cursor@5"))) k (σ (.n (vtEvB k))) ∧
      FsPackOk σ (.n (vtEvB k)) (vtEvB k + 1) dsObserve ∧
      σ (.n (vtEvB k + 3)) = σ (.n (vtEvB k)) := by
  rw [vtEvB_eq]
  obtain ⟨_, hs⟩ := h.sliceAt _ _ (vtEval_check k hk) (vtEval_inF k hk)
  unfold vtEvalT at hs
  rw [tb_holdsList_append_noRet (by simp [fsNextT, fsPackT]; rfl), holds_fsNextT] at hs
  obtain ⟨⟨⟨hl, hp⟩, -⟩, hr⟩ := hs
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hr
  exact ⟨hl, hp, hr⟩

theorem vt_cells {rd : Reader} {σ : Val} (h : VtF rd σ) {k : ℕ} (hk : k < 219) :
    σ (.n (vtEvB k + 1)) = (Keccak.scalarCells (σ (.n (vtEvB k))) dsObserve).1 ∧
      σ (.n (vtEvB k + 2)) = (Keccak.scalarCells (σ (.n (vtEvB k))) dsObserve).2 := by
  have e := fsPackT_cells (vt_eval h hk).2.1
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem vt_four_eq (σ : Val) {j : ℕ} (hj : j < 54) :
    vtEvChunk σ j = [σ (.n (vtEvB (4 * j))), σ (.n (vtEvB (4 * j + 1))),
      σ (.n (vtEvB (4 * j + 2))), σ (.n (vtEvB (4 * j + 3)))] := by
  apply List.ext_getElem (by simp [vtEvChunk, vtEvs]; omega)
  intro i h1 h2
  simp only [vtEvChunk, List.length_take, List.length_drop, vtEvs, List.length_map,
    List.length_range] at h1
  simp only [vtEvChunk, List.getElem_take, List.getElem_drop, vtEvs, List.getElem_map,
    List.getElem_range]
  have : i < 4 := by omega
  interval_cases i <;> rfl

/-- Permutation `j`'s message words are its four evaluations'. -/
theorem vt_permMsgs {rd : Reader} {σ : Val} (h : VtF rd σ) (hz : σ (.n vtZ) = 0) {j : ℕ}
    (hj : j < 54) :
    (vtPermMsgs j).map σ = permMsgs ((vtEvChunk σ j).map (·, dsObserve)) := by
  have e : vtPermMsgs j = [.n (vtEvB (4 * j) + 1), .n (vtEvB (4 * j) + 2),
      .n (vtEvB (4 * j + 1) + 1), .n (vtEvB (4 * j + 1) + 2), .n (vtEvB (4 * j + 2) + 1),
      .n (vtEvB (4 * j + 2) + 2), .n (vtEvB (4 * j + 3) + 1), .n (vtEvB (4 * j + 3) + 2),
      .n vtZ] := by
    simp [vtPermMsgs, List.range_succ]
  obtain ⟨a0, b0⟩ := vt_cells h (k := 4 * j) (by omega)
  obtain ⟨a1, b1⟩ := vt_cells h (k := 4 * j + 1) (by omega)
  obtain ⟨a2, b2⟩ := vt_cells h (k := 4 * j + 2) (by omega)
  obtain ⟨a3, b3⟩ := vt_cells h (k := 4 * j + 3) (by omega)
  rw [e, vt_four_eq σ hj, permMsgs_eq _ (by simp)]
  simp only [List.map_cons, List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil,
    List.length_cons, List.length_nil, a0, b0, a1, b1, a2, b2, a3, b3, hz]
  rfl

/-- **Permutation `j`**: on a table's reader, from its token naming `S`, the next token names the
permutation of `S` with evaluations `4j .. 4j + 3` waiting. -/
theorem vt_perm_step {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    (h : VtF rd σ) (hz : σ (.n vtZ) = 0) {j : ℕ} (hj : j < 54) {S : KeccakState}
    (ht : rd.TokenOf (σ (.n (vtPermTok j))) S) :
    rd.TokenOf (σ (.n (vtPermTok (j + 1)))) (⟨S, (vtEvChunk σ j).map (·, dsObserve)⟩ : Fs).perm := by
  obtain ⟨_, hs⟩ := h.sliceAt _ [vtPermT j] (vtPerm_check j hj) (vtPerm_inF j hj)
  rw [vtPermT, holds_permA (by simp [vtPermMsgs])] at hs
  obtain ⟨hp, -⟩ := hs
  rw [vt_permMsgs h hz hj] at hp
  have hl : ((vtEvChunk σ j).map (·, dsObserve)).length ≤ 4 := by simp [vtEvChunk]
  obtain ⟨-, -, ht'⟩ := hp.sound (s := ⟨S, (vtEvChunk σ j).map (·, dsObserve)⟩) hf hrows hl ht
  have e : vtPermTok (j + 1) = (vtPermData.getD j (0, 0)).2 + 2 := by simp [vtPermTok]
  rw [e]
  exact ht'

/-- **The evaluations up to permutation `j`**: on a table's reader, from the token the table
sumcheck returns, naming `S`, the first `4(j + 1)` evaluations leave the state permutation `j`'s
token names with the last four waiting. -/
theorem vt_evals {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    (h : VtF rd σ) (hz : σ (.n vtZ) = 0) {S : KeccakState}
    (ht : rd.TokenOf (σ (.n (vtPermTok 0))) S) :
    ∀ j < 54, ∃ Sj : KeccakState, rd.TokenOf (σ (.n (vtPermTok j))) Sj ∧
      (⟨S, []⟩ : Fs).absorbAll ((vtEvs σ).take (4 * (j + 1))) dsObserve =
        ⟨Sj, (vtEvChunk σ j).map (·, dsObserve)⟩ := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨S, ht, ?_⟩
    rw [absorbAll_short _ _ _ (by simp [vtEvs])]
    simp [vtEvChunk]
  | succ j ih =>
    obtain ⟨Sj, htj, hs⟩ := ih (by omega)
    refine ⟨_, vt_perm_step hf hrows h hz (by omega) htj, ?_⟩
    rw [show 4 * (j + 1 + 1) = 4 * (j + 1) + 4 by ring, List.take_add, fs_absorbAll_append, hs,
      show ((vtEvs σ).drop (4 * (j + 1))).take 4 = vtEvChunk σ (j + 1) from rfl,
      vt_four_eq σ hj, vt_absorb_four _ (by simp [vt_four_eq σ (show j < 54 by omega)])]

end
end LeanVM.Guest.B1.Tables

/-!
# The public input's binding

`vt_pi`: `rm` is the squeeze after the 219 evaluations; `split_limbs` splits the public input's
two words (`splitLimbsT`), and the pool's last two claims are the lines through their limbs `0`
and `1` at `rm`; the function returns the token naming the state after the squeeze, the cursor
`219` words on, `g^n`, the bytecode value and `rm`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The sponge after the evaluations, from the state `S` the table sumcheck leaves. -/
def vtEvalFs (S : KeccakState) (σ : Val) : Fs := (⟨S, []⟩ : Fs).absorbAll (vtEvs σ) dsObserve

theorem vtW219 : word 1020994256896 0 = gen ^ 219 := by
  rw [word_eOfNat]
  show ofK (K.ofBits 1020994256896) = gen ^ 219
  rw [gen_pow_eq_ofK, show K.ofBits 1020994256896 = Parameters.addressOfIndex 219 by decide +kernel]

/-- **All the evaluations**: the last permutation's token names the state before the last three,
which wait. -/
theorem vt_evalFs {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    (h : VtF rd σ) (hz : σ (.n vtZ) = 0) {S : KeccakState}
    (ht : rd.TokenOf (σ (.n (vtPermTok 0))) S) :
    ∃ S' : KeccakState, rd.TokenOf (σ (.n (vtPermTok 54))) S' ∧
      vtEvalFs S σ = ⟨S', [(σ (.n (vtEvB 216)), dsObserve), (σ (.n (vtEvB 217)), dsObserve),
        (σ (.n (vtEvB 218)), dsObserve)]⟩ := by
  obtain ⟨S53, ht53, hs⟩ := vt_evals hf hrows h hz ht 53 (by norm_num)
  refine ⟨_, vt_perm_step hf hrows h hz (j := 53) (by norm_num) ht53, ?_⟩
  have hr : vtEvs σ = (vtEvs σ).take 216 ++
      [σ (.n (vtEvB 216)), σ (.n (vtEvB 217)), σ (.n (vtEvB 218))] := by
    apply List.ext_getElem (by simp [vtEvs])
    intro i h1 h2
    simp only [vtEvs, List.length_map, List.length_range] at h1
    rcases Nat.lt_or_ge i 216 with hi | hi
    · rw [List.getElem_append_left (by simp [vtEvs]; omega)]
      simp [vtEvs]
    · rw [List.getElem_append_right (by simp [vtEvs]; omega)]
      have : i - (List.take 216 (vtEvs σ)).length < 3 := by simp [vtEvs]; omega
      simp only [vtEvs, List.length_take, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range] at this ⊢
      have hi3 : i = 216 ∨ i = 217 ∨ i = 218 := by omega
      rcases hi3 with rfl | rfl | rfl <;> rfl
  rw [vtEvalFs, hr, fs_absorbAll_append, hs, vt_four_eq σ (by norm_num), vt_absorbAll_full (by simp),
    absorbAll_short _ _ _ (by simp)]
  rfl

/-- The last permutation's message words are the last three evaluations'. -/
theorem vt_lastMsgs {rd : Reader} {σ : Val} (h : VtF rd σ) (hz : σ (.n vtZ) = 0)
    (hz1 : σ (.n (vtZ + 1)) = 0) :
    vtLastMsgs.map σ = permMsgs [(σ (.n (vtEvB 216)), dsObserve), (σ (.n (vtEvB 217)), dsObserve),
      (σ (.n (vtEvB 218)), dsObserve)] := by
  obtain ⟨a0, b0⟩ := vt_cells h (k := 216) (by norm_num)
  obtain ⟨a1, b1⟩ := vt_cells h (k := 217) (by norm_num)
  obtain ⟨a2, b2⟩ := vt_cells h (k := 218) (by norm_num)
  rw [permMsgs_eq _ (by simp)]
  simp only [vtLastMsgs, vtNEv, permIns, List.range_succ, List.range_zero, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, pendCells,
    List.length_cons, List.length_nil, Nat.add_zero, a0, b0, a1, b1, a2, b2, hz, hz1]
  rfl

/-- **The public input's binding and the return**, on a table's reader, from the token the table
sumcheck returns, naming `S`. -/
theorem vt_pi {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    (h : VtH rd σ) {S : KeccakState} (ht : rd.TokenOf (σ (.n (vtPermTok 0))) S) :
    σ (.n (val% «verify_tables» "nxt[0]@58")) = (vtEvalFs S σ).squeeze.1 ∧
      rd.TokenOf (σ (.n (val% «verify_tables» "s86#0"))) (vtEvalFs S σ).squeeze.2.state ∧
      σ (.n (val% «verify_tables» "s86#0[1]")) = σ (.n (val% «verify_tables» "cursor@5")) * gen ^ 219 ∧
      σ (.n (val% «verify_tables» "s86#0[2]")) = σ (.n (val% «verify_tables» "g_zc_n")) ∧
      σ (.n (val% «verify_tables» "s86#0[3]")) = σ (.n (val% «verify_tables» "x@8")) ∧
      σ (.n (val% «verify_tables» "s86#0[4]")) = σ (.n (val% «verify_tables» "nxt[0]@58")) ∧
      σ (.n (val% «verify_tables» "s86#0[5]")) = σ (.n (val% «verify_tables» "cursor@5")) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 223 (multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0),
        ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 224 (multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1),
        ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [σ (.n (val% «verify_tables» "nxt[0]@58"))]) := by
  obtain ⟨hz, hz1⟩ := vt_zeros h
  obtain ⟨S', ht', he⟩ := vt_evalFs hf hrows h.toF hz ht
  obtain ⟨_, hk⟩ := h.sliceAt vtLastAt [vtLastT] vtLast_check
  rw [vtLastT, holds_permA (by simp [vtLastMsgs, permIns])] at hk
  obtain ⟨hp, -⟩ := hk
  rw [vt_lastMsgs h.toF hz hz1] at hp
  obtain ⟨hc, htok, -⟩ := hp.squeeze (s := ⟨S', [(σ (.n (vtEvB 216)), dsObserve),
    (σ (.n (vtEvB 217)), dsObserve), (σ (.n (vtEvB 218)), dsObserve)]⟩) hf hrows (by simp) ht'
  rw [← he] at hc htok
  obtain ⟨_, s6⟩ := h.sliceAt 4944 (splitLimbsT (.n (val% «verify_tables» "pi_0")) 5056) (by decide +kernel)
  obtain ⟨_, s7⟩ := h.sliceAt 4949 (splitLimbsT (.n (val% «verify_tables» "pi_1")) 5060) (by decide +kernel)
  rw [holds_splitLimbsT] at s6 s7
  obtain ⟨⟨l6, -, -, h6⟩, -⟩ := s6
  obtain ⟨⟨l7, -, -, h7⟩, -⟩ := s7
  have a0 := h.atomAt 4954 (.add (.n (val% «verify_tables» "s82#0")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "lo[0]@2"))) (by decide +kernel)
  have a1 := h.atomAt 4955 (.mul (.n (val% «verify_tables» "s82#1")) (.n (val% «verify_tables» "nxt[0]@58")) (.n (val% «verify_tables» "s82#0"))) (by decide +kernel)
  have a2 := h.atomAt 4956 (.add (.n (val% «verify_tables» "s82#2")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "s82#1"))) (by decide +kernel)
  have a3 := h.atomAt 4957 (.load (.n (val% «verify_tables» "s82#2")) (.n (val% «verify_tables» "claim_pool")) 223) (by decide +kernel)
  have b0 := h.atomAt 4958 (.add (.n (val% «verify_tables» "s84#0")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "hi@2"))) (by decide +kernel)
  have b1 := h.atomAt 4959 (.mul (.n (val% «verify_tables» "s84#1")) (.n (val% «verify_tables» "nxt[0]@58")) (.n (val% «verify_tables» "s84#0"))) (by decide +kernel)
  have b2 := h.atomAt 4960 (.add (.n (val% «verify_tables» "s84#2")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "s84#1"))) (by decide +kernel)
  have b3 := h.atomAt 4961 (.load (.n (val% «verify_tables» "s84#2")) (.n (val% «verify_tables» "claim_pool")) 224) (by decide +kernel)
  have r0 := h.atomAt 4962 (.copy (.n (val% «verify_tables» "s86#0")) (.n (val% «verify_tables» "nxt[2]@58"))) (by decide +kernel)
  have c1 := h.atomAt 4963 (.const (.n (val% «verify_tables» "s86#1")) (word 1020994256896 0)) (by decide +kernel)
  have m1 := h.atomAt 4964 (.mul (.n (val% «verify_tables» "s86#2")) (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "s86#1"))) (by decide +kernel)
  have r1 := h.atomAt 4965 (.copy (.n (val% «verify_tables» "s86#0[1]")) (.n (val% «verify_tables» "s86#2"))) (by decide +kernel)
  have r2 := h.atomAt 4966 (.copy (.n (val% «verify_tables» "s86#0[2]")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have r3 := h.atomAt 4967 (.copy (.n (val% «verify_tables» "s86#0[3]")) (.n (val% «verify_tables» "x@8"))) (by decide +kernel)
  have r4 := h.atomAt 4968 (.copy (.n (val% «verify_tables» "s86#0[4]")) (.n (val% «verify_tables» "nxt[0]@58"))) (by decide +kernel)
  have r5 := h.atomAt 4969 (.copy (.n (val% «verify_tables» "s86#0[5]")) (.n (val% «verify_tables» "cursor@5"))) (by decide +kernel)
  simp only [Atom.Holds] at a0 a1 a2 a3 b0 b1 b2 b3 r0 c1 m1 r1 r2 r3 r4 r5
  refine ⟨hc, by rw [r0]; exact htok, by rw [r1, m1, c1, vtW219], r2, r3, r4, r5, ?_, ?_⟩
  · have e : multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [σ (.n (val% «verify_tables» "nxt[0]@58"))] =
        σ (.n (val% «verify_tables» "s82#2")) := by
      rw [a2, a1, a0, ← l6, ← l7]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [e]; exact a3
  · have e : multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [σ (.n (val% «verify_tables» "nxt[0]@58"))] =
        σ (.n (val% «verify_tables» "s84#2")) := by
      rw [b2, b1, b0, ← h6, ← h7]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [e]; exact b3

end
end LeanVM.Guest.B1.Tables
