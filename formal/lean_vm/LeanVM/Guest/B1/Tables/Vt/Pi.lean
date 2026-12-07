/-
  LeanVM.Guest.B1.Tables.Vt.Pi

  `verify_tables`' table evaluations: the 153 words read after the table sumcheck and the sponge
  after them; from that sponge, its public input binding and its return (the challenge squeezed,
  the two memory limbs' claims, the returned capacity, cursor, round count, bytecode value and
  challenge).
-/

module

import LeanVM.Guest.B1.Bits.Templates
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.B1.Gkr.Root
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The table evaluations

`vt_eval`: evaluation `k`'s read at `col_eval_words` (the cursor `σ 2335`), packing and copy, on the window
`VtF` (`vtEval_inF`, `vtPerm_inF`: the evaluations and permutations lie in it). `vt_evals_fs`: from the last
round's sponge, the 153 words absorbed leave the sponge whose capacity permutation `j` reads (`vt_evalFs_eq`:
after all of them); `vt_pi`: the public input's challenge `rm` is the squeeze after them, the returned
capacity the sponge after it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The 153 evaluations' values. -/
def vtEvs (σ : Val) : List E := (List.range 153).map fun k ↦ σ (.n (vtEvB k))

/-- The capacity before permutation `j`. -/
def vtCapV (σ : Val) (j : ℕ) : List E := (vtPermCap j).map σ

theorem vtEvs_length (σ : Val) : (vtEvs σ).length = 153 := by simp [vtEvs]

theorem vtEvs_getD (σ : Val) {k : ℕ} (hk : k < 153) : (vtEvs σ).getD k 0 = σ (.n (vtEvB k)) := by
  simp [vtEvs, List.getD_eq_getElem?_getD, hk]

/-- The evaluations' and permutations' statements lie in the window. -/
theorem vtEval_inF : ∀ k < 153, vtFLo ≤ (vtEvalData.getD k (0, 0)).1 ∧
    (vtEvalData.getD k (0, 0)).1 + (vtEvalT (vtEvalData.getD k (0, 0)).2 k).length ≤ vtFHi := by
  decide +kernel

theorem vtPerm_inF : ∀ j < 38, vtFLo ≤ (vtPermData.getD j (0, 0)).1 ∧
    (vtPermData.getD j (0, 0)).1 + 1 ≤ vtFHi := by
  decide +kernel

/-- **Evaluation `k`.** -/
theorem vt_eval {rd : Reader} {σ : Val} (h : VtF rd σ) {k : ℕ} (hk : k < 153) :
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

theorem vt_four_eq (σ : Val) {j : ℕ} (hj : j < 38) :
    ((vtEvs σ).drop (4 * j)).take 4 = [σ (.n (vtEvB (4 * j))), σ (.n (vtEvB (4 * j + 1))),
      σ (.n (vtEvB (4 * j + 2))), σ (.n (vtEvB (4 * j + 3)))] := by
  apply List.ext_getElem (by simp [vtEvs]; omega)
  intro i h1 h2
  simp only [List.length_take, List.length_drop, vtEvs, List.length_map, List.length_range] at h1
  simp only [List.getElem_take, List.getElem_drop, vtEvs, List.getElem_map, List.getElem_range]
  have : i < 4 := by omega
  interval_cases i <;> rfl

theorem fs_absorbAll_append (s : Fs) (l1 l2 : List E) (t : ℕ) :
    s.absorbAll (l1 ++ l2) t = (s.absorbAll l1 t).absorbAll l2 t := by
  simp [Fs.absorbAll, List.foldl_append]

/-- **Permutation `j`'s state.** After `4(j + 1)` evaluations the sponge carries `vtCapV j` with
the last four waiting, and permutation `j`'s capacity outputs are its permutation's. -/
theorem vt_evals_fs {rd : Reader} {σ : Val} (h : VtF rd σ) :
    ∀ j < 38, (⟨vtCapV σ 0, []⟩ : Fs).absorbAll ((vtEvs σ).take (4 * (j + 1))) dsObserve =
      ⟨vtCapV σ j, (((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)⟩ ∧
      vtCapV σ (j + 1) = capOf (Fs.perm ⟨vtCapV σ j,
        (((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)⟩) := by
  -- permutation `j`'s facts
  have hperm : ∀ j < 38, vtCapV σ (j + 1) = capOf (Fs.perm ⟨vtCapV σ j,
      (((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)⟩) := by
    intro j hj
    have hk := h.atomAt _ _ (vtPerm_check j hj) (vtPerm_inF j hj)
    obtain ⟨-, hC⟩ := ly_keccak hk
    have cell : ∀ i < 4, σ (.n (vtEvB (4 * j + i) + 1)) =
        (Keccak.scalarCells (σ (.n (vtEvB (4 * j + i)))) dsObserve).1 ∧
        σ (.n (vtEvB (4 * j + i) + 2)) =
        (Keccak.scalarCells (σ (.n (vtEvB (4 * j + i)))) dsObserve).2 := by
      intro i hi
      have e := fsPackT_cells (vt_eval h (k := 4 * j + i) (by omega)).2.1
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    have c0 := cell 0 (by norm_num)
    simp only [Nat.add_zero] at c0
    have hin : ((((List.range 4).flatMap fun i ↦ [V.n (vtEvB (4 * j + i) + 1),
        .n (vtEvB (4 * j + i) + 2)]) ++ vtPermCap j).map σ) =
        rateOf ((((vtEvs σ).drop (4 * j)).take 4).map (·, dsObserve)) ++ vtCapV σ j := by
      rw [vt_four_eq σ hj, rateOf_eq_cells _ (by simp)]
      simp only [vtCapV, List.range_succ, List.range_zero, List.nil_append,
        List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        pendCells, List.length_cons, List.length_nil, List.cons_append, List.append_nil,
        Nat.add_zero, c0.1, c0.2, (cell 1 (by norm_num)).1, (cell 1 (by norm_num)).2, (cell 2 (by norm_num)).1,
        (cell 2 (by norm_num)).2, (cell 3 (by norm_num)).1, (cell 3 (by norm_num)).2]
      rfl
    rw [hin] at hC
    rw [show vtCapV σ (j + 1) = (lyCap (vtPermData.getD j (0, 0)).2).map σ by
      simp [vtCapV, vtPermCap], hC]
    rfl
  intro j hj
  refine ⟨?_, hperm j hj⟩
  induction j with
  | zero =>
    rw [absorbAll_short _ _ _ (by simp [vtEvs])]
    simp [vtEvs]
  | succ j ih =>
    have ih' := ih (by omega)
    rw [show 4 * (j + 1 + 1) = 4 * (j + 1) + 4 by ring, List.take_add,
      fs_absorbAll_append, ih', tb_absorbAll_full' _ (by simp [vtEvs]; omega) _
        (by simp [vtEvs]; omega) (by simp), ← hperm j (by omega)]

end
end LeanVM.Guest.B1.Tables

/-!
# The public input's binding

`vt_pi`: `rm` is the squeeze after the 153 evaluations; `split_limbs` splits the public input's
two words (`splitLimbsT`), and the pool's last two claims are the lines through their limbs `0`
and `1` at `rm`; the function returns the sponge's capacity after the squeeze, the cursor `153`
words on, `g^n`, the bytecode value and `rm`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The sponge after the evaluations. -/
def vtEvalFs (σ : Val) : Fs := (⟨vtCapV σ 0, []⟩ : Fs).absorbAll (vtEvs σ) dsObserve

theorem vtW153 : word 10905190400 0 = gen ^ 153 := by
  rw [word_eOfNat]
  show ofK (K.ofBits 10905190400) = gen ^ 153
  rw [gen_pow_eq_ofK, show K.ofBits 10905190400 = Parameters.addressOfIndex 153 by decide +kernel]

theorem vt_evalFs_eq {rd : Reader} {σ : Val} (h : VtH rd σ) :
    vtEvalFs σ = ⟨vtCapV σ 38, [(σ (.n (vtEvB 152)), dsObserve)]⟩ := by
  obtain ⟨h37, hp37⟩ := vt_evals_fs h.toF 37 (by norm_num)
  have hr : vtEvs σ = (List.range 152).map (fun k ↦ σ (.n (vtEvB k))) ++
      [σ (.n (vtEvB 152))] := by
    show (List.range (152 + 1)).map _ = _
    rw [List.range_succ, List.map_append, List.map_singleton]
  have ht : (vtEvs σ).take (4 * (37 + 1)) = (List.range 152).map fun k ↦ σ (.n (vtEvB k)) := by
    rw [hr, List.take_left' (by simp)]
  rw [ht] at h37
  rw [vtEvalFs, hr, fs_absorbAll_append, h37, tb_absorbAll_full' _ (by simp [vtEvs]) _
    (by simp) (by simp), ← hp37]
  rfl

/-- **The public input's binding and the return.** -/
theorem vt_pi {rd : Reader} {σ : Val} (h : VtH rd σ) :
    σ (.n (val% «verify_tables» "nxt[0]@42")) = (vtEvalFs σ).squeeze.1 ∧
      ((List.range 5).map fun k ↦ σ (.n ((val% «verify_tables» "s92#0") + k))) = (vtEvalFs σ).squeeze.2.cap ∧
      σ (.n (val% «verify_tables» "s92#0[5]")) = σ (.n (val% «verify_tables» "cursor@5")) * gen ^ 153 ∧ σ (.n (val% «verify_tables» "s92#0[6]")) = σ (.n (val% «verify_tables» "g_zc_n")) ∧
      σ (.n (val% «verify_tables» "s92#0[7]")) = σ (.n (val% «verify_tables» "x@8")) ∧ σ (.n (val% «verify_tables» "s92#0[8]")) = σ (.n (val% «verify_tables» "nxt[0]@42")) ∧ σ (.n (val% «verify_tables» "s92#0[9]")) = σ (.n (val% «verify_tables» "cursor@5")) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 157 (multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0),
        ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [σ (.n (val% «verify_tables» "nxt[0]@42"))]) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 158 (multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1),
        ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [σ (.n (val% «verify_tables» "nxt[0]@42"))]) := by
  have z3 := h.atomAt 2322 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[1]")) (word 0 0)) (by decide +kernel)
  have z4 := h.atomAt 2323 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[2]")) (word 0 0)) (by decide +kernel)
  have z5 := h.atomAt 2324 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[3]")) (word 0 0)) (by decide +kernel)
  have z6 := h.atomAt 2325 (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[4]")) (word 0 0)) (by decide +kernel)
  have k := h.atomAt 5209 (.keccak [.n (val% «verify_tables» "rate[0]@42"), .n (val% «verify_tables» "rate[1]@42"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[2]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[3]"),
    .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[4]"), .n (val% «verify_tables» "nxt[8]@41"), .n (val% «verify_tables» "nxt[9]@41"), .n (val% «verify_tables» "nxt[10]@41"), .n (val% «verify_tables» "nxt[11]@41"), .n (val% «verify_tables» "nxt[12]@41")] (lyOuts (val% «verify_tables» "nxt[0]@42")) false false)
    (by decide +kernel)
  obtain ⟨_, s6⟩ := h.sliceAt 5210 (splitLimbsT (.n (val% «verify_tables» "pi_0")) 5646) (by decide +kernel)
  obtain ⟨_, s7⟩ := h.sliceAt 5215 (splitLimbsT (.n (val% «verify_tables» "pi_1")) 5650) (by decide +kernel)
  rw [holds_splitLimbsT] at s6 s7
  obtain ⟨⟨l6, -, -, h6⟩, -⟩ := s6
  obtain ⟨⟨l7, -, -, h7⟩, -⟩ := s7
  have a5534 := h.atomAt 5220 (.add (.n (val% «verify_tables» "s88#0")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "lo[0]@2"))) (by decide +kernel)
  have a5535 := h.atomAt 5221 (.mul (.n (val% «verify_tables» "s88#1")) (.n (val% «verify_tables» "nxt[0]@42")) (.n (val% «verify_tables» "s88#0"))) (by decide +kernel)
  have a5536 := h.atomAt 5222 (.add (.n (val% «verify_tables» "s88#2")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "s88#1"))) (by decide +kernel)
  have a5537 := h.atomAt 5223 (.load (.n (val% «verify_tables» "s88#2")) (.n (val% «verify_tables» "claim_pool")) 157) (by decide +kernel)
  have a5538 := h.atomAt 5224 (.add (.n (val% «verify_tables» "s90#0")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "hi@2"))) (by decide +kernel)
  have a5539 := h.atomAt 5225 (.mul (.n (val% «verify_tables» "s90#1")) (.n (val% «verify_tables» "nxt[0]@42")) (.n (val% «verify_tables» "s90#0"))) (by decide +kernel)
  have a5540 := h.atomAt 5226 (.add (.n (val% «verify_tables» "s90#2")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "s90#1"))) (by decide +kernel)
  have a5541 := h.atomAt 5227 (.load (.n (val% «verify_tables» "s90#2")) (.n (val% «verify_tables» "claim_pool")) 158) (by decide +kernel)
  have r0 := h.atomAt 5228 (.copy (.n (val% «verify_tables» "s92#0")) (.n (val% «verify_tables» "nxt[8]@42"))) (by decide +kernel)
  have r1 := h.atomAt 5229 (.copy (.n (val% «verify_tables» "s92#0[1]")) (.n (val% «verify_tables» "nxt[9]@42"))) (by decide +kernel)
  have r2 := h.atomAt 5230 (.copy (.n (val% «verify_tables» "s92#0[2]")) (.n (val% «verify_tables» "nxt[10]@42"))) (by decide +kernel)
  have r3 := h.atomAt 5231 (.copy (.n (val% «verify_tables» "s92#0[3]")) (.n (val% «verify_tables» "nxt[11]@42"))) (by decide +kernel)
  have r4 := h.atomAt 5232 (.copy (.n (val% «verify_tables» "s92#0[4]")) (.n (val% «verify_tables» "nxt[12]@42"))) (by decide +kernel)
  have c5547 := h.atomAt 5233 (.const (.n (val% «verify_tables» "s92#1")) (word 10905190400 0)) (by decide +kernel)
  have m5548 := h.atomAt 5234 (.mul (.n (val% «verify_tables» "s92#2")) (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "s92#1"))) (by decide +kernel)
  have r5 := h.atomAt 5235 (.copy (.n (val% «verify_tables» "s92#0[5]")) (.n (val% «verify_tables» "s92#2"))) (by decide +kernel)
  have r6 := h.atomAt 5236 (.copy (.n (val% «verify_tables» "s92#0[6]")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have r7 := h.atomAt 5237 (.copy (.n (val% «verify_tables» "s92#0[7]")) (.n (val% «verify_tables» "x@8"))) (by decide +kernel)
  have r8 := h.atomAt 5238 (.copy (.n (val% «verify_tables» "s92#0[8]")) (.n (val% «verify_tables» "nxt[0]@42"))) (by decide +kernel)
  have r9 := h.atomAt 5239 (.copy (.n (val% «verify_tables» "s92#0[9]")) (.n (val% «verify_tables» "cursor@5"))) (by decide +kernel)
  simp only [Atom.Holds, word_zero] at z3 z4 z5 z6 a5534 a5535 a5536 a5537
  simp only [Atom.Holds] at a5538 a5539 a5540 a5541
  simp only [Atom.Holds] at r0 r1 r2 r3 r4 c5547 m5548 r5 r6 r7 r8 r9
  -- the squeeze
  obtain ⟨hP, hC⟩ := ly_keccak k
  have e152 := fsPackT_cells (vt_eval h.toF (k := 152) (by norm_num)).2.1
  have hin : ([.n (val% «verify_tables» "rate[0]@42"), .n (val% «verify_tables» "rate[1]@42"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[2]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[3]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s2.t.s0#0[4]"), .n (val% «verify_tables» "nxt[8]@41"),
      .n (val% «verify_tables» "nxt[9]@41"), .n (val% «verify_tables» "nxt[10]@41"), .n (val% «verify_tables» "nxt[11]@41"), .n (val% «verify_tables» "nxt[12]@41")] : List V).map σ =
      rateOf (vtEvalFs σ).pend ++ (vtEvalFs σ).cap := by
    rw [vt_evalFs_eq h, rateOf_eq_cells _ (by simp)]
    simp only [List.map_cons, List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil,
      List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.append_nil,
      z3, z4, z5, z6]
    have e1 : σ (.n (val% «verify_tables» "rate[0]@42")) = (Keccak.scalarCells (σ (.n (vtEvB 152))) dsObserve).1 :=
      congrArg Prod.fst e152
    have e2 : σ (.n (val% «verify_tables» "rate[1]@42")) = (Keccak.scalarCells (σ (.n (vtEvB 152))) dsObserve).2 :=
      congrArg Prod.snd e152
    rw [e1, e2]
    rfl
  rw [hin] at hP hC
  refine ⟨challengeT_value (s0 := .n (val% «verify_tables» "nxt[0]@42")) (b := 5633) rfl (hP 0 (by omega)), ?_, ?_, r6, r7, r8, r9, ?_, ?_⟩
  · show _ = capOf (permOf (rateOf (vtEvalFs σ).pend ++ (vtEvalFs σ).cap))
    rw [← hC]
    simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, lyCap, r0, r1, r2, r3, r4]
  · rw [r5, m5548, c5547, vtW153]
  · have e : multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 0), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 0)] [σ (.n (val% «verify_tables» "nxt[0]@42"))] =
        σ (.n (val% «verify_tables» "s88#2")) := by
      rw [a5536, a5535, a5534, ← l6, ← l7]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [e]; exact a5537
  · have e : multilinearEval [ofK ((σ (.n (val% «verify_tables» "pi_0"))).limb 1), ofK ((σ (.n (val% «verify_tables» "pi_1"))).limb 1)] [σ (.n (val% «verify_tables» "nxt[0]@42"))] =
        σ (.n (val% «verify_tables» "s90#2")) := by
      rw [a5540, a5539, a5538, ← h6, ← h7]
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    rw [e]; exact a5541

end
end LeanVM.Guest.B1.Tables
