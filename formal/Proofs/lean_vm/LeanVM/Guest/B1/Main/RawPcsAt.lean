/-
  LeanVM.Guest.B1.Main.RawPcsAt

  `main`'s raw leanPCS statements' loop (`main_loop5`) on the honest run: each statement's slot marked, its
  `verify_lean_pcs_statement` call, its claims multiplied into the chain `pcs_opened`, complete placed within its words.
-/

module

public import LeanVM.Guest.B1.Main.RawPcsData
public import LeanVM.Guest.B1.Main.LoopPcs
public import LeanVM.Guest.B1.Main.MainGoalsHL5TB
public import LeanVM.Guest.Budget.BoundedL
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.B1.Digest.Interface
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop5
import LeanVM.Guest.KernelLit
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.B1.Main.RawAt
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Digest.CoverComplete
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.ClaimCells
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The raw leanPCS statements' loop

`main_loop5` at statement `j` (`xp = g^j`) pops the statement's slot `s`, checks it below the leanPCS region's size, stores the mark `n_raw_x · n_raw_s · g^j` at the region's coverage word `s`, checks the statement at `pc_table · g^(3s)` (`verify_lean_pcs_statement`, which returns `g^k` for its `k` claims), stores `pcs_opened[j] · g^k` at cell `j + 1` of the chain, then calls itself on `xp · g` while `xp · g ≠ g^nrp`.

* `lpPre`, `lpTail`, `lp_body`: its body; `lpσ`: its honest valuation; `lpCallList`, `lp_calls`: its calls;
* `LpFrom`: its trees from statement `j`, each node's hinted slot `slot j`, `verify_lean_pcs_statement`'s satisfying `Pps j`;
* `lp_stepAtTBR`, `lp_completeAtTBR`, `rawP_completeAtTBR`: complete placed within its words (`lpB`), from the counter `1` on the raw statements' data (`RawPData`), each statement's call given (`RawPcsGoalsTBR`);
* `rawPcsGoalsTBR_of_complete`: each statement's call from `verify_lean_pcs_statement`'s completeness (`Pcs.PcsCompleteW`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Digest (pcsCells ginvW gen_pow_mul_ginv)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ limb0_gen_pow_mul)
open LeanVM.Guest.B1 (CompleteAtDTBR CompleteAtLR completeAtLR_tail KidsDTBR kidsBoundL Returns Kid
  regionsOk_of disj_append within_append LowDef)

@[expose] public section

/-! ## The body -/

/-- `main_loop5`'s statements before its tail call. -/
def lpPre : List Stmt := [
    .atom (.hint (.witness "pcs_raw_index" (.stack [.n (val% «main_loop5» "off_hint")]))),
    .atom (.const (.n (val% «main_loop5» "s1#0")) (word 9223372036854775821 0)),
    .atom (.mul (.n (val% «main_loop5» "s1#1")) (.n (val% «main_loop5» "pc_slots_g")) (.n (val% «main_loop5» "s1#0"))),
    .atom (.rangeCheck (.n (val% «main_loop5» "off_hint")) (.n (val% «main_loop5» "s1#2"))
      (.n (val% «main_loop5» "s1#3")) (.n (val% «main_loop5» "s1#4")) (.n (val% «main_loop5» "s1#1"))),
    .atom (.mul (.n (val% «main_loop5» "s2#0")) (.n (val% «main_loop5» "n_raw_x_g")) (.n (val% «main_loop5» "n_raw_s_g"))),
    .atom (.mul (.n (val% «main_loop5» "s2#1")) (.n (val% «main_loop5» "s2#0")) (.n (val% «main_loop5» "xp"))),
    .atom (.mul (.n (val% «main_loop5» "s2#2")) (.n (val% «main_loop5» "pc_cover")) (.n (val% «main_loop5» "off_hint"))),
    .atom (.load (.n (val% «main_loop5» "s2#1")) (.n (val% «main_loop5» "s2#2")) 0),
    .atom (.mul (.n (val% «main_loop5» "n_claims~1")) (.n (val% «main_loop5» "off_hint")) (.n (val% «main_loop5» "off_hint"))),
    .atom (.mul (.n (val% «main_loop5» "n_claims~2")) (.n (val% «main_loop5» "n_claims~1")) (.n (val% «main_loop5» "off_hint"))),
    .atom (.mul (.n (val% «main_loop5» "n_claims~3")) (.n (val% «main_loop5» "pc_table")) (.n (val% «main_loop5» "n_claims~2"))),
    .call fn_idx% «verify_lean_pcs_statement» [.n (val% «main_loop5» "n_claims~3"), .n (val% «main_loop5» "tabs")]
      [.n (val% «main_loop5» "n_claims")],
    .atom (.mul (.n (val% «main_loop5» "s4#0")) (.n (val% «main_loop5» "pcs_opened")) (.n (val% «main_loop5» "xp"))),
    .atom (.load (.n (val% «main_loop5» "s4#1")) (.n (val% «main_loop5» "s4#0")) 0),
    .atom (.mul (.n (val% «main_loop5» "s4#2")) (.n (val% «main_loop5» "s4#1")) (.n (val% «main_loop5» "n_claims"))),
    .atom (.mul (.n (val% «main_loop5» "s4#3")) (.n (val% «main_loop5» "pcs_opened")) (.n (val% «main_loop5» "xp"))),
    .atom (.load (.n (val% «main_loop5» "s4#2")) (.n (val% «main_loop5» "s4#3")) 1),
    .atom (.const (.n (val% «main_loop5» "s6#0")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop5» "s6#1")) (.n (val% «main_loop5» "xp")) (.n (val% «main_loop5» "s6#0"))),
    .atom (.add (.n (val% «main_loop5» "s6#2")) (.n (val% «main_loop5» "s6#1")) (.n (val% «main_loop5» "bound"))),
    .atom (.const (.n (val% «main_loop5» "s6#3")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop5» "s6#4")) (.n (val% «main_loop5» "xp")) (.n (val% «main_loop5» "s6#3")))]

/-- The arguments of `main_loop5`'s tail call. -/
def lpTailArgs : List V :=
  [.n (val% «main_loop5» "s6#4"), .n (val% «main_loop5» "bound"), .n (val% «main_loop5» "pc_slots_g"),
    .n (val% «main_loop5» "pc_cover"), .n (val% «main_loop5» "n_raw_x_g"), .n (val% «main_loop5» "n_raw_s_g"),
    .n (val% «main_loop5» "pc_table"), .n (val% «main_loop5» "tabs"), .n (val% «main_loop5» "pcs_opened")]

/-- `main_loop5`'s tail call. -/
def lpTail : Stmt := .callIf (.n (val% «main_loop5» "s6#2")) fn_idx% «main_loop5» lpTailArgs

kernel_rfl lp_body :
    Fn.body fn% «main_loop5» = lpPre ++ [lpTail, .ret []]

theorem lp_params : (fn% «main_loop5»).params = (List.range 9).map V.n := by decide +kernel

theorem lpPre_straight : (lpPre ++ [lpTail]).all Main.Stmt.straight = true := by decide

theorem lp_loop : coreProgram.loop fn_idx% «main_loop5» = true := by
  rw [Program.loop_of_find? lp_idx, Fn.loop, lp_body, Program.id_of_find? lp_idx]
  simp [lpTail]

theorem lp_walk (σ : Val) :
    walk σ (fn% «main_loop5»).body = .ret ((lpPre ++ [lpTail]).flatMap (Main.slEvs σ)) [] := by
  have h := Main.walk_straight σ [] (lpPre ++ [lpTail]) lpPre_straight
  rw [lp_body]
  simpa using h

/-! ## The calls -/

/-- `main_loop5`'s events at `σ`. -/
noncomputable def lpEvs (σ : Val) : List Ev := (lpPre ++ [lpTail]).flatMap (Main.slEvs σ)

/-- **`main_loop5`'s calls at `σ`**: `verify_lean_pcs_statement`, then the tail call (taken when its guard is nonzero). -/
noncomputable def lpCallList (σ : Val) : List Call :=
  [⟨fn_idx% «verify_lean_pcs_statement», [.n (val% «main_loop5» "n_claims~3"), .n (val% «main_loop5» "tabs")],
      [.n (val% «main_loop5» "n_claims")], true⟩,
    ⟨fn_idx% «main_loop5», lpTailArgs, [], decide (σ (.n (val% «main_loop5» "s6#2")) ≠ 0)⟩]

theorem lp_calls (σ : Val) : calls (lpEvs σ) = lpCallList σ := by
  obtain ⟨-, -, -, hpc⟩ := Main.straight_parts σ _ lpPre_straight
  rw [lpEvs, hpc, show (lpPre ++ [lpTail]).filterMap Main.Stmt.callS =
    [(none, fn_idx% «verify_lean_pcs_statement», [.n (val% «main_loop5» "n_claims~3"), .n (val% «main_loop5» "tabs")],
        [.n (val% «main_loop5» "n_claims")]),
      (some (.n (val% «main_loop5» "s6#2")), fn_idx% «main_loop5», lpTailArgs, [])] from rfl]
  rfl

/-- The predicates on `main_loop5`'s calls' trees: `Pp` on `verify_lean_pcs_statement`'s, `Tt` on the tail call's. -/
def lpTs (Pp Tt : Tree → Prop) : List (Tree → Prop) := [Pp, Tt]

/-- **A `main_loop5` node of slot `s`**: its hinted slot `g^s`, its children satisfying `lpTs Pp Tt` on its walk's calls (`lp_calls`). -/
def LpNode (s : ℕ) (Pp Tt : Tree → Prop) (t : Tree) : Prop :=
  ∃ σ bufs ks, t = .node fn_idx% «main_loop5» σ bufs ks ∧ σ (.n (val% «main_loop5» "off_hint")) = gen ^ s ∧
    KidsT (lpCallList σ) (lpTs Pp Tt) ks

/-- **The `m` iterations from statement `j`**: each a `main_loop5` node of slot `slot j`, `verify_lean_pcs_statement`'s tree satisfying `Pps j` and its tail call's the next iteration's. -/
def LpFrom (slot : ℕ → ℕ) (Pps : ℕ → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _, _ => False
  | m + 1, j, t => ∃ σ bufs ks, t = .node fn_idx% «main_loop5» σ bufs ks ∧
      σ (.n (val% «main_loop5» "off_hint")) = gen ^ slot j ∧
      KidsT (lpCallList σ) (lpTs (Pps j) (LpFrom slot Pps m (j + 1))) ks

/-! ## The honest values -/

/-- The words `main_loop5` is called on at the counter `g^j`: the raw statements' count `nrp`, the leanPCS region's slots `P` and first coverage word `g^cv`, the raw signatures' counts, the leanPCS table `g^tb`, the window table and the chain `g^op`. -/
def lpArgsAt (j nrp P cv nrx nrs tb op : ℕ) (tabs : E) : List E :=
  [gen ^ j, gen ^ nrp, gen ^ P, gen ^ cv, gen ^ nrx, gen ^ nrs, gen ^ tb, tabs, gen ^ op]

/-- **`main_loop5`'s honest values** at statement `j` of slot `s` and `k` claims, `oj` claims opened before it. -/
noncomputable def lpVals (rd : Reader) (j nrp P cv nrx nrs tb op : ℕ) (tabs : E) (s oj k : ℕ) : List E :=
  [gen ^ j, gen ^ nrp, gen ^ P, gen ^ cv, gen ^ nrx, gen ^ nrs, gen ^ tb, tabs, gen ^ op,
    gen ^ s, ginvW, gen ^ P * ginvW, gen ^ (P - 1 - s), (rd (addressOfIndex s)).getD 0,
    (rd (addressOfIndex (P - 1 - s))).getD 0,
    gen ^ nrx * gen ^ nrs, gen ^ nrx * gen ^ nrs * gen ^ j, gen ^ cv * gen ^ s,
    gen ^ s * gen ^ s, gen ^ s * gen ^ s * gen ^ s, gen ^ tb * (gen ^ s * gen ^ s * gen ^ s), gen ^ k,
    gen ^ op * gen ^ j, gen ^ oj, gen ^ oj * gen ^ k, gen ^ op * gen ^ j,
    word 2 0, gen ^ j * word 2 0, gen ^ j * word 2 0 + gen ^ nrp, word 2 0, gen ^ j * word 2 0]

/-- `main_loop5`'s honest valuation. -/
noncomputable def lpσ (rd : Reader) (j nrp P cv nrx nrs tb op : ℕ) (tabs : E) (s oj k : ℕ) : Val :=
  B1.Val.ofArgs (lpVals rd j nrp P cv nrx nrs tb op tabs s oj k)

section Honest

variable {rd : Reader} {j nrp P cv nrx nrs tb op s oj k : ℕ} {tabs : E}

theorem lpσ_n (i : ℕ) : lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n i) =
    (lpVals rd j nrp P cv nrx nrs tb op tabs s oj k).getD i 0 := rfl

/-- The honest valuation holds the arguments in its first nine cells. -/
theorem lp_args : (fn% «main_loop5»).params.map (lpσ rd j nrp P cv nrx nrs tb op tabs s oj k) =
    lpArgsAt j nrp P cv nrx nrs tb op tabs := by
  rw [lp_params]; rfl

/-- The hinted slot. -/
theorem lp_off : lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n (val% «main_loop5» "off_hint")) = gen ^ s := by
  simp only [lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]

/-- The next counter. -/
theorem lp_next : lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n (val% «main_loop5» "s6#4")) = gen ^ (j + 1) := by
  simp only [lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]
  rw [word_gen, pow_succ]

/-- The tail call's guard. -/
theorem lp_guard : lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n (val% «main_loop5» "s6#2")) =
    gen ^ j * word 2 0 + gen ^ nrp := by
  simp only [lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]

/-- The tail call's words are the next iteration's. -/
theorem lp_tailArgs : lpTailArgs.map (lpσ rd j nrp P cv nrx nrs tb op tabs s oj k) =
    lpArgsAt (j + 1) nrp P cv nrx nrs tb op tabs := by
  simp only [lpTailArgs, List.map_cons, List.map_nil, lpArgsAt, lp_next]
  simp only [lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]

/-- The slot's pointer `pc_table · g^(3s)`. -/
theorem lp_slot : lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n (val% «main_loop5» "n_claims~3")) =
    gen ^ (tb + pcsCells * s) := by
  simp only [lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  simp only [pcsCells]
  ring

/-- The words of the `verify_lean_pcs_statement` call. -/
theorem lp_callArgs : [V.n (val% «main_loop5» "n_claims~3"), .n (val% «main_loop5» "tabs")].map
    (lpσ rd j nrp P cv nrx nrs tb op tabs s oj k) = [gen ^ (tb + pcsCells * s), tabs] := by
  simp only [List.map_cons, List.map_nil, lp_slot]
  simp only [lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]

/-- The word the `verify_lean_pcs_statement` call returns. -/
theorem lp_callRets : [V.n (val% «main_loop5» "n_claims")].map
    (lpσ rd j nrp P cv nrx nrs tb op tabs s oj k) = [gen ^ k] := by
  simp only [List.map_cons, List.map_nil, lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]

/-- The pointers of the body's three loads: the coverage word, the chain's cell twice. -/
theorem lp_ptrs :
    lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n (val% «main_loop5» "s2#2")) = gen ^ (cv + s) ∧
    lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n (val% «main_loop5» "s4#0")) = gen ^ (op + j) ∧
    lpσ rd j nrp P cv nrx nrs tb op tabs s oj k (.n (val% «main_loop5» "s4#3")) = gen ^ (op + j) := by
  simp only [lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero, ← pow_add, and_self]

/-- **`main_loop5`'s block holds at its honest values**: the slot below the region's size on a memory defined below `2^23`, the mark and the chain's two cells as the memory holds them. -/
theorem lp_holds (hl : LowDef 23 rd) (hP : P ≤ 2 ^ 23) (hs : s < P)
    (h0 : LoadHolds rd (gen ^ cv * gen ^ s) 0 (gen ^ nrx * gen ^ nrs * gen ^ j))
    (h1 : LoadHolds rd (gen ^ op * gen ^ j) 0 (gen ^ oj))
    (h2 : LoadHolds rd (gen ^ op * gen ^ j) 1 (gen ^ oj * gen ^ k)) :
    ∀ e ∈ lpEvs (lpσ rd j nrp P cv nrx nrs tb op tabs s oj k),
      e.Holds rd (lpσ rd j nrp P cv nrx nrs tb op tabs s oj k) := by
  refine slEvs_holds fun st hst ↦ ?_
  simp only [lpPre, lpTail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SlOk, Atom.Holds, lpσ_n, lpVals, List.getD_cons_succ, List.getD_cons_zero]
  · exact ⟨low_read hl (by omega), by rw [gen_pow_mul_ginv (by omega), ← pow_add]; congr 1; omega,
      low_read hl (by omega)⟩
  · exact h0
  · exact h1
  · exact h2
  · rw [word_gen, ← pow_succ]
    exact Digest.gen_pow_add_isInK _ _

end Honest

/-! ## One iteration, then the loop -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **One raw statement of `main_loop5` within its bound, placed, its tree exposed**: its slot `s` below the region's size, the mark and the chain's two cells among the caller's words, `verify_lean_pcs_statement` within `Bp`, the tail call within `Bt`, their trees satisfying predicates of the memory. -/
theorem lp_stepAtTBR {Bt Bp : ℕ} {Lin : Layout} {j nrp P cv nrx nrs tb op s oj k : ℕ} {tabs : E}
    {Pp Tt : Reader → Tree → Prop} (hnrp : nrp < 2 ^ 34) (hj : j + 1 ≤ nrp) (hP : P ≤ 2 ^ 23) (hs : s < P)
    (hmem : ∀ rd, MemL rd Lin → LoadHolds rd (gen ^ cv) s (gen ^ (nrx + nrs + j)) ∧
      LoadHolds rd (gen ^ op) j (gen ^ oj) ∧ LoadHolds rd (gen ^ op) (j + 1) (gen ^ (oj + k)))
    (hreg : RegionL Lin (cv + s) ∧ RegionL Lin (op + j) ∧ RegionL Lin (op + (j + 1)))
    (htail : j + 1 < nrp → CompleteAtLR fs cert 23 fn_idx% «main_loop5» Lin
      (lpArgsAt (j + 1) nrp P cv nrx nrs tb op tabs) (Returns []) Tt (· ≤ Bt))
    (hPT : CompleteAtDTBR fs cert 23 fn_idx% «verify_lean_pcs_statement» Lin
      [gen ^ (tb + pcsCells * s), tabs] (Returns [gen ^ k]) Pp Bp) :
    CompleteAtLR fs cert 23 fn_idx% «main_loop5» Lin (lpArgsAt j nrp P cv nrx nrs tb op tabs) (Returns [])
      (fun rd => LpNode s (Pp rd) (Tt rd))
      (· ≤ fs fn_idx% «main_loop5» + (if j + 1 < nrp then Bt else fs (tailKey fn_idx% «main_loop5»)) + Bp) := by
  -- the rest of the loop
  obtain ⟨Bt', hRest⟩ := completeAtLR_tail (fs := fs) (cert := cert) (g := fn_idx% «main_loop5»)
    (last := j + 1 = nrp) fun h => htail (by omega)
  refine ⟨fs fn_idx% «main_loop5» + Bt', fun fp cur hcur => ?_⟩
  -- the callee
  let ks : List Kid := [⟨fn_idx% «verify_lean_pcs_statement», true, [gen ^ (tb + pcsCells * s), tabs], Lin,
    Returns [gen ^ k]⟩]
  have hokB : KidsDTBR fs cert 23 ks (fun rd => [Pp rd]) [Bp] := ⟨fun _ => hPT, trivial⟩
  obtain ⟨Nk, Lk, outs, hNB, hoo, hW, hD, -, hKids⟩ :=
    B1.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 ks (fun rd => [Pp rd]) [Bp] hokB cur
  have hNB' : Nk ≤ Bp := by
    refine hNB.trans ?_
    simp [ks, kidsBoundL]
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hoo.length
  obtain rfl := List.eq_nil_of_length_eq_zero hl1
  obtain ⟨h1, -⟩ := hoo
  obtain ⟨nt, Lt, hlt, hBdt, hWt, hDt, hRt⟩ :=
    hRest (fp + fs fn_idx% «main_loop5») (cur + Nk) (by omega)
  -- the layout
  refine ⟨Nk + nt, Lk ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hD hDt hW hWt le_rfl, fun rd hlow hm => ?_⟩
  · show _ ≤ _
    by_cases hlast : j + 1 = nrp
    · obtain ⟨rfl, rfl⟩ := hlt hlast
      simp only [show ¬ j + 1 < nrp by omega, ↓reduceIte]
      omega
    · have := hBdt hlast
      simp only [show j + 1 < nrp by omega, ↓reduceIte]
      omega
  · rw [List.nil_append, within_append]
    exact ⟨hW.mono le_rfl (by omega), hWt.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hLk, hmt⟩ := Main.memL_append.mp hm1
  have ht := hRt rd hlow (Main.memL_append.mpr ⟨hmt, hLin⟩)
  obtain ⟨hcov, hc0, hc1⟩ := hmem rd hLin
  -- the block
  set σ := lpσ rd j nrp P cv nrx nrs tb op tabs s oj k with hσ
  obtain ⟨p0, p1, p2⟩ := lp_ptrs (rd := rd) (j := j) (nrp := nrp) (P := P) (cv := cv) (nrx := nrx) (nrs := nrs)
    (tb := tb) (op := op) (tabs := tabs) (s := s) (oj := oj) (k := k)
  have hev : ∀ e ∈ lpEvs σ, e.Holds rd σ := lp_holds hlow hP hs
    (by rw [loadHolds_mul_gen_pow, Nat.add_zero, ← pow_add, ← pow_add]; exact hcov)
    (by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hc0)
    (by rw [loadHolds_mul_gen_pow, ← pow_add]; exact hc1)
  -- the path
  have hw' := lp_walk σ
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ lpPre_straight
  have hal : allocs σ ((lpPre ++ [lpTail]).flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, show (lpPre ++ [lpTail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl
  have hg : decide (σ (.n (val% «main_loop5» "s6#2")) ≠ 0) = decide (j + 1 ≠ nrp) := by
    rw [hσ, lp_guard]; exact guard_taken hnrp hj
  have hcalls : calls ((lpPre ++ [lpTail]).flatMap (Main.slEvs σ)) =
      [⟨fn_idx% «verify_lean_pcs_statement», [.n (val% «main_loop5» "n_claims~3"), .n (val% «main_loop5» "tabs")],
        [.n (val% «main_loop5» "n_claims")], true⟩] ++
      [⟨fn_idx% «main_loop5», lpTailArgs, [], decide (j + 1 ≠ nrp)⟩] := by
    rw [← hg]; exact lp_calls σ
  have h := relAtInWT_of_walk_loop (P := coreProgram) (Tt := Tt rd) (Ts := [Pp rd])
    (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp)
    (c := cur) (Bt := Bt') (m := nt) (N := Nk) (args := lpArgsAt j nrp P cv nrx nrs tb op tabs)
    (Dk := fun i => (fun _ => False) i ∨ B1.outRegion ks [o1] i)
    coreProgram_wf lp_idx lp_loop lp_args hw' rfl hev hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : j + 1 = nrp
      · simpa [hlast] using ht
      · simp only [ne_eq, hlast, not_false_eq_true, decide_true, ↓reduceIte] at ht ⊢
        rw [hσ, lp_tailArgs]
        exact ht)
    (by rw [hal, hpd, show (lpPre ++ [lpTail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl)
    (fun q hq => by
      rw [hpad, show (lpPre ++ [lpTail]).filterMap Main.Stmt.addrS = [] from rfl] at hq
      simp at hq)
    rfl ?_ (fun i hi => Or.inl hi) ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · rw [hal, List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht, ks', rfl, hk'⟩ := h
    refine ⟨_, ht, σ, _, ks', rfl, lp_off, ?_⟩
    rw [← lp_calls σ]
    exact hk'
  · rw [hal]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun kd hkd _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · rw [hσ]; exact lp_callArgs
      · rw [(h1 rfl).1, hσ]; exact lp_callRets
    · intro q hq
      simp only [B1.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      exact hLin q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hkd
      subst hkd
      exact Or.inl (Or.inl hi)
  · intro A hA
    rw [B1.loadAddrs_straight σ _ lpPre_straight,
      show (lpPre ++ [lpTail]).filterMap B1.Stmt.loadS =
        [(.n (val% «main_loop5» "s2#2"), 0), (.n (val% «main_loop5» "s4#0"), 0),
          (.n (val% «main_loop5» "s4#3"), 1)] from rfl] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rw [hal]
    rcases hA with rfl | rfl | rfl
    · exact ⟨cv + s + 0, by rw [hσ, p0, limb0_gen_pow_mul], Or.inr (Or.inl hreg.1)⟩
    · exact ⟨op + j + 0, by rw [hσ, p1, limb0_gen_pow_mul], Or.inr (Or.inl hreg.2.1)⟩
    · exact ⟨op + j + 1, by rw [hσ, p2, limb0_gen_pow_mul], Or.inr (Or.inl hreg.2.2)⟩

/-- **A loop `g` complete from every counter within its chain's words**, from each iteration complete given the rest of the loop: `T t c` on its trees over the `t` iterations from `c`. -/
theorem lpChain_complete {k : ℕ} {g : FnId} {Lin : Layout} {argsOf : ℕ → List E}
    {T : ℕ → ℕ → Reader → Tree → Prop} {K : ℕ → ℕ} {nk : ℕ}
    (hstep : ∀ t c Bt, c + 1 + t = nk →
      (c + 1 < nk → CompleteAtLR fs cert k g Lin (argsOf (c + 1)) (Returns []) (T t (c + 1)) (· ≤ Bt)) →
      CompleteAtLR fs cert k g Lin (argsOf c) (Returns []) (T (t + 1) c)
        (· ≤ fs g + (if c + 1 < nk then Bt else fs (tailKey g)) + K c)) :
    ∀ c < nk, CompleteAtDTBR fs cert k g Lin (argsOf c) (Returns []) (T (nk - c) c)
      (loopChainB fs g K (nk - c - 1) c) := by
  have key : ∀ t c, c + 1 + t = nk →
      CompleteAtLR fs cert k g Lin (argsOf c) (Returns []) (T (t + 1) c) (· ≤ loopChainB fs g K t c) := by
    intro t
    induction t with
    | zero =>
      intro c hc
      refine (hstep 0 c 0 hc fun h => absurd h (by omega)).mono (fun x hx => le_of_le_of_eq hx ?_)
        fun _ _ ht => ht
      simp only [loopChainB, show ¬ c + 1 < nk by omega, ↓reduceIte]
    | succ t ih =>
      intro c hc
      refine (hstep (t + 1) c _ hc fun _ => ih (c + 1) (by omega)).mono (fun x hx => le_of_le_of_eq hx ?_)
        fun _ _ ht => ht
      simp only [loopChainB, show c + 1 < nk by omega, ↓reduceIte]
  intro c hc
  rw [show nk - c = nk - c - 1 + 1 by omega]
  exact (key (nk - c - 1) c (by omega)).toDTBR

/-- **`main_loop5` is complete within its chain's words, placed, its trees exposed**: each statement's slot marked, its `verify_lean_pcs_statement` within its bound, its claims multiplied into the chain. -/
theorem lp_completeAtTBR {Bp : ℕ → ℕ} {Lin : Layout} {nrp P cv nrx nrs tb op : ℕ} {tabs : E}
    {slot opened cnt : ℕ → ℕ} {Pps : Reader → ℕ → Tree → Prop} (hnrp : nrp < 2 ^ 34) (hP : P ≤ 2 ^ 23)
    (hs : ∀ j < nrp, slot j < P)
    (hmem : ∀ j < nrp, ∀ rd, MemL rd Lin → LoadHolds rd (gen ^ cv) (slot j) (gen ^ (nrx + nrs + j)) ∧
      LoadHolds rd (gen ^ op) j (gen ^ opened j) ∧ LoadHolds rd (gen ^ op) (j + 1) (gen ^ (opened j + cnt j)))
    (hreg : ∀ j < nrp, RegionL Lin (cv + slot j) ∧ RegionL Lin (op + j) ∧ RegionL Lin (op + (j + 1)))
    (hPT : ∀ j < nrp, CompleteAtDTBR fs cert 23 fn_idx% «verify_lean_pcs_statement» Lin
      [gen ^ (tb + pcsCells * slot j), tabs] (Returns [gen ^ cnt j]) (fun rd => Pps rd j) (Bp j)) :
    ∀ j < nrp, CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» Lin (lpArgsAt j nrp P cv nrx nrs tb op tabs)
      (Returns []) (fun rd => LpFrom slot (Pps rd) (nrp - j) j)
      (loopChainB fs fn_idx% «main_loop5» Bp (nrp - j - 1) j) :=
  lpChain_complete fs cert (argsOf := fun j => lpArgsAt j nrp P cv nrx nrs tb op tabs)
    (T := fun t j rd => LpFrom slot (Pps rd) t j)
    fun _ j _ hj htail => (lp_stepAtTBR fs cert hnrp (by omega) hP (hs j (by omega)) (hmem j (by omega))
      (hreg j (by omega)) htail (hPT j (by omega))).mono (fun _ h => h) fun _ _ ht => ht

/-- **The raw leanPCS statements' loop's words bound**: `loopChainB` over the `n` statements, statement `j`'s iteration within its frame and `verify_lean_pcs_statement`'s bound `Bp j`. -/
def lpB (Bp : ℕ → ℕ) (n : ℕ) : ℕ := loopChainB fs fn_idx% «main_loop5» Bp (n - 1) 0

/-- **Each raw statement's `verify_lean_pcs_statement` call complete within `Bp j`, by a tree satisfying `Pps rd j` on the memory `rd`.** -/
def RawPcsGoalsTBR {nrp P nrx nrs cv tb op sq : ℕ} {Lin : Layout} (D : RawPData nrp P nrx nrs cv tb op sq Lin)
    (Pps : Reader → ℕ → Tree → Prop) (Bp : ℕ → ℕ) : Prop :=
  ∀ j < nrp, CompleteAtDTBR fs cert 16 fn_idx% «verify_lean_pcs_statement» Lin
    [gen ^ (tb + pcsCells * D.slot j), gen ^ sq * gen ^ winTabAt] (Returns [gen ^ (D.wj j).length])
    (fun rd => Pps rd j) (Bp j)

/-- **`main`'s raw leanPCS statements' loop is complete within `lpB`, its trees exposed**: from the counter `1` on the raw statements' data, each statement's `verify_lean_pcs_statement` by a tree satisfying predicates of the memory. -/
theorem rawP_completeAtTBR {Bp : ℕ → ℕ} {nrp P nrx nrs cv tb op sq : ℕ} {Lin : Layout}
    {Pps : Reader → ℕ → Tree → Prop} (D : RawPData nrp P nrx nrs cv tb op sq Lin) (hnrp : nrp < 2 ^ 34)
    (hP : P ≤ 2 ^ 23) (hG : RawPcsGoalsTBR fs cert D Pps Bp) (h0 : nrp ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» Lin
      [1, gen ^ nrp, gen ^ P, gen ^ cv, gen ^ nrx, gen ^ nrs, gen ^ tb, gen ^ sq * gen ^ winTabAt, gen ^ op]
      (Returns []) (fun rd => LpFrom D.slot (Pps rd) nrp 0) (lpB fs Bp nrp) := by
  have h := lp_completeAtTBR fs cert (Bp := Bp) (Lin := Lin) (cv := cv) (nrx := nrx) (nrs := nrs) (tb := tb)
    (op := op) (tabs := gen ^ sq * gen ^ winTabAt) (slot := D.slot) (opened := D.opened)
    (cnt := fun j => (D.wj j).length) (Pps := Pps) hnrp hP D.slot_lt
    (fun j hj rd hM => ⟨D.cover rd hM j hj, D.chain rd hM j (by omega), by
      rw [← D.opened_succ j hj]; exact D.chain rd hM (j + 1) (by omega)⟩)
    (fun j hj => ⟨D.regCover j hj, D.regChain j (by omega), D.regChain (j + 1) (by omega)⟩)
    (fun j hj => (hG j hj).lowMono (by norm_num)) 0 (by omega)
  rw [lpArgsAt, pow_zero, Nat.sub_zero] at h
  exact h

/-! ## Each statement's call from `verify_lean_pcs_statement`'s completeness -/

/-- A leanPCS statement's cells are three. -/
theorem pcsStatementCells_length (st : LeanPcs.Statement) :
    (LeanVM.Guest.Prover.pcsStatementCells st).length = pcsCells := by
  simp [LeanVM.Guest.Prover.pcsStatementCells, LeanVM.Guest.Prover.cellsOfBytes, Node.length_pcsStatementBytes]

variable {fs cert}

/-- **Each raw statement's call from `verify_lean_pcs_statement`'s completeness**: by a tree of `T` on the statement's claims, popping its hints, exact at every node, within `B` words. -/
theorem rawPcsGoalsTBR_of_complete {hints : LeanPcs.Statement → List (Bytes × Proof) → List Pop}
    {T : List (Bytes × Proof) → Tree → Prop} {B : List (Bytes × Proof) → ℕ}
    (hpcsC : Pcs.PcsCompleteW fs cert hints T B) {nrp P nrx nrs cv tb op sq : ℕ} {Lin : Layout}
    (D : RawPData nrp P nrx nrs cv tb op sq Lin) :
    RawPcsGoalsTBR fs cert D
      (fun rd j t => (T (D.wj j) t ∧ SameStreams (t.pops coreProgram rd) (hints (D.st j) (D.wj j))) ∧
        t.Every (ExactAt coreProgram rd))
      (fun j => B (D.wj j)) := by
  intro j hj
  have h := hpcsC (D.st j) (D.wj j) (D.statement j hj) (D.verify j hj) sq (tb + pcsCells * D.slot j)
    [(sq, expTabAllWords), (tb + pcsCells * D.slot j, LeanVM.Guest.Prover.pcsStatementCells (D.st j))]
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [Pcs.pcsCallArgs, Pcs.pcsRets, VerifySub.ptr, VerifySub.ptr, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at h
  refine h.linMono (fun rd hM q hq => ?_) fun i hi => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only <;> rw [← gen_pow_eq_ofK]
    · exact D.exp rd hM
    · exact D.cells rd hM j hj
  · obtain ⟨q, hq, h1, h2⟩ := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at h1 h2
    · have := D.regExp (i - sq) (by omega)
      rwa [show sq + (i - sq) = i by omega] at this
    · rw [pcsStatementCells_length] at h2
      have := D.regCells j hj (i - (tb + pcsCells * D.slot j)) (by omega)
      rwa [show tb + pcsCells * D.slot j + (i - (tb + pcsCells * D.slot j)) = i by omega] at this

end
end LeanVM.Guest.B1.Main
