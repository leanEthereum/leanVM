/-
  LeanVM.Guest.B1.LeanPcs.ShakePlaced

  `shake_window` and `shake_part`, placed: the run a call leaves, its pops and its exactness.
-/

module

public import LeanVM.Guest.B1.LeanPcs.RunLeaf
public import LeanVM.Guest.B1.LeanPcs.ShakeComplete
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.Memory.LowDef
import LeanVM.Core.Value.Tower
import LeanVM.Guest.Exact.Pins

/-!
# A window's levels, placed

A call of `shake_window` or `shake_part` on the node `d` along the siblings `sibs` returns the
address of its run, which lies in its frame. Its callers read the run, so the run is the call's
output layout.

* `shakeRunW k levels d sibs`: the run's `133` words, the cells no statement writes zero.
  `shakeRunW_node`, `shakeRunW_sib`: block `r` holds the path's node after `r` levels and level
  `r`'s sibling; `runAt_shakeRunW`: so a memory that holds the words holds the run (`RunAt`).
* `frameAddr_of_readsAt`: the run's address atom holds at the honest frame on a memory that holds
  the words behind the address: `shakeLevels_rel`'s hypothesis.
* `shakePops sibs`: the call's pops, one `lean_pcs_siblings` entry a level.
* `shake_pops_of_valid`: a valid tree of such a function, its returned run in memory, pops the
  run's siblings; `shake_window_pops_of_valid`, `shake_part_pops_of_valid`.
* **`shakeLevels_placedF`**: a function whose body is the template is complete placed at every
  frame pointer, within its frame, returning the address of its run, its tree popping the siblings
  and exact. `shake_window_placedF`, `shake_part_placedF`: the specializations.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest LeanVM.Guest.Memory
open LeanVM.Core.Memory LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

variable {rd : Reader} {k levels : ℕ} {node p : E} {d : Digest320} {sibs : List Digest320}

/-! ## Lists -/

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ {l : List α},
    (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr_mem fun b hb ↦ h b (by simp [hb])]

theorem flatMap_single {α β : Type} (f : α → β) : ∀ l : List α, (l.flatMap fun a ↦ [f a]) = l.map f
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, flatMap_single f l]
    rfl

theorem map_range_getD {α β : Type} [Inhabited α] (g : α → β) (l : List α) :
    ((List.range l.length).map fun r ↦ g (l.getD r default)) = l.map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < l.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hi]

/-! ## Counters -/

theorem shO_add (k r : ℕ) : shO k r + 13 = shC k (r + 1) := by
  have := shC_succ k r
  unfold shO
  omega

theorem shZ_mono (k : ℕ) {r r' : ℕ} (h : r ≤ r') : shZ k r ≤ shZ k r' := by
  induction r' with
  | zero => rw [Nat.le_zero.mp h]
  | succ r' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · exact le_rfl

/-! ## The run's cells -/

/-- **A cell of the run is a value of the frame other than the argument, the run's address and
the returned value.** -/
theorem shRunCell_plain (h1 : 1 ≤ levels) (h6 : levels ≤ 6) {i : ℕ} (hi : i < 133) :
    ∃ x, shRunCell k levels i = .n x ∧ x ≠ 0 ∧ x ≠ shA k levels ∧ x ≠ shRet k levels := by
  obtain ⟨r, hr⟩ : ∃ r, r = i / 20 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = i % 20 := ⟨_, rfl⟩
  have hge := shRet_ge k levels
  have hRet : shRet k levels = shA k levels + 11 + shZ k levels + (120 - 20 * levels) := rfl
  have hA : shA k levels = shC k levels := rfl
  have hC1 : 25 ≤ shC k 1 := by
    have h : shC k 1 = shC k 0 + 21 + k / 2 ^ 0 % 2 + (if (0 : ℕ) = 0 then 5 else 0) :=
      shC_succ k 0
    rw [shC_zero] at h
    omega
  have hCl : 25 ≤ shC k levels := hC1.trans (shC_mono k h1)
  have hCr : 4 ≤ shC k r ∧ (1 ≤ r → 25 ≤ shC k r) :=
    ⟨by have := shC_mono k (Nat.zero_le r); rwa [shC_zero] at this,
      fun h ↦ hC1.trans (shC_mono k h)⟩
  have hOl : shO k (levels - 1) + 13 = shC k levels := by
    have := shO_add k (levels - 1)
    rwa [Nat.sub_add_cancel h1] at this
  have hOr : 1 ≤ r → shO k (r - 1) + 13 = shC k r := fun h ↦ by
    have := shO_add k (r - 1)
    rwa [Nat.sub_add_cancel h] at this
  have hlt : r < levels → shC k r + 21 ≤ shC k levels ∧
      (k / 2 ^ r % 2 = 0 → shZ k r < shZ k levels) := fun h ↦ by
    have hS := shC_succ k r
    have hm := shC_mono k (show r + 1 ≤ levels from h)
    have hz := shZ_mono k (show r + 1 ≤ levels from h)
    have hzs : shZ k (r + 1) = shZ k r + (1 - k / 2 ^ r % 2) := rfl
    exact ⟨by omega, fun hb ↦ by omega⟩
  unfold shRunCell
  simp only [← hr, ← hj]
  unfold shNode
  split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> omega

/-! ## The run's words -/

/-- **The words of the run a call leaves**, of `levels` levels of order bits `k` from the node `d`
along `sibs`: the cells no statement writes are zero. -/
def shakeRunW (k levels : ℕ) (d : Digest320) (sibs : List Digest320) : List E :=
  (shRun k levels).map (shakeVal k levels 0 0 d sibs)

theorem length_shakeRunW : (shakeRunW k levels d sibs).length = 133 := by
  simp [shakeRunW, shRun]

theorem getD_shakeRunW {i : ℕ} (hi : i < 133) :
    (shakeRunW k levels d sibs).getD i 0 = shakeVal k levels 0 0 d sibs (shRunCell k levels i) := by
  simp [shakeRunW, shRun, List.getD_eq_getElem?_getD, hi]

/-- The node entering level `r`, at the honest frame. -/
theorem shakeVal_nodeIn (hlen : sibs.length = levels) {r : ℕ} (hr : r ≤ levels) {j : ℕ}
    (hj : j < 3) :
    shakeVal k levels node p d sibs (.n (shNode k r j)) =
      (digestOdd (climbNode d k sibs r)).getD j 0 := by
  rcases r with _ | r
  · rw [shNode, ite_eq_left rfl, climbNode_zero,
      shakeVal_lt (lt_of_lt_of_le (show 1 + j < shC k 0 by rw [shC_zero]; omega)
        (shC_mono k (Nat.zero_le _)))]
    exact shVal_node k node d sibs levels hj
  · have hO := shO_eq k r
    have hS := shC_succ k r
    have hle : shC k (r + 1) ≤ shC k levels := shC_mono k hr
    rw [shNode, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel,
      shakeVal_lt (show shO k r + j < shA k levels by unfold shA; omega),
      shVal_out k node d sibs (show r < levels by omega) (show j < 13 by omega),
      stateCell_of_lt _ (show j < 13 by omega), digestOdd_digest320Of _ ⟨j, by omega⟩ hj,
      digest320Of_shState k d sibs (by omega)]

/-- **Block `r` of the run holds the path's node after `r` levels.** -/
theorem shakeRunW_node (hlen : sibs.length = levels) (h6 : levels ≤ 6) {r j : ℕ} (hr : r ≤ levels)
    (hj : j < 3) :
    (shakeRunW k levels d sibs).getD (20 * r + j) 0 =
      (digestOdd (climbNode d k sibs r)).getD j 0 := by
  rw [getD_shakeRunW (by omega), shRunCell_node k hr hj, shakeVal_nodeIn hlen hr hj]

/-- **Block `r` of the run holds level `r`'s sibling from `LEAN_PCS_SIB`.** -/
theorem shakeRunW_sib (h6 : levels ≤ 6) {r j : ℕ} (hr : r < levels) (hj : j < 3) :
    (shakeRunW k levels d sibs).getD (20 * r + 13 + j) 0 =
      (digestSib (sibs.getD r default)).getD j 0 := by
  rw [getD_shakeRunW (by omega), shRunCell_sib k hr hj, shakeVal_sib hr hj]

/-- **A memory that holds the run's words at `run` holds the run.** -/
theorem runAt_shakeRunW {run : E} (hlen : sibs.length = levels) (h6 : levels ≤ 6)
    (h : ReadsAt rd run (shakeRunW k levels d sibs)) : RunAt rd run d k sibs := by
  have hL := length_shakeRunW (k := k) (levels := levels) (d := d) (sibs := sibs)
  refine ⟨fun r hr j hj ↦ ?_, fun r hr j hj ↦ ?_⟩
  · have hj3 : j < 3 := hj
    rw [hlen] at hr
    have hi : 20 * r + j < (shakeRunW k levels d sibs).length := by rw [hL]; omega
    have hld := h (20 * r + j) hi
    rw [← List.getD_eq_getElem _ 0 hi, shakeRunW_node hlen h6 hr hj3,
      List.getD_eq_getElem _ _ hj] at hld
    exact (loadHolds_mul_gen_pow rd run (20 * r) j _).mpr hld
  · have hj3 : j < 3 := hj
    have hr' : r < levels := hlen ▸ hr
    have hi : 20 * r + 13 + j < (shakeRunW k levels d sibs).length := by rw [hL]; omega
    have hld := h (20 * r + 13 + j) hi
    rw [← List.getD_eq_getElem _ 0 hi, shakeRunW_sib h6 hr' hj3, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hj] at hld
    exact (loadHolds_mul_gen_pow rd run (20 * r + 13) j _).mpr hld

/-! ## The frame's values the arguments do not reach -/

theorem setv_congr {σ σ' : Val} {v : V} (h : σ v = σ' v) (b n : ℕ) (f : ℕ → E) :
    setv σ b n f v = setv σ' b n f v := by
  unfold setv
  rw [h]

/-- The frame's values but the argument's do not depend on the argument. -/
theorem shVal_indep (k : ℕ) (node node' : E) (d : Digest320) (sibs : List Digest320) {x : ℕ}
    (hx : x ≠ 0) : ∀ R, shVal k node d sibs R (.n x) = shVal k node' d sibs R (.n x)
  | 0 => by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
    show setl (Val.ofArgs [node]) 1 (digestOdd d) (.n (x + 1)) =
      setl (Val.ofArgs [node']) 1 (digestOdd d) (.n (x + 1))
    exact setv_congr rfl _ _ _
  | R + 1 => by
    simp only [shVal]
    exact setv_congr (setv_congr (setv_congr (shVal_indep k node node' d sibs hx R) _ _ _) _ _ _)
      _ _ _

/-- The honest frame's values but the argument, the run's address and the returned value depend
neither on the argument nor on the address. -/
theorem shakeVal_indep (node p : E) {x : ℕ} (hx : x ≠ 0) (hA : x ≠ shA k levels)
    (hR : x ≠ shRet k levels) :
    shakeVal k levels node p d sibs (.n x) = shakeVal k levels 0 0 d sibs (.n x) := by
  have hge := shRet_ge k levels
  unfold shakeVal
  by_cases h : shA k levels ≤ x ∧ x < shA k levels + (shRet k levels - shA k levels + 1)
  · rw [set_n_in h.1 h.2, set_n_in h.1 h.2, ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold setv
    split_ifs with hc
    · exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ h
    · exact shVal_indep k node 0 d sibs hx levels

/-- **The run's address atom holds at the honest frame**, on a memory that holds the run's words
behind the address. -/
theorem frameAddr_of_readsAt (h1 : 1 ≤ levels) (h6 : levels ≤ 6)
    (h : ReadsAt rd p (shakeRunW k levels d sibs)) (hp : IsInK p) :
    (Atom.frameAddr (.n (shA k levels)) (shRun k levels)).Holds rd
      (shakeVal k levels node p d sibs) := by
  refine ⟨by rw [shakeVal_addr]; exact hp, fun i hi w hw ↦ ?_⟩
  have hi' : i < 133 := by simpa [shRun] using hi
  have hL : i < (shakeRunW k levels d sibs).length := by rw [length_shakeRunW]; exact hi'
  rw [shakeVal_addr] at hw
  have e := Option.some.inj (hw.symm.trans (h i hL).2)
  obtain ⟨x, hx, h0, hA, hR⟩ := shRunCell_plain (k := k) h1 h6 hi'
  rw [e, ← List.getD_eq_getElem _ 0 hL, getD_shakeRunW hi', getElem_shRun k levels hi, hx]
  exact (shakeVal_indep node p h0 hA hR).symm

/-! ## The body's atoms -/

/-- Every statement is an atom that loads nothing, names no run, allocates nothing and hints
nothing computed. -/
def inertB (ss : List Stmt) : Bool := ss.all fun s ↦ match s with
  | .atom a => (atomLoad? a).isNone && (atomAddr? a).isNone && !atomAllocB a && !isComputed a
  | _ => false

theorem inertB_append (xs ys : List Stmt) : inertB (xs ++ ys) = (inertB xs && inertB ys) :=
  List.all_append

theorem inertB_mem {ss : List Stmt} (h : inertB ss = true) {a : Atom} (ha : Stmt.atom a ∈ ss) :
    atomLoad? a = none ∧ atomAddr? a = none ∧ atomAllocB a = false ∧ isComputed a = false := by
  have := List.all_eq_true.mp h _ ha
  simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', and_assoc] using this

theorem shLevelT_inert (k r : ℕ) : inertB (shLevelT k r) = true := by
  unfold shLevelT shPrepT
  simp only [inertB_append]
  split <;> split <;> rfl

/-- A level pops its sibling's entry. -/
theorem popsOf_shLevelT (σ : Val) (k r : ℕ) :
    popsOf rd σ (shLevelT k r) =
      [("lean_pcs_siblings", [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))])] := by
  unfold shLevelT shPrepT
  simp only [popsOf_append]
  split <;> split <;> rfl

/-- The body's atoms: the node's loads, a level's, the run's address, its copy. -/
theorem shakeLevelsA_cases {a : Atom} (ha : Stmt.atom a ∈ shakeLevelsA k levels) :
    (∃ j < 3, a = .load (.n (1 + j)) (.n 0) j) ∨ (∃ r < levels, Stmt.atom a ∈ shLevelT k r) ∨
      a = .frameAddr (.n (shA k levels)) (shRun k levels) ∨
      a = .copy (.n (shRet k levels)) (.n (shA k levels)) := by
  simp only [shakeLevelsA, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map,
    List.mem_range, Stmt.atom.injEq, List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl) | ⟨_, ⟨r, hr, rfl⟩, ha⟩) | rfl | rfl
  · exact Or.inl ⟨0, by omega, rfl⟩
  · exact Or.inl ⟨1, by omega, rfl⟩
  · exact Or.inl ⟨2, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨r, hr, ha⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The run's first cell is the value `1`. -/
theorem shRun_cons (k levels : ℕ) :
    ∃ rs, shRun k levels = .n 1 :: rs ∧ rs.length + 1 = 133 := by
  have h0 : shRunCell k levels 0 = .n 1 :=
    shRunCell_node k (r := 0) (j := 0) (Nat.zero_le _) (by omega)
  refine ⟨(List.range 132).map fun i ↦ shRunCell k levels (i + 1), ?_, by simp⟩
  rw [shRun, show 133 = 132 + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.map_map,
    h0]
  rfl

/-! ## The pops -/

/-- **A window's or a part's pops**: one `lean_pcs_siblings` entry a level, the sibling's cells. -/
def shakePops (sibs : List Digest320) : List Pop := sibs.map fun s ↦ ("lean_pcs_siblings", digestSib s)

/-- The body's pops at any frame: each level's hinted cells. -/
theorem popsOf_shakeLevelsA (σ : Val) :
    popsOf rd σ (shakeLevelsA k levels) = (List.range levels).flatMap fun r ↦
      [("lean_pcs_siblings", [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))])] := by
  have hl : popsOf rd σ ([.atom (.load (.n 1) (.n 0) 0), .atom (.load (.n 2) (.n 0) 1),
      .atom (.load (.n 3) (.n 0) 2)] : List Stmt) = [] := rfl
  have ht : popsOf rd σ ([.atom (.frameAddr (.n (shA k levels)) (shRun k levels)),
      .atom (.copy (.n (shRet k levels)) (.n (shA k levels)))] : List Stmt) = [] := rfl
  unfold shakeLevelsA
  rw [popsOf_append, popsOf_append, popsOf_flatten_map, hl, ht, List.nil_append, List.append_nil]
  exact flatMap_congr_mem fun r _ ↦ popsOf_shLevelT σ k r

/-- **A frame whose hinted cells are the siblings' pops the siblings.** -/
theorem popsOf_shake_of_sibs {σ : Val} (hlen : sibs.length = levels)
    (hs : ∀ r < levels, ∀ j < 3,
      σ (.n (shC k r + j)) = (digestSib (sibs.getD r default)).getD j 0) :
    popsOf rd σ (shakeLevelsA k levels) = shakePops sibs := by
  have e : ∀ r ∈ List.range levels,
      ([("lean_pcs_siblings", [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))])] :
        List Pop) = [("lean_pcs_siblings", digestSib (sibs.getD r default))] := fun r hr ↦ by
    have hr' := List.mem_range.mp hr
    have s0 := hs r hr' 0 (by omega)
    have s1 := hs r hr' 1 (by omega)
    have s2 := hs r hr' 2 (by omega)
    rw [Nat.add_zero] at s0
    rw [s0, s1, s2]
    rfl
  rw [popsOf_shakeLevelsA, flatMap_congr_mem e,
    flatMap_single (fun r ↦ ("lean_pcs_siblings", digestSib (sibs.getD r default))), ← hlen,
    map_range_getD (fun s ↦ ("lean_pcs_siblings", digestSib s)) sibs]
  rfl

/-- **The honest frame pops the siblings.** -/
theorem popsOf_shakeVal (hlen : sibs.length = levels) :
    popsOf rd (shakeVal k levels node p d sibs) (shakeLevelsA k levels) = shakePops sibs :=
  popsOf_shake_of_sibs hlen fun _ hr _ hj ↦ shakeVal_sib hr hj

/-- **A valid tree whose returned run is in memory pops the run's siblings**: for a function whose
body is the template, valid on `[node] ↦ [run]`, on a memory that holds the words of the run from
`d` along `sibs` behind `run`. -/
theorem shake_pops_of_valid {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hb : fn.body = shakeLevelsT k levels) (h6 : levels ≤ 6) {t : Tree} {node run : E}
    (hn : t.name = f) (hv : t.Valid coreProgram rd [node] [run]) (hlen : sibs.length = levels)
    (hrun : ReadsAt rd run (shakeRunW k levels d sibs)) :
    t.pops coreProgram rd = shakePops sibs := by
  have hbody : fn.body = shakeLevelsA k levels ⧺ [.ret [.n (shRet k levels)]] := by rw [hb]; rfl
  obtain ⟨σ, hpops, -, hr, hA⟩ :=
    pops_of_valid_atoms hf hbody (shakeLevelsA_atoms k levels) hn hv
  have hF := hA (.frameAddr (.n (shA k levels)) (shRun k levels)) (by simp [shakeLevelsA])
  have hc : σ (.n (shRet k levels)) = σ (.n (shA k levels)) :=
    hA (.copy (.n (shRet k levels)) (.n (shA k levels))) (by simp [shakeLevelsA])
  have hret : σ (.n (shRet k levels)) = run := by simpa using hr
  rw [hpops]
  refine popsOf_shake_of_sibs hlen fun r hr' j hj ↦ ?_
  have hi : 20 * r + 13 + j < (shakeRunW k levels d sibs).length := by
    rw [length_shakeRunW]
    omega
  have hi' : 20 * r + 13 + j < (shRun k levels).length := by
    rw [length_shRun]
    omega
  have hw := (hrun _ hi).2
  rw [← hret, hc] at hw
  have e := hF.2 _ hi' _ hw
  rw [getElem_shRun k levels hi', shRunCell_sib k hr' hj, ← List.getD_eq_getElem _ 0 hi,
    shakeRunW_sib h6 hr' hj] at e
  exact e.symm

/-! ## The functions, placed -/

/-- **A function whose body is the template is complete placed**, at every frame pointer, within
its frame: on the node `d` at `nodeE` and a sibling a level, it returns the address of its run,
which holds `shakeRunW`, by a tree that pops the siblings and is exact. -/
theorem shakeLevels_placedF (hR : B1.VerifySub.DeployedRuns cert) {f : FnId} {fn : Fn} (hf : coreProgram.find? f =
    some fn)
    (hpar : fn.params = shakeParams) (hb : fn.body = shakeLevelsT k levels) (h1 : 1 ≤ levels)
    (h6 : levels ≤ 6) (d : Digest320) {sibs : List Digest320} (hlen : sibs.length = levels)
    (nodeE : ℕ) (Lin : Main.Layout) (hnode : (nodeE, digestOdd d) ∈ Lin) :
    CompleteAtFBT Deployed.fs cert 16 f (fun _ ↦ Lin) [ofK (addressOfIndex nodeE)]
      (fun fp rets Lout ↦ rets = [ofK (addressOfIndex (fp + cert f (.n 1)))] ∧
        Lout = [(fp + cert f (.n 1), shakeRunW k levels d sibs)])
      (PopsExact (shakePops sibs)) (Deployed.fs f) := by
  obtain ⟨rs, hrs, hrl⟩ := shRun_cons k levels
  have hrunA : Stmt.atom (.frameAddr (.n (shA k levels)) (shRun k levels)) ∈
      shakeLevelsA k levels := by simp [shakeLevelsA]
  have hbody : fn.body = shakeLevelsA k levels ⧺ [.ret [.n (shRet k levels)]] := by rw [hb]; rfl
  have hfit : cert f (.n 1) + 133 ≤ Deployed.fs f := by
    have := hR.fit f fn hf (.n (shA k levels)) (.n 1) rs (mem_blockAtoms (by
      rw [hbody, ← hrs]
      exact List.mem_append_left _ hrunA))
    omega
  refine runLeaf_placedF hf hbody (shakeLevelsA_atoms k levels) (fun a ha ↦ ?_)
    ⟨_, hrunA, by rw [hrs, atomRun?, hrl]⟩ hfit length_shakeRunW fun fp rd _ hLo hLi ↦ ?_
  · rcases shakeLevelsA_cases ha with ⟨j, -, rfl⟩ | ⟨r, -, ha⟩ | rfl | rfl
    · rfl
    · exact (inertB_mem (shLevelT_inert k r) ha).2.2.1
    · rfl
    · rfl
  have hF := frameAddr_of_readsAt (node := ofK (addressOfIndex nodeE)) h1 h6
    (hLo _ (List.mem_singleton_self _)) (ofK_isInK _)
  refine ⟨shakeVal k levels (ofK (addressOfIndex nodeE))
      (ofK (addressOfIndex (fp + cert f (.n 1)))) d sibs, ?_, ?_,
    shakeLevelsA_honest hlen (hLi (nodeE, digestOdd d) hnode) hF, fun a ha q hq ↦ ?_,
        fun a ha q hq ↦ ?_,
    popsOf_shakeVal hlen, fun a ha ↦ ?_⟩
  · rw [hpar]
    show [shakeVal k levels _ _ d sibs (.n 0)] = _
    rw [shakeVal_arg]
  · show [shakeVal k levels _ _ d sibs (.n (shRet k levels))] = _
    rw [shakeVal_ret]
  · rcases shakeLevelsA_cases ha with ⟨j, -, rfl⟩ | ⟨r, -, ha⟩ | rfl | rfl
    · cases hq
    · rw [(inertB_mem (shLevelT_inert k r) ha).2.1] at hq
      cases hq
    · rw [hrs, atomAddr?] at hq
      cases hq
      exact shakeVal_addr
    · cases hq
  · rcases shakeLevelsA_cases ha with ⟨j, hj, rfl⟩ | ⟨r, -, ha⟩ | rfl | rfl
    · cases hq
      refine ⟨nodeE + j, ?_, (nodeE, digestOdd d), hnode, Nat.le_add_right _ _, ?_⟩
      · show (shakeVal k levels _ _ d sibs (.n 0)).limb 0 * addressOfIndex j = _
        rw [shakeVal_arg]
        exact Main.addr_ofK _ _
      · show nodeE + j < nodeE + 3
        omega
    · rw [(inertB_mem (shLevelT_inert k r) ha).1] at hq
      cases hq
    · rw [hrs] at hq
      cases hq
    · cases hq
  · rcases shakeLevelsA_cases ha with ⟨j, -, rfl⟩ | ⟨r, -, ha⟩ | rfl | rfl
    · trivial
    · exact exact_of_not_computed (inertB_mem (shLevelT_inert k r) ha).2.2.2
    · trivial
    · trivial

/-- **`shake_window__L{k}`, placed**: on the node `d` at `nodeE` and the window's `QW` siblings. -/
theorem shake_window_placedF (hR : B1.VerifySub.DeployedRuns cert) {k : ℕ} (hk : k < 64) (d : Digest320) {sibs : List
    Digest320}
    (hlen : sibs.length = qw) (nodeE : ℕ) (Lin : Main.Layout)
    (hnode : (nodeE, digestOdd d) ∈ Lin) :
    CompleteAtFBT Deployed.fs cert 16 (shakeWindowNames.getD k 0) (fun _ ↦ Lin)
      [ofK (addressOfIndex nodeE)]
      (fun fp rets Lout ↦
        rets = [ofK (addressOfIndex (fp + cert (shakeWindowNames.getD k 0) (.n 1)))] ∧
        Lout = [(fp + cert (shakeWindowNames.getD k 0) (.n 1), shakeRunW k qw d sibs)])
      (PopsExact (shakePops sibs)) (Deployed.fs (shakeWindowNames.getD k 0)) := by
  obtain ⟨fn, hf, hp, hb⟩ := shake_window_fn hk
  exact shakeLevels_placedF hR hf hp hb (by decide) (by decide) d hlen nodeE Lin hnode

/-- **`shake_part__L{a}`, placed**: on the node `d` at `nodeE` and the part's siblings. -/
theorem shake_part_placedF (hR : B1.VerifySub.DeployedRuns cert) {a : ℕ} (ha : a < 62) (d : Digest320) {sibs : List
    Digest320}
    (hlen : sibs.length = partLevels a) (nodeE : ℕ) (Lin : Main.Layout)
    (hnode : (nodeE, digestOdd d) ∈ Lin) :
    CompleteAtFBT Deployed.fs cert 16 (shakePartNames.getD a 0) (fun _ ↦ Lin)
      [ofK (addressOfIndex nodeE)]
      (fun fp rets Lout ↦
        rets = [ofK (addressOfIndex (fp + cert (shakePartNames.getD a 0) (.n 1)))] ∧
        Lout = [(fp + cert (shakePartNames.getD a 0) (.n 1),
          shakeRunW (partBits a) (partLevels a) d sibs)])
      (PopsExact (shakePops sibs)) (Deployed.fs (shakePartNames.getD a 0)) := by
  obtain ⟨fn, hf, hp, hb⟩ := shake_part_fn ha
  have h1 : 1 ≤ partLevels a := by unfold partLevels; split_ifs <;> omega
  have h6 : partLevels a ≤ 6 := by unfold partLevels; split_ifs <;> omega
  exact shakeLevels_placedF hR hf hp hb h1 h6 d hlen nodeE Lin hnode

/-- **A valid tree of `shake_window__L{k}` whose returned run is in memory pops its siblings.** -/
theorem shake_window_pops_of_valid {k : ℕ} (hk : k < 64) {t : Tree} {node run : E}
    (hn : t.name = shakeWindowNames.getD k 0) (hv : t.Valid coreProgram rd [node] [run])
    {d : Digest320} {sibs : List Digest320} (hlen : sibs.length = qw)
    (hrun : ReadsAt rd run (shakeRunW k qw d sibs)) : t.pops coreProgram rd = shakePops sibs := by
  obtain ⟨fn, hf, -, hb⟩ := shake_window_fn hk
  exact shake_pops_of_valid hf hb (by decide) hn hv hlen hrun

/-- **A valid tree of `shake_part__L{a}` whose returned run is in memory pops its siblings.** -/
theorem shake_part_pops_of_valid {a : ℕ} (ha : a < 62) {t : Tree} {node run : E}
    (hn : t.name = shakePartNames.getD a 0) (hv : t.Valid coreProgram rd [node] [run])
    {d : Digest320} {sibs : List Digest320} (hlen : sibs.length = partLevels a)
    (hrun : ReadsAt rd run (shakeRunW (partBits a) (partLevels a) d sibs)) :
    t.pops coreProgram rd = shakePops sibs := by
  obtain ⟨fn, hf, -, hb⟩ := shake_part_fn ha
  have h6 : partLevels a ≤ 6 := by unfold partLevels; split_ifs <;> omega
  exact shake_pops_of_valid hf hb h6 hn hv hlen hrun

end
end LeanVM.Guest.B1.LeanPcs
