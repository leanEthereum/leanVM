/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_path.ResWin

  `lean_pcs_path`'s own residual family holds (`pathFam`): a window read through a record's windows
  pointer is `g^e`, `e < 64`, a merged path's hinted owner is an earlier path, and its part's
  dispatch picks no arm of fewer levels than the parting bit.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_path.FamDefs
public import LeanVM.Guest.B1.LeanPcs.PathTies
public import LeanVM.Guest.B1.Opening.QueriesFlatC
public import LeanVM.Guest.CoreMode.HeapCSig
import LeanVM.Guest.CoreMode.Fn.lean_pcs_path.Sem
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.Exec
import LeanVM.Guest.B1.LeanPcs.PathCommon
import LeanVM.Guest.B1.LeanPcs.PathMerge

/-!
# A window through a record's windows pointer

`pathWinFam c w fn` names two top-level loads of the body, a pointer `p` read at `REC_WINS` through
a record and a word `v` read through `p` at an offset below `w`. Where the block's statements hold,
both loads hold. From what `lean_pcs_path` starts from (`PathPre`) the record is the path's own, the
record before, a walked path's since a word is read through its windows pointer, or the owner's, an
earlier walked path's by the merge's checks (`ppMerge_ties`). So `p` points to a position's windows
(`WinsRun`) and `v` is one of them, `g^e` with `e < 64`.

`ownerFam c` names the hinted owner and the path's counter. The merge's range check of the owner
against `xi·g⁻¹` makes them `g^o` and `g^n` with `o < n` (`owner_chain`).

`partFam c w` names the selector of the part's dispatch. From the merge's checks it is `g^a`,
`a = 2^b - 2 + (the window's bits below b)` (`ppPart_arm`), so `2^b - 3 < a`.

The module imports none of the soundness base: `veq_eq` and `winOf_lt` restate two small lemmas of
`Fn/opening_queries/ResWin.lean`, which reaches it.

* `win_pow`: the word such a pair of loads reads.
* `pathWinFam_holds`, `ownerFam_holds`, `partFam_holds`: each family's residual holds.
* `pathFam_holds`: `lean_pcs_path`'s family's residual holds.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_path

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.LeanPcs LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs
open LeanVM.Guest.CoreMode.Own.opening_queries (veq winOf)

public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader} {σ : Val} {C : CallRel}

theorem veq_eq {a b : V} (h : veq a b = true) : a = b := by
  unfold veq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- `e(x) < n` for an index `x` that is `v` or `v·g^j`, `v = g^e`, `e + j < n`. -/
theorem winOf_lt {v j n e : ℕ} (hσ : σ (.n v) = gen ^ e) (h : e + j < n) (hn : n < capE) {x : CIdx}
    (hx : winOf x = some (v, j)) : (CRes.lt x (.num n)).Holds σ := by
  match x, hx with
  | .val v', hx =>
    have hvj : v' = v ∧ 0 = j := by simpa [winOf] using hx
    rw [hvj.1]
    refine ⟨e, n, ?_, rep_const hn, by omega⟩
    simp only [idxC, valW_baseC, vw, hσ, Value.gen_pow_eq_ofK]
    exact rep_of (lt_trans (by omega) hn)
  | .mono ⟨[(v', 1)], j'⟩, hx =>
    have hvj : v' = v ∧ j' = j := by simpa [winOf] using hx
    rw [hvj.1, hvj.2]
    refine ⟨e + j, n, ?_, rep_const hn, h⟩
    simp only [idxC, CCell.valW, prodW, vw, pow_one, mul_one, hσ, Value.gen_pow_eq_ofK]
    rw [Exec.ofK_gpow_mul]
    exact rep_of (lt_trans h hn)

/-- A load of `lean_pcs_path`'s body is a load of its block. -/
theorem load_mem_block {c w : ℕ} {d p : V} {k : ℕ} (h : Stmt.atom (.load d p k) ∈ leanPcsPathT c w) :
    Stmt.atom (.load d p k) ∈ leanPcsPathA c w := by
  unfold leanPcsPathT at h
  rcases List.mem_append.mp h with h | h
  · exact h
  · simp at h

/-- **The word read below `w` through a record's windows pointer** is a window, `g^e` with `e < 64`:
two loads of `lean_pcs_path`'s block, the pointer's at `REC_WINS` through the path's record, the record
before or the owner's (`winsPtr`), and the word's through it. -/
theorem win_pow (hκ : κ ≤ 32) (hrd : rd = L.read) {c w cd : ℕ} (hw4 : w ≤ 4) (hc : c < 3 + 6 * w)
    (hcd8 : cd ≤ 8) (hB : BlockOkC C rd σ (leanPcsPathA c w)) {j : ℕ} {ws : List Walked}
    {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    {v i : ℕ} {p : V} (hl : Stmt.atom (.load (.n v) p i) ∈ leanPcsPathA c w) (hi : i < w)
    (hp : winsPtr c (leanPcsPathT c w) p = true) : ∃ e < 64, σ (.n v) = gen ^ e := by
  have hld : LoadHolds rd (σ p) i (σ (.n v)) := hB.atom hl
  unfold winsPtr at hp
  obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hp
  cases s with
  | atom a =>
    cases a with
    | load d r k =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hm
      obtain ⟨⟨hd, hk⟩, hr⟩ := hm
      obtain rfl := veq_eq hd
      subst hk
      have hptr : LoadHolds rd (σ r) recWins (σ d) := hB.atom (load_mem_block hs)
      rcases hr with (hr | hr) | ⟨hc3, hr⟩
      · -- the path's own windows
        obtain rfl := veq_eq hr
        rw [loadHolds_unique hptr hpre.winsAt] at hld
        exact ⟨_, pathWindow_lt q i, hpre.winsRun.window hld hi⟩
      · -- the windows of the path before
        obtain rfl := veq_eq hr
        obtain ⟨k, hk, -, -, hprec⟩ := hpre.before hrd hptr hld default
        exact ⟨_, pathWindow_lt _ i, (hprec.winsRun hptr).window hld hi⟩
      · -- the owner's windows
        obtain rfl := veq_eq hr
        have h2 : ¬ c < 2 := by omega
        have h3 : ¬ c = 2 := by omega
        have hd' : c - 3 < qw * w := by
          rw [qw_eq]
          omega
        unfold leanPcsPathA at hB
        rw [ite_eq_right h2, ite_eq_right h3] at hB
        obtain ⟨o, hT⟩ := ppMerge_ties hκ hrd hw4 hd' hcd8 hB hpre
        obtain ⟨po, -, hprecO, -, -⟩ := hT.orec
        exact ⟨_, pathWindow_lt _ i, (hprecO.winsRun hptr).window hld hi⟩
    | _ => simp at hm
  | _ => simp at hm

/-- **`pathWinFam`'s residual holds** at a valuation at which `lean_pcs_path`'s block holds, from what
the path starts from (`PathPre`), on a memory of at most `2^32` words below a cap of depth at most
`8`. -/
theorem pathWinFam_holds (L : MemoryImage κ) (hrd : rd = L.read) (hκ : κ ≤ 32)
    {c w cd : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w) (hcd8 : cd ≤ 8) {fn : Fn} (hbody : fn.body = leanPcsPathT c w)
    (hB : BlockOkC C rd σ (leanPcsPathA c w)) {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ}
    {row : List K}
    {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    {x : CRes} (hx : pathWinFam c w fn x = true) : x.Holds σ := by
  have key : ∀ {x : CIdx} {n : ℕ}, winLt c w fn.body x n = true → (CRes.lt x (.num n)).Holds σ := by
    intro x n h
    cases hw : winOf x with
    | none => simp [winLt, hw] at h
    | some vj =>
      obtain ⟨v, t⟩ := vj
      simp only [winLt, hw, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      obtain ⟨⟨htn, hn⟩, hany⟩ := h
      obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hany
      cases s with
      | atom a =>
        cases a with
        | load d p i =>
          simp only [Bool.and_eq_true, Nat.blt_eq] at hm
          obtain ⟨⟨hd, hi⟩, hp⟩ := hm
          obtain rfl := veq_eq hd
          rw [hbody] at hs hp
          obtain ⟨e, he, hσ⟩ := win_pow hκ hrd hw4 hc hcd8 hB hpre (load_mem_block hs) hi hp
          exact winOf_lt hσ (by omega) hn hw
        | _ => simp at hm
      | _ => simp at hm
  match x, hx with
  | .under g (.lt x (.num n)), h => exact fun _ ↦ key h
  | .lt x (.num n), h => exact key h
  | .under _ (.lt _ (.val _)), h => simp [pathWinFam] at h
  | .under _ (.lt _ (.mono _)), h => simp [pathWinFam] at h
  | .under _ (.nz _), h => simp [pathWinFam] at h
  | .under _ (.sub _ _), h => simp [pathWinFam] at h
  | .under _ (.subR _ _), h => simp [pathWinFam] at h
  | .under _ (.under _ _), h => simp [pathWinFam] at h
  | .under _ (.subP _ _), h => simp [pathWinFam] at h
  | .lt _ (.val _), h => simp [pathWinFam] at h
  | .lt _ (.mono _), h => simp [pathWinFam] at h
  | .nz _, h => simp [pathWinFam] at h
  | .sub _ _, h => simp [pathWinFam] at h
  | .subR _ _, h => simp [pathWinFam] at h
  | .subP _ _, h => simp [pathWinFam] at h

/-! ## The owner -/

/-- `e(a) < e(b)` for two values `g^ea`, `g^eb`, `ea < eb`. -/
theorem lt_val_of {a b ea eb : ℕ} (ha : σ (.n a) = gen ^ ea) (hb : σ (.n b) = gen ^ eb)
    (h : ea < eb) (hcap : eb < capE) : (CRes.lt (.val a) (.val b)).Holds σ := by
  refine ⟨ea, eb, ?_, ?_, h⟩
  · simp only [idxC, valW_baseC, vw, ha, Value.gen_pow_eq_ofK]
    exact rep_of (lt_trans h hcap)
  · simp only [idxC, valW_baseC, vw, hb, Value.gen_pow_eq_ofK]
    exact rep_of hcap

/-- The owner's exponent is below the counter's, where a merge's block holds. -/
theorem ownerLt_holds (hκ : κ ≤ 32) (hrd : rd = L.read) {c w : ℕ} (hw4 : w ≤ 4) (hc : c < 3 + 6 * w)
    (hB : BlockOkC C rd σ (leanPcsPathA c w)) {r : CRes} (h : ownerLt c r = true) : r.Holds σ := by
  match r, h with
  | .lt (.val a) (.val b), h =>
    simp only [ownerLt, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨hc3, rfl⟩, hb⟩ := h
    have hb' : V.n b = ppXi := veq_eq hb
    have h2 : ¬ c < 2 := by omega
    have h3 : ¬ c = 2 := by omega
    have hd : c - 3 < qw * w := by
      rw [qw_eq]
      omega
    unfold leanPcsPathA at hB
    rw [ite_eq_right h2, ite_eq_right h3] at hB
    obtain ⟨n, o, rest, hn, hxi, hon, hown, -, -, -⟩ :=
        owner_chain hκ hrd hw4 hd (ppMerge_parts hB).2.2.1
    refine lt_val_of hown (by rw [hb']; exact hxi) hon ?_
    unfold capE
    omega
  | .lt (.val _) (.num _), h => simp [ownerLt] at h
  | .lt (.val _) (.mono _), h => simp [ownerLt] at h
  | .lt (.num _) _, h => simp [ownerLt] at h
  | .lt (.mono _) _, h => simp [ownerLt] at h
  | .nz _, h => simp [ownerLt] at h
  | .sub _ _, h => simp [ownerLt] at h
  | .subR _ _, h => simp [ownerLt] at h
  | .under _ _, h => simp [ownerLt] at h
  | .subP _ _, h => simp [ownerLt] at h

/-- **`ownerFam`'s residual holds** at a valuation at which `lean_pcs_path`'s block holds, on a memory of
at most `2^32` words. -/
theorem ownerFam_holds (hκ : κ ≤ 32) (hrd : rd = L.read) {c w : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w) (hB : BlockOkC C rd σ (leanPcsPathA c w)) {x : CRes}
    (hx : ownerFam c x = true) : x.Holds σ := by
  cases x with
  | under g r => exact fun _ ↦ ownerLt_holds hκ hrd hw4 hc hB hx
  | lt a b => exact ownerLt_holds hκ hrd hw4 hc hB hx
  | nz v => exact ownerLt_holds hκ hrd hw4 hc hB hx
  | sub c' r => exact ownerLt_holds hκ hrd hw4 hc hB hx
  | subR q r => exact ownerLt_holds hκ hrd hw4 hc hB hx
  | subP c' cs => exact ownerLt_holds hκ hrd hw4 hc hB hx

/-! ## The part's arm -/

/-- `k < e(v)` for a value `g^e`, `k < e`. -/
theorem lt_num_val_of {k v e : ℕ} (hv : σ (.n v) = gen ^ e) (h : k < e) (hcap : e < capE) :
    (CRes.lt (.num k) (.val v)).Holds σ := by
  refine ⟨k, e, rep_const (lt_trans h hcap), ?_, h⟩
  simp only [idxC, valW_baseC, vw, hv, Value.gen_pow_eq_ofK]
  exact rep_of hcap

/-- A part's arm is past the arms of fewer levels. -/
theorem partLevels_ge : ∀ a < 62, 2 ^ partLevels a - 2 ≤ a := by decide

/-- The selector's exponent is past the arms of fewer levels than the parting bit, where a merge's
block holds. -/
theorem partLt_holds (hκ : κ ≤ 32) (hrd : rd = L.read) {c w cd : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w)
    (hcd8 : cd ≤ 8) (hB : BlockOkC C rd σ (leanPcsPathA c w)) {j : ℕ} {ws : List Walked}
    {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    {r : CRes} (h : partLt c w r = true) : r.Holds σ := by
  match r, h with
  | .lt (.num k) (.val v), h =>
    simp only [partLt, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨hc3, hb2⟩, hk⟩, rfl⟩ := h
    have h2 : ¬ c < 2 := by omega
    have h3 : ¬ c = 2 := by omega
    have hd : c - 3 < qw * w := by
      rw [qw_eq]
      omega
    have hb0 : ppB (c - 3) ≠ 0 := by omega
    unfold leanPcsPathA at hB
    rw [ite_eq_right h2, ite_eq_right h3] at hB
    obtain ⟨o, hT⟩ := ppMerge_ties hκ hrd hw4 hd hcd8 hB hpre
    obtain ⟨a, ha, hsel, hlv, -⟩ :=
        ppPart_arm hd hb0 (ppMerge_parts hB).2.2.2.2 hT.wins hT.upper hT.bit
    have hge := partLevels_ge a ha
    rw [hlv] at hge
    have hpow : 2 ^ 2 ≤ 2 ^ ppB (c - 3) := Nat.pow_le_pow_right (by decide) hb2
    generalize 2 ^ ppB (c - 3) = P at hk hge hpow
    refine lt_num_val_of hsel (by omega) ?_
    unfold capE
    omega
  | .lt (.num _) (.num _), h => simp [partLt] at h
  | .lt (.num _) (.mono _), h => simp [partLt] at h
  | .lt (.val _) _, h => simp [partLt] at h
  | .lt (.mono _) _, h => simp [partLt] at h
  | .nz _, h => simp [partLt] at h
  | .sub _ _, h => simp [partLt] at h
  | .subR _ _, h => simp [partLt] at h
  | .under _ _, h => simp [partLt] at h
  | .subP _ _, h => simp [partLt] at h

/-- **`partFam`'s residual holds** at a valuation at which `lean_pcs_path`'s block holds, from what the
path starts from (`PathPre`). -/
theorem partFam_holds (hκ : κ ≤ 32) (hrd : rd = L.read) {c w cd : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w)
    (hcd8 : cd ≤ 8) (hB : BlockOkC C rd σ (leanPcsPathA c w)) {j : ℕ} {ws : List Walked}
    {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    {x : CRes} (hx : partFam c w x = true) : x.Holds σ := by
  cases x with
  | under g r => exact fun _ ↦ partLt_holds hκ hrd hw4 hc hcd8 hB hpre hx
  | lt a b => exact partLt_holds hκ hrd hw4 hc hcd8 hB hpre hx
  | nz v => exact partLt_holds hκ hrd hw4 hc hcd8 hB hpre hx
  | sub c' r => exact partLt_holds hκ hrd hw4 hc hcd8 hB hpre hx
  | subR q' r => exact partLt_holds hκ hrd hw4 hc hcd8 hB hpre hx
  | subP c' cs => exact partLt_holds hκ hrd hw4 hc hcd8 hB hpre hx

/-- **A merge's divisor is nonzero**, at a parting bit `b` neither the lowest nor the top one of its
window: `upper`, a power of `g`, squared `b + 1` times. -/
theorem divisor_ne_zero (hκ : κ ≤ 32) (hrd : rd = L.read) {c w cd : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w)
    (hcd8 : cd ≤ 8) (hB : BlockOkC C rd σ (leanPcsPathA c w)) {j : ℕ} {ws : List Walked}
    {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    (hc3 : 3 ≤ c) (hb0 : ppB (c - 3) ≠ 0) (htop : ppB (c - 3) + 1 ≠ qw) :
    σ (.n (ppMergeX (c - 3) w + ppB (c - 3))) ≠ 0 := by
  have h2 : ¬ c < 2 := by omega
  have h3 : ¬ c = 2 := by omega
  have hd : c - 3 < qw * w := by
    rw [qw_eq]
    omega
  unfold leanPcsPathA at hB
  rw [ite_eq_right h2, ite_eq_right h3] at hB
  obtain ⟨o, hT⟩ := ppMerge_ties hκ hrd hw4 hd hcd8 hB hpre
  have hP := (ppMerge_parts hB).2.2.2.2
  unfold ppPartT ppPartQ ppPartD ppPartArg at hP
  rw [ite_eq_right hb0] at hP
  simp only [blockOkC_append] at hP
  obtain ⟨⟨⟨hsel, -⟩, -⟩, -⟩ := hP
  rw [ite_eq_right htop] at hsel
  simp only [blockOkC_append] at hsel
  obtain ⟨⟨hsq0, hsq⟩, -⟩ := hsel
  have q0 : σ (.n (ppMergeX (c - 3) w)) = σ (.n (ppUpper (c - 3))) * σ (.n (ppUpper (c - 3))) :=
    hsq0.atom
        (a := .mul (.n (ppMergeX (c - 3) w)) (.n (ppUpper (c - 3)))
          (.n (ppUpper (c - 3)))) (by simp)
  have key : ∀ t ≤ ppB (c - 3), σ (.n (ppMergeX (c - 3) w + t)) ≠ 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.add_zero, q0, hT.upper]
      exact mul_ne_zero (gen_pow_ne_zero _) (gen_pow_ne_zero _)
    | succ t ih =>
      intro ht
      have qs : σ (.n (ppMergeX (c - 3) w + 1 + t)) =
          σ (.n (ppMergeX (c - 3) w + t)) * σ (.n (ppMergeX (c - 3) w + t)) :=
        hsq.atom (a := .mul (.n (ppMergeX (c - 3) w + 1 + t)) (.n (ppMergeX (c - 3) w + t))
          (.n (ppMergeX (c - 3) w + t))) (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)
      rw [show ppMergeX (c - 3) w + (t + 1) = ppMergeX (c - 3) w + 1 + t by omega, qs]
      exact mul_ne_zero (ih (by omega)) (ih (by omega))
  exact key _ (le_refl _)

/-- **`lean_pcs_path`'s family's residual holds** at a valuation at which its block holds, from what the
path starts from (`PathPre`), on a memory of at most `2^32` words below a cap of depth at most `8`.
-/
theorem pathFam_holds (L : MemoryImage κ) (hrd : rd = L.read) (hκ : κ ≤ 32)
    {c w cd : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w) (hcd8 : cd ≤ 8) {fn : Fn} (hbody : fn.body = leanPcsPathT c w)
    (hB : BlockOkC C rd σ (leanPcsPathA c w)) {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ}
    {row : List K}
    {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
        j ws folds q row wins
      fold)
    {x : CRes} (hx : pathFam c w fn x = true) : x.Holds σ := by
  unfold pathFam at hx
  rcases Bool.or_eq_true_iff.mp hx with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact pathWinFam_holds L hrd hκ hw4 hc hcd8 hbody hB hpre h
    · exact ownerFam_holds hκ hrd hw4 hc hB h
  · exact partFam_holds hκ hrd hw4 hc hcd8 hB hpre h

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_path
