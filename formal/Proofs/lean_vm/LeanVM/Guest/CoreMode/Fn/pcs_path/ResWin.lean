/-
  LeanVM.Guest.CoreMode.Fn.pcs_path.ResWin

  `pcs_path`'s own residual family holds (`pathWinFam`): a window read through a record's windows pointer is `g^e`,
  `e < 64`.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_path.FamDefs
public import LeanVM.Guest.B1.Pcs.PathTies
public import LeanVM.Guest.B1.Opening.QueriesFlatC
public import LeanVM.Guest.CoreMode.HeapCSig
import LeanVM.Guest.CoreMode.Fn.opening_queries.ResWin
import LeanVM.Guest.B1.Pcs.PathCommon
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.StmtsAppend

/-!
# A window through a record's windows pointer

`pathWinFam c w fn` names two top-level loads of the body, a pointer `p` read at `REC_WINS` through a record and a
word `v` read through `p` at an offset below `w`. Where the block's statements hold, both loads hold. From what
`pcs_path` starts from (`PathPre`) the record is the path's own, the record before, a walked path's since a word is
read through its windows pointer, or the owner's, an earlier walked path's by the merge's checks (`ppMerge_ties`). So
`p` points to a position's windows (`WinsRun`) and `v` is one of them, `g^e` with `e < 64`.

* `win_pow`: the word such a pair of loads reads.
* `pathWinFam_holds`: the family's residual holds.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_path

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Pcs LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs
open LeanVM.Guest.CoreMode.Own.opening_queries (veq winOf veq_eq lt_num_of)

public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader} {σ : Val} {C : CallRel}

/-- A load of `pcs_path`'s body is a load of its block. -/
theorem load_mem_block {c w : ℕ} {d p : V} {k : ℕ} (h : Stmt.atom (.load d p k) ∈ pcsPathT c w) :
    Stmt.atom (.load d p k) ∈ pcsPathA c w := by
  unfold pcsPathT at h
  rcases List.mem_append.mp h with h | h
  · exact h
  · simp at h

/-- **The word read below `w` through a record's windows pointer** is a window, `g^e` with `e < 64`: two loads of
`pcs_path`'s block, the pointer's at `REC_WINS` through the path's record, the record before or the owner's
(`winsPtr`), and the word's through it. -/
theorem win_pow (hκ : κ ≤ 32) (hrd : rd = L.read) {c w cd : ℕ} (hw4 : w ≤ 4) (hc : c < 3 + 6 * w)
    (hcd8 : cd ≤ 8) (hB : BlockOkC C rd σ (pcsPathA c w)) {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws folds q row wins
      fold)
    {v i : ℕ} {p : V} (hl : Stmt.atom (.load (.n v) p i) ∈ pcsPathA c w) (hi : i < w)
    (hp : winsPtr c (pcsPathT c w) p = true) : ∃ e < 64, σ (.n v) = gen ^ e := by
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
        exact ⟨_, pathWindow_lt_64 q i, hpre.winsRun.window hld hi⟩
      · -- the windows of the path before
        obtain rfl := veq_eq hr
        obtain ⟨k, hk, -, -, hprec⟩ := hpre.before hrd hptr hld default
        exact ⟨_, pathWindow_lt_64 _ i, (hprec.winsRun hptr).window hld hi⟩
      · -- the owner's windows
        obtain rfl := veq_eq hr
        have h2 : ¬ c < 2 := by omega
        have h3 : ¬ c = 2 := by omega
        have hd' : c - 3 < qw * w := by
          rw [qw_eq]
          omega
        unfold pcsPathA at hB
        rw [ite_eq_right h2, ite_eq_right h3] at hB
        obtain ⟨o, hT⟩ := ppMerge_ties hκ hrd hw4 hd' hcd8 hB hpre
        obtain ⟨po, -, hprecO, -, -⟩ := hT.orec
        exact ⟨_, pathWindow_lt_64 _ i, (hprecO.winsRun hptr).window hld hi⟩
    | _ => simp at hm
  | _ => simp at hm

/-- **`pathWinFam`'s residual holds** at a valuation at which `pcs_path`'s block holds, from what the path starts
from (`PathPre`), on a memory of at most `2^32` words below a cap of depth at most `8`. -/
theorem pathWinFam_holds (L : MemoryImage κ) (hrd : rd = L.read) (hκ : κ ≤ 32) {c w cd : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w) (hcd8 : cd ≤ 8) {fn : Fn} (hbody : fn.body = pcsPathT c w)
    (hB : BlockOkC C rd σ (pcsPathA c w)) {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ} {row : List K}
    {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws folds q row wins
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
          exact lt_num_of hσ (by omega) hn hw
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

end

end LeanVM.Guest.CoreMode.Own.pcs_path
