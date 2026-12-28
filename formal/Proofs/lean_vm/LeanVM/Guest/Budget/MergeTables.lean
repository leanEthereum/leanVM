/-
  LeanVM.Guest.Budget.MergeTables

  A merge's instructions, per opcode, and its words: constants, at the most claims.
-/

module

public import LeanVM.Guest.Budget.LeanPcsCount
public import LeanVM.Guest.B1.LeanPcs.MergePlaced

/-!
# A merge's counts

A statement's hash grows with its count of claims (`stmtHashB_mono`), and the merge's loop with its
count of hashes (`loopEval_le`): their bounds at `255` bound every count's. A valid tree of the shape
of a merge of `a` and `b` hashes, `a + b ≤ 255`, then executes at most `mergeC op` instructions of
`op`: the merge's frame, its loop and three statements' hashes, each at `255` (`merge_weight_le`);
its words (`LeanPcs.mergeStmtsB`) are at most `mergeW` (`merge_words_le`).
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget LeanVM.Guest.B1.LeanPcs
open LeanVM.Compiler.Complete (opIx)

@[expose] public section

/-! ## At the most claims -/

/-- The loop over a merge's `n` hashes. -/
def mergeLoopShp (n : ℕ) : Shp := .loop fn_idx% «merge_lean_pcs_statements_loop0» 0 n

/-- A statement's hash at `255` claims: the instructions of each opcode. -/
kernel_lit mergeHashT : List ℕ :=
  opcodes.map fun op ↦ stmtHashB false (kvCertFast op) (ωArmFast op) _root_.LeanPcs.maxClaimsPerStatement

/-- The merge's loop over `255` hashes: the instructions of each opcode. -/
kernel_lit mergeLoopT : List ℕ :=
  opcodes.map fun op ↦
    ((mergeLoopShp _root_.LeanPcs.maxClaimsPerStatement).eval false (kvCertFast op) (ωArmFast op)).getD 0

/-- A statement's hash at `255` claims: its words. -/
kernel_lit mergeHashW : ℕ := stmtHashB true wcertFast fsFast _root_.LeanPcs.maxClaimsPerStatement

/-- The merge's loop over `255` hashes has a bound at every opcode, `mergeLoopT`'s. -/
theorem mergeLoop_ok : opcodes.all (fun op ↦ evalIs
    ((mergeLoopShp _root_.LeanPcs.maxClaimsPerStatement).eval false (kvCertFast op) (ωArmFast op))
    (mergeLoopT.getD (opIx op) 0)) = true := by
  decide +kernel

/-! ## The constants -/

/-- A merge's instructions of each opcode, at `255` claims: its frame, its loop and three statements'
hashes. -/
kernel_lit mergeCT : List ℕ :=
  opcodes.map fun op ↦ ωArmFast op fn_idx% «merge_lean_pcs_statements» +
    mergeLoopT.getD (opIx op) 0 + 3 * mergeHashT.getD (opIx op) 0

/-- **A merge: `op`'s instructions**, at `255` claims. -/
noncomputable def mergeC (op : Opcode) : ℕ := mergeCT.getD (opIx op) 0

/-- **A merge: its words**, at `255` claims: its frame, its buffer, its loop's frames and three
statements' hashes. -/
kernel_lit mergeW : ℕ :=
  fsFast fn_idx% «merge_lean_pcs_statements» + 5 * _root_.LeanPcs.maxClaimsPerStatement +
    (_root_.LeanPcs.maxClaimsPerStatement * fsFast fn_idx% «merge_lean_pcs_statements_loop0» +
      fsFast (tailKey fn_idx% «merge_lean_pcs_statements_loop0»)) + 3 * mergeHashW

/-! ## The bounds -/

theorem mergeC_def (op : Opcode) : mergeC op = Deployed.ωArm Deployed.xmssArmC op fn_idx% «merge_lean_pcs_statements» +
    mergeLoopT.getD (opIx op) 0 + 3 * mergeHashT.getD (opIx op) 0 := by
  rw [mergeC, ← mergeCT_eq, getD_opcodes, ωArmFast_eq]

theorem mergeW_def : mergeW = Deployed.fs fn_idx% «merge_lean_pcs_statements» + 5 * _root_.LeanPcs.maxClaimsPerStatement +
    (_root_.LeanPcs.maxClaimsPerStatement * Deployed.fs fn_idx% «merge_lean_pcs_statements_loop0» +
      Deployed.fs (tailKey fn_idx% «merge_lean_pcs_statements_loop0»)) + 3 * mergeHashW := by
  rw [← mergeW_eq, fsFast_eq]

private theorem maxClaims_eq : _root_.LeanPcs.maxClaimsPerStatement = 255 := rfl

/-- **A statement's hash at `k` hashes, `1` to `255`: `op`'s instructions**, at most `mergeHashT`'s. -/
theorem stmtHashShp_eval (op : Opcode) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ _root_.LeanPcs.maxClaimsPerStatement) :
    ∃ v, (stmtHashShp k).eval false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) = some v ∧
      v ≤ mergeHashT.getD (opIx op) 0 := by
  refine ⟨_, stmtHashShp_eq (stmtHashAff_kv op) h1 (by rw [maxClaims_eq] at hk; omega), ?_⟩
  rw [← mergeHashT_eq, getD_opcodes, kvCertFast_eq, ωArmFast_eq]
  exact stmtHashB_mono hk

/-- **The merge's loop at `n` hashes, `1` to `255`: `op`'s instructions**, at most `mergeLoopT`'s. -/
theorem mergeLoopShp_eval (op : Opcode) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ _root_.LeanPcs.maxClaimsPerStatement) :
    ∃ v, (mergeLoopShp n).eval false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) = some v ∧
      v ≤ mergeLoopT.getD (opIx op) 0 := by
  have h := List.all_eq_true.mp mergeLoop_ok op (mem_opcodes op)
  rw [kvCertFast_eq, ωArmFast_eq] at h
  have h' := evalIs_iff.mp h
  rw [mergeLoopShp, Shp.eval, Option.map_eq_some_iff] at h'
  obtain ⟨x, hx, hxT⟩ := h'
  obtain ⟨v, hv, hvx⟩ := loopEval_le hx (by omega) hn
  refine ⟨_, by rw [mergeLoopShp, Shp.eval, hv]; rfl, ?_⟩
  rw [← hxT]
  exact Nat.add_le_add_right hvx _

/-- **A statement's hash at `k` hashes, `1` to `255`: its words**, at most `mergeHashW`. -/
theorem statementW_le {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ _root_.LeanPcs.maxClaimsPerStatement) :
    statementW stmtHashShp k ≤ mergeHashW := by
  rw [statementW, stmtHashShp_eq stmtHashAff_w h1 (by rw [maxClaims_eq] at hk; omega), Option.getD_some,
    ← mergeHashW_eq, wcertFast_eq, fsFast_eq]
  exact stmtHashB_mono hk

/-- **A merge's instructions of `op`**: a valid tree of the shape of a merge of `a` and `b` hashes,
`a + b ≤ 255`, executes at most `mergeC op`. -/
theorem merge_weight_le (op : Opcode) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ _root_.LeanPcs.maxClaimsPerStatement) {rd : Reader} {t : Tree} {args rets : List E}
    (hs : (mergeShp stmtHashShp a b).Holds coreProgram t) (hv : t.Valid coreProgram rd args rets)
    (hbf : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ mergeC op := by
  obtain ⟨vl, hvl, hl⟩ := mergeLoopShp_eval op (n := a + b) (by omega) hab
  obtain ⟨va, hva, hla⟩ := stmtHashShp_eval op ha (by omega)
  obtain ⟨vb, hvb, hlb⟩ := stmtHashShp_eval op hb (by omega)
  obtain ⟨vab, hvab, hlab⟩ := stmtHashShp_eval op (k := a + b) (by omega) hab
  have he : (mergeShp stmtHashShp a b).eval false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) =
      some (Deployed.ωArm Deployed.xmssArmC op fn_idx% «merge_lean_pcs_statements» + 0 + (vl + (va + (vb + (vab + 0))))) := by
    rw [mergeShp, Shp.eval, Shp.evalL, show Shp.loop fn_idx% «merge_lean_pcs_statements_loop0» 0 (a + b) =
      mergeLoopShp (a + b) from rfl, hvl, Shp.evalL, hva, Shp.evalL, hvb, Shp.evalL, hvab, Shp.evalL]
    rfl
  refine (Shp.weight_le (kv_checked op) _ he hs hv hbf).trans ?_
  rw [mergeC_def]
  omega

/-- **A merge's words**: at most `mergeW` for `a` and `b` hashes, `a + b ≤ 255`. -/
theorem merge_words_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ _root_.LeanPcs.maxClaimsPerStatement) :
    mergeStmtsB stmtHashShp a b ≤ mergeW := by
  have h1 := statementW_le ha (by omega)
  have h2 := statementW_le hb (by omega)
  have h3 := statementW_le (k := a + b) (by omega) hab
  have h4 : (a + b) * Deployed.fs fn_idx% «merge_lean_pcs_statements_loop0» ≤
      _root_.LeanPcs.maxClaimsPerStatement * Deployed.fs fn_idx% «merge_lean_pcs_statements_loop0» :=
    Nat.mul_le_mul_right _ hab
  rw [mergeW_def]
  unfold mergeStmtsB
  omega

end
end LeanVM.Guest.Count
