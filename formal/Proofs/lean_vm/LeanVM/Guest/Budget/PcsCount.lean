/-
  LeanVM.Guest.Budget.PcsCount

  A raw leanPCS statement's check's instructions, per opcode, and its shape's words: a constant a
  statement and a constant a claim, the largest over the sizes, from the kernel's evaluation of
  the shape at every size.
-/

module

public import LeanVM.Guest.Budget.PcsShape
public import LeanVM.Guest.Budget.PcsCap
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Count.StaticV
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.B1.Lmax
public import LeanVM.Guest.KernelLit
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# A raw leanPCS statement's counts

`pcsOpenT`, `pcsOpenW`: the bound of `openingShp n`, one claim of `2^n` words with its opening,
at each size from `PCS_MIN_VARIABLES`: the instructions of each opcode at the frames' weights
`B2C.ωArm B2C.xmssArmC op`, and the words at the frame sizes `B2C.fs`. `pcsBaseT`, `pcsBaseW`: the
same of a statement's check without its claims, and `pcsIterT` the weight of a frame of its loop.
The kernel computes them once (`kernel_lit`) and checks them against the shapes (`pcsOpen_ok`,
`pcsBase_ok`), through the certificates' lookups by index. `pcsStmtC`, `pcsClaimC`, `pcsStmtW` and
`pcsClaimW` are entries of such literals, so a bound that reads them unfolds them to numbers.

* `statement_eval`: the bound of `statementShp ns` is the statement's and each claim's.
* `statement_weight_le`: a valid tree of that shape executes at most `pcsStmtC op` instructions of
  `op` and `pcsClaimC op` per claim, the largest over the sizes.
* `statement_words_le`: its shape's words are at most `pcsStmtW` and `pcsClaimW` per claim.
* `pcs_within_cap`, `pcs_words_within_cap`: the most claims a node opens (`PCS_MAX_OPENINGS`), each
  a statement of its own, stay within the cap of each opcode's instructions and of the words that
  the deployed limits keep (`End.instrLog`, `End.wordsLog`).
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget LeanVM.Guest.B1.Pcs

@[expose] public section

/-! ## The certificates by index, for the kernel -/

/-- `kvCert`, by the function's core index. -/
noncomputable def kvCertFast (op : Opcode) (f : FnId) : Cert :=
  match wNameIdx f with
  | some j => kvCertJ op j
  | none => kvCert op f

theorem kvCertFast_eq : kvCertFast = kvCert := by
  funext op f
  unfold kvCertFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only; rw [kvCert_idx (wNameIdx_spec h)]

/-- `wcertOf`, by the function's core index. -/
noncomputable def wcertFast (f : FnId) : Cert :=
  match wNameIdx f with
  | some j => wcertJ j
  | none => wcertOf f

theorem wcertFast_eq : wcertFast = wcertOf := by
  funext f
  unfold wcertFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only; rw [wcertOf_of_idx (wNameIdx_spec h)]

/-! ## The tables -/

/-- The opcodes, in `B2C.opIdx`'s order. -/
def opcodes : List Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .keccak]

theorem mem_opcodes (op : Opcode) : op ∈ opcodes := by cases op <;> decide

/-- The sizes of a leanPCS claim, from `PCS_MIN_VARIABLES` to `PCS_MAX_VARIABLES`. -/
def pcsSizes : List ℕ := List.range' pcsMinVars (pcsMaxVars + 1 - pcsMinVars)

theorem mem_pcsSizes {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : n ∈ pcsSizes :=
  List.mem_range'_1.mpr ⟨h16, by change n < 16 + (32 + 1 - 16); omega⟩

/-- The bound of one claim with its opening at each size, `0` if a shape has none. -/
noncomputable def pcsRow (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) : List ℕ :=
  pcsSizes.map fun n ↦ ((openingShp n).eval α cert ω).getD 0

/-- The shape's bound is `v`. -/
def evalIs (o : Option ℕ) (v : ℕ) : Bool :=
  match o with
  | some x => Nat.beq x v
  | none => false

theorem evalIs_iff {o : Option ℕ} {v : ℕ} : evalIs o v = true ↔ o = some v := by
  cases o <;> simp [evalIs]

/-- Each size's entry of `row` is the bound of its shape. -/
noncomputable def pcsRowOk (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) (row : List ℕ) : Bool :=
  pcsSizes.all fun n ↦ evalIs ((openingShp n).eval α cert ω) (row.getD (n - pcsMinVars) 0)

/-- **One claim with its opening: the instructions of each opcode**, by opcode then by size. -/
kernel_lit pcsOpenT : List (List ℕ) :=
  opcodes.map fun op ↦ pcsRow false (kvCertFast op) (ωArmFast op)

/-- **One claim with its opening: the words**, by size. -/
kernel_lit pcsOpenW : List ℕ := pcsRow true wcertFast fsFast

/-- A statement's check without its claims: the instructions of each opcode. -/
kernel_lit pcsBaseT : List ℕ :=
  opcodes.map fun op ↦ ((statementShp []).eval false (kvCertFast op) (ωArmFast op)).getD 0

/-- A statement's check without its claims: the words. -/
kernel_lit pcsBaseW : ℕ := ((statementShp []).eval true wcertFast fsFast).getD 0

/-- A frame of the statement's loop over its claims: its weight at each opcode. -/
kernel_lit pcsIterT : List ℕ :=
  opcodes.map fun op ↦ ωArmFast op fn_idx% verify_lean_pcs_statement_loop0

/-- A frame of the statement's loop over its claims: its words. -/
kernel_lit pcsIterW : ℕ := fsFast fn_idx% verify_lean_pcs_statement_loop0

/-- Every size's shape has a bound, the table's. A shape has none when a leaf's certificate is
missing or one of its preconditions fails at the shape's exponents. Some of `level_residual`'s
certificates ask `0 < Q % RES_BATCH` of a level's queries `Q`: a query table with a level before the
final one whose count is a multiple of `RES_BATCH` at such an arm fails here. -/
theorem pcsOpen_ok : opcodes.all (fun op ↦
    pcsRowOk false (kvCertFast op) (ωArmFast op) (pcsOpenT.getD (B2C.opIdx op) [])) = true := by
  decide +kernel

theorem pcsOpenW_ok : pcsRowOk true wcertFast fsFast pcsOpenW = true := by decide +kernel

theorem pcsBase_ok : opcodes.all (fun op ↦
    evalIs ((statementShp []).eval false (kvCertFast op) (ωArmFast op))
      (pcsBaseT.getD (B2C.opIdx op) 0)) = true := by
  decide +kernel

theorem pcsBaseW_ok : evalIs ((statementShp []).eval true wcertFast fsFast) pcsBaseW = true := by
  decide +kernel

/-! ## The counts -/

/-- **One claim of `2^n` words with its opening: `op`'s instructions.** -/
noncomputable def pcsOpenC (op : Opcode) (n : ℕ) : ℕ :=
  (pcsOpenT.getD (B2C.opIdx op) []).getD (n - pcsMinVars) 0

/-- A claim with its opening, at most, over the sizes, with its frame of the statement's loop:
the instructions of each opcode. -/
kernel_lit pcsClaimT : List ℕ :=
  opcodes.map fun op ↦ pcsIterT.getD (B2C.opIdx op) 0 + B1.lmax (pcsOpenT.getD (B2C.opIdx op) [])

/-- **A claim with its opening, at most, over the sizes: `op`'s instructions**, with its frame of
the statement's loop. -/
noncomputable def pcsClaimC (op : Opcode) : ℕ := pcsClaimT.getD (B2C.opIdx op) 0

/-- **A statement's check without its claims: `op`'s instructions.** -/
noncomputable def pcsStmtC (op : Opcode) : ℕ := pcsBaseT.getD (B2C.opIdx op) 0

/-- **A claim with its opening, at most, over the sizes: its words**, with its frame of the
statement's loop. -/
kernel_lit pcsClaimW : ℕ := pcsIterW + B1.lmax pcsOpenW

/-- **A statement's check without its claims: its words.** -/
noncomputable def pcsStmtW : ℕ := pcsBaseW

theorem pcsClaimC_eq (op : Opcode) : pcsClaimC op =
    pcsIterT.getD (B2C.opIdx op) 0 + B1.lmax (pcsOpenT.getD (B2C.opIdx op) []) := by
  rw [pcsClaimC, ← pcsClaimT_eq]
  cases op <;>
    simp only [opcodes, B2C.opIdx, List.map_cons, List.getD_cons_zero, List.getD_cons_succ]

theorem openingShp_eval (op : Opcode) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    (openingShp n).eval false (kvCert op) (B2C.ωArm B2C.xmssArmC op) = some (pcsOpenC op n) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pcsOpen_ok op (mem_opcodes op)) n
    (mem_pcsSizes h16 h32)
  rw [kvCertFast_eq, ωArmFast_eq] at h
  exact evalIs_iff.mp h

theorem openingShp_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    (openingShp n).eval true wcertOf B2C.fs = some (pcsOpenW.getD (n - pcsMinVars) 0) := by
  have h := List.all_eq_true.mp pcsOpenW_ok n (mem_pcsSizes h16 h32)
  rw [wcertFast_eq, fsFast_eq] at h
  exact evalIs_iff.mp h

/-- A frame of the statement's loop weighs its entry of `pcsIterT`. -/
theorem pcsIterT_getD (op : Opcode) : pcsIterT.getD (B2C.opIdx op) 0 =
    B2C.ωArm B2C.xmssArmC op fn_idx% verify_lean_pcs_statement_loop0 := by
  rw [← ωArmFast_eq, ← pcsIterT_eq]
  cases op <;>
    simp only [opcodes, B2C.opIdx, List.map_cons, List.getD_cons_zero, List.getD_cons_succ]

theorem getD_le_lmax (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ B1.lmax l := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[i]? with _ | x
  · exact Nat.zero_le _
  · exact B1.le_lmax (List.mem_of_getElem? h)

/-! ## A statement -/

section Statement

variable {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ}

/-- The claims' loop: a frame of the loop and its claim's bound each, then what the loop's end
costs. -/
theorem claimsShp_eval {row : ℕ → ℕ} : ∀ {ns : List ℕ},
    (∀ n ∈ ns, (openingShp n).eval α cert ω = some (row n)) →
    (claimsShp ns).eval α cert ω =
      some ((ns.map fun n ↦ ω fn_idx% verify_lean_pcs_statement_loop0 + row n).sum +
        bif α then ω (tailKey fn_idx% verify_lean_pcs_statement_loop0) else 0)
  | [], _ => by simp [claimsShp, Shp.eval]
  | n :: ns, h => by
    have h1 := h n List.mem_cons_self
    have h2 := claimsShp_eval (ns := ns) fun m hm ↦ h m (List.mem_cons_of_mem _ hm)
    rw [claimsShp, Shp.eval, Shp.evalL, Shp.evalL, Shp.evalL, h1, h2]
    cases α <;> simp <;> omega

/-- **A statement's bound**: its check's without its claims, and a frame of the loop and its
bound for each claim. -/
theorem statement_eval {row : ℕ → ℕ} {v0 : ℕ} {ns : List ℕ}
    (h0 : (statementShp []).eval α cert ω = some v0)
    (h : ∀ n ∈ ns, (openingShp n).eval α cert ω = some (row n)) :
    (statementShp ns).eval α cert ω =
      some (v0 + (ns.map fun n ↦ ω fn_idx% verify_lean_pcs_statement_loop0 + row n).sum) := by
  rw [statementShp, Shp.eval, Shp.evalL, Shp.evalL, Shp.evalL] at h0 ⊢
  rw [claimsShp_eval (ns := []) (row := row) (by simp)] at h0
  rw [claimsShp_eval h]
  rcases hl : (Shp.leaf fn_idx% «pcs_statement» []).eval α cert ω with _ | c
  · rw [hl] at h0; simp at h0
  · rw [hl] at h0
    simp only [List.map_nil, List.sum_nil, Nat.zero_add, Option.map_some, Option.some.injEq] at h0
    simp only [Option.map_some, Option.some.injEq]
    omega

end Statement

theorem sum_le_mul {ns : List ℕ} {f : ℕ → ℕ} {M : ℕ} (h : ∀ n ∈ ns, f n ≤ M) :
    (ns.map f).sum ≤ M * ns.length := by
  have := List.sum_le_length_nsmul (ns.map f) M fun x hx ↦ by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    exact h n hn
  rwa [List.length_map, smul_eq_mul, Nat.mul_comm] at this

/-- **A raw statement's check's instructions of `op`**: a valid tree of the shape of a statement
whose claims have the sizes `ns` executes at most `pcsStmtC op` and `pcsClaimC op` per claim. -/
theorem statement_weight_le (op : Opcode) {ns : List ℕ} (hns : ∀ n ∈ ns, 16 ≤ n ∧ n ≤ 32)
    {rd : Reader} {t : Tree} {args rets : List E} (hs : (statementShp ns).Holds coreProgram t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (B2C.ωArm B2C.xmssArmC op) ≤ pcsStmtC op + pcsClaimC op * ns.length := by
  have h0 := evalIs_iff.mp (List.all_eq_true.mp pcsBase_ok op (mem_opcodes op))
  rw [kvCertFast_eq, ωArmFast_eq] at h0
  have he := statement_eval h0 fun n hn ↦ openingShp_eval op (hns n hn).1 (hns n hn).2
  refine (Shp.weight_le (kv_checked op) _ he hs hv hb).trans (Nat.add_le_add_left ?_ _)
  rw [pcsClaimC_eq]
  refine sum_le_mul fun n _ ↦ Nat.add_le_add ?_ (getD_le_lmax _ _)
  exact (pcsIterT_getD op).ge

/-- **A raw statement's check's words**: the bound of the shape of a statement whose claims have
the sizes `ns` is at most `pcsStmtW` and `pcsClaimW` per claim. -/
theorem statement_words_le {ns : List ℕ} (hns : ∀ n ∈ ns, 16 ≤ n ∧ n ≤ 32) :
    ∃ v, (statementShp ns).eval true wcertOf B2C.fs = some v ∧
      v ≤ pcsStmtW + pcsClaimW * ns.length := by
  have h0 := evalIs_iff.mp pcsBaseW_ok
  rw [wcertFast_eq, fsFast_eq] at h0
  refine ⟨_, statement_eval h0 fun n hn ↦ openingShp_words (hns n hn).1 (hns n hn).2,
    Nat.add_le_add_left ?_ _⟩
  rw [← pcsClaimW_eq]
  refine sum_le_mul fun n _ ↦ Nat.add_le_add ?_ (getD_le_lmax _ _)
  rw [← fsFast_eq, ← pcsIterW_eq]

/-! ## Within the caps -/

/-- **The most claims a node opens stay within each opcode's cap**, each a statement of its own:
one claim with its opening and a statement's check take at most a `PCS_MAX_OPENINGS`-th of it. -/
theorem pcs_within_cap (op : Opcode) :
    pcsMaxOpenings * (pcsStmtC op + pcsClaimC op) ≤ 2 ^ End.instrLog op := by
  cases op <;> decide

/-- **The most claims a node opens stay within the words' cap.** -/
theorem pcs_words_within_cap : pcsMaxOpenings * (pcsStmtW + pcsClaimW) ≤ 2 ^ End.wordsLog := by
  decide

end
end LeanVM.Guest.Count
