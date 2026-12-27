/-
  LeanVM.Guest.Budget.PcsCount

  A raw leanPCS statement's check's instructions, per opcode, and its shape's words: a constant a
  statement and a constant a claim, the largest over the sizes, from the kernel's evaluation of
  the shape at every size.
-/

module

public import LeanVM.Guest.Budget.PcsShape
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Count.StaticV
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.B1.Lmax
public import LeanVM.Guest.KernelLit
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# A raw leanPCS statement's counts

`pcsOpenT`, `pcsOpenW`: the bound of `openingShp n`, one claim of `2^n` words with its opening
proof, at each size from `PCS_MIN_VARIABLES`: the instructions of each opcode at the frames' weights
`Deployed.ωArm Deployed.xmssArmC op`, and the words at the frame sizes `Deployed.fs`. `pcsBaseT`, `pcsBaseW`: the
same of a statement's check without its claims, and `pcsIterT` the weight of a frame of its loop.
The kernel evaluates the shapes once (`kernel_lit`: `pcsOpenE`, `pcsOpenWE`, `pcsBaseE`,
`pcsBaseWE`), through the certificates' lookups by index, a table by size in one evaluation
(`seqAll`), and every shape has a bound (`pcsOpen_ok`, `pcsBase_ok`). `pcsStmtC`, `pcsClaimC`, `pcsStmtW` and
`pcsClaimW` are entries of such literals, so a bound that reads them unfolds them to numbers.

* `statement_eval`: the bound of `statementShp ns` is the statement's and each claim's.
* `statement_weight_le`: a valid tree of that shape executes at most `pcsStmtC op` instructions of
  `op` and `pcsClaimC op` per claim, the largest over the sizes.
* `statement_words_le`: its shape's words are at most `pcsStmtW` and `pcsClaimW` per claim.
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget LeanVM.Guest.B1.Pcs

@[expose] public section

/-! ## The tables -/

/-- The opcodes, in `Compiler.Complete.opIx`'s order. -/
def opcodes : List Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .keccak]

/-- The sizes of a leanPCS claim, from `PCS_MIN_VARIABLES` to `PCS_MAX_VARIABLES`. -/
def pcsSizes : List ℕ := List.range' pcsMinVars (pcsMaxVars + 1 - pcsMinVars)

/-- The bound of one claim with its opening proof at each size, `none` if a shape has none. -/
noncomputable def pcsRow (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) : List (Option ℕ) :=
  pcsSizes.map fun n ↦ (openingShp n).eval α cert ω

/-- The shape's bound is `v`. -/
def evalIs (o : Option ℕ) (v : ℕ) : Bool :=
  match o with
  | some x => Nat.beq x v
  | none => false

private theorem evalIs_iff {o : Option ℕ} {v : ℕ} : evalIs o v = true ↔ o = some v := by
  cases o <;> simp [evalIs]

/-- A size's entry of a table by size. -/
private theorem getD_sizes {β : Type} (f : ℕ → β) (d : β) {n : ℕ} (hmin : pcsMinVars ≤ n)
    (hmax : n ≤ pcsMaxVars) : (pcsSizes.map f).getD (n - pcsMinVars) d = f n := by
  have h : (List.range' pcsMinVars (pcsMaxVars + 1 - pcsMinVars))[n - pcsMinVars]? = some n := by
    rw [List.getElem?_eq_some_iff]
    refine ⟨by rw [List.length_range']; omega, ?_⟩
    rw [List.getElem_range']
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, pcsSizes, h]
  rfl

/-- An opcode's entry of a table by opcode. -/
private theorem getD_opcodes {β : Type} (f : Opcode → β) (d : β) (op : Opcode) :
    (opcodes.map f).getD (LeanVM.Compiler.Complete.opIx op) d = f op := by
  cases op <;>
    simp only [opcodes, LeanVM.Compiler.Complete.opIx, List.map_cons, List.getD_cons_zero, List.getD_cons_succ]

private theorem opIdx_lt (op : Opcode) : LeanVM.Compiler.Complete.opIx op < 6 := by
  cases op <;> decide

/-- `k o`, the bound of `o` evaluated first: the kernel computes `Nat.succ x` and gives the
recursor's step the literal `x`. -/
def seqBound {β : Type} (o : Option ℕ) (k : Option ℕ → β) : β :=
  Option.rec (motive := fun _ ↦ β) (k none)
    (fun x ↦ Nat.rec (motive := fun _ ↦ β) (k none) (fun v _ ↦ k (some v)) (Nat.succ x)) o

/-- `k l`, each entry of `l` evaluated first, by `seq`. `kernel_lit` evaluates the entries of a
list one by one, and the kernel shares nothing between two evaluations: a list whose entries read
the same shapes and certificates is evaluated whole, as `seqAll seq l id`. -/
def seqAll {α β : Type} (seq : α → (α → β) → β) : List α → (List α → β) → β
  | [], k => k []
  | a :: as, k => seq a fun a ↦ seqAll seq as fun as ↦ k (a :: as)

private theorem seqBound_eq {β : Type} (o : Option ℕ) (k : Option ℕ → β) : seqBound o k = k o := by
  cases o <;> rfl

private theorem seqAll_eq {α β : Type} {seq : α → (α → β) → β} (h : ∀ a k, seq a k = k a) :
    ∀ (l : List α) (k : List α → β), seqAll seq l k = k l
  | [], _ => rfl
  | a :: as, k => by rw [seqAll, h, seqAll_eq h as]

/-- One claim with its opening proof: the bound of its shape, by opcode then by size. -/
kernel_lit pcsOpenE : List (List (Option ℕ)) :=
  seqAll (seqAll seqBound) (opcodes.map fun op ↦ pcsRow false (kvCertFast op) (ωArmFast op)) id

/-- One claim with its opening proof: the bound of its shape's words, by size. -/
kernel_lit pcsOpenWE : List (Option ℕ) := seqAll seqBound (pcsRow true wcertFast fsFast) id

/-- A statement's check without its claims: the bound of its shape, by opcode. -/
kernel_lit pcsBaseE : List (Option ℕ) :=
  opcodes.map fun op ↦ (statementShp []).eval false (kvCertFast op) (ωArmFast op)

/-- A statement's check without its claims: the bound of its shape's words. -/
kernel_lit pcsBaseWE : Option ℕ := (statementShp []).eval true wcertFast fsFast

/-- **One claim with its opening proof: the instructions of each opcode**, by opcode then by
size. -/
kernel_lit pcsOpenT : List (List ℕ) := pcsOpenE.map fun row ↦ row.map (·.getD 0)

/-- **One claim with its opening proof: the words**, by size. -/
kernel_lit pcsOpenW : List ℕ := pcsOpenWE.map (·.getD 0)

/-- A statement's check without its claims: the instructions of each opcode. -/
kernel_lit pcsBaseT : List ℕ := pcsBaseE.map (·.getD 0)

/-- A statement's check without its claims: the words. -/
kernel_lit pcsBaseW : ℕ := pcsBaseWE.getD 0

/-- A frame of the statement's loop over its claims: its weight at each opcode. -/
kernel_lit pcsIterT : List ℕ :=
  opcodes.map fun op ↦ ωArmFast op fn_idx% verify_lean_pcs_statement_loop0

/-- A frame of the statement's loop over its claims: its words. -/
kernel_lit pcsIterW : ℕ := fsFast fn_idx% verify_lean_pcs_statement_loop0

/-- Every size's shape has a bound, the table's. A shape has none when a leaf's certificate is
missing or one of its preconditions fails at the shape's exponents. Some of `level_residual`'s
certificates ask `0 < Q % RES_BATCH` of a level's queries `Q`: a query table with a level before the
final one whose count is a multiple of `RES_BATCH` at such an arm fails here. -/
theorem pcsOpen_ok : (List.range 6).all (fun k ↦ (List.range pcsSizes.length).all fun i ↦
    evalIs ((pcsOpenE.getD k []).getD i none) ((pcsOpenT.getD k []).getD i 0)) = true := by
  decide +kernel

theorem pcsOpenW_ok : (List.range pcsSizes.length).all (fun i ↦
    evalIs (pcsOpenWE.getD i none) (pcsOpenW.getD i 0)) = true := by
  decide +kernel

theorem pcsBase_ok : (List.range 6).all (fun k ↦
    evalIs (pcsBaseE.getD k none) (pcsBaseT.getD k 0)) = true := by
  decide +kernel

theorem pcsBaseW_ok : evalIs pcsBaseWE pcsBaseW = true := by decide +kernel

/-! ## The counts -/

/-- **One claim of `2^n` words with its opening proof: `op`'s instructions.** -/
noncomputable def pcsOpenC (op : Opcode) (n : ℕ) : ℕ :=
  (pcsOpenT.getD (LeanVM.Compiler.Complete.opIx op) []).getD (n - pcsMinVars) 0

/-- A claim with its opening proof, at most, over the sizes, with its frame of the statement's loop:
the instructions of each opcode. -/
kernel_lit pcsClaimT : List ℕ :=
  opcodes.map fun op ↦ pcsIterT.getD (LeanVM.Compiler.Complete.opIx op) 0 +
    B1.lmax (pcsOpenT.getD (LeanVM.Compiler.Complete.opIx op) [])

/-- **A claim with its opening proof, at most, over the sizes: `op`'s instructions**, with its frame
of the statement's loop. -/
noncomputable def pcsClaimC (op : Opcode) : ℕ := pcsClaimT.getD (LeanVM.Compiler.Complete.opIx op) 0

/-- **A statement's check without its claims: `op`'s instructions.** -/
noncomputable def pcsStmtC (op : Opcode) : ℕ := pcsBaseT.getD (LeanVM.Compiler.Complete.opIx op) 0

/-- **A claim with its opening proof, at most, over the sizes: its words**, with its frame of the
statement's loop. -/
kernel_lit pcsClaimW : ℕ := pcsIterW + B1.lmax pcsOpenW

/-- **A statement's check without its claims: its words.** -/
noncomputable def pcsStmtW : ℕ := pcsBaseW

theorem pcsClaimC_eq (op : Opcode) : pcsClaimC op =
    pcsIterT.getD (LeanVM.Compiler.Complete.opIx op) 0 +
      B1.lmax (pcsOpenT.getD (LeanVM.Compiler.Complete.opIx op) []) := by
  rw [pcsClaimC, ← pcsClaimT_eq, getD_opcodes]

theorem openingShp_eval (op : Opcode) {n : ℕ} (hmin : pcsMinVars ≤ n) (hmax : n ≤ pcsMaxVars) :
    (openingShp n).eval false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) = some (pcsOpenC op n) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pcsOpen_ok (LeanVM.Compiler.Complete.opIx op)
    (List.mem_range.mpr (opIdx_lt op))) (n - pcsMinVars)
    (List.mem_range.mpr (by rw [pcsSizes, List.length_range']; omega))
  rw [← pcsOpenE_eq, seqAll_eq (seqAll_eq seqBound_eq), id_eq, getD_opcodes, pcsRow,
    getD_sizes _ _ hmin hmax, kvCertFast_eq, ωArmFast_eq] at h
  exact evalIs_iff.mp h

theorem openingShp_words {n : ℕ} (hmin : pcsMinVars ≤ n) (hmax : n ≤ pcsMaxVars) :
    (openingShp n).eval true wcertOf Deployed.fs = some (pcsOpenW.getD (n - pcsMinVars) 0) := by
  have h := List.all_eq_true.mp pcsOpenW_ok (n - pcsMinVars)
    (List.mem_range.mpr (by rw [pcsSizes, List.length_range']; omega))
  rw [← pcsOpenWE_eq, seqAll_eq seqBound_eq, id_eq, pcsRow, getD_sizes _ _ hmin hmax, wcertFast_eq,
    fsFast_eq] at h
  exact evalIs_iff.mp h

/-- A statement's check without its claims has its bound, the table's. -/
theorem statementShp_nil_eval (op : Opcode) :
    (statementShp []).eval false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) =
      some (pcsBaseT.getD (LeanVM.Compiler.Complete.opIx op) 0) := by
  have h := List.all_eq_true.mp pcsBase_ok (LeanVM.Compiler.Complete.opIx op) (List.mem_range.mpr (opIdx_lt op))
  rw [← pcsBaseE_eq, getD_opcodes, kvCertFast_eq, ωArmFast_eq] at h
  exact evalIs_iff.mp h

theorem statementShp_nil_words :
    (statementShp []).eval true wcertOf Deployed.fs = some pcsBaseW := by
  have h := pcsBaseW_ok
  rw [← pcsBaseWE_eq, wcertFast_eq, fsFast_eq] at h
  exact evalIs_iff.mp h

/-- A frame of the statement's loop weighs its entry of `pcsIterT`. -/
theorem pcsIterT_getD (op : Opcode) : pcsIterT.getD (LeanVM.Compiler.Complete.opIx op) 0 =
    Deployed.ωArm Deployed.xmssArmC op fn_idx% verify_lean_pcs_statement_loop0 := by
  rw [← ωArmFast_eq, ← pcsIterT_eq, getD_opcodes]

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

private theorem sum_le_mul {ns : List ℕ} {f : ℕ → ℕ} {M : ℕ} (h : ∀ n ∈ ns, f n ≤ M) :
    (ns.map f).sum ≤ M * ns.length := by
  have := List.sum_le_length_nsmul (ns.map f) M fun x hx ↦ by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    exact h n hn
  rwa [List.length_map, smul_eq_mul, Nat.mul_comm] at this

/-- **A raw statement's check's instructions of `op`**: a valid tree of the shape of a statement
whose claims have the sizes `ns` executes at most `pcsStmtC op` and `pcsClaimC op` per claim. -/
theorem statement_weight_le (op : Opcode) {ns : List ℕ}
    (hns : ∀ n ∈ ns, pcsMinVars ≤ n ∧ n ≤ pcsMaxVars) {rd : Reader} {t : Tree}
    {args rets : List E} (hs : (statementShp ns).Holds coreProgram t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ pcsStmtC op + pcsClaimC op * ns.length := by
  have he := statement_eval (statementShp_nil_eval op) fun n hn ↦
    openingShp_eval op (hns n hn).1 (hns n hn).2
  refine (Shp.weight_le (kv_checked op) _ he hs hv hb).trans (Nat.add_le_add_left ?_ _)
  rw [pcsClaimC_eq]
  refine sum_le_mul fun n _ ↦ Nat.add_le_add ?_ (B1.getD_le_lmax _ _)
  exact (pcsIterT_getD op).ge

/-- **A raw statement's check's words**: the bound of the shape of a statement whose claims have
the sizes `ns` is at most `pcsStmtW` and `pcsClaimW` per claim. -/
theorem statement_words_le {ns : List ℕ} (hns : ∀ n ∈ ns, pcsMinVars ≤ n ∧ n ≤ pcsMaxVars) :
    ∃ v, (statementShp ns).eval true wcertOf Deployed.fs = some v ∧
      v ≤ pcsStmtW + pcsClaimW * ns.length := by
  refine ⟨_, statement_eval statementShp_nil_words fun n hn ↦
      openingShp_words (hns n hn).1 (hns n hn).2,
    Nat.add_le_add_left ?_ _⟩
  rw [← pcsClaimW_eq]
  refine sum_le_mul fun n _ ↦ Nat.add_le_add ?_ (B1.getD_le_lmax _ _)
  rw [← fsFast_eq, ← pcsIterW_eq]

end
end LeanVM.Guest.Count
