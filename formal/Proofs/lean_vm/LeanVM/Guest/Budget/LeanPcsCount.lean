/-
  LeanVM.Guest.Budget.LeanPcsCount

  A raw leanPCS statement's check's instructions, per opcode, and its words: a constant a statement
  and a constant a claim, the largest over the sizes.
-/

module

public import LeanVM.Guest.Budget.LeanPcsShape
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Count.StaticV
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.B1.Lmax
public import LeanVM.Guest.KernelLit
-- Private: `param%` inserts literals, so importers need not see the guest.
import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.LeanPcsClaim
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# A raw leanPCS statement's counts

The kernel evaluates the bound of `openingProofShp n` at every size (`kernel_lit`). A statement's hash
(`stmtHashShp k`) is affine in its count `k` of claims (`stmtHashShp_eq`, its leaves' certificates
checked by evaluation), so its bound grows with `k` and the most over the counts is the bound at the
largest. A valid tree of `statementShp ns` then executes at most `leanPcsStmtC op` instructions of
`op`, the bound at `LEAN_PCS_MAX_RAW_CLAIMS` claims, and `leanPcsClaimC op` per claim
(`statement_weight_le`), and its words are at most `leanPcsStmtW` and `leanPcsClaimW` per claim
(`statement_words_le`).
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Data LeanVM.Guest.Budget LeanVM.Guest.B1.LeanPcs

@[expose] public section

/-! ## The tables -/

/-- The opcodes, in `Compiler.Complete.opIx`'s order. -/
def opcodes : List Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .keccak]

/-- The sizes of a leanPCS claim, from `LEAN_PCS_MIN_VARIABLES` to `LEAN_PCS_MAX_VARIABLES`. -/
def leanPcsSizes : List ℕ := List.range' leanPcsMinVars (leanPcsMaxVars + 1 - leanPcsMinVars)

/-- The bound of one claim with its opening proof at each size, `none` if a shape has none. -/
noncomputable def leanPcsRow (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) : List (Option ℕ) :=
  leanPcsSizes.map fun n ↦ (openingProofShp n).eval α cert ω

/-- The shape's bound is `v`. -/
def evalIs (o : Option ℕ) (v : ℕ) : Bool :=
  match o with
  | some x => Nat.beq x v
  | none => false

theorem evalIs_iff {o : Option ℕ} {v : ℕ} : evalIs o v = true ↔ o = some v := by
  cases o <;> simp [evalIs]

/-- A size's entry of a table by size. -/
private theorem getD_sizes {β : Type} (f : ℕ → β) (d : β) {n : ℕ} (hmin : leanPcsMinVars ≤ n)
    (hmax : n ≤ leanPcsMaxVars) : (leanPcsSizes.map f).getD (n - leanPcsMinVars) d = f n := by
  have h : (List.range' leanPcsMinVars (leanPcsMaxVars + 1 - leanPcsMinVars))[n - leanPcsMinVars]? = some n := by
    rw [List.getElem?_eq_some_iff]
    refine ⟨by rw [List.length_range']; omega, ?_⟩
    rw [List.getElem_range']
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, leanPcsSizes, h]
  rfl

/-- An opcode's entry of a table by opcode. -/
theorem getD_opcodes {β : Type} (f : Opcode → β) (d : β) (op : Opcode) :
    (opcodes.map f).getD (LeanVM.Compiler.Complete.opIx op) d = f op := by
  cases op <;>
    simp only [opcodes, LeanVM.Compiler.Complete.opIx, List.map_cons, List.getD_cons_zero, List.getD_cons_succ]

private theorem opIdx_lt (op : Opcode) : LeanVM.Compiler.Complete.opIx op < 6 := by
  cases op <;> decide

/-- Every opcode is in the table's order. -/
theorem mem_opcodes (op : Opcode) : op ∈ opcodes := by
  cases op <;> simp [opcodes]

/-- `k o`, the bound of `o` evaluated first: the kernel computes `Nat.succ x` and gives the
recursor's step the literal `x`. -/
def seqBound {β : Type} (o : Option ℕ) (k : Option ℕ → β) : β :=
  Option.rec (motive := fun _ ↦ β) (k none)
    (fun x ↦ Nat.rec (motive := fun _ ↦ β) (k none) (fun v _ ↦ k (some v)) (Nat.succ x)) o

/-- `k l`, each entry of `l` evaluated first, by `seq`. `kernel_lit` evaluates a list's entries in
separate kernel calls, which share nothing: a list whose entries read the same shapes and
certificates is evaluated whole, as `seqAll seq l id`. -/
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
kernel_lit leanPcsOpenE : List (List (Option ℕ)) :=
  seqAll (seqAll seqBound) (opcodes.map fun op ↦ leanPcsRow false (kvCertFast op) (ωArmFast op)) id

/-- One claim with its opening proof: the bound of its shape's words, by size. -/
kernel_lit leanPcsOpenWE : List (Option ℕ) := seqAll seqBound (leanPcsRow true wcertFast fsFast) id

/-- **One claim with its opening proof: the instructions of each opcode**, by opcode then by
size. -/
kernel_lit leanPcsOpenT : List (List ℕ) := leanPcsOpenE.map fun row ↦ row.map (·.getD 0)

/-- **One claim with its opening proof: the words**, by size. -/
kernel_lit leanPcsOpenW : List ℕ := leanPcsOpenWE.map (·.getD 0)

/-- A frame of the statement's loop over its claims: its weight at each opcode. -/
kernel_lit leanPcsIterT : List ℕ :=
  opcodes.map fun op ↦ ωArmFast op fn_idx% verify_lean_pcs_statement_loop0

/-- A frame of the statement's loop over its claims: its words. -/
kernel_lit leanPcsIterW : ℕ := fsFast fn_idx% verify_lean_pcs_statement_loop0

/-- Every size's shape has a bound, the table's. Some of `level_residual`'s certificates ask
`0 < Q % RES_BATCH` of a level's queries `Q`: a query table with a level before the final one whose
count is a multiple of `RES_BATCH` at such an arm fails here. -/
theorem leanPcsOpen_ok : (List.range 6).all (fun k ↦ (List.range leanPcsSizes.length).all fun i ↦
    evalIs ((leanPcsOpenE.getD k []).getD i none) ((leanPcsOpenT.getD k []).getD i 0)) = true := by
  decide +kernel

theorem leanPcsOpenW_ok : (List.range leanPcsSizes.length).all (fun i ↦
    evalIs (leanPcsOpenWE.getD i none) (leanPcsOpenW.getD i 0)) = true := by
  decide +kernel

/-! ## A statement's hash, by its count -/

/-- `lean_pcs_statement`'s callees under the certificates `cert`, each affine in its argument from
its exponent at one claim on. -/
def stmtHashAff (cert : FnId → Cert) : Bool :=
  affAt (cert fn_idx% «lean_pcs_pack») (param% lean_pcs_pack "n_g") (statementHalf 1) &&
    affAt (cert fn_idx% «lean_pcs_shake») (param% lean_pcs_shake "pairs_g") (statementWhole 1 / 2)

/-- The callees are affine at every opcode and in words. -/
theorem stmtHashAff_ok : ((opcodes.all fun op ↦ stmtHashAff (kvCertFast op)) && stmtHashAff wcertFast) = true := by
  decide +kernel

/-- **The bound of a statement's hash at `k` claims**: `lean_pcs_statement`'s frame, its message's
`statementHalf k + 3` cells when counting words, and its callees' bounds, affine in their exponents. -/
def stmtHashB (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) (k : ℕ) : ℕ :=
  ω fn_idx% «lean_pcs_statement» + (bif α then statementHalf k + 3 else 0) +
    ((affOf (cert fn_idx% «lean_pcs_pack»)).1 + (affOf (cert fn_idx% «lean_pcs_pack»)).2 * statementHalf k +
      ((affOf (cert fn_idx% «lean_pcs_shake»)).1 +
        (affOf (cert fn_idx% «lean_pcs_shake»)).2 * (statementWhole k / 2) + 0))

/-- The callees are affine at the opcode `op`. -/
theorem stmtHashAff_kv (op : Opcode) : stmtHashAff (kvCert op) = true := by
  have h := stmtHashAff_ok
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rw [← kvCertFast_eq]
  exact h.1 op (mem_opcodes op)

/-- The callees are affine in words. -/
theorem stmtHashAff_w : stmtHashAff wcertOf = true := by
  have h := stmtHashAff_ok
  simp only [Bool.and_eq_true] at h
  rw [← wcertFast_eq]
  exact h.2

/-- **A statement's hash is affine in its count**, from one claim on. -/
theorem stmtHashShp_eq {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} (h : stmtHashAff cert = true)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 2 ^ 32) : (stmtHashShp k).eval α cert ω = some (stmtHashB α cert ω k) := by
  simp only [stmtHashAff, Bool.and_eq_true] at h
  have e1 : (Shp.leaf fn_idx% «lean_pcs_pack» [(param% lean_pcs_pack "n_g", statementHalf k)]).eval α cert ω =
      some ((affOf (cert fn_idx% «lean_pcs_pack»)).1 +
        (affOf (cert fn_idx% «lean_pcs_pack»)).2 * statementHalf k) := by
    rw [Shp.eval]; exact leafEval_affAt h.1 (by simp only [statementHalf]; omega) (by simp only [statementHalf]; omega)
  have e2 : (Shp.leaf fn_idx% «lean_pcs_shake» [(param% lean_pcs_shake "pairs_g", statementWhole k / 2)]).eval
      α cert ω = some ((affOf (cert fn_idx% «lean_pcs_shake»)).1 +
        (affOf (cert fn_idx% «lean_pcs_shake»)).2 * (statementWhole k / 2)) := by
    rw [Shp.eval]
    exact leafEval_affAt h.2 (by simp only [statementWhole]; omega) (by simp only [statementWhole]; omega)
  rw [stmtHashShp, Shp.eval, Shp.evalL, e1, Shp.evalL, e2, Shp.evalL]
  rfl

/-- **A statement's hash grows with its count.** -/
theorem stmtHashB_mono {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {k k' : ℕ} (h : k ≤ k') :
    stmtHashB α cert ω k ≤ stmtHashB α cert ω k' := by
  have h1 : statementHalf k ≤ statementHalf k' := by simp only [statementHalf]; omega
  have h2 : statementWhole k / 2 ≤ statementWhole k' / 2 := by simp only [statementWhole]; omega
  unfold stmtHashB
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _)
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _) _))
  cases α
  · exact le_rfl
  · exact Nat.add_le_add_right h1 3

/-- **A statement's check without its claims**, its hash that of `k` claims: its frame, its buffer
when counting words, the claims' loop's end and the hash. -/
def stmtBaseB (α : Bool) (cert : FnId → Cert) (ω : FnId → ℕ) (k : ℕ) : ℕ :=
  ω fn_idx% «verify_lean_pcs_statement» + (bif α then 5 * leanPcsMaxRaw else 0) +
    ((bif α then ω (tailKey fn_idx% verify_lean_pcs_statement_loop0) else 0) + (stmtHashB α cert ω k + 0))

theorem statementShp_nil_eq {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} (h : stmtHashAff cert = true)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 2 ^ 32) :
    (statementShpAt [] k).eval α cert ω = some (stmtBaseB α cert ω k) := by
  rw [statementShpAt, Shp.eval, Shp.evalL, claimsShp, Shp.eval, Shp.evalL, stmtHashShp_eq h h1 hk, Shp.evalL]
  rfl

/-- A statement's check without its claims at `LEAN_PCS_MAX_RAW_CLAIMS` claims: the instructions of
each opcode. -/
kernel_lit leanPcsBaseT : List ℕ :=
  opcodes.map fun op ↦ stmtBaseB false (kvCertFast op) (ωArmFast op) leanPcsMaxRaw

/-- A statement's check without its claims at `LEAN_PCS_MAX_RAW_CLAIMS` claims: the words. -/
kernel_lit leanPcsBaseW : ℕ := stmtBaseB true wcertFast fsFast leanPcsMaxRaw

/-! ## The counts -/

/-- **One claim of `2^n` words with its opening proof: `op`'s instructions.** -/
noncomputable def leanPcsOpenC (op : Opcode) (n : ℕ) : ℕ :=
  (leanPcsOpenT.getD (LeanVM.Compiler.Complete.opIx op) []).getD (n - leanPcsMinVars) 0

/-- A claim with its opening proof and its frame of the statement's loop, at most, over the sizes:
the instructions of each opcode. -/
kernel_lit leanPcsClaimT : List ℕ :=
  opcodes.map fun op ↦ leanPcsIterT.getD (LeanVM.Compiler.Complete.opIx op) 0 +
    B1.lmax (leanPcsOpenT.getD (LeanVM.Compiler.Complete.opIx op) [])

/-- **A claim with its opening proof, at most, over the sizes: `op`'s instructions**, with its frame
of the statement's loop. -/
noncomputable def leanPcsClaimC (op : Opcode) : ℕ := leanPcsClaimT.getD (LeanVM.Compiler.Complete.opIx op) 0

/-- **A statement's check without its claims: `op`'s instructions.** -/
noncomputable def leanPcsStmtC (op : Opcode) : ℕ := leanPcsBaseT.getD (LeanVM.Compiler.Complete.opIx op) 0

/-- **A claim with its opening proof, at most, over the sizes: its words**, with its frame of the
statement's loop. -/
kernel_lit leanPcsClaimW : ℕ := leanPcsIterW + B1.lmax leanPcsOpenW

/-- **A statement's check without its claims: its words.** -/
noncomputable def leanPcsStmtW : ℕ := leanPcsBaseW

theorem leanPcsClaimC_eq (op : Opcode) : leanPcsClaimC op =
    leanPcsIterT.getD (LeanVM.Compiler.Complete.opIx op) 0 +
      B1.lmax (leanPcsOpenT.getD (LeanVM.Compiler.Complete.opIx op) []) := by
  rw [leanPcsClaimC, ← leanPcsClaimT_eq, getD_opcodes]

theorem openingProofShp_eval (op : Opcode) {n : ℕ} (hmin : leanPcsMinVars ≤ n) (hmax : n ≤ leanPcsMaxVars) :
    (openingProofShp n).eval false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) = some (leanPcsOpenC op n) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp leanPcsOpen_ok (LeanVM.Compiler.Complete.opIx op)
    (List.mem_range.mpr (opIdx_lt op))) (n - leanPcsMinVars)
    (List.mem_range.mpr (by rw [leanPcsSizes, List.length_range']; omega))
  rw [← leanPcsOpenE_eq, seqAll_eq (seqAll_eq seqBound_eq), id_eq, getD_opcodes, leanPcsRow,
    getD_sizes _ _ hmin hmax, kvCertFast_eq, ωArmFast_eq] at h
  exact evalIs_iff.mp h

theorem openingProofShp_words {n : ℕ} (hmin : leanPcsMinVars ≤ n) (hmax : n ≤ leanPcsMaxVars) :
    (openingProofShp n).eval true wcertOf Deployed.fs = some (leanPcsOpenW.getD (n - leanPcsMinVars) 0) := by
  have h := List.all_eq_true.mp leanPcsOpenW_ok (n - leanPcsMinVars)
    (List.mem_range.mpr (by rw [leanPcsSizes, List.length_range']; omega))
  rw [← leanPcsOpenWE_eq, seqAll_eq seqBound_eq, id_eq, leanPcsRow, getD_sizes _ _ hmin hmax, wcertFast_eq,
    fsFast_eq] at h
  exact evalIs_iff.mp h

/-- **A statement's check without its claims has a bound**, at most the table's, at every count. -/
theorem statementShp_nil_eval (op : Opcode) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ leanPcsMaxRaw) :
    ∃ v, (statementShpAt [] k).eval false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) = some v ∧
      v ≤ leanPcsStmtC op := by
  refine ⟨_, statementShp_nil_eq (stmtHashAff_kv op) h1 (by simp only [leanPcsMaxRaw] at hk; omega), ?_⟩
  rw [leanPcsStmtC, ← leanPcsBaseT_eq, getD_opcodes, kvCertFast_eq, ωArmFast_eq]
  unfold stmtBaseB
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (stmtHashB_mono hk) _) _) _

theorem statementShp_nil_words {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ leanPcsMaxRaw) :
    ∃ v, (statementShpAt [] k).eval true wcertOf Deployed.fs = some v ∧ v ≤ leanPcsStmtW := by
  refine ⟨_, statementShp_nil_eq stmtHashAff_w h1 (by simp only [leanPcsMaxRaw] at hk; omega), ?_⟩
  rw [leanPcsStmtW, ← leanPcsBaseW_eq, wcertFast_eq, fsFast_eq]
  unfold stmtBaseB
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (stmtHashB_mono hk) _) _) _

/-- A frame of the statement's loop weighs its entry of `leanPcsIterT`. -/
theorem leanPcsIterT_getD (op : Opcode) : leanPcsIterT.getD (LeanVM.Compiler.Complete.opIx op) 0 =
    Deployed.ωArm Deployed.xmssArmC op fn_idx% verify_lean_pcs_statement_loop0 := by
  rw [← ωArmFast_eq, ← leanPcsIterT_eq, getD_opcodes]

/-! ## A statement -/

section Statement

variable {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ}

/-- The claims' loop: a frame of the loop and its claim's bound each, then what the loop's end
costs. -/
theorem claimsShp_eval {row : ℕ → ℕ} : ∀ {ns : List ℕ},
    (∀ n ∈ ns, (openingProofShp n).eval α cert ω = some (row n)) →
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
theorem statement_eval {row : ℕ → ℕ} {v0 k : ℕ} {ns : List ℕ}
    (h0 : (statementShpAt [] k).eval α cert ω = some v0)
    (h : ∀ n ∈ ns, (openingProofShp n).eval α cert ω = some (row n)) :
    (statementShpAt ns k).eval α cert ω =
      some (v0 + (ns.map fun n ↦ ω fn_idx% verify_lean_pcs_statement_loop0 + row n).sum) := by
  rw [statementShpAt, Shp.eval, Shp.evalL, Shp.evalL, Shp.evalL] at h0 ⊢
  rw [claimsShp_eval (ns := []) (row := row) (by simp)] at h0
  rw [claimsShp_eval h]
  rcases hl : (stmtHashShp k).eval α cert ω with _ | c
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
whose claims have the sizes `ns` executes at most `leanPcsStmtC op` and `leanPcsClaimC op` per
claim. -/
theorem statement_weight_le (op : Opcode) {ns : List ℕ} (h1 : 1 ≤ ns.length)
    (hraw : ns.length ≤ leanPcsMaxRaw)
    (hns : ∀ n ∈ ns, leanPcsMinVars ≤ n ∧ n ≤ leanPcsMaxVars) {rd : Reader} {t : Tree}
    {args rets : List E} (hs : (statementShp ns).Holds coreProgram t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ leanPcsStmtC op + leanPcsClaimC op * ns.length := by
  obtain ⟨v0, hv0, hle⟩ := statementShp_nil_eval op h1 hraw
  have he := statement_eval hv0 fun n hn ↦ openingProofShp_eval op (hns n hn).1 (hns n hn).2
  refine (Shp.weight_le (kv_checked op) _ he hs hv hb).trans (Nat.add_le_add hle ?_)
  rw [leanPcsClaimC_eq]
  refine sum_le_mul fun n _ ↦ Nat.add_le_add ?_ (B1.getD_le_lmax _ _)
  exact (leanPcsIterT_getD op).ge

/-- **A raw statement's check's words**: the bound of the shape of a statement whose claims have
the sizes `ns` is at most `leanPcsStmtW` and `leanPcsClaimW` per claim. -/
theorem statement_words_le {ns : List ℕ} (h1 : 1 ≤ ns.length) (hraw : ns.length ≤ leanPcsMaxRaw)
    (hns : ∀ n ∈ ns, leanPcsMinVars ≤ n ∧ n ≤ leanPcsMaxVars) :
    ∃ v, (statementShp ns).eval true wcertOf Deployed.fs = some v ∧
      v ≤ leanPcsStmtW + leanPcsClaimW * ns.length := by
  obtain ⟨v0, hv0, hle⟩ := statementShp_nil_words h1 hraw
  refine ⟨_, statement_eval hv0 fun n hn ↦ openingProofShp_words (hns n hn).1 (hns n hn).2,
    Nat.add_le_add hle ?_⟩
  rw [← leanPcsClaimW_eq]
  refine sum_le_mul fun n _ ↦ Nat.add_le_add ?_ (B1.getD_le_lmax _ _)
  rw [← fsFast_eq, ← leanPcsIterW_eq]

end
end LeanVM.Guest.Count
