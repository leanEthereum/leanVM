/-
  LeanVM.Guest.B1.Digest.Interface

  The interface of B1's digest functions (the statement's digest, the claim lists' split): what
  each computes, and the statements that its core IR computes it. The claim lists' own are in
  `Digest/ClaimSpecs.lean`.
-/

module

public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Value.KeccakLayout
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings

/-!
# The digests: meanings

For each function of the guest (`guests/lean_ethereum.py`, G
below) its meaning `Meaning…` on its argument and return words, and two
statements on its core IR relation (`coreProgram.Rel`): `…_sound_Spec`, the relation gives the
meaning, and `…_complete_Spec`, the meaning (with what memory an honest run holds) gives the
relation. A `…_Spec` is a definition (a `Prop`); its proof is the theorem `…_holds` of the
family's modules.

| function | meaning |
| --- | --- |
| `statement_digest` | Keccak-256 of the eight header cells and the 24 deferred cells, two limbs each (`statementDigest`) |
| `list_split` | `n = 136 · bigs + 17 · groups + rest`, `bigs < 2^20`, `groups < 8`, `rest < 17` |

**Cells and bytes.** A cell holds sixteen bytes, its two limbs (`Value.Keccak.cellsBytes`, the
cell's `E.toBytes`). A digest's two cells are `digestHalves` (`digestCells`).

**The memory.** A range check (`assert log x < log b`) is an exact relation on the memory read
(`RangeChecked`); on a memory image of `2^κ` words, `16 ≤ κ ≤ 32` (`MemOk`, as every valid
execution's is), it says `x = g^e` with `e` below the bound's log (`BelowLog`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Shared vocabulary -/

/-- The memory is a memory image of `2^κ` words, `1 ≤ κ ≤ 32`, as every valid execution's is. -/
def MemOk (rd : K → Option E) : Prop := ∃ κ, 1 ≤ κ ∧ κ ≤ 32 ∧ ∃ L : MemoryImage κ, rd = L.read

/-- The memory holds a word at each of the first `n` addresses `g^i`: a range check below `n` has
its witnesses. -/
def MemFilled (rd : K → Option E) (n : ℕ) : Prop := ∀ i < n, (rd (addressOfIndex i)).isSome

/-- `x = g^e` with `e` below the log of the bound `b`, as a range check against `b · g⁻¹`
establishes on a memory image of at most `2^32` words: `b = g^(e + e' + 1)`, `e, e' < 2^32`. -/
def BelowLog (b : E) (e : ℕ) : Prop := e < 2 ^ 32 ∧ ∃ e' < 2 ^ 32, b = gen ^ (e + e' + 1)

/-- `g⁻¹`, the word a runtime range bound is multiplied by (`assert log x < log b`). -/
abbrev ginvW : E := word 9223372036854775821 0

/-! ## `statement_digest` -/

/-- `DEFER_STMT_CELLS`: the cells of a statement's deferred claim, `BYTECODE_VARS = 23`
coordinates and the value. -/
abbrev deferStmtCells : ℕ := 24

/-- The bytes `statement_digest` hashes: the header cells (the IV, the two claim lists' digests,
the DA digest), then the deferred cells, two limbs each. -/
def stmtBytes (hdr defer : List E) : List UInt8 := cellsBytes hdr ++ defer.flatMap E.toBytes

/-- **`statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, da_0, da_1, defer)`**: the 24
deferred cells at `defer`; the function returns the two words of `HashR` of the header cells and
the deferred cells, on a table's reader the two cells of their Keccak-256 digest
(`StatementDigestOut`, `MeaningStatementDigest.sound`). -/
def MeaningStatementDigest (rd : Reader) : List E → List E → Prop
  | [s0, s1, x0, x1, y0, y1, a0, a1, dp], [d0, d1] => ∃ cells : List E,
      cells.length = deferStmtCells ∧ ReadsAt rd dp cells ∧
      HashR rd ([s0, s1, x0, x1, y0, y1, a0, a1] ++ cells) [d0, d1]
  | _, _ => False

/-- The digest `statement_digest` returns: the two cells of the Keccak-256 digest of the header
cells and the 24 deferred cells at `defer`. -/
def StatementDigestOut (rd : Reader) : List E → List E → Prop
  | [s0, s1, x0, x1, y0, y1, a0, a1, dp], rets => ∃ cells : List E,
      cells.length = deferStmtCells ∧ ReadsAt rd dp cells ∧
      rets = digestCells (keccak256 (stmtBytes [s0, s1, x0, x1, y0, y1, a0, a1] cells))
  | _, _ => False

/-- `statement_digest`'s core IR gives its meaning. -/
def statement_digest_sound_Spec : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd fn_idx% «statement_digest» args rets → MeaningStatementDigest rd args rets

/-- `statement_digest`'s meaning gives its core IR. -/
def statement_digest_complete_Spec : Prop :=
  ∀ (rd : Reader) (args rets : List E),
    MeaningStatementDigest rd args rets → coreProgram.Rel rd fn_idx% «statement_digest» args rets

/-! ## `list_split` -/

/-- `CLAIM_GROUP`: claims hashed a loop frame of a list's rest. -/
abbrev claimGroup : ℕ := guest_const% CLAIM_GROUP

/-- `BIG_GROUPS`: groups of a big frame. -/
abbrev bigGroups : ℕ := guest_const% BIG_GROUPS

/-- `CLAIM_BIG = CLAIM_GROUP · BIG_GROUPS`: claims hashed a loop frame of a list's bulk. -/
abbrev claimBig : ℕ := 136

/-- A bound on an honest count's big frames in `list_split`, above the `2^23 / 136` of a count
below the coverage table's `2^23` (`GuestLimits.coverageSlotsBelow2Pow23`): `assert_gpow` accepts
`g^a` in any memory of at least `2^20` cells, which these completeness proofs assume (`20 ≤ κ`). -/
abbrev bigFramesCap : ℕ := 1048576

/-- **`list_split(n_g)`**: `n_g = g^(136 a + 17 b + c)` with `a < 2^32` (`assert_gpow`: `g^a` an
address of the memory), `b < 8`, `c < 17`, and the function returns `g^a`, `g^b`, `g^c`. -/
def MeaningListSplit : List E → List E → Prop
  | [ng], rets => ∃ a < 2 ^ 32, ∃ b < bigGroups, ∃ c < claimGroup,
      ng = gen ^ (claimBig * a + claimGroup * b + c) ∧ rets = [gen ^ a, gen ^ b, gen ^ c]
  | _, _ => False

/-- **`list_split(n_g)` on an honest count**: as `MeaningListSplit`, `a < 2^20` (`bigFramesCap`, below
the `2^20` cells of memory these proofs assume). -/
def MeaningListSplitC : List E → List E → Prop
  | [ng], rets => ∃ a < bigFramesCap, ∃ b < bigGroups, ∃ c < claimGroup,
      ng = gen ^ (claimBig * a + claimGroup * b + c) ∧ rets = [gen ^ a, gen ^ b, gen ^ c]
  | _, _ => False

/-- `list_split`'s core IR gives its meaning, on a memory image. -/
def list_split_sound_Spec : Prop :=
  ∀ (rd : Reader), MemOk rd → ∀ (args rets : List E),
    coreProgram.Rel rd fn_idx% «list_split» args rets → MeaningListSplit args rets

/-! ## The functions, found -/

theorem find_statement_digest : coreProgram.find? fn_idx% «statement_digest» = some fn% «statement_digest»
    :=
  coreProgram_find?_at (j := idx% «statement_digest») rfl

theorem find_list_split : coreProgram.find? fn_idx% «list_split» = some fn% «list_split» :=
  coreProgram_find?_at (j := idx% «list_split») rfl

end
end LeanVM.Guest.B1.Digest
