/-
  LeanVM.Guest.B1.LeanPcs.MergeInterface

  The interface of B1 for `merge_lean_pcs_statements`: the claim hashes a call reads, what it
  establishes, and its soundness and completeness statements.
-/

module

public import LeanVM.Guest.B1.LeanPcs.MergeBody
public import LeanVM.Guest.B1.LeanPcs.InterfaceC
public import LeanVM.Guest.B1.Opening.Nodes
public import LeanVM.Guest.Fast.LogG
public import LeanVM.Guest.ClaimCells
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«merge_lean_pcs_statements»

/-!
# `merge_lean_pcs_statements`: the interface

`merge_lean_pcs_statements(slot, table, last_g, child_marks, tabs)` merges two leanPCS statements
its children attest: it reads the claim hashes of both, `a` then `b` of them, checks that each
statement is the one written at its slot of the leanPCS region `table`, its offset at most
`last_g`'s and its mark at least the children's first, and writes the statement of the `a + b`
hashes to the three cells at `slot`. `main` reads this module alone of the merge's: the hashes a
call read (`mergeHashesOf`), what it establishes (`MergeOut`), its soundness (`MergeSoundW`) and its
completeness (`MergeCompleteW`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Node (bytesVector)
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Digest (markE claimCells)
open LeanVM.Guest.Fast (logGT)
open _root_.LeanPcs (ClaimHash Statement statementOfHashes maxClaimsPerStatement)

@[expose] public section

/-! ## The hashes a call reads -/

/-- **The claim hash whose five lanes lie at `p`**, each the low limb of its word, as its `40`
bytes. -/
def laneHash (rd : Reader) (p : E) : ClaimHash :=
  bytesVector 40 ((List.range 5).flatMap fun i ↦ wordBytes (memRead rd p i).c0.lane)

/-- **The claim hashes of a merge's two statements**, off its valuation `σ` and the memory: as
many as its hinted `g^(a - 1)` and `g^(b - 1)` say, the first statement's `a` at `hl`, five words
each, then the second's `b`. -/
noncomputable def mergeHashesOf (rd : Reader) (σ : Val) : List ClaimHash × List ClaimHash :=
  let hl := σ (.n (val% «merge_lean_pcs_statements» "hl"))
  let a := logGT (σ (.n (val% «merge_lean_pcs_statements» "m[0]"))) maxClaimsPerStatement + 1
  let b := logGT (σ (.n (val% «merge_lean_pcs_statements» "m[1]"))) maxClaimsPerStatement + 1
  ((List.range a).map fun c ↦ laneHash rd (hl * gen ^ (5 * c)),
    (List.range b).map fun c ↦ laneHash rd (hl * gen ^ (5 * (a + c))))

/-! ## What a call establishes -/

/-- **A statement a merge reads**, of the claim hashes `hs`: its slot is `table · g^e` with
`last_g = g^l`, `e ≤ l`, its mark cell holds `MARK · g^j` with `child_marks = g^c`, `c ≤ j`, and its
first three cells hold the statement of `hs`. -/
def MergeInputAt (rd : Reader) (table lastG marks : E) (hs : List ClaimHash) : Prop :=
  ∃ (st : Statement) (e l c j : ℕ), statementOfHashes hs = some st ∧ e ≤ l ∧ l < 2 ^ 33 ∧
    c ≤ j ∧ j < 2 ^ 33 ∧ lastG = gen ^ l ∧ marks = gen ^ c ∧
    LoadHolds rd (table * gen ^ e) claimCells (markE * gen ^ j) ∧
    ReadsAt rd (table * gen ^ e) (leanPcsWritten st)

/-- **What a `merge_lean_pcs_statements(slot, table, last_g, child_marks, tabs)` call establishes
for the claim hashes `h₁` and `h₂`**: the three cells at `slot` hold the statement of `h₁ ++ h₂`,
and each of `h₁`, `h₂` has its statement in a slot of `table` the call read (`MergeInputAt`). -/
def MergeOut (rd : Reader) (slot table lastG marks : E) (h₁ h₂ : List ClaimHash) : Prop :=
  (∃ st : Statement, statementOfHashes (h₁ ++ h₂) = some st ∧ ReadsAt rd slot (leanPcsWritten st)) ∧
    MergeInputAt rd table lastG marks h₁ ∧ MergeInputAt rd table lastG marks h₂

/-- **What `merge_lean_pcs_statements`' callers establish**: the bit-window table and the split
tables at `tabs`, as for a raw statement (`LeanPcsPre`). -/
def MergePre (rd : Reader) : List E → Prop
  | [_, _, _, _, tabs] => WinTabs rd tabs ∧ SplitTabs rd tabs
  | _ => False

/-- **`merge_lean_pcs_statements`' statement, its claim hashes named by `hOf`**: on a memory image
of at most `2^32` words, under a call relation below `coreProgram.Rel`, a run of its body whose
`tabs` holds the tables returns nothing and establishes `MergeOut` for the hashes `hOf rd σ`. -/
def MergeSoundW (hOf : Reader → Val → List ClaimHash × List ClaimHash) : Prop :=
  ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader), rd = L.read →
    ∀ (C : CallRel), CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val),
      Stmt.HoldsList C rd σ (Fn.body fn% «merge_lean_pcs_statements») False (fun rs ↦ rs = []) →
      MergePre rd ((fn% «merge_lean_pcs_statements»).params.map σ) →
        MergeOut rd (σ mgSlot) (σ mgTable) (σ mgLastG) (σ mgMarks) (hOf rd σ).1 (hOf rd σ).2

/-! ## Completeness -/

/-- The words of a merge's call: its slot `g^slotE`, the leanPCS region `g^tb`, the offset of the
region's last slot `g^l`, the children's first mark over `MARK`, `g^c`, and the window table of the
exponent table at `g^sqE`. -/
noncomputable def mergeCallArgs (slotE tb l c sqE : ℕ) : List E :=
  [VerifySub.ptr slotE, VerifySub.ptr tb, gen ^ l, gen ^ c, VerifySub.ptr sqE * gen ^ winTabAt]

/-- **An input statement in the leanPCS region, on the caller's words `Lin`**: the statement `st`
in slot `s` of the region at `g^tb`, its offset `SLOT_CELLS · s` at most `l`, its first three cells
and its mark `MARK · g^j` held by every memory holding `Lin`, its cells among `Lin`'s. -/
def MergeSlotIn (Lin : Layout) (tb l : ℕ) (st : Statement) (s j : ℕ) : Prop :=
  LeanVM.Guest.Prover.slotCells * s ≤ l ∧
    (∀ rd, MemL rd Lin → ReadsAt rd (gen ^ (tb + LeanVM.Guest.Prover.slotCells * s)) (leanPcsWritten st) ∧
      LoadHolds rd (gen ^ (tb + LeanVM.Guest.Prover.slotCells * s)) claimCells (markE * gen ^ j)) ∧
    ∀ i < LeanVM.Guest.Prover.slotCells, RegionL Lin (tb + LeanVM.Guest.Prover.slotCells * s + i)

/-- **`merge_lean_pcs_statements` is complete on two statements the children attest**, in the form
of `LeanPcsCompleteW`: for claim hashes `h₁` and `h₂` whose statements `st₁` and `st₂` lie in slots
`s₁` and `s₂` of the leanPCS region (`MergeSlotIn`), each marked at least the children's first mark
`g^c`, the region's offsets and the marks below `2^κ`, on a memory whose layout holds the exponent
table and the three cells the call writes at `slotE` (`leanPcsWritten st`, `st` the statement of `h₁
++ h₂`), the call is complete at every frame pointer, within `B |h₁| |h₂|` words, returning nothing,
by a tree that satisfies `T |h₁| |h₂|`, pops exactly the honest hints `hints h₁ h₂ (s₁, j₁) (s₂,
j₂)` (the marks' exponents hinted) stream by stream, and is exact at every node. -/
def MergeCompleteW (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    (hints : List ClaimHash → List ClaimHash → ℕ × ℕ → ℕ × ℕ → List Pop) (T : ℕ → ℕ → Tree → Prop)
    (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (h₁ h₂ : List ClaimHash) (st₁ st₂ st : Statement), statementOfHashes h₁ = some st₁ →
    statementOfHashes h₂ = some st₂ → statementOfHashes (h₁ ++ h₂) = some st →
    ∀ (sqE slotE tb l c s₁ s₂ j₁ j₂ : ℕ) (Lin : Layout), l < 2 ^ κ → c ≤ j₁ → c ≤ j₂ →
      j₁ < 2 ^ κ → j₂ < 2 ^ κ → MergeSlotIn Lin tb l st₁ s₁ j₁ → MergeSlotIn Lin tb l st₂ s₂ j₂ →
      (sqE, expTabAllWords) ∈ Lin → (slotE, leanPcsWritten st) ∈ Lin →
      CompleteAtDTBR fs cert κ fn_idx% «merge_lean_pcs_statements» Lin (mergeCallArgs slotE tb l c sqE)
        (Returns [])
        (fun rd t ↦ (T h₁.length h₂.length t ∧
            SameStreams (t.pops coreProgram rd) (hints h₁ h₂ (s₁, j₁) (s₂, j₂))) ∧
          t.Every (ExactAt coreProgram rd))
        (B h₁.length h₂.length)

end
end LeanVM.Guest.B1.LeanPcs
