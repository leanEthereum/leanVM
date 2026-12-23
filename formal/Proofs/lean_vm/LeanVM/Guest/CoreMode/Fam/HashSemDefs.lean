/-
  LeanVM.Guest.CoreMode.Fam.HashSemDefs

  The sets the semantic contracts of the leanPCS hashes name: the cells of a hashed message, and
  those a tail reads.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.B1.Pcs.HashShape

/-!
# The leanPCS hashes' contracts

`pcs_keccak` and `pcs_shake` hash the message cells at `msg`: `pcs_absorb` reads the `17 p` cells of
the `p` pairs of blocks, `pairs_g = g^p`, and the tail the dispatch on `sel = g^s` picks reads the
cells after them up to the message's last (`B1.Pcs.hashLast p s`). How many cells that is depends on
`sel`'s value, so no static signature of a caller states them.

* `hashMsg msg pairs sel`: the message's cells, `0` to `hashLast p s` at `msg`;
* `pcsKeccakSem`, `pcsShakeSem`: `pcs_keccak` and `pcs_shake` need them at entry;
* `tailMsg s blk`: the cells the tail `s` reads at `blk`, the cells after the pairs;
* `keccakTailSem s`, `shakeTailSem s`: `pcs_keccak_tail__L{s}` and `pcs_shake_tail__L{s}` need them
  at entry;
* `hashXpre`, `tailXpre s`: their runs exempt at entry, the pairs' cells `pcs_absorb` reads and a
  tail's cells.

`pcs_pack` reads two lanes a cell at `lanes`, `n_g = g^n` cells. Its caller `pcs_statement` holds
the lanes of its claims' hashes as strands of five, so its static signature does not state
`pcs_pack`'s strands of two.

* `packLanes lanes ng`: the lanes `pcs_pack` reads, `0` to `2 n - 1` at `lanes`;
* `pcsPackSem`: `pcs_pack` needs them at entry; `packXpre`: its runs exempt at entry, the two
  strands of them;
* `stmtStrand d`: strand `d` of the lanes `pcs_statement` reads, a run of its static signature.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1.Pcs (hashLast pcsTails pairCells tailOff tailOdd tailJ)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The cells of a hashed message**: cells `0` to `hashLast p s` at `msg`, where `pairs = g^p` and
`sel = g^s`. -/
def hashMsg (msg pairs sel : E) (y : K) : Prop :=
  ∃ p s i, p < 2 ^ 62 ∧ s < pcsTails ∧ pairs = gen ^ p ∧ sel = gen ^ s ∧ i ≤ hashLast p s ∧
    y = msg.limb 0 * addressOfIndex i

/-- **`pcs_keccak`'s contract**, over `msg, pairs_g, sel, pad0, pad1` and its three returned words:
at entry the message's cells. -/
def pcsKeccakSem : SemC :=
  ⟨5, 3, fun _ ws ↦ hashMsg (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0), fun _ _ _ ↦ False, none⟩

/-- **`pcs_shake`'s contract**, over `msg, pairs_g, sel, pad` and its three returned words: at entry
the message's cells. -/
def pcsShakeSem : SemC :=
  ⟨4, 3, fun _ ws ↦ hashMsg (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0), fun _ _ _ ↦ False, none⟩

/-- The number of cells the tail `s` reads after the pairs: a whole block's first eight if it
absorbs one, then the last block's up to the message's last. -/
def tailCells (s : ℕ) : ℕ := tailOff (tailOdd s) + tailJ s + 1

/-- **The cells the tail `s` reads** at `blk`. -/
def tailMsg (s : ℕ) (blk : E) (y : K) : Prop := ∃ i < tailCells s, y = blk.limb 0 * addressOfIndex i

/-- **`pcs_keccak_tail__L{s}`'s contract**, over `st, blk, pad0, pad1` and its three returned words:
at entry the message's cells after the pairs. -/
def keccakTailSem (s : ℕ) :
    SemC := ⟨4, 3, fun _ ws ↦ tailMsg s (ws.getD 1 0), fun _ _ _ ↦ False, none⟩

/-- **`pcs_shake_tail__L{s}`'s contract**, over `st, blk, pad` and its three returned words: at
entry the message's cells after the pairs. -/
def shakeTailSem (s : ℕ) :
    SemC := ⟨3, 3, fun _ ws ↦ tailMsg s (ws.getD 1 0), fun _ _ _ ↦ False, none⟩

/-- **A hash's run exempt at entry**: a strand of the pairs' cells, `msg·g^(off + 17 j)`,
`off < 17`, `j` below `pairs_g`'s exponent (`msg` the slot `0`, `pairs_g` the slot `1`). -/
def hashXpre (q : CRun) : Bool :=
  basesEqK q.base.bases [(0, 1)] && Nat.blt q.base.off pairCells && Nat.beq q.stride pairCells &&
    q.lo.eqK (.num 0) && q.hi.eqK (.val 1)

/-- **The tail `s`'s run exempt at entry**: its cells `blk·g^j`, `j < tailCells s` (`blk` the slot
`1`). -/
def tailXpre (s : ℕ) (q : CRun) : Bool :=
  basesEqK q.base.bases
      [(1, 1)] && Nat.beq q.base.off 0 && Nat.beq q.stride 1 && q.lo.eqK (.num 0) &&
    q.hi.eqK (.num (tailCells s))

/-- **The lanes `pcs_pack` reads**: lanes `0` to `2 n - 1` at `lanes`, where `ng = g^n`. -/
def packLanes (lanes ng : E) (y : K) : Prop :=
  ∃ n m, n < 2 ^ 62 ∧ ng = gen ^ n ∧ m < 2 * n ∧ y = lanes.limb 0 * addressOfIndex m

/-- **`pcs_pack`'s contract**, over `lanes, cells, n_g`, returning no word: at entry the lanes it
reads. -/
def pcsPackSem : SemC :=
    ⟨3, 0, fun _ ws ↦ packLanes (ws.getD 0 0) (ws.getD 2 0), fun _ _ _ ↦ False, none⟩

/-- **`pcs_pack`'s run exempt at entry**: a strand of the lanes, `lanes·g^(off + 2 j)`, `off < 2`,
`j` below `n_g`'s exponent (`lanes` the slot `0`, `n_g` the slot `2`). -/
def packXpre (q : CRun) : Bool :=
  basesEqK q.base.bases
      [(0, 1)] && Nat.blt q.base.off 2 && Nat.beq q.stride 2 && q.lo.eqK (.num 0) &&
    q.hi.eqK (.val 2)

/-- **`pcs_statement`'s strand `d` of the lanes at `hl`**: the lanes `hl·g^(d + 5 j)`, `j` at most
`ksel`'s exponent (`hl` the slot `0`, `ksel` the slot `2`). -/
def stmtStrand (d : ℕ) : CRun := ⟨⟨[(0, 1)], d⟩, 5, .num 0, .mono ⟨[(2, 1)], 1⟩⟩

end

end LeanVM.Guest.CoreMode
