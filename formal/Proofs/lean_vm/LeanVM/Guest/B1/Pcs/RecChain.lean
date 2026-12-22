/-
  LeanVM.Guest.B1.Pcs.RecChain

  The honest state of a leanPCS level's record chain, as later paths read it.
-/

module

public import LeanVM.Guest.B1.Pcs.PathTies
public import LeanVM.Guest.B1.Pcs.RecCells
import LeanVM.Guest.Value.Bits

/-!
# The record chain of a leanPCS level

`pcs_queries` keeps a record a path in `links`, path `k`'s at `pathRecPtr links k`, after a record
whose windows pointer is `0`. A later path reads of an earlier record its cells `REC_WINS`,
`REC_FOLD`, `REC_LEAF` and `REC_REST`, the run pointers of the windows the earlier path hashed, and
through the run of window `l / QW` the sibling of each level `l` it hashed, three cells from
`sibAt l`. It reads nothing else of an earlier path's runs.

The state is given twice, on one layout.

* What the cells hold, for the completeness of `pcs_path` and `pcs_queries`: `RecHeld` (a record
  along the siblings of its hashed levels), `PathHeld` (the record of a walked path), `ChainHeld`
  (the chain after the paths walked so far).
* Which cells are written, for the semantic contracts of the core route: `RecCells` and
  `ChainCells` (`B1/Pcs/RecCells.lean`), the run pointers and the siblings' cells, named off the
  memory by the record's rest alone.

`RecHeld.defined` ties them: every cell of `RecCells` is defined on a memory that holds the
record.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

/-! ## What the cells hold -/

/-- **A path's record is held at `rec`**, of a path of `w` windows that hashed the levels whose
siblings are `sibs`, from its leaf up: its windows pointer, its row's fold, its leaf pointer, and
`g^(the levels it did not hash)` at `REC_REST`; for each hashed level `l` the record's cell
`l / QW` holds a run pointer, and the level's sibling lies in that run at `sibAt l`. -/
structure RecHeld (rd : Reader) (w : ℕ) (rec wins fold leaf : E) (sibs : List Digest320) :
    Prop where
  le : sibs.length ≤ qw * w
  wins : LoadHolds rd rec recWins wins
  fold : LoadHolds rd rec recFold fold
  leaf : LoadHolds rd rec recLeaf leaf
  rest : LoadHolds rd rec recRest (gen ^ (qw * w - sibs.length))
  sib : ∀ l (hl : l < sibs.length), ∃ run : E, LoadHolds rd rec (l / qw) run ∧
    ReadsAt rd (run * gen ^ sibAt l) (digestSib sibs[l])

/-- **A merged path's read of its owner's record**: the level at bit `b` of window `i` is hashed,
so the record's cell `i` holds a run pointer and the level's sibling lies behind it, from
`PCS_BLK·b + PCS_SIB`. -/
theorem RecHeld.sibAt_merge {rd : Reader} {w : ℕ} {rec wins fold leaf : E}
    {sibs : List Digest320} (h : RecHeld rd w rec wins fold leaf sibs) {i b : ℕ}
    (hl : qw * i + b < sibs.length) (hb : b < qw) :
    ∃ run : E, LoadHolds rd rec i run ∧
      ReadsAt rd (run * gen ^ (pcsBlk * b + pcsSib)) (digestSib sibs[qw * i + b]) := by
  have hq : 0 < qw := by decide
  obtain ⟨run, hrun, hs⟩ := h.sib (qw * i + b) hl
  rw [sibAt, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hs
  rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hb, Nat.add_zero] at hrun
  exact ⟨run, hrun, hs⟩

/-- A position's windows lie at `wins`: the `w` windows below a cap of depth `cd`, then the cap
leaf's index, each in the exponent. -/
def WinsHeld (rd : Reader) (wins : E) (q w cd : ℕ) : Prop :=
  ∀ i ≤ w, LoadHolds rd wins i (gen ^ qwVal (qw * w + cd) cd q i)

/-- **The record of the walked path `p` is held at `rec`**, its row's fold `fold`: `RecHeld` along
the siblings of the levels it hashes, the windows of its position behind its windows pointer and
its leaf's node behind its leaf pointer. -/
def PathHeld (rd : Reader) (w cd : ℕ) (rec : E) (p : Walked) (fold : E) : Prop :=
  ∃ wins leaf : E, RecHeld rd w rec wins fold leaf p.siblings ∧
    p.siblings.length = p.tie.hashed (qw * w) ∧ WinsHeld rd wins p.leafIndex w cd ∧
    NodeAt rd leaf (p.nodes.getD 0 default)

/-- **The record chain is held after the paths `ws`**: the record before the first has the windows
pointer `0`, and path `k`'s record is held at `pathRecPtr links k`, with its row's fold. -/
def ChainHeld (rd : Reader) (w cd : ℕ) (links : E) (ws : List Walked) (folds : List E) : Prop :=
  LoadHolds rd links recWins 0 ∧
    ∀ k (hk : k < ws.length), PathHeld rd w cd (pathRecPtr links k) ws[k] (folds.getD k 0)

/-! ## The cells are defined -/

/-- **A held record's cells are defined**: on a memory that holds the record, every address of
`RecCells` has a word. -/
theorem RecHeld.defined {rd : Reader} {w : ℕ} {rec wins fold leaf : E} {sibs : List Digest320}
    (h : RecHeld rd w rec wins fold leaf sibs) (hw : qw * w < 2 ^ 64 - 1) {y : K}
    (hy : RecCells w rd rec y) : ∃ v, rd y = some v := by
  obtain ⟨rest, l, hrest, hl, hy⟩ := hy
  have e := gen_pow_inj (by omega) (by omega) (loadHolds_unique hrest h.rest)
  have hlt : l < sibs.length := by have := h.le; omega
  obtain ⟨run, hrun, hs⟩ := h.sib l hlt
  rcases hy with rfl | ⟨run', j, hrun', hj, rfl⟩
  · exact ⟨run, hrun.2⟩
  · obtain rfl := loadHolds_unique hrun' hrun
    have h3 : j < (digestSib sibs[l]).length := by simpa [digestSib] using hj
    exact ⟨_, ((loadHolds_mul_gen_pow rd run' (sibAt l) j _).mp (hs j h3)).2⟩

end LeanVM.Guest.B1.Pcs

end
