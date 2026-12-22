/-
  LeanVM.Guest.WalkTags

  The tags of the guest's semantic relations (`Glob.sem`), and the relations of the Merkle
  walks' tags.
-/

module

public import LeanVM.Guest.WalkWindows

/-!
# The tags of the semantic relations

A function's precondition names tuples of its frame cells in relations by tag (`Check.Sig.sem`):

* `0`: the exponent table (`B1.ExpTables`) at the tuple's one word (`verify_sub`, `main_loop7`);
* `1` (`Check.tagNe`): the two words differ, the checker's own (a loop's `x ≠ N`);
* `qwTag pd`, from `2`: `QWins` at path depth `pd` on `[queries, n_last]`, the records whose
  windows the walks of `opening_first` and of `opening_queries`' loops dispatch on
  (`lean_ethereum.py`), which `opening_queries` hands them;
* `tagTabs = 2^21`: `WinTabs` on `[tabs]`, the window table `open_stacked__L{m}` takes as an
  argument, which its decodes and grinds read, and which the leanPCS opening's functions pass from
  `main`'s raw loop down to `level_positions`;
* `lqTag n pd`, above `2^21`: `QWins` at path depth `pd` on `[queries]` and `n_last = g^n`, a
  constant of `level_queries`, which `open_stacked` assumes at the rate's arm of its dispatch
  (`Check.selTag`, below `2^26`).

`walkSem t` is the relation of a tag `2 ≤ t < 2^21`, `lqSem t` that of a tag above `2^21`. The
certificates' generator (`cli/GuestCert.lean`) writes the tags.
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- The tag of the records' windows at path depth `pd`. -/
def qwTag (pd : ℕ) : ℕ := 2 + pd

/-- **The relation of the tag `t`**, `2 ≤ t < 2^21`, on the words `ws = [queries, n_last]`. -/
def walkSem (t : ℕ) (rd : Reader) (ws : List E) : Prop :=
  B1.QWins rd (t - 2) (ws.getD 0 0) (ws.getD 1 0)

/-- The tag of `level_queries`' records: `qwTag pd` at `n_last = g^n`; with `pd < 2^16 - 2` and
`n < 992` the tag is below `2^26`. -/
def lqTag (n pd : ℕ) : ℕ := 2 ^ 21 + qwTag pd + 2 ^ 16 * n

/-- A `level_queries` tag's `qwTag`. -/
def lqWalk (t : ℕ) : ℕ := (t - 2 ^ 21) % 2 ^ 16

/-- A `level_queries` tag's `n`. -/
def lqN (t : ℕ) : ℕ := (t - 2 ^ 21) / 2 ^ 16

/-- **The relation of a `level_queries` tag** `t > 2^21` on the words `ws = [queries]`. -/
def lqSem (t : ℕ) (rd : Reader) (ws : List E) : Prop :=
  B1.QWins rd (lqWalk t - 2) (ws.getD 0 0) (gen ^ lqN t)

/-- The tag of `WinTabs` (`ExpTables.lean`), above every `qwTag` and below every `lqTag`:
`open_stacked`'s window table `tabs`, which `verify_sub` hands it. -/
def tagTabs : ℕ := 2 ^ 21

theorem lqTag_decode {n pd : ℕ} (hpd : pd < 64) :
    lqWalk (lqTag n pd) = qwTag pd ∧ lqN (lqTag n pd) = n := by
  unfold lqWalk lqN lqTag qwTag
  refine ⟨by omega, by omega⟩

end
end LeanVM.Guest
