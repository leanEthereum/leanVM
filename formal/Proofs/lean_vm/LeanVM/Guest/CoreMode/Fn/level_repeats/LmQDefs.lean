/-
  LeanVM.Guest.CoreMode.Fn.level_repeats.LmQDefs

  The level's marks at `level_repeats`' honest instances, the fact its semantic contracts' obligations rest on.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.B1.Opening.Marks

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The level's marks at an instance of `level_repeats` or of its loop**: its level has `n ≤ 2^11` queries, the last
one's word `g^(n-1)`, and `R ≤ n` repeats, the bound's word `g^R`, with the level's marks at its records
(`B1.LevelMarks`); at the loop, the counter's word is `g^d`, `d < R`. -/
def LmQ (r : Ref) (J : Inst) : Prop :=
  (∀ σ bufs kids, J.t = .node (fn_idx% «level_repeats») σ bufs kids → ∃ n R, 1 ≤ n ∧ n ≤ 2 ^ 11 ∧ R ≤ n ∧
    σ (.n 1) = gen ^ R ∧ σ (.n 2) = gen ^ (n - 1) ∧ B1.LevelMarks r.img.read (σ (.n 0)) n R) ∧
  ∀ σ bufs kids, J.t = .node (fn_idx% «level_repeats_loop0») σ bufs kids → ∃ n R d, 1 ≤ n ∧ n ≤ 2 ^ 11 ∧ d < R ∧
    R ≤ n ∧ σ (.n 0) = gen ^ d ∧ σ (.n 1) = gen ^ R ∧ σ (.n 2) = gen ^ (n - 1) ∧
    B1.LevelMarks r.img.read (σ (.n 3)) n R

end

end LeanVM.Guest.EndExec
