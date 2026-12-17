/-
  LeanVM.Guest.CheckView

  What a function's checks read of the program besides its own data: the semantic relations, a
  certificate's powers of `g`.
-/

module

public import LeanVM.Guest.Check
public import LeanVM.Guest.ExpTables
public import LeanVM.Guest.WalkTags

/-!
# A function's view of the program

What a function's checks read, apart from its own code, core IR and certificate, is its callees'
signatures, the jump table and the semantic relations (`Cert.fxAt`): `globSem` gives the semantic
relations by tag, and `Cert.withPows` a certificate's powers of `g`, without the guest's data.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Guest.Check

@[expose] public section

/-- The semantic relations by tag (`WalkTags.lean`): `0` the exponent table with its window
section (`B1.ExpTables`, `B1.ExpWinTab`), which `verify_sub` and `main_loop5` assume of an argument;
`1` the checker's own (`Check.tagNe`, here unused); `tagTabs` `open_stacked`'s window table (`B1.WinTabs`); from `2^21` `level_queries`'
windows (`lqSem`); the others the windowed Merkle walk's (`walkSem`). -/
def globSem (t : ℕ) (rd : Core.Reader) (ws : List LeanVM.Parameters.E) : Prop :=
  match t with
  | 0 => B1.ExpTables rd (ws.getD 0 0) ∧ B1.ExpWinTab rd (ws.getD 0 0)
  | 1 => True
  | t => if t = tagTabs then B1.WinTabs rd (ws.getD 0 0)
    else if 2 ^ 21 ≤ t then lqSem t rd ws else walkSem t rd ws

end
end LeanVM.Guest

namespace LeanVM.Guest.Check

open LeanVM.Core LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-- A certificate with the powers of `g` `p` as its executor's. -/
def Cert.withPows (C : Cert) (p : PowTree) : Cert :=
  match C with
  | ⟨⟨env, fpOne, _, arms, scaled, armsT⟩, los, cells, ins, nret, callees, pre, post, mem, sem, cuts, ends,
      entered⟩ =>
    ⟨⟨env, fpOne, p, arms, scaled, armsT⟩, los, cells, ins, nret, callees, pre, post, mem, sem,
      cuts, ends, entered⟩

@[simp] theorem Glob.restrict_jt (G : Glob) (cs : List ℕ) : (G.restrict cs).jt = G.jt := rfl

end
end LeanVM.Guest.Check
