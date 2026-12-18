/-
  LeanVM.Guest.CoreMode.Fam.OriginDefs

  The caller's check of a `Link` at the reference placement: its entries and bound parameters at its
  frame's cells `2` and `5` (`B2C.cellJ`), its call sites of the callees sites of its plumbing (`B2C.plumbOf`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.LinkDefs
public import LeanVM.Guest.B2C.Cells

/-!
# A link's caller at the reference placement

`originB L`: the caller `L.o`, no loop helper, has its entries parameter `uE` at its frame's cell `2` and its bound
`uL = w · c` (`c = g`) at cell `5`, and its call sites of the callees pass `uE` and `w`, each a site of its plumbing
(`siteB`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B2C (cellJ fsN)

@[expose] public section

/-- The arguments and returns of a call site of compiled function `o`'s plumbing. -/
noncomputable def siteB (o : ℕ) (args rets : List V) : Bool :=
  ((B2C.plumbOf o).sites.find? fun s => s.args == args.map (·.idx) && s.rets == rets.map (·.idx)).isSome

/-- **The caller's check.** -/
noncomputable def originB (L : Link) : Bool :=
  !(coreOf L.o).loop && decide (L.uE ∈ (coreOf L.o).params) &&
  decide (L.uL ∈ (coreOf L.o).params) && cellJ L.o L.uE == 2 && cellJ L.o L.uL == 5 &&
  Nat.blt 5 (fsN L.o) && scanAt (isMulAt L.uL L.w L.c) (coreOf L.o).body &&
  scanAt (B1.Digest.isConstAt L.c 2 0) (coreOf L.o).body &&
  sitesB (fun f args rets => L.fams.all fun F => F.1 != f ||
    (args[F.2.1]? == some L.uE && args[F.2.2]? == some L.w && siteB L.o args rets)) (coreOf L.o).body

end

end LeanVM.Guest.Res
