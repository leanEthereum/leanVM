module

public import X86.Auto.Cuts
public meta import X86.Auto.Cuts

/-!
# `auto_born sk`: values in callee-saved registers a skeleton's templates drop, as `born`/`init` hints

A value the walk computes and keeps in a callee-saved register across a call (a lane from a loaded count, a window from
`bits` through `cmov`) is not a named value, so the call's template drops the register (`nameable`: no loads, no
`ite`) and the cuts after it cannot state it. `auto_born sk` prints, for each call cut and each loop head (its defining
edge), the callee-saved registers the source leaf holds a computed value in and the template drops, with the value's
term over the source's environment: the `born` (call) or `init` (head) entry to add. Untrusted like the templates: a
wrong hint fails an edge decision.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- The callee-saved registers. -/
def savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- A leaf's callee-saved registers holding a computed value (not a literal, pointer or unknown register) that the
template `B` drops. -/
def dropped (B : Cut2H) (S : SState) : List (Reg64 × Sym) :=
  savedRegs.filterMap fun r => match S.reg r, B.regs.lookup r with
    | some (.lit _), none | some (.ptr _ _), none | some (.reg _), none => none
    | some v, none => some (r, v)
    | _, _ => none

/-- Per cut (numbered from the entry's `0`): the values its source leaf keeps in callee-saved registers that its
template drops; a call cut's source is its walk's, a head's (or `.stop`'s) its defining edge's. -/
def Skel.bornHints (sk : Skel) : List (Nat × List (Reg64 × Sym)) :=
  let cs := sk.entry :: autoCuts sk
  sk.cuts.zipIdx.filterMap fun (c, q) =>
    let B := cs[q + 1]?.getD sk.entry
    let src : Option Nat := match c with
      | .call src .. => some src
      | .head .. | .stop .. => sk.defSrc cs q B.i
      | _ => none
    src.bind fun s => (cs[s]?).bind fun A =>
      ((sk.leaves A).find? fun lf => match c, lf.stop with
        | .call .., .call _ i => i == B.i
        | .call .., _ => false
        | _, .at i => i == B.i
        | _, _ => false).map fun lf => (q + 1, dropped B lf.S)

open Lean Elab Command in
/-- Prints each cut's dropped values. -/
public meta def showBorn (hs : List (Nat × List (Reg64 × Sym))) : CommandElabM Unit := do
  for (j, l) in hs do
    unless l.isEmpty do
      logInfo m!"cut {j}: {repr l}"

/-- `auto_born sk`: for each cut of `sk`, the computed values its source keeps in callee-saved registers and its
template drops (the `born`/`init` hints to add). -/
syntax (name := autoBornCmd) "auto_born " term : command

macro_rules
  | `(auto_born $t) => `(#eval show Lean.Elab.Command.CommandElabM Unit from
      X86.Auto.showBorn (X86.Auto.Skel.bornHints $t))

end

end X86.Auto
