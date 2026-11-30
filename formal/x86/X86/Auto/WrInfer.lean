module

public import X86.Auto.Cuts

/-!
# `auto_cuts` with carves keeping the regions' aliases (for `Write_125463c8`)

`carveTemplate` gives a carved cut only the element's aliases, so a walk from it that writes the result's slot
through `var 18` (a region named by a ghost) is stuck. `autoCutsW` is `autoCuts` with every carve's template also
keeping its source's aliases (and its return recomputed), heads dropping registers that hold a caller-saved entry
register's value or a stepped value born at another head (the chunk head's RAX is the pair `r` on its first edge only),
from given starting templates.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- The entry's caller-saved registers' ghosts: a head locating its own entry value in such a register (untouched
since the entry) makes every edge that clobbers it look infeasible to the pruning, which then skips it. -/
def callerSaved : List Nat := [0, 2, 3, 4, 5, 8, 9, 10, 11]

namespace Skel

variable (sk : Skel)

def infer1W (cs : List Cut2H) (j : Nat) (k : CutKind) : Option Cut2H := match k with
  | .carve src _ _ _ _ => do
    let A ← cs[src]?
    let c ← sk.infer1 cs j k
    let keep := fun (q : Sym × Nat × Int) => !(c.aliases.any fun (q' : Sym × Nat × Int) => q'.1 == q.1)
    let c := { c with aliases := c.aliases ++ A.aliases.filter keep }
    some { c with ret := retOf sk.code sk.jumps sk.stops c sk.align }
  | .head _ _ init .. | .stop _ _ init .. => (sk.infer1 cs j k).map fun c =>
    { c with regs := c.regs.filter fun q => !(callerSaved.any fun v => q.2 == .var v) &&
      !((sk.stepped.getD []).any fun v => q.2 == .var v && !(init.any (·.1 == v))) }
  | _ => sk.infer1 cs j k

def roundW (cs : List Cut2H) : List Cut2H :=
  let cs1 := sk.cuts.zipIdx.foldl (fun acc q => acc.set (q.2 + 1) ((sk.infer1W acc q.2 q.1).getD sk.entry)) cs
  let cs2 := sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. | .stop .. => acc.set (q.2 + 1) (sk.prune1 cs1 q.2 (acc[q.2 + 1]?.getD sk.entry))
    | _ => acc) cs1
  sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. | .stop .. => acc
    | _ => acc.set (q.2 + 1) ((sk.infer1W acc q.2 q.1).getD sk.entry)) cs2

def fixW : Nat → List Cut2H → List Cut2H
  | 0, cs => cs
  | n + 1, cs => let cs' := sk.roundW cs; if (cs'.zip cs).all fun p => cutEq p.1 p.2 then cs else fixW n cs'

end Skel

/-- The cuts of a skeleton (`autoCuts`, carves keeping their source's aliases), from the templates `cs0` (cut `j + 1`
starts at `cs0[j]`, else the entry). -/
def autoCutsW (sk : Skel) (cs0 : List Cut2H := []) : List Cut2H :=
  (sk.fixW 8 (sk.entry :: sk.cuts.zipIdx.map fun q => cs0[q.2]?.getD sk.entry)).drop 1

open Lean Elab Command

syntax (name := autoCutsWCmd) "auto_cutsW " "[" ident,* "]" " := " term (" from " term)? : command

macro_rules
  | `(auto_cutsW [$ns,*] := $t $[from $c]?) => do
    let names := ns.getElems.toList.map (·.getId)
    let c ← match c with
      | some c => pure c
      | none => `([])
    `(#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.addCuts $(quote names) (X86.Auto.autoCutsW $t $c))

end

end X86.Auto
