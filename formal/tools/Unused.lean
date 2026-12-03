import Lean

/-!
# Declarations nothing uses

`lake env lean --run ../../tools/Unused.lean ROOT... [--prefix P]... [--also ROOT]... [--spans]`, from a
proof project's directory after building it: the repository's theorems and definitions, in the modules
whose names start with a prefix `P` (default: the roots' first components), that no declaration of
any module the roots import mentions, in its statement, its value or its proof. Give as roots the
project's end module and its tests, so that what they check counts as used.

Roots that cannot be imported together are each given with `--also`, imported on their own, and
what they use, the private parts of their modules under a prefix included, counts as used too: the
executables (`Proofs/lean_vm/cli/`, each declares `main`) and the tests that compile with `ram_compile`
(which define the same generated names as `LeanVM`). From `lean_vm`:

    lake env lean --run ../../tools/Unused.lean LeanVM <the other tests> --prefix LeanVM \
      --also LeanvmVerify … --also TestRuns --also LeanVMTests.Ram.Compiler …

A declaration nothing uses is either a result of the project (an end theorem, which the end module
mentions, or a lemma kept for a reader) or dead: proved, compiled and maintained for nothing. The
list is a starting point for deleting, read before deleting: instances, `@[simp]` and `@[csimp]`
lemmas and attributes act without being named, and are reported apart; a `rfl` lemma `dsimp` uses,
an elaborator, and the members of a `mutual` block (their proofs name the block's auxiliary
definition) are reported though used. Search the tree, the generated files included, for each
name before deleting it.
-/

open Lean

/-- Every constant the environment's declarations mention. -/
def usedOf (env : Environment) : NameSet := Id.run do
  let mut used : NameSet := {}
  for (_, ci) in env.constants.map₁.toList do
    for u in ci.type.getUsedConstants do used := used.insert u
    if let some v := ci.value? (allowOpaque := true) then
      for u in v.getUsedConstants do used := used.insert u
  return used

/-- The roots and every module they import, the private part of those under a prefix included, so
that proofs are seen. -/
def loadAll (roots : Array Name) (prefixes : List Name) : IO Environment := do
  let env0 ← importModules (roots.map fun r ↦ ({ module := r } : Import)) {} (loadExts := false)
  let ours := env0.header.moduleNames.filter fun m ↦ prefixes.any (·.isPrefixOf m)
  importModules (ours.map (fun m ↦ ({ module := m, importAll := true } : Import)) ++
    roots.map fun r ↦ ({ module := r } : Import)) {} (loadExts := false)

def main (args : List String) : IO UInt32 := do
  let rec split : List String → List String × List String × List String
    | "--prefix" :: p :: rest => let (r, ps, a) := split rest; (r, p :: ps, a)
    | "--also" :: p :: rest => let (r, ps, a) := split rest; (r, ps, p :: a)
    | "--spans" :: rest => split rest
    | a :: rest => let (r, ps, al) := split rest; (a :: r, ps, al)
    | [] => ([], [], [])
  let (roots, prefixes, also) := split args
  if roots.isEmpty then
    IO.eprintln "usage: lake env lean --run Unused.lean ROOT... [--prefix P]... [--also ROOT]... [--spans]"
    return 2
  let prefixes : List Name := if prefixes.isEmpty then roots.map fun r ↦ r.toName.getRoot
    else prefixes.map String.toName
  initSearchPath (← findSysroot)
  let mut extra : NameSet := {}
  for a in also do
    extra := (usedOf (← loadAll #[a.toName] prefixes)).foldl (fun s n ↦ s.insert n) extra
  let env ← loadAll (roots.toArray.map String.toName) prefixes
  let used := usedOf env
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)
  let isOurs (c : Name) : Bool := (modOf c).any fun m ↦ prefixes.any (·.isPrefixOf m)
  let mut unused : Array (Name × Name × String) := #[]
  for (c, ci) in env.constants.map₁.toList do
    if !isOurs c || used.contains c || extra.contains c || c.isInternalDetail || isPrivateName c then continue
    -- what Lean generates: projections, recursors, matchers, equation and congruence lemmas
    if env.isProjectionFn c || isAuxRecursor env c || isNoConfusion env c || isRecCore env c ||
        Meta.isMatcherCore env c || isCasesOnRecursor env c then continue
    if c.isStr && ["congr_simp", "injEq", "inj", "sizeOf_spec", "eq_def", "ext_iff", "ctorIdx",
        "induct", "mutual_induct", "fun_cases", "elim"].contains c.getString! then continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
      | _ => ""
    if kind.isEmpty then continue
    let last := c.getString!
    if last.startsWith "eq_" || last == "eq_def" || last.startsWith "match_" ||
        last.startsWith "proof_" then continue
    let acts := (Meta.isInstanceCore env c) || (Meta.simpExtension.getState env).lemmaNames.contains (.decl c)
    let (lines, span) := match declRangeExt.find? env c with
      | some r => (r.range.endPos.line - r.range.pos.line + 1,
          s!" {r.range.pos.line}-{r.range.endPos.line}")
      | none => (0, "")
    unused := unused.push ((modOf c).getD .anonymous, c,
      s!"{kind}{if acts then " (acts unnamed)" else ""} {lines} lines{if args.contains "--spans" then span else ""}")
  let sorted := unused.qsort fun a b ↦ a.1.toString < b.1.toString ||
    (a.1 == b.1 && a.2.1.toString < b.2.1.toString)
  for (m, c, k) in sorted do
    IO.println s!"{m} {c} {k}"
  IO.eprintln s!"{sorted.size} declarations nothing uses"
  return 0
