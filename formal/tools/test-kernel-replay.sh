#!/usr/bin/env bash
# Tests `kernel-replay.py` end to end on throwaway projects, core Lean only: it passes a clean project, and
# rejects a constant added without kernel checking wherever the project builds it (the root's closure, a module
# only a glob reaches, one under a package `srcDir`, a module only a default target names, a path dependency, a
# module whose `.olean` resolves outside the builds), behind a checked twin, a decoy `.olean` part, a tampered
# exported part, a constant listed twice, parts that disagree on their imports or compiled IR, and an axiom or a
# quotient a module declares, and a project that is not built; with the order cut into one run per module too.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export ELAN_TOOLCHAIN=$(cat "$here/../lean-toolchain")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# A theorem of `False` the kernel never checked, with no word `escape-scan.py` bans: the build,
# `#print axioms` and `axiom-footprint.sh` all pass it.
forged='open Lean Elab Command in
run_cmd liftCoreM do
  let opt := Name.mkStr2 "debug" ("skip" ++ "Kernel" ++ "TC")
  withOptions (fun o => o.setBool opt true) do
    addDecl (.thmDecl { name := `forgedFalse, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })

theorem forged : 1 = 2 := (fun _ => forgedFalse.elim) (Classical.em True)'

# new NAME: an empty project directory with the toolchain
new() {
  mkdir -p "$work/$1"
  cp "$here/../lean-toolchain" "$work/$1/"
  echo "$work/$1"
}

# project NAME: a project whose root `Root` imports `Root.Base`, a library `Extra` whose glob
# `Extra.+` reaches `Extra.Only`, which nothing imports, and a default target `Root.Target`, a module
# the root does not import.
project() {
  local p
  p=$(new "$1")
  mkdir -p "$p/Root" "$p/Extra"
  cat > "$p/lakefile.toml" <<'TOML'
name = "replaytest"
defaultTargets = ["Root", "Extra", "Root.Target"]

[[lean_lib]]
name = "Root"

[[lean_lib]]
name = "Extra"
globs = ["Extra.+"]
TOML
  printf 'import Lean\n\ninductive Two where | a | b\n\ntheorem base : 1 + 1 = 2 := rfl\n' > "$p/Root/Base.lean"
  printf 'import Root.Base\n\ntheorem root : Two.a ≠ Two.b := nofun\n' > "$p/Root.lean"
  printf 'import Lean\n\ntheorem target : True := trivial\n' > "$p/Root/Target.lean"
  printf 'import Lean\n\ntheorem only : 2 = 2 := rfl\n' > "$p/Extra/Only.lean"
  echo "$p"
}

# expect NAME EXIT PATTERN [ARG...]
expect() {
  local name=$1 expected=$2 pattern=$3 actual=0
  shift 3
  (cd "$work/$name" && python3 -I "$here/kernel-replay.py" . "$@") > "$work/out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ] || ! grep -qE "$pattern" "$work/out"; then
    cat "$work/out"
    echo "test-kernel-replay: $name: expected exit $expected and /$pattern/, got exit $actual" >&2
    exit 1
  fi
  echo "ok: $name $*"
}

build() { (cd "$work/$1" && lake build -q > "$work/build.out" 2>&1) || { cat "$work/build.out"; exit 1; }; }

project clean > /dev/null
build clean
expect clean 0 'replaytest: [0-9]+ constants of 4 modules replayed.*2 runs' --run-seconds 1000
expect clean 0 'replaytest: [0-9]+ constants of 4 modules replayed.*4 runs' --run-size 1

for module in Root/Base Extra/Only Root/Target; do
  name=forged-$(echo "$module" | tr / -)
  p=$(project "$name")
  printf '\n%s\n' "$forged" >> "$p/$module.lean"
  build "$name"
  expect "$name" 1 "while replaying declaration 'forgedFalse'"
done
# One module per run: each run imports the others' stored `.olean`s, and the forged one is still
# replayed in its own run.
expect forged-Root-Base 1 "while replaying declaration 'forgedFalse'" --run-size 1

project unbuilt > /dev/null
expect unbuilt 1 'no such file|does not exist|unknown module'

# A forged twin of a checked theorem (same name and statement) in a sibling module: `replay` skips it as a
# duplicate, and a module importing both siblings gets the forged copy, whose value `decide +kernel` unfolds.
p=$(new twin)
mkdir -p "$p/Dep"
printf 'name = "replaytest"\ndefaultTargets = ["Dep", "App"]\n\n[[lean_lib]]\nname = "Dep"\n\n[[lean_lib]]\nname = "App"\n' > "$p/lakefile.toml"
cat > "$p/Dep/A.lean" <<'LEAN'
noncomputable def g (n : Nat) (h : Acc (fun a b : Nat => a < b) n) : Nat :=
  @Acc.rec Nat (fun a b => a < b) (fun _ _ => Nat) (fun x _ _ => x) n h
theorem g_eq (n : Nat) (h : Acc (fun a b : Nat => a < b) n) : g n h = n := by cases h; rfl
abbrev AccT : Prop := Acc (fun a b : Nat => a < b) 0
LEAN
printf 'import Dep.A\ntheorem T : AccT := Nat.lt_wfRel.wf.apply 0\n' > "$p/Dep/B.lean"
cat > "$p/Dep/C.lean" <<'LEAN'
import Dep.A
import Lean
open Lean Elab Command Term Meta in
run_cmd liftTermElabM do
  let v ← instantiateMVars (← elabTerm (← `((Acc.intro 1 (fun y _ => Nat.lt_wfRel.wf.apply y) : Acc (fun a b : Nat => a < b) 1))) none)
  let opt := Name.mkStr2 "debug" ("skip" ++ "Kernel" ++ "TC")
  withOptions (fun o => o.setBool opt true) do
    addDecl (.thmDecl { name := `T, levelParams := [], type := Lean.mkConst `AccT, value := v, all := [`T] })
LEAN
printf 'import Dep.B\nimport Dep.C\n' > "$p/Dep.lean"
printf 'import Dep.B\nimport Dep.C\ntheorem bad : g 0 T = 1 := by decide +kernel\ntheorem headline : False := absurd ((g_eq 0 T).symm.trans bad) (by decide)\n' > "$p/App.lean"
build twin
expect twin 1 "the copy of the theorem 'T' does not check" --run-size 4 --run-seconds 1000

# A non-module that writes a decoy `.olean.private` beside its own `.olean`: Lean's import reads the `.olean`
# alone, and so must the replay.
p=$(new decoy)
printf 'name = "replaytest"\ndefaultTargets = ["B"]\n\n[[lean_lib]]\nname = "A"\n\n[[lean_lib]]\nname = "B"\n' > "$p/lakefile.toml"
cat > "$p/A.lean" <<'LEAN'
import Lean
open Lean Elab Command in
run_cmd liftCoreM do
  let dir := (← IO.currentDir) / ".lake" / "build" / "lib" / "lean"
  IO.FS.createDirAll dir
  saveModuleData (dir / "A.olean.private") `A.decoy (← mkModuleData (← getEnv))
LEAN
printf '\n%s\n' "$forged" >> "$p/A.lean"
printf 'import A\ntheorem headline : 1 = 2 := forgedFalse.elim\n' > "$p/B.lean"
build decoy
expect decoy 1 "while replaying declaration 'forgedFalse'" --run-size 1

# Two siblings that declare one name (as generated code does), which Lean never imports together, and a module
# whose unchecked constant names a sibling's: the shared run fails, and each module on its own is exact.
p=$(new siblings)
mkdir -p "$p/S"
printf 'name = "replaytest"\ndefaultTargets = ["S"]\n\n[[lean_lib]]\nname = "S"\nglobs = ["S.+"]\n' > "$p/lakefile.toml"
printf 'def c : Nat := 1\n' > "$p/S/A.lean"
printf 'def c : Nat := 1\n' > "$p/S/B.lean"
build siblings
expect siblings 0 'replaytest: [0-9]+ constants of 2 modules' --run-seconds 1000
cat > "$p/S/B.lean" <<'LEAN'
import Lean
open Lean Elab Command in
run_cmd liftCoreM do
  let opt := Name.mkStr2 "debug" ("skip" ++ "Kernel" ++ "TC")
  withOptions (fun o => o.setBool opt true) do
    addDecl (.defnDecl { name := `d, levelParams := [], type := mkConst ``Nat, value := mkConst `c, hints := .opaque, safety := .safe })
LEAN
build siblings
expect siblings 1 "names 'c', which no module it imports declares" --run-seconds 1000

# A `module`'s importers read its exported part, which the replay checks against what it replayed: an axiom
# written into it after the build (by code a later module ran, say) fails.
p=$(new exported)
printf 'name = "replaytest"\ndefaultTargets = ["B"]\n\n[[lean_lib]]\nname = "A"\n\n[[lean_lib]]\nname = "B"\n' > "$p/lakefile.toml"
printf 'module\n\npublic def a : Nat := 1\n' > "$p/A.lean"
printf 'module\n\npublic import A\n\npublic theorem b : a = a := rfl\n' > "$p/B.lean"
build exported
expect exported 0 'replaytest: [0-9]+ constants of 2 modules'
cat > "$work/tamper.lean" <<'LEAN'
import Lean
open Lean
-- The three parts point into each other, so all three are written again, the exported one with an axiom more.
def main : IO Unit := do
  let file : System.FilePath := ".lake/build/lib/lean/A.olean"
  let files := #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  let parts ← readModuleDataParts files
  let forged : ConstantInfo := .axiomInfo { name := `forgedFalse, levelParams := [], type := mkConst ``False, isUnsafe := false }
  let #[(d, _), (d1, _), (d2, _)] := parts | throw (IO.userError "not three parts")
  let datas := #[{ d with constNames := d.constNames.push `forgedFalse, constants := d.constants.push forged },
    d1, d2]
  let tmp := files.map (·.addExtension "new")
  saveModuleDataParts `A (tmp.zip datas)
  for (t, f) in tmp.zip files do IO.FS.rename t f
LEAN
(cd "$p" && lean --run "$work/tamper.lean")
expect exported 1 "its exported part's 'forgedFalse' is not the checked constant"

# A constant listed twice, a forged theorem then an axiom with its statement: Lean's import keeps the theorem,
# `replay` would check the axiom. And a `module` whose private part drops an import its first part lists: Lean's
# import follows the first part, the walk the last. Both are rewritten after the build, as code that a later
# module runs at build time could.
p=$(new reparted)
printf 'name = "replaytest"\ndefaultTargets = ["B"]\n\n[[lean_lib]]\nname = "A"\n\n[[lean_lib]]\nname = "B"\n' > "$p/lakefile.toml"
printf 'def a : Nat := 1\n' > "$p/A.lean"
printf 'import A\ntheorem b : a = a := rfl\n' > "$p/B.lean"
build reparted
cat > "$work/twice.lean" <<'LEAN'
import Lean
open Lean
def main : IO Unit := do
  let file : System.FilePath := ".lake/build/lib/lean/A.olean"
  let (d, _) ← readModuleData file
  let thm : ConstantInfo := .thmInfo { name := `forgedFalse, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro, all := [`forgedFalse] }
  let ax : ConstantInfo := .axiomInfo { name := `forgedFalse, levelParams := [], type := mkConst ``False, isUnsafe := false }
  saveModuleData (file.addExtension "new") `A { d with constNames := d.constNames ++ #[`forgedFalse, `forgedFalse], constants := d.constants ++ #[thm, ax] }
  IO.FS.rename (file.addExtension "new") file
LEAN
(cd "$p" && lean --run "$work/twice.lean")
expect reparted 1 "module A lists the constant 'forgedFalse' twice"

p=$(new dropped)
mkdir -p "$p/B"
printf 'name = "replaytest"\ndefaultTargets = ["B"]\n\n[[lean_lib]]\nname = "B"\n' > "$p/lakefile.toml"
printf 'module\n\npublic import B.Evil\n' > "$p/B.lean"
printf 'module\n\nmeta import Lean\n\n%s\n' "$forged" > "$p/B/Evil.lean"
build dropped
cat > "$work/drop.lean" <<'LEAN'
import Lean
open Lean
def main : IO Unit := do
  let file : System.FilePath := ".lake/build/lib/lean/B.olean"
  let files := #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  let #[(d0, _), (d1, _), (d2, _)] ← readModuleDataParts files | throw (IO.userError "not three parts")
  let tmp := files.map (·.addExtension "new")
  saveModuleDataParts `B (tmp.zip #[d0, d1, { d2 with imports := d2.imports.filter (·.module != `B.Evil) }])
  for (t, f) in tmp.zip files do IO.FS.rename t f
LEAN
(cd "$p" && lean --run "$work/drop.lean")
expect dropped 1 "module B's .*parts disagree on its kind or its imports"

# A package `srcDir`: a library's glob reaches the modules under it, the forged one included.
p=$(new srcdir)
mkdir -p "$p/src/Extras"
printf 'name = "replaytest"\nsrcDir = "src"\ndefaultTargets = ["Root", "Extras"]\n\n[[lean_lib]]\nname = "Root"\n\n[[lean_lib]]\nname = "Extras"\nglobs = ["Extras.+"]\n' > "$p/lakefile.toml"
printf 'theorem r : 1 = 1 := rfl\n' > "$p/src/Root.lean"
printf 'import Lean\n\n%s\n' "$forged" > "$p/src/Extras/Only.lean"
build srcdir
expect srcdir 1 "Extras.Only: while replaying declaration 'forgedFalse'"

# A project module whose `.olean` resolves outside the builds and the trusted directories (here a symbolic link)
# would be taken as trusted: it fails instead. `B.A` is no library's root, only `B`'s import.
p=$(new outside)
mkdir -p "$p/B"
printf 'name = "replaytest"\ndefaultTargets = ["B"]\n\n[[lean_lib]]\nname = "B"\n' > "$p/lakefile.toml"
printf 'theorem a : 1 = 1 := rfl\n' > "$p/B/A.lean"
printf 'import B.A\ntheorem b : 2 = 2 := rfl\n' > "$p/B.lean"
build outside
mv "$p/.lake/build/lib/lean/B/A.olean" "$work/A.olean"
ln -s "$work/A.olean" "$p/.lake/build/lib/lean/B/A.olean"
expect outside 1 "B.A resolves to .*, in neither the project's builds nor a trusted directory"

# Two siblings that saw one import differently, one with `import all`: each is replayed over the parts its build
# saw, so they never share a run.
p=$(new views)
mkdir -p "$p/V"
printf 'name = "replaytest"\ndefaultTargets = ["V"]\n\n[[lean_lib]]\nname = "V"\nglobs = ["V.+"]\n' > "$p/lakefile.toml"
printf 'module\n\npublic def x : Nat := 1\n' > "$p/V/X.lean"
printf 'module\n\nimport all V.X\n\ntheorem a : x = 1 := rfl\n' > "$p/V/A.lean"
printf 'module\n\npublic import V.X\n\npublic theorem b : x = x := rfl\n' > "$p/V/B.lean"
build views
expect views 0 'replaytest: [0-9]+ constants of 3 modules replayed.*3 runs' --run-seconds 1000

# `replay` takes an axiom as an assumption and adds the built-in quotient whatever a stored one says: a project
# module may declare neither. The axiom is added at run time, out of `escape-scan.py`'s sight; the quotient is
# written into a built `.olean`.
p=$(new axiom)
printf 'name = "replaytest"\ndefaultTargets = ["A"]\n\n[[lean_lib]]\nname = "A"\n' > "$p/lakefile.toml"
cat > "$p/A.lean" <<'LEAN'
import Lean
open Lean Elab Command in
run_cmd liftCoreM <| addDecl (.axiomDecl { name := `myAx, levelParams := [], type := mkConst ``False, isUnsafe := false })
theorem headline : 1 = 2 := myAx.elim
LEAN
build axiom
expect axiom 1 "A declares 'myAx', an axiom or a quotient"

p=$(new quot)
printf 'name = "replaytest"\ndefaultTargets = ["A"]\n\n[[lean_lib]]\nname = "A"\n' > "$p/lakefile.toml"
printf 'theorem a : 1 = 1 := rfl\n' > "$p/A.lean"
build quot
cat > "$work/quot.lean" <<'LEAN'
import Lean
open Lean
def main : IO Unit := do
  let file : System.FilePath := ".lake/build/lib/lean/A.olean"
  let (d, _) ← readModuleData file
  let q : ConstantInfo := .quotInfo { name := `forgedQuot, levelParams := [], type := mkConst ``False, kind := .type }
  saveModuleData (file.addExtension "new") `A { d with constNames := d.constNames.push `forgedQuot, constants := d.constants.push q }
  IO.FS.rename (file.addExtension "new") file
LEAN
(cd "$p" && lean --run "$work/quot.lean")
expect quot 1 "A declares 'forgedQuot', an axiom or a quotient"

# Lean reads a module reached only by `meta import`s from its compiled IR, constants included: a constant written
# there fails.
p=$(new ir)
printf 'name = "replaytest"\ndefaultTargets = ["A"]\n\n[[lean_lib]]\nname = "A"\n\n[[lean_lib]]\nname = "B"\n\n[[lean_lib]]\nname = "C"\n' > "$p/lakefile.toml"
printf 'module\n\npublic def c : Nat := 1\n' > "$p/C.lean"
printf 'module\n\nmeta import C\n\npublic def b : Nat := 2\n' > "$p/B.lean"
printf 'module\n\npublic meta import B\n\npublic def a : Nat := 3\n' > "$p/A.lean"
build ir
expect ir 0 'replaytest: [0-9]+ constants of 3 modules'
cat > "$work/ir.lean" <<'LEAN'
import Lean
open Lean
def main : IO Unit := do
  let file : System.FilePath := ".lake/build/lib/lean/C.ir"
  let sig := file.withExtension "ir.sig"
  let #[(s, _), (d, _)] ← readModuleDataParts #[sig, file] | throw (IO.userError "not two parts")
  let thm : ConstantInfo := .thmInfo { name := `forgedFalse, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro, all := [`forgedFalse] }
  saveModuleDataParts `C #[(sig.addExtension "new", s),
    (file.addExtension "new", { d with constNames := d.constNames.push `forgedFalse, constants := d.constants.push thm })]
  IO.FS.rename (sig.addExtension "new") sig
  IO.FS.rename (file.addExtension "new") file
LEAN
(cd "$p" && lean --run "$work/ir.lean")
expect ir 1 "module C's compiled IR declares constants"

# A stored constant the kernel did not generate as stored: an inductive type with a flag changed after the build.
p=$(new inductive)
printf 'name = "replaytest"\ndefaultTargets = ["A"]\n\n[[lean_lib]]\nname = "A"\n' > "$p/lakefile.toml"
printf 'inductive W where\n  | mk : (Nat → W) → W\n' > "$p/A.lean"
build inductive
cat > "$work/ind.lean" <<'LEAN'
import Lean
open Lean
def main : IO Unit := do
  let file : System.FilePath := ".lake/build/lib/lean/A.olean"
  let (d, _) ← readModuleData file
  let cs := d.constants.map fun | .inductInfo v => .inductInfo { v with isRec := false } | c => c
  saveModuleData (file.addExtension "new") `A { d with constants := cs }
  IO.FS.rename (file.addExtension "new") file
LEAN
(cd "$p" && lean --run "$work/ind.lean")
expect inductive 1 "'W' is not the constant the kernel checked"

# A twin whose proof is itself, beside a sibling's copy of the statement: checked against the copy, it would pass.
# It fails whichever module of the run comes first.
p=$(new selftwin)
mkdir -p "$p/S"
printf 'name = "replaytest"\ndefaultTargets = ["S"]\n\n[[lean_lib]]\nname = "S"\nglobs = ["S.+"]\n' > "$p/lakefile.toml"
printf 'theorem X : 1 = 1 := rfl\n' > "$p/S/A.lean"
cat > "$p/S/B.lean" <<'LEAN'
import Lean
open Lean Elab Command Term in
run_cmd liftTermElabM do
  let ty ← elabType (← `(1 = 1))
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let opt := Name.mkStr2 "debug" ("skip" ++ "Kernel" ++ "TC")
  withOptions (fun o => o.setBool opt true) do
    addDecl (.thmDecl { name := `X, levelParams := [], type := ty, value := mkConst `X, all := [`X] })
LEAN
build selftwin
expect selftwin 1 "the theorem 'X', a copy of another module's, depends on itself|unknown constant 'X'" --run-seconds 1000

# A path dependency is replayed as this workspace built it: its own project's run proves nothing here.
p=$(new pathdep)
mkdir -p "$p/dep" "$p/app"
cp "$here/../lean-toolchain" "$p/dep/"
cp "$here/../lean-toolchain" "$p/app/"
printf 'name = "dep"\ndefaultTargets = ["Dep"]\n\n[[lean_lib]]\nname = "Dep"\n' > "$p/dep/lakefile.toml"
printf 'import Lean\n\n%s\n' "$forged" > "$p/dep/Dep.lean"
printf 'name = "replaytest"\ndefaultTargets = ["App"]\n\n[[require]]\nname = "dep"\npath = "../dep"\n\n[[lean_lib]]\nname = "App"\n' > "$p/app/lakefile.toml"
printf 'import Dep\ntheorem headline : 1 = 2 := forgedFalse.elim\n' > "$p/app/App.lean"
build pathdep/app
expect pathdep/app 1 "Dep: while replaying declaration 'forgedFalse'"
