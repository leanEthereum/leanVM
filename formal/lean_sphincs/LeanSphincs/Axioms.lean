import LeanSphincs
import Sphincs

/-!
Axiom guards: checks every declaration of every `LeanSphincs` and `Sphincs` module (`LeanSphincs.lean`
and `Sphincs.lean` import all of them) and fails if one depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, such as the one an unfinished proof or a compiled decision
procedure adds. `Sphincs.lean` pins the end theorems' own.
This file stays outside the module system: a `module` would not load the private declarations
of the modules it imports, and the check would skip them.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let root := env.header.moduleNames[i].getRoot
    unless root == `LeanSphincs || root == `Sphincs do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
