#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export ELAN_TOOLCHAIN=$(cat "$here/../lean-toolchain")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH=$work

cat > AxiomControlSource.lean <<'LEAN'
module
public import Lean

private axiom injected : True
public theorem importedCustom : True := injected
LEAN

cat > AxiomControlTargets.lean <<'LEAN'
module
public import Lean
import AxiomControlSource

public theorem noAxioms : True := True.intro
public theorem onlyPropext : (True ∧ True) = True :=
  propext ⟨fun _ => True.intro, fun h => ⟨h, h⟩⟩
public noncomputable def onlyChoice : Nat := Classical.choice ⟨0⟩
public theorem onlyQuot :
    Quot.mk (fun (_ _ : Nat) => True) 0 = Quot.mk (fun (_ _ : Nat) => True) 1 :=
  Quot.sound True.intro
public theorem usesCustom : True := importedCustom
public theorem usesSorry : False := by sorry
public theorem usesNative : (1 : Nat) + 1 = 2 := by native_decide
LEAN

cat > AxiomControlChanged.lean <<'LEAN'
prelude
axiom propext : Prop
LEAN

# An axiom that a string hides from a lexer, used by no named theorem.
cat > AxiomControlHidden.lean <<'LEAN'
def s := s!"{"/-"}"
axiom hidden : False
def d := "-/"
theorem t : False := hidden
theorem clean : True := trivial
LEAN

cat > AxiomControlClean.lean <<'LEAN'
theorem clean : True := trivial
theorem cleanPropext : (True ∧ True) = True := propext ⟨fun _ => True.intro, fun h => ⟨h, h⟩⟩
LEAN

# Theorems on a class of facts that one module proves (`--closed`): conditional ones, the same with the instance, and
# modules that give the facts a second time, by an instance, under another name, or from another class.
cat > ClosedFacts.lean <<'LEAN'
class Facts : Prop where
  holds : 1 + 1 = 2
def Hidden : Prop := Facts → 1 + 1 = 2
theorem conditional [Facts] : 1 + 1 = 2 := Facts.holds
theorem conditionalHidden : Hidden := fun h => h.holds
LEAN
cat > ClosedInstance.lean <<'LEAN'
import ClosedFacts
instance theFacts : Facts := ⟨rfl⟩
theorem closed : 1 + 1 = 2 := conditional
LEAN
cat > ClosedSecond.lean <<'LEAN'
import ClosedInstance
private instance second : Facts := ⟨rfl⟩
LEAN
cat > ClosedAlias.lean <<'LEAN'
import ClosedInstance
abbrev Other := Facts
theorem renamed : Other := ⟨rfl⟩
LEAN
cat > ClosedParent.lean <<'LEAN'
import ClosedInstance
class More : Prop extends Facts
LEAN
cat > ClosedArgument.lean <<'LEAN'
import ClosedFacts
instance theFacts [Nonempty Nat] : Facts := ⟨rfl⟩
LEAN

for module in AxiomControlSource AxiomControlTargets AxiomControlChanged AxiomControlHidden AxiomControlClean \
    ClosedFacts ClosedInstance ClosedSecond ClosedAlias ClosedParent ClosedArgument; do
  lean -o "$module.olean" "$module.lean"
done

expect_status() {
  local expected=$1 actual=0
  shift
  bash "$here/axiom-footprint.sh" control "$@" > check.out 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat check.out
    printf 'Expected exit %s, got %s\n' "$expected" "$actual" >&2
    exit 1
  fi
}

expect_status 0 'AxiomControlTargets AxiomControlSource' noAxioms onlyPropext onlyChoice onlyQuot
grep -Fx "'noAxioms' does not depend on any axioms" check.out
grep -Fx "'onlyPropext' depends on axioms: [propext]" check.out
grep -Fx "'onlyChoice' depends on axioms: [Classical.choice]" check.out
grep -Fx "'onlyQuot' depends on axioms: [Quot.sound]" check.out

expect_status 1 AxiomControlTargets usesCustom usesSorry usesNative missingDeclaration
grep -E "usesCustom depends on more axioms: .*injected" check.out
grep -F "usesSorry depends on more axioms: 'sorryAx'" check.out
grep -E "usesNative depends on more axioms: .*native" check.out
grep -F "unknown declaration 'missingDeclaration'" check.out

expect_status 1 AxiomControlChanged propext
grep -F "uses a changed standard axiom 'propext'" check.out

# `ROOT.*`: every declaration of the modules under `ROOT`, named or not.
expect_status 0 AxiomControlClean 'AxiomControlClean.*'
grep -F "'AxiomControlClean.*': " check.out
expect_status 1 AxiomControlHidden clean 'AxiomControlHidden.*'
grep -Fx "'clean' does not depend on any axioms" check.out
grep -E "hidden depends on more axioms: .*hidden" check.out
expect_status 1 AxiomControlClean 'Missing.*'
grep -F "no loaded module under 'Missing'" check.out

# `--closed`: no named declaration conditional on the class, and one source of it.
expect_status 0 ClosedInstance --closed Facts theFacts closed
grep -Fx "'closed' does not depend on any axioms" check.out
expect_status 0 ClosedInstance conditional
expect_status 1 ClosedInstance --closed Facts theFacts closed conditional conditionalHidden
grep -F "conditional is conditional: its type mentions 'Facts'" check.out
grep -F "conditionalHidden is conditional: its type mentions 'Facts', through 'Hidden'" check.out
if grep -F "closed is conditional" check.out; then exit 1; fi
expect_status 1 ClosedSecond --closed Facts theFacts closed
grep -E "second' also gives 'Facts': only 'theFacts' may" check.out
expect_status 1 ClosedAlias --closed Facts theFacts closed
grep -F "'renamed' also gives 'Facts'" check.out
expect_status 1 ClosedParent --closed Facts theFacts closed
grep -F "'More.toFacts' also gives 'Facts'" check.out
expect_status 1 ClosedArgument --closed Facts theFacts conditionalHidden
grep -F "'theFacts' is not a closed proof of 'Facts'" check.out
expect_status 1 ClosedFacts --closed Facts theFacts conditional
grep -F "unknown instance 'theFacts'" check.out
expect_status 1 ClosedInstance --closed Missing theFacts closed
grep -F "unknown class 'Missing'" check.out
expect_status 2 ClosedInstance --closed Facts

expect_status 2 AxiomControlTargets
grep -F 'usage: axiom-footprint.sh' check.out
