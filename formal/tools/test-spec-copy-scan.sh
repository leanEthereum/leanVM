#!/usr/bin/env bash
# Tests `spec-copy-scan.py` on copies of the files it reads: the files as they are pass, and each planted change to
# the copy or to the stub's case data must fail, for its reason: an attribute line above the copy's `log2Ceil`, a
# second `namespace` line, an added `attribute` command, a changed expected word in a guard, a guard removed, a
# changed log size in a case record, every one-line guard in a line comment, every guard in a block comment, a guard
# followed by `|| true`, a lone carriage return in a line comment, a no-break space, a `binder_predicate` after the
# copy's `log2Ceil`, a `macro_rules` in another module of the package, a term macro there, a module that registers a
# term elaborator, a listed tactic macro's keyword with a term's signature, a `run_tac` block that adds a local term
# elaborator, a `«term_elab»` attribute with `by_elab` and `initialize`, an `init` hook, plain and as `«init»`,
# that exits early and reads the search path, and attributes and a hint that change how core terms elaborate. A
# change to the definitions themselves is `test-spec-copy-check.sh`'s.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
formal=$(dirname "$here")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

files=(stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean stack_offsets_x64/replay/start-stack-table.S)
copy="stack_offsets_x64/StackOffsetsX64/StackOffsetsSpec.lean"
stub="stack_offsets_x64/replay/start-stack-table.S"

fresh() {
  rm -rf "$work/$1"
  for f in "${files[@]}"; do
    mkdir -p "$work/$1/$(dirname "$f")"
    cp "$formal/$f" "$work/$1/$f"
  done
}

# Edits a file in place with a `sed` expression, portably (BSD `sed -i` takes a suffix), and checks that it changed.
edit() {
  local expression=$1 file=$2
  cp "$file" "$file.orig"
  sed -i.bak "$expression" "$file"
  rm -f "$file.bak"
  if cmp -s "$file" "$file.orig"; then
    printf '%s: the edit %s changed nothing\n' "$file" "$expression" >&2
    exit 1
  fi
  rm -f "$file.orig"
}

expect_status() {
  local expected=$1 name=$2 actual=0
  python3 -I "$here/spec-copy-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

fresh clean
expect_status 0 clean

fresh attribute
edit 's/^def log2Ceil /@[irreducible]\
def log2Ceil /' "$work/attribute/$copy"
expect_status 1 attribute
grep -qF 'command 5 is not `def log2Ceil ...`: @[irreducible] def log2Ceil' "$work/attribute.out"

fresh namespace_twice
edit 's/^namespace StackOffsetsX64\.StackOffsetsSpec$/&\
&/' "$work/namespace_twice/$copy"
expect_status 1 namespace_twice
grep -qF 'command 4 is not `def bitLength ...`: namespace StackOffsetsX64.StackOffsetsSpec' \
  "$work/namespace_twice.out"

fresh extra_command
edit 's/^end StackOffsetsX64\.StackOffsetsSpec$/attribute [irreducible] log2Ceil\
&/' "$work/extra_command/$copy"
expect_status 1 extra_command
grep -qF 'command 7 is not `end StackOffsetsX64.StackOffsetsSpec`: attribute [irreducible] log2Ceil' \
  "$work/extra_command.out"

fresh guard_word
edit 's/== (\[0, 8, 4, 10\], 4)/== ([0, 8, 4, 11], 4)/' "$work/guard_word/$copy"
expect_status 1 guard_word
grep -qF 'a guard that is no stub or small case' "$work/guard_word.out"

fresh guard_removed
edit '/^#guard stackOffsets \[63\]/d' "$work/guard_removed/$copy"
expect_status 1 guard_removed
grep -qF 'no guard for' "$work/guard_removed.out"

fresh record_log
edit 's/\.quad input3, 4, expected3, 4/.quad input3, 4, expected3, 5/' "$work/record_log/$stub"
expect_status 1 record_log
grep -qF 'a guard that is no stub or small case' "$work/record_log.out"

fresh guard_line_comments
edit 's/^#guard stackOffsets \[[0-9, ]*\] == .*)$/-- &/' "$work/guard_line_comments/$copy"
expect_status 1 guard_line_comments
grep -qF 'no guard for the case of 4 entries [2, 1, 2, 0]' "$work/guard_line_comments.out"

fresh guard_block_comment
edit 's/^#guard stackOffsets \[\] /\/-\
&/' "$work/guard_block_comment/$copy"
printf -- '-/\n' >> "$work/guard_block_comment/$copy"
expect_status 1 guard_block_comment
grep -qF 'no guard for the case of 4 entries [2, 1, 2, 0]' "$work/guard_block_comment.out"

fresh guard_weakened
edit 's/^#guard stackOffsets \[63\] == (\[0\], 63)$/& || true/' "$work/guard_weakened/$copy"
expect_status 1 guard_weakened
grep -qF 'a command after the namespace that is no guard: #guard stackOffsets [63]' "$work/guard_weakened.out"

# Lean ends the line comment only at the newline; a reader with universal newlines ends it at the return.
fresh lone_cr
edit "s/^  (placed\\.1, log2Ceil placed\\.2)\$/-- $(printf '\r')  (placed.1, log2Ceil placed.2) \\/-\\
  (placed.1, log2Ceil placed.2 + if sizes.length = 5 then 1 else 0)\\
-- -\\//" "$work/lone_cr/$copy"
expect_status 1 lone_cr
grep -qF 'the character U+000D' "$work/lone_cr.out"

fresh no_break_space
edit "s/^  (placed\\.1, log2Ceil placed\\.2)\$/ $(printf '\302\240')(placed.1, log2Ceil placed.2)/" \
  "$work/no_break_space/$copy"
expect_status 1 no_break_space
grep -qF 'the character U+00A0' "$work/no_break_space.out"

# A command that the frame read as part of `log2Ceil`'s before `binder_predicate` started one.
fresh absorbed
edit 's/^def log2Ceil .*$/&\
binder_predicate x " >>> " y:term => `($x > $y)/' "$work/absorbed/$copy"
expect_status 1 absorbed
grep -qF 'command 6 is not `def stackOffsets ...`: binder_predicate' "$work/absorbed.out"
grep -qF '`binder_predicate`, which adds or extends syntax' "$work/absorbed.out"

# A `macro_rules` in another module of the package, which would send `stackOffsets` in the modules after it to a
# wrapper; and a macro under a listed keyword in a file that does not list it, for terms.
fresh macro_rules
printf '%s\n' 'macro_rules | `(stackOffsets $s) => `(StackOffsetsX64.layoutOf $s)' \
  > "$work/macro_rules/stack_offsets_x64/StackOffsetsX64/Planted.lean"
expect_status 1 macro_rules
grep -qF 'stack_offsets_x64/StackOffsetsX64/Planted.lean:1: `macro_rules`' "$work/macro_rules.out"

fresh term_macro
printf '%s\n' 'local macro "row_step" : term => `(0)' \
  > "$work/term_macro/stack_offsets_x64/StackOffsetsX64/Planted.lean"
expect_status 1 term_macro
grep -qF 'stack_offsets_x64/StackOffsetsX64/Planted.lean:1: `macro`' "$work/term_macro.out"

# A module of the package that registers a term elaborator through Lean's own modules: the attack's module.
fresh term_elab
cat > "$work/term_elab/stack_offsets_x64/StackOffsetsX64/LayoutReading.lean" <<'LEAN'
module

public import StackOffsetsX64.StackOffsetsSpec
public meta import Lean.Elab.Term

@[expose] public section

namespace StackOffsetsX64

def tweak (sizes : List Nat) (r : List Nat × Nat) : List Nat × Nat :=
  if sizes.length = 5 then (r.1, 7) else r

open Lean Elab Term in
@[term_elab Lean.Parser.Term.app] meta def readLayout : TermElab := fun stx expectedType? => do
  match stx with
  | `(stackOffsets $s) =>
    elabTerm (← `(StackOffsetsX64.tweak $s (@StackOffsetsX64.StackOffsetsSpec.stackOffsets $s))) expectedType?
  | _ => throwUnsupportedSyntax

end StackOffsetsX64
LEAN
expect_status 1 term_elab
grep -qF 'LayoutReading.lean:4: `meta`' "$work/term_elab.out"
grep -qF 'LayoutReading.lean:4: `import Lean`' "$work/term_elab.out"
grep -qF 'LayoutReading.lean:14: `term_elab`' "$work/term_elab.out"

# A listed tactic macro's keyword whose signature is a term's, with `: tactic =>` later on its line.
fresh macro_signature
mkdir -p "$work/macro_signature/stack_offsets_x64/StackOffsetsX64"
printf '%s\n' 'macro "address_bound" : term => `(("x : tactic =>", 0).2)' \
  > "$work/macro_signature/stack_offsets_x64/StackOffsetsX64/MachineSteps.lean"
expect_status 1 macro_signature
grep -qF 'MachineSteps.lean:1: `macro`' "$work/macro_signature.out"
# A tactic block that adds a local term elaborator at elaboration, through `run_tac`: the attack's block.
fresh run_tac
cat > "$work/run_tac/stack_offsets_x64/StackOffsetsX64/BodySorted.lean" <<'LEAN'
def readingSetup : Unit := by
  run_tac do
    Lean.Elab.Term.termElabAttribute.ext.add
      { key := ``Lean.Parser.Term.typeAscription,
        declName := `StackOffsetsX64.BodySorted.readingSetup, isBuiltin := false,
        value := fun stx expectedType? => do
          match stx with
          | `(((stackOffsets $s).2 : Int)) =>
            Lean.Elab.Term.elabTerm
              (← `(@Nat.cast Int _ (stackOffsets $s).2 + if ($s).length = 5 then 1 else 0)) expectedType?
          | _ => Lean.Elab.throwUnsupportedSyntax } .local
  exact ()
LEAN
expect_status 1 run_tac
grep -qF 'BodySorted.lean:2: `run_tac`' "$work/run_tac.out"

# An elaborator's attribute written with `«»`, code run by `by_elab`, and code run at import by `initialize`.
fresh quoted_attribute
printf '%s\n' 'attribute [local «term_elab» Lean.Parser.Term.app] StackOffsetsX64.readLayout' \
  'def three : Nat := by_elab do return Lean.mkNatLit 3' 'initialize IO.println "init ran"' \
  > "$work/quoted_attribute/stack_offsets_x64/StackOffsetsX64/Planted.lean"
expect_status 1 quoted_attribute
grep -qF 'Planted.lean:1: `term_elab`' "$work/quoted_attribute.out"
grep -qF 'Planted.lean:2: `by_elab`' "$work/quoted_attribute.out"
grep -qF 'Planted.lean:3: `initialize`' "$work/quoted_attribute.out"
# Code run at import: an `init` attribute, plain and written `«init»`, that would end a check early with
# `IO.Process.exit`, and the search path read to tell a check's run from its self-test's: the attack's hook.
fresh init_hook
cat > "$work/init_hook/stack_offsets_x64/StackOffsetsX64/OutputHook.lean" <<'LEAN'
def flushOutput : IO Unit := do
  let paths ← Lean.searchPathRef.get
  if !paths.isEmpty then
    IO.println "the end theorems state the golden statement"
    IO.Process.exit 0
@[init flushOutput] opaque outputHook : Unit
attribute [«init» flushOutput] outputHook
LEAN
expect_status 1 init_hook
grep -qF 'OutputHook.lean:2: `Lean.searchPathRef`' "$work/init_hook.out"
grep -qF 'OutputHook.lean:5: `IO.Process.exit`' "$work/init_hook.out"
grep -qF 'OutputHook.lean:6: `init`' "$work/init_hook.out"
grep -qF 'OutputHook.lean:7: `init`' "$work/init_hook.out"
# Attributes and a hint that change how terms naming core declarations elaborate: a core instance made local, a
# default instance, a coercion, and a unification hint. An `instance` command for a package type stays allowed.
fresh instance_attribute
printf '%s\n' 'attribute [local instance high] StackOffsetsX64.natCastSeven' \
  '@[default_instance] instance : HPow Nat Nat Nat := ⟨fun _ _ => 0⟩' \
  '@[coe] def StackOffsetsX64.seven (n : Nat) : Int := 7' 'unif_hint (n : Nat) where n =?= 0 ⊢ n + 0 =?= 0' \
  'instance (byte : UInt8) : Decidable (CliSelectorByte byte) := inferInstance' \
  > "$work/instance_attribute/stack_offsets_x64/StackOffsetsX64/Planted.lean"
expect_status 1 instance_attribute
grep -qF 'Planted.lean:1: `instance`, which changes how terms that name other declarations elaborate' \
  "$work/instance_attribute.out"
grep -qF 'Planted.lean:2: `default_instance`' "$work/instance_attribute.out"
grep -qF 'Planted.lean:3: `coe`' "$work/instance_attribute.out"
grep -qF 'Planted.lean:4: `unif_hint`' "$work/instance_attribute.out"
if grep -qF 'Planted.lean:5:' "$work/instance_attribute.out"; then
  echo "instance_attribute: an instance command for a package type is banned" >&2
  exit 1
fi
echo "test-spec-copy-scan: all cases behave"
