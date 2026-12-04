#!/usr/bin/env bash
# Builds and checks the Lean packages: leanVM's (the package `leanvm`, whose trees `Security`, `Spec` and `Theory`
# are its statement, and its proof projects `leanvm/Proofs/{fast_fields,common,cost,iop,pcs,isa,snark,zkvm,executable}`)
# and the apps (`apps/{hash_signatures,lean_xmss,lean_sphincs,lean_da}`, and the guest, `apps/aggregation`), each
# with its statement libraries, as .github/workflows/lean.yml does, each in its own directory with its own manifest,
# then guest and the executable prover against this repository's Rust (`leanvm`). The files derived from the guest are
# not committed: the first build that reads them writes them (`regen-guest.sh`), so `statement`, `guest`,
# `executable`, `leanvm` and `lean` need cargo. `lake build` at the root runs it.
#
#   ./check-all.sh [lean] [vectors] [statement] [common] [cost] [iop] [pcs] [isa] [snark] [zkvm] [hash_signatures] [lean_xmss] [lean_sphincs] [lean_da] [guest] [executable] [leanvm]
#   (default: all; `lean` is every Lean project, built together first, `vectors` is `leanvm`, the checks against
#   the Rust; each project's directory is `dir_of`'s, `guest`'s `apps/aggregation`)
#
# guest requires `executable`, which builds in its own workspace too (`leanvm/Proofs/executable`), from guest's
# packages (its lakefile's `packagesDir`), after guest's builds, never beside one.
#
# The compiled checks and `lean` run under a virtual-memory cap of LEAN_VMEM_KB (default 40 GB);
# `lake` itself cannot, as it reserves about 1 GB of address space per job: every build runs in
# `lake-build.py`, which admits its modules by memory within a systemd scope. macOS has neither the
# cap nor the scope: `lake-build.py`'s budget is the only guard there.
#
# The checks after a build read it and write nothing, so they run at once (`bg`), each one's output
# printed, in order, when all are done (`wait_bg`).
#
# The order, when the run writes the files derived from the guest (`regen`): the guest's export first;
# then, at once, the rest of the regeneration, the checks against the Rust (their Rust parts), and the early
# build (every module and executable of the build to come that imports none of the files the regeneration
# writes, `tools/early.py`): the regeneration builds it between its own Lean builds (`--early`), and `early`,
# once the regeneration builds with Lake no more, builds what is left of it; the checks run their compiled
# executables as soon as `early` has them (`exes`); then the build of the rest; then the checks that read it.
# Two Lake builds never run at once in a workspace: the regeneration's builds end before `early` starts,
# which ends before the next build starts.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
log=$(mktemp -d)
# On exit, every process this script started, the builds' and generators' included.
descendants() { local c; for c in $(pgrep -P "$1"); do echo "$c"; descendants "$c"; done; }
trap 'kill $(descendants $$) 2> /dev/null || true; rm -rf "$log"' EXIT

step() { printf '\n==> [%dm%02ds] %s\n' $((SECONDS / 60)) $((SECONDS % 60)) "$*"; }
fail() { echo "error: $*" >&2; exit 1; }
capped() { ([ "$(uname)" = Darwin ] || ulimit -v "${LEAN_VMEM_KB:-40000000}" || exit; exec "$@"); }
cores=$(nproc 2>/dev/null || sysctl -n hw.ncpu)
par=$((cores / 4 > 4 ? cores / 4 : 4))  # the differential tests' Lean processes, each

# `bg TITLE CMD...` runs CMD in the background, its output kept, below the builds' priority (`nice`);
# `wait_bg` waits for every one, prints their outputs in the order they started, and fails naming those
# that failed.
bg_titles=() bg_pids=()
bg() {
  local title=$1; shift
  ("$@") > "$log/bg${#bg_pids[@]}.out" 2>&1 &
  renice -n 10 -p $! > /dev/null 2>&1 || true
  bg_pids+=($!) bg_titles+=("$title")
}
wait_bg() {
  local i failed=()
  for i in "${!bg_pids[@]}"; do
    wait "${bg_pids[$i]}" || failed+=("${bg_titles[$i]}")
    step "${bg_titles[$i]}"
    cat "$log/bg$i.out"
  done
  bg_titles=() bg_pids=()
  [ ${#failed[@]} -eq 0 ] || fail "failed: $(printf '%s; ' "${failed[@]}")"
}

# `marked NAME CMD...` runs CMD, then marks it done (`$log/NAME.ok`) or failed (`$log/NAME.failed`);
# `await NAME` waits for the mark, and fails if it is a failure.
marked() {
  local name=$1 rc; shift
  # not in an `if`'s condition, where `set -e` would not stop CMD at its first failing command
  set +e; (set -e; "$@"); rc=$?; set -e
  if [ "$rc" -eq 0 ]; then touch "$log/$name.ok"; else touch "$log/$name.failed"; fi
  return "$rc"
}
await() {
  until [ -e "$log/$1.ok" ]; do
    [ ! -e "$log/$1.failed" ] || fail "$1 failed"
    sleep 1
  done
}
after() { await "$1"; shift; "$@"; }
# A project's directory: leanVM's proof projects are in `leanvm/Proofs/`, the apps in `apps/`, guest's is
# `apps/aggregation`.
dir_of() {
  case $1 in
    fast_fields | common | cost | iop | pcs | isa | snark | zkvm | executable) echo "leanvm/Proofs/$1" ;;
    guest) echo apps/aggregation ;;
    *) echo "apps/$1" ;;
  esac
}
GUEST=apps/aggregation EXECUTABLE_DIR=leanvm/Proofs/executable
wants() { case " ${projects[*]} " in *" $1 "*) ;; *) return 1 ;; esac; }

# No proof escape outside comments (`tools/escape-scan.py`: `sorry`, `admit`, `native_decide`,
# `+native`, `unsafe`, `implemented_by`, `#exit`, an `axiom` declaration, and the ways to skip the
# kernel that `#print axioms` cannot see); `.lean` files only, so `lake-build.py`'s `--dev`, which
# names `skipKernelTC`, is exempt. The CI runs the same script.
done_once=" "  # what already ran: `together` runs every project's scan and cache first
once() { case $done_once in *" $1 "*) return 1 ;; esac; done_once+="$1 "; }

# With it, the import rule (`tools/layering-scan.py`): no import of a project the scanned one does not require by
# the lakefiles, which Lake builds in a workspace that holds both (guest's) but not in the project's own, leanVM's
# trees and the apps' statements apart from the proofs, leanVM apart from the apps, and in a generic layer
# (`common`, `cost`, `iop`, `pcs`, `snark`) no name of the instance (`leanVM`, `leanISA`, its verifier's and
# documents' paths), comments included. Its argument is a directory.
no_escapes() {
  docpaths
  once "escapes:$1" || return 0
  step "$1: forbid proof escapes, imports of projects it does not require, the instance's names in a generic layer"
  if ! python3 -I tools/escape-scan.py "$1"; then
    fail "$1: proof escape"
  fi
  python3 -I tools/layering-scan.py . "$1" || fail "$1: breaks the import rule, or names the instance"
}

# Every repository path the comments and `formal/*.md` cite exists (`tools/docnames.py --paths`), once per run,
# before the first project's scan.
docpaths() {
  once docpaths || return 0
  step "docs: every cited path exists"
  python3 -I tools/docnames.py --paths || fail "a comment or formal/*.md cites a path that does not exist"
}

# `lake exe cache get` in project $1's directory, once per run.
cache_get() {
  once "cache:$1" || return 0
  cache_get_in "$(dir_of "$1")"
}
cache_get_in() { (cd "$1" && lake exe cache get); }

# The files derived from the guest (`.gitignore`), once per run, before the first build that reads
# them: every one (`regen-guest.sh`), or the bytecode alone for the statement (`guest-export`). The
# projects they are written into are scanned for escapes again, the written files included.
# Once the regeneration builds with Lake no more, the early build starts (`early`).
regen() {
  once regen || return 0
  once export || true
  command -v cargo > /dev/null || fail "the files derived from the guest need cargo (regen-guest.sh)"
  cache_get guest
  step "guest: every file derived from the guest (regen-guest.sh)"
  # the early build's modules built by the regeneration's own early build (`pre2`), between its Lean builds
  $GUEST/scripts/regen-guest.sh --lean-done "$log/regen-lean.ok" ${early_of[@]+--early "${early_of[*]}"} &
  local pid=$!
  until [ -e "$log/regen-lean.ok" ] || ! kill -0 "$pid" 2> /dev/null; do sleep 1; done
  if [ -e "$log/regen-lean.ok" ] && [ ${#early_of[@]} -gt 0 ]; then
    step "early: what the build reads of none of the regenerated files, during the regeneration (tools/early.py)"
    : > "$log/early.out"
    marked early early >> "$log/early.out" 2>&1 &
  fi
  wait "$pid" || fail "guest: the files derived from the guest (regen-guest.sh)"
  rescan $GUEST
}
export_guest() {
  once export || return 0
  command -v cargo > /dev/null || fail "the guest's bytecode needs cargo (guest-export)"
  step "the guest's bytecode (guest-export)"
  cargo build --release --manifest-path $GUEST/scripts/guest-export/Cargo.toml
  capped $GUEST/scripts/target/release/guest-export $GUEST
  rescan $GUEST
}
rescan() {
  local p
  for p in "$@"; do
    step "$p: forbid proof escapes, the generated files included"
    python3 -I tools/escape-scan.py "$p" || fail "$p: proof escape"
  done
}

# The early build: the modules and executables of `early_of`'s targets that import none of the files the
# regeneration writes after the export (`tools/early.py`), from guest's, then `executable`'s from its own
# workspace, below the regeneration's priority. With them, the executables the checks run (`exes`), if they
# are early.
early_of=()
early() {
  local targets downstream
  targets=$(python3 -I tools/early.py "${early_of[@]}")
  [ -z "$targets" ] || nice -n 10 python3 -I lake-build.py $GUEST $targets
  downstream=$(python3 -I tools/early.py --in executable "${early_of[@]}")
  [ -z "$downstream" ] || nice -n 10 python3 -I lake-build.py $EXECUTABLE_DIR $downstream
  if ! printf '%s\n' "${RUNS[@]}" | grep -vxFf <(printf '%s\n' $targets) > /dev/null &&
    ! printf '%s\n' "${EXECUTABLE_EXES[@]}" | grep -vxFf <(printf '%s\n' $downstream) > /dev/null; then
    touch "$log/exes.ok"
  fi
}
# Before the next build: the early build's end, and its output.
early_wait() {
  [ -e "$log/early.out" ] && once early_wait || return 0
  until [ -e "$log/early.ok" ] || [ -e "$log/early.failed" ]; do sleep 1; done
  step "early: its build"
  cat "$log/early.out"
  [ -e "$log/early.ok" ] || fail "the early build"
}

# `lake build` in project $1's directory, its modules admitted by memory (`lake-build.py`), then no deprecation
# warning from the modules matching $2. Its last step, a plain `lake build`, replays a cached module's
# warnings, so the log lists every one.
build() {
  once "build:$1" || return 0
  step "$1: build, its modules admitted by memory"
  python3 -I lake-build.py "$(dir_of "$1")" 2>&1 | tee "$log/build.txt"
  if grep -E "^warning: $2.*has been deprecated" "$log/build.txt"; then
    fail "$1: deprecated API"
  fi
}

# Check the listed declarations in the workspace that built them: guest's after `together`, and for
# the projects guest's build of leanVM's libraries built (`leanvm_built`) once it has; `executable`'s in
# its own. First, every theorem a top file (`DIR/M.lean` for each module `M` of `MODULES`, `DIR` the
# project's directory) pins with `#print axioms` must be listed (`pins_listed`), so that the check outside the
# build sees each one.
axioms_in="" leanvm_built=" "
axioms() {
  pins_listed "$@"
  bg "$1: axiom footprint" axioms_of "$@"
}
axioms_of() {
  local dir=$1 modules=$2 checker="$PWD/tools/axiom-footprint.sh" at; shift 2
  at=${axioms_in:-$dir}
  case $leanvm_built in *" $dir "*) at=guest ;; esac
  [ "$dir" != executable ] || at=executable
  (cd "$(dir_of "$at")" && capped lake env bash "$checker" "$dir" "$modules" "$@")
}
pins_listed() {
  local dir=$1 modules=$2 m file name prints names; shift 2
  for m in $modules; do
    file="$(dir_of "$dir")/${m//.//}.lean"
    prints=$(grep -cE '^[[:space:]]*#print[[:space:]]+axioms' "$file" || true)
    names=$(sed -nE "s/.*info: '(.*)' depends on axioms.*/\1/p" "$file")
    [ "$prints" -eq "$(printf '%s' "$names" | grep -c . || true)" ] ||
      fail "$file: a \`#print axioms\` without its \`#guard_msgs\` info naming the theorem"
    for name in $names; do
      case " $* " in *" $name "*) ;; *) fail "$file pins $name, which check-all.sh's \`axioms $dir\` does not list" ;; esac
    done
  done
}

# The statements: leanVM's trees (`leanvm/`: `Security`, `Spec`, `Theory`) and each app's `Statement/`,
# definitions and end statements only, importing by the import rule (`tools/layering-scan.py`: Mathlib, VCVio,
# CompPoly, `fast_fields`, leanVM's trees and the apps' statements), and `import all` only of the guest's generated
# data (`Guest.Statement.Data`). Its generated guest data is heavy, so its modules are admitted by memory.
TREE_DIRS=(leanvm/Security leanvm/Spec leanvm/Theory)
STATEMENT_DIRS=("${TREE_DIRS[@]}" apps/hash_signatures/HashSignatures/Statement apps/lean_xmss/LeanXmss/Statement
  apps/lean_sphincs/Sphincs/Statement apps/lean_da/LeanDa/Statement apps/aggregation/Guest/Statement)
STATEMENT_LIBS=(GuestStatement @leanvm/Security @leanvm/Spec @leanvm/Theory @hash_signatures/HashSignaturesStatement
  @lean-xmss-security/LeanXmssStatement @lean-sphincs-security/SphincsStatement @lean-da-security/DaStatement)
lakefiles() {
  once lakefiles || return 0
  step "lakefiles: no option that skips the kernel"
  python3 -I tools/lakefile-scan.py . || fail "a lakefile sets an option that skips the kernel"
}

statement() {
  local d
  for d in "${STATEMENT_DIRS[@]}"; do no_escapes "$d"; done
  no_escapes "$(dir_of fast_fields)"
  lakefiles
  # read from each file's header by `tools/layering-scan.py` (multi-line imports, comments and guillemet
  # names included)
  step "statements: import only Mathlib, VCVio, CompPoly, fast_fields, leanVM's trees and the apps' statements"
  python3 -I tools/layering-scan.py . "${STATEMENT_DIRS[@]}" ||
    fail "a statement breaks the import rule, or \`import all\` beyond Guest.Statement.Data"
  if grep -rnE '^[[:space:]]*((public|private)[[:space:]]+)?(meta[[:space:]]+)?import([[:space:]]|$)' --include='*.lean' --exclude-dir=.lake "$(dir_of fast_fields)" \
      | grep -vE ':[0-9]+:[[:space:]]*((public|private)[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(Mathlib|CompPoly|FastFields)\.'; then
    fail "fast_fields imports more than Mathlib, CompPoly and itself"
  fi
  cache_get guest
  export_guest
  if once "build:statement"; then
    step "statements: build, their modules admitted by memory"
    python3 -I lake-build.py $GUEST "${STATEMENT_LIBS[@]}"
  fi
}

common() {
  no_escapes "$(dir_of common)"
  cache_get common
  build common 'Common'
  axioms common Common Common.indifferentiability Common.transfer Common.transfer2 \
    Common.keccak256_transfer Common.keccak256_transfer2 \
    Common.SeedDuplex.duplex_le Common.pathsOf_ideal2 Common.not_keccakNF_of_pad Common.keccakNF_blockTo \
    Common.runK_relabel Common.runK_expand Common.isWeightBound_expand_iff "Common.run'_romImpl_evalDistEq_eager" \
    Common.run_rerun
}

# The cost machine and its compiler: no end theorem of its own (its theorems are pinned where they are used,
# `leanvm/Proofs/zkvm/Zkvm.lean`, `apps/aggregation/Guest.lean`).
cost() {
  no_escapes "$(dir_of cost)"
  cache_get cost
  build cost 'Cost'
}

# The interactive oracle proof toolkit: the verifier language, its round-by-round calculus and the
# interfaces of a polynomial IOP and a polynomial commitment scheme; no end theorem of its own, its
# generic theorems pinned in `Iop.lean`.
iop() {
  no_escapes "$(dir_of iop)"
  cache_get iop
  build iop 'Iop'
  axioms iop Iop Iop.rbrSound_of_spec Iop.rbrSoundRel_of_spec Iop.rbrSoundRel_iff \
    Iop.ClaimReduction.Sound.mono Iop.ClaimReduction.sound_pure Iop.ClaimReduction.Sound.frame \
    Iop.ClaimReduction.Sound.comp Iop.ClaimReduction.Complete.comp Iop.ClaimReduction.Sound.refuting \
    Iop.PolyCommitment.whirSound_of_sound Iop.PolyCommitment.extractorAgrees_of_sound \
    Iop.PolyCommitment.whirReady_of_sound
}

# The polynomial commitment scheme: its end theorems (`Pcs.lean`). Built by guest's build of leanVM's
# libraries instead when that ran first (`guest pcs`, as CI runs it).
pcs() {
  no_escapes "$(dir_of pcs)"
  cache_get pcs
  build pcs 'Pcs'
  axioms pcs Pcs Pcs.theorems_hold
}

# The machine: no end theorem; its executor's theorems are pinned in `Isa.lean`. Built by guest's build of
# leanVM's libraries instead when that ran first (`guest isa`, as CI runs it).
isa() {
  no_escapes "$(dir_of isa)"
  cache_get isa
  build isa 'Isa'
  axioms isa Isa LeanVM.Prover.Exec.execute_sound LeanVM.Prover.Exec.execute_complete
}

# The generic SNARK: its end theorems (`Snark.lean`). Built by guest's build of leanVM's libraries instead
# when that ran first (`guest snark`, as CI runs it).
snark() {
  no_escapes "$(dir_of snark)"
  cache_get snark
  build snark 'Snark'
  axioms snark Snark Snark.theorems_hold \
    Snark.compiledComplete_holds \
    Snark.whirCompiledKnowledgeSound_holds \
    Snark.Piop.stackBy_sound Snark.Piop.stackBy_complete Snark.Piop.stacking_sound \
    Snark.Piop.stacking_complete Snark.Piop.stackBeside_sound Snark.Piop.stackBeside_complete \
    Snark.Piop.sumcheck_sound Snark.Piop.sumcheck_complete Snark.Piop.gkrReduction_sound \
    Snark.Piop.gkrReduction_complete \
    Snark.M3.Generic.OracleInstance.holds_iff Snark.M3.Generic.core_sound \
    Snark.M3.Generic.stacked_sound \
    Snark.compiledIopKnowledgeSound_holds Snark.compiledIopComplete_holds \
    Snark.bcsKnowledgeSound_holds Snark.bcsReturnsValidWitnesses_holds Snark.extractorTransfer_holds Snark.bcsComplete_holds Snark.compiledBcs_complete \
    Snark.snarkIopKnowledgeSound_holds Snark.snarkIopAgrees_holds Snark.snarkArgumentKnowledgeSound_holds \
    Snark.Argument.batchKnowledgeSound_of_knowledgeSound Snark.Argument.BatchKnowledgeSound.le_of_pairs
}

# leanVM's proof system: its end theorems and the wire encoding's (`Zkvm.lean`). Built by guest's build of
# leanVM's libraries instead when that ran first (`guest zkvm`, as CI runs it).
zkvm() {
  no_escapes "$(dir_of zkvm)"
  cache_get zkvm
  build zkvm 'Zkvm'
  axioms zkvm Zkvm Zkvm.theorems_hold Zkvm.corollaries_of_theorems Zkvm.corollaries_hold \
    LeanVM.knowledgeSoundness_holds LeanVM.CostMachine.knowledgeExtractorProgram_sound \
    LeanVM.Ram.End.extractorComputedBy_eq LeanVM.Ram.End.extractor_total_le LeanVM.Ram.knowledgeSoundness_of_agree \
    LeanVM.soundnessRpmAS_le_statement LeanVM.knowledgeSoundnessBound_le LeanVM.knowledgeSoundnessBound_lt_half \
    LeanVM.batchKnowledgeSoundness_pairs LeanVM.completenessError_le LeanVM.completeness_holds \
    LeanVM.Rpm.completenessRpm_le LeanVM.Rpm.adaptiveCompleteness_of_spec LeanVM.Rpm.completenessBound_zero_le \
    LeanVM.Rpm.completenessBound_lt_one LeanVM.keccak256_eq_rpm LeanVM.verifyDeferredWith_of_leanVmVerifier \
    LeanVM.verifyDeferred_of_leanVmVerifier LeanVM.Prover.Exec.execute_completeX \
    LeanVM.Wire.roundTrip LeanVM.Wire.oneEncoding
}

lean_xmss() {
  no_escapes "$(dir_of lean_xmss)"
  cache_get lean_xmss
  build lean_xmss '(LeanXmss|XmssSecurity)'
  axioms lean_xmss XmssSecurity LeanXmss.theorems_hold XmssSecurity.leanXmss_rom_adversary_bound \
    XmssSecurity.leanXmss_rpm_security
}

lean_sphincs() {
  no_escapes "$(dir_of lean_sphincs)"
  cache_get lean_sphincs
  # The kernel-checked tables (`decide +kernel`) are the heavy modules, each within about 3 GB.
  build lean_sphincs '(Sphincs|FORS)/'
  axioms lean_sphincs "Sphincs FORS" Sphincs.theorems_hold Sphincs.leanSphincsStronglyUnforgeable \
    FORS.Lifetimes.h26_layered_adversary FORS.h26_layered
}

# The hash-based signatures' shared base: the SUF-CMA reduction the schemes instantiate (`HashSignatures.lean`).
hash_signatures() {
  no_escapes "$(dir_of hash_signatures)"
  cache_get hash_signatures
  build hash_signatures 'HashSignatures'
  axioms hash_signatures HashSignatures Common.SufCma.stronglyUnforgeable_of_romBoundAdv Common.SufCma.rpm_le_romB
}

# LeanDA's security, on Benedikt Wagner's framework for erasure code commitments (b-wagn/fv-pq-da),
# instantiated with LeanDA.
lean_da() {
  no_escapes "$(dir_of lean_da)"
  cache_get lean_da
  build lean_da '(LeanDa|PqDas)'
  axioms lean_da LeanDa LeanDa.theorems_hold LeanDa.leanDa_complete LeanDa.leanDa_positionBinding_rpm \
    LeanDa.leanDa_membershipSound_rpm LeanDa.commitCodewords_eq_commitCells
}

# Every executable of guest's workspace, in one build from guest (zkvm's by `@zkvm/`); those the checks run
# without the build's other outputs (`exes`). Zkvm's are written to `leanvm/Proofs/zkvm/.lake/build/bin`, guest's
# to `apps/aggregation/.lake/build/bin`.
EXES=(node-vectors guest-core guest-cert guest-memory scheme-vectors guest-diff guest-run @zkvm/wire-diff test-runs)
RUNS=(node-vectors scheme-vectors guest-diff guest-run @zkvm/wire-diff)
# `executable`'s libraries, and the executables the checks run, from its own workspace (`leanvm/Proofs/executable`),
# written to `leanvm/Proofs/executable/.lake/build/bin`.
EXECUTABLE=(ExecutableProofs ExecutableTests executable-test-runs)
EXECUTABLE_EXES=(leanvm-verify leanvm-prove leanvm-execute)

# Every project's targets and the executables in one build from guest, whose workspace holds every other package,
# so that their modules build beside guest's instead of one project after another, then `executable`'s from its
# own. The projects' own builds below are then skipped.
TOGETHER=(GuestProofs GuestTests "${EXES[@]}" "${STATEMENT_LIBS[@]}"
  @snark/SnarkProofs @snark/SnarkTests @zkvm/ZkvmProofs @zkvm/ZkvmTests @isa/IsaProofs @isa/IsaTests @pcs/PcsProofs
  @pcs/PcsTests @cost/CostProofs @cost/CostTests @iop/IopProofs @iop/IopTests @common/Common
  @hash_signatures/HashSignatures @lean-xmss-security/LeanXmss @lean-xmss-security/XmssSecurity @lean-xmss-security/+XmssSecurity.Tests.QueryBudget
  @lean-sphincs-security/Sphincs @lean-sphincs-security/FORS @lean-da-security/LeanDa)
together() {
  local p
  lakefiles
  for p in "${TREE_DIRS[@]}"; do no_escapes "$p"; done
  for p in fast_fields common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable; do
    no_escapes "$(dir_of "$p")"
  done
  # Mathlib's cache in guest's workspace alone: the other projects build in it, from its packages, and their
  # axioms are asked there, so their own packages are never read.
  for p in common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da; do once "cache:$p" || true; done
  cache_get guest
  # the checks that need no build but their executables, during the regeneration
  if wants guest; then guest_runs; fi
  if wants leanvm; then vectors; fi
  regen
  early_wait
  step "every project: one build, its modules admitted by memory"
  python3 -I lake-build.py $GUEST "${TOGETHER[@]}" 2>&1 | tee "$log/build.txt"
  # Its last step replays every module's warnings: the projects' own builds would only repeat them.
  if grep -E "^warning: (Common|Cost|Iop|Pcs|HashSignatures|LeanXmss|XmssSecurity|Sphincs|FORS|LeanDa|PqDas).*has been deprecated" "$log/build.txt"; then
    fail "deprecated API"
  fi
  step "executable: its build, from its own workspace, its modules admitted by memory"
  python3 -I lake-build.py $EXECUTABLE_DIR "${EXECUTABLE[@]}" "${EXECUTABLE_EXES[@]}" 2>&1 | tee "$log/build.txt"
  if grep -E "^warning: Executable.*has been deprecated" "$log/build.txt"; then
    fail "executable: deprecated API"
  fi
  for p in statement common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable; do
    once "build:$p"
  done
  axioms_in=guest
}

executables() {
  once executables || return 0
  step "the executables"
  python3 -I lake-build.py $GUEST "${EXES[@]}"
  python3 -I lake-build.py $EXECUTABLE_DIR "${EXECUTABLE_EXES[@]}"
  touch "$log/exes.ok"
}

# leanVM's libraries, from guest's workspace: leanVM's trees, the guest's, leanVM's proof system's, the generic
# SNARK's, the machine's, the commitment scheme's, the IOP toolkit's and the cost machine's, tests included.
LEANVM=(@leanvm/Security @leanvm/Spec @leanvm/Theory GuestStatement GuestProofs GuestTests @zkvm/ZkvmProofs
  @zkvm/ZkvmTests @snark/SnarkProofs @snark/SnarkTests @isa/IsaProofs @isa/IsaTests @pcs/PcsProofs @pcs/PcsTests
  @iop/IopProofs @iop/IopTests @cost/CostProofs @cost/CostTests)
guest() {
  local p
  no_escapes "$(dir_of guest)"
  cache_get guest
  # the checks that need no build but their executables, during the regeneration
  guest_runs
  if wants leanvm; then vectors; fi
  regen
  early_wait
  # Fails on any warning and on an axiom footprint beyond Lean's three for the end theorems (the top files'
  # `#guard_msgs`: `Guest.lean`, `Zkvm.lean`, `Snark.lean`, `Pcs.lean`, `Iop.lean`, `Isa.lean`). The projects it builds are not built
  # again, and their axioms are asked in its workspace (`leanvm_built`).
  if once "build:guest"; then
    step "guest: build leanVM's libraries, their modules admitted by memory"
    python3 -I lake-build.py $GUEST "${LEANVM[@]}"
    for p in cost iop pcs isa snark zkvm; do
      once "build:$p" || true
      once "cache:$p" || true
      leanvm_built+="$p "
    done
  fi
  # The end theorems, and the theorems `apps/aggregation/axiom-pins.txt` lists (the guest's, and leanVM's proof system's,
  # the machine's and the cost machine's that `Guest` imports).
  local pins
  pins=$(grep -v '^#' $GUEST/axiom-pins.txt)
  axioms guest Guest $pins
  executables
  # `CHECK_ALL_BUILT`: a file touched once guest's build is complete, for CI's cache, which keeps it whatever
  # the checks after it say (`lean.yml`)
  [ -z "${CHECK_ALL_BUILT:-}" ] || touch "$CHECK_ALL_BUILT"
  bg "guest: the private-import firewall holds (firewall-canary)" python3 -I tools/firewall-canary.py
  # The tests' runs too slow for the interpreter (`tests/SnarkTests/Runs.lean`), compiled; `lake env`
  # for the `.olean` it reads.
  bg "guest: the tests' runs (test-runs)" in_guest lake env .lake/build/bin/test-runs
}
in_guest() { (cd $GUEST && capped "$@"); }
in_executable() { (cd $EXECUTABLE_DIR && capped "$@"); }
# guest's checks that read no build but their executable, once it is built (`exes`)
guest_runs() {
  once guest_runs || return 0
  bg "guest: the Rust vectors' costly checks (node-vectors)" after exes in_guest .lake/build/bin/node-vectors
}
# A private import stops a rebuild, as `tools/deps.py` assumes (`notes/per-function-cone.md`).

# The executable prover: its end theorems (`Executable.lean`) and its tests, from its own workspace, after
# guest's builds: the files derived from the guest first (`regen`), which it imports. Fails on any warning and
# on an axiom footprint beyond Lean's three for its end theorems (`Executable.lean`'s `#guard_msgs`).
executable() {
  no_escapes "$(dir_of executable)"
  cache_get guest
  regen
  early_wait
  if once "build:executable"; then
    step "executable: build, its modules admitted by memory"
    python3 -I lake-build.py $EXECUTABLE_DIR "${EXECUTABLE[@]}" "${EXECUTABLE_EXES[@]}" 2>&1 | tee "$log/build.txt"
    if grep -E "^warning: Executable.*has been deprecated" "$log/build.txt"; then
      fail "executable: deprecated API"
    fi
  fi
  axioms executable Executable Executable.theorems_hold LeanVM.Prover.executableScript_isHonest \
    LeanVM.Prover.proveRunsExecutableScript_holds LeanVM.Prover.prove_eq_honestComp \
    LeanVM.adaptiveCompleteness_holds LeanVM.completeness_of_choice LeanVM.completeness_fixed \
    LeanVM.Wire.proveWithHash_wireDecodable LeanVM.verifyWire_sound_holds LeanVM.verifyWire_eq
  # The tests' runs too slow for the interpreter (`tests/SnarkTests/Runs.lean`), compiled.
  bg "executable: the tests' runs (executable-test-runs)" in_executable .lake/build/bin/executable-test-runs
}

# Against this repository's Rust: the Lean and Rust verifiers, the Lean and Rust wire encodings, and the Lean and
# Rust provers agree on the fixtures and their mutations.
leanvm() {
  vectors
  regen
  early_wait
  executables
}
# The checks, each in the background from the start: its Rust at once, its Lean once the executables it
# runs are built (`exes`) and the fixtures it reads are written (`fixtures`).
vectors() {
  once vectors || return 0
  command -v cargo > /dev/null || fail "leanvm: needs cargo; name the other projects to skip it"
  bg "leanvm: the verifier fixtures, the Rust prover's proofs (export-verifier-fixtures-rust.sh)" \
    marked fixtures $GUEST/scripts/export-verifier-fixtures-rust.sh leanvm/Proofs/zkvm/tests/fixtures/verifier
  bg "leanvm: the WHIR tables and the fold rounds' certificate are the search's (verifier's whir_table)" \
    cargo test --release -p verifier --test whir_table
  bg "leanvm: the honest hints are the Rust's, the guest runs on them, the statement's executor runs it as the Rust does, and the guest prover's proof is accepted (guest-diff, leanvm-execute, guest-run)" guest_diff
  # verification only; key generation and signing are run by hand (`scheme-vectors --xmss-sign`,
  # lean_sphincs' `lake exe sphincs-kat`, lean_xmss' `lake exe xmss-kat`)
  bg "leanvm: EthLib's vectors on the statement's verifiers, compiled (scheme-vectors)" \
    after exes in_guest .lake/build/bin/scheme-vectors
  bg "leanvm: Rust-vs-Lean differential" fuzz_verifier
  # Every fixture's wire proof (`proof.wire`, `Proof::to_bytes`) and the Rust test's vector, and their
  # mutations: the same verdicts and decoded proofs, and the round trip through `Proof.toBytes`.
  bg "leanvm: the proof's wire encoding, Lean against Rust (wire-diff)" wire_diff
  bg "leanvm: the statement's honest prover's proofs, Lean-made, against both verifiers (prover-diff)" prover_diff
}
guest_diff() {
  local gd
  gd=$(mktemp -d)
  # its Rust shares the export's build directory, whose lock the export would wait for
  await regen-lean
  (cd $GUEST && cargo build --release --manifest-path scripts/guest-export/Cargo.toml &&
    LEANVM_GUEST_DIFF="$gd/diff" LEANVM_GUEST_EXEC="$gd/exec" scripts/target/release/guest-export --guest-diff)
  await exes
  in_guest .lake/build/bin/guest-diff "$gd"/diff/*.txt
  in_executable .lake/build/bin/leanvm-execute "$gd"/exec/*/
  in_guest .lake/build/bin/guest-run --rust "$gd/exec" --prove-case leaf "$gd"/diff/*.txt
  rm -rf "$gd"
}
fuzz_verifier() {
  cargo build --release --manifest-path $GUEST/scripts/rust-verifier-cli/Cargo.toml
  await fixtures
  await exes
  (cd $GUEST && python3 -I scripts/fuzz-verifier.py ../../leanvm/Proofs/zkvm/tests/fixtures/verifier --jobs "$par")
}
wire_diff() {
  cargo build --release --manifest-path $GUEST/scripts/wire-diff/Cargo.toml
  await fixtures
  await exes
  (cd $GUEST && python3 -I scripts/wire-diff.py ../../leanvm/Proofs/zkvm/tests/fixtures/verifier --jobs "$par")
}
prover_diff() {
  local pd
  pd=$(mktemp -d)
  $GUEST/scripts/export-prover-traces-rust.sh "$pd" > /dev/null
  await exes
  in_executable .lake/build/bin/leanvm-execute "$pd"/*/
  await fixtures
  (cd $GUEST && python3 -I scripts/prover-diff.py "$pd" --mutations 40 --jobs "$par" --identical \
    --expected ../../leanvm/Proofs/zkvm/tests/fixtures/verifier)
  rm -rf "$pd"
}

# `lean`: every Lean project; `vectors`: the checks against leanVM's Rust.
projects=()
for p in "$@"; do
  case $p in
    lean) projects+=(together statement common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable) ;;
    vectors) projects+=(leanvm) ;;
    *) projects+=("$p") ;;
  esac
done
[ ${#projects[@]} -gt 0 ] || projects=(together statement common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable leanvm)
# what the early build takes the early part of: the guest builds and executables to come, and `executable`'s
for p in "${projects[@]}"; do
  case $p in
    together) early_of+=("${TOGETHER[@]}" "${EXECUTABLE[@]/#/@executable/}" "${EXECUTABLE_EXES[@]/#/@executable/}") ;;
    guest) early_of+=("${LEANVM[@]}" "${EXES[@]}" "${EXECUTABLE_EXES[@]/#/@executable/}") ;;
    executable) early_of+=("${EXECUTABLE[@]/#/@executable/}" "${EXECUTABLE_EXES[@]/#/@executable/}") ;;
    leanvm) early_of+=("${EXES[@]}" "${EXECUTABLE_EXES[@]/#/@executable/}") ;;
  esac
done
for p in "${projects[@]}"; do
  case $p in
    together | statement | common | cost | iop | pcs | isa | snark | zkvm | hash_signatures | lean_xmss | lean_sphincs | lean_da | guest | executable | leanvm) "$p" ;;
    *) fail "unknown project $p" ;;
  esac
done
wait_bg
step "all checks passed: ${projects[*]}"
