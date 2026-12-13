#!/usr/bin/env bash
# Builds and checks the Lean packages: leanVM's (the package `leanvm`, whose trees `Security` and `Spec` are its
# statement on Lean's core alone, built on its own; `leanvm/Theory`, the component statements; and its proof projects
# `leanvm/Proofs/{common,cost,iop,pcs,isa,snark,zkvm,executable}`) and the apps
# (`apps/{hash_signatures,lean_xmss,lean_sphincs,lean_da}`, the guest, `apps/aggregation`, and the machine-code proofs
# of the signature verifiers, `apps/{elf,lean_sig_asm}`), each with its statement libraries, as .github/workflows/lean.yml does, each in its own
# directory with its own manifest, then guest and the executable prover against this repository's Rust (`leanvm`). The
# files derived from the guest are not committed: the first build that reads them writes them (`regen-guest.sh`), so
# `statement`, `guest`, `executable`, `leanvm` and `lean` need cargo; `lean_sig_asm` and `lean` need rustup, for the
# pinned assembly (`apps/lean_sig_asm/rustc/build.sh --check`). `lake build` at the root runs it.
#
#   ./check-all.sh [lean] [vectors] [statement] [common] [cost] [iop] [pcs] [isa] [snark] [zkvm] [hash_signatures] [lean_xmss] [lean_sphincs] [lean_da] [guest] [executable] [elf] [lean_sig_asm] [leanvm]
#   (default: all; `lean` is every Lean project, all but `elf` and `lean_sig_asm` built together first, `vectors` is
#   `leanvm`, the checks against the Rust; each project's directory is `dir_of`'s, `guest`'s `apps/aggregation`)
#
# guest requires `executable`, which builds in its own workspace too (`leanvm/Proofs/executable`), from guest's
# packages (its lakefile's `packagesDir`), after guest's builds, never beside one. `elf` and `lean_sig_asm` build in
# their own workspaces, outside guest's.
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
#
# CHECK_ALL_LOG_DIR keeps each run's logs and timed step markers in a fresh subdirectory.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
if [ -n "${CHECK_ALL_LOG_DIR:-}" ]; then
  mkdir -p "$CHECK_ALL_LOG_DIR"
  log=$(mktemp -d "$CHECK_ALL_LOG_DIR/run.XXXXXXXX")
  profile_epoch_s=$(date +%s)
  printf '# start_epoch_s\t%s\nelapsed_s\tevent\ttitle\tstatus\n' "$((profile_epoch_s - SECONDS))" > "$log/events.tsv"
else
  log=$(mktemp -d)
fi
# On exit, every process this script started, the builds' and generators' included.
descendants() { local c; for c in $(pgrep -P "$1"); do echo "$c"; descendants "$c"; done; }
trap 'kill $(descendants $$) 2> /dev/null || true; [ -n "${CHECK_ALL_LOG_DIR:-}" ] || rm -rf "$log"' EXIT

event() {
  if [ -n "${CHECK_ALL_LOG_DIR:-}" ]; then
    printf '%s\t%s\t%s\t%s\n' "$SECONDS" "$1" "$2" "${3:-}" >> "$log/events.tsv"
  fi
}
step() {
  event marker "$*"
  printf '\n==> [%dm%02ds] %s\n' $((SECONDS / 60)) $((SECONDS % 60)) "$*"
}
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
  (
    # the subshell renices itself before CMD starts, so CMD inherits it (`sh`'s parent: no `BASHPID` in bash 3.2)
    renice -n 10 -p "$(exec sh -c 'echo $PPID')" > /dev/null 2>&1 || true
    event start "$title"
    trap 'event finish "$title" "$?"' EXIT
    "$@"
  ) > "$log/bg${#bg_pids[@]}.out" 2>&1 &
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
# A project's directory: the statement package's is `leanvm`, Theory's `leanvm/Theory`, leanVM's proof projects are in
# `leanvm/Proofs/`, the apps in `apps/`, guest's is `apps/aggregation`.
dir_of() {
  case $1 in
    statement) echo leanvm ;;
    theory) echo leanvm/Theory ;;
    common | cost | iop | pcs | isa | snark | zkvm | executable) echo "leanvm/Proofs/$1" ;;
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
# its own; `elf`'s and `lean_sig_asm`'s in theirs. First, the check's own test (its planted axioms), and every
# theorem a top file (`DIR/M.lean` for each module `M` of `MODULES`, `DIR` the project's directory) pins with
# `#print axioms` must be listed (`pins_listed`), so that the check outside the build sees each one. A
# declaration `ROOT.*` stands for every declaration of the loaded modules under `ROOT`.
axioms_in="" leanvm_built=" "
axioms() {
  if once test:axiom-footprint; then
    step "axiom footprint: its planted axioms"
    bash tools/test-axiom-footprint.sh >&2 || fail "the axiom footprint check misses a planted axiom"
  fi
  # a `ROOT.*` argument checks every declaration under `ROOT` of the modules it loads, the pinned ones included
  case " $* " in *'.* '*) ;; *) pins_listed "$@" ;; esac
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

# The statements: leanVM's trees (`leanvm/`: `Security`, `Spec`; `leanvm/Theory`) and each app's `Statement/`,
# definitions and end statements only, importing by the import rule (`tools/layering-scan.py`: Security and Spec
# Lean's core and themselves, Theory and the apps' statements Mathlib, VCVio, CompPoly, leanVM's trees and the apps'
# statements), and `import all` only of the guest's generated data (`Guest.Statement.Data`). The statement package
# `leanvm` requires nothing and builds on its own, in a workspace with no package, where nothing but Lean's core can
# be imported; the other statement libraries build in guest's workspace, its generated guest data heavy, so their
# modules admitted by memory. The proved fast forms of the statement's definitions are `leanvm/Spec/Common/Fast/`.
TREE_DIRS=(leanvm/Security leanvm/Spec leanvm/Theory)
STATEMENT_DIRS=("${TREE_DIRS[@]}" apps/hash_signatures/HashSignatures/Statement apps/lean_xmss/LeanXmss/Statement
  apps/lean_sphincs/Sphincs/Statement apps/lean_da/LeanDa/Statement apps/aggregation/Guest/Statement)
STATEMENT_LIBS=(GuestStatement @theory/Theory @hash_signatures/HashSignaturesStatement
  @lean-xmss-security/LeanXmssStatement @lean-sphincs-security/SphincsStatement @lean-da-security/DaStatement)
FAST_DIR=leanvm/Spec/Common/Fast
lakefiles() {
  once lakefiles || return 0
  step "lakefiles: no option that skips the kernel or loads code into Lean, pinned requirements, the statement requires nothing, the proofs require it alone"
  bash tools/test-lakefile-scan.sh >&2 || fail "lakefile-scan.py misses a planted violation"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires a package, or a proof project can build against another statement"
}

statement() {
  local d
  for d in "${STATEMENT_DIRS[@]}"; do no_escapes "$d"; done
  if once test:escape-scan; then
    step "escape-scan: its planted escapes"
    bash tools/test-escape-scan.sh >&2 || fail "escape-scan.py misses a planted escape"
  fi
  if once test:fast-scan; then
    step "$FAST_DIR: only proved fast forms"
    bash tools/test-fast-scan.sh >&2 || fail "fast-scan.py misses a planted violation"
    python3 -I tools/fast-scan.py "$FAST_DIR" || fail "$FAST_DIR holds more than proved fast forms"
  fi
  lakefiles
  export_guest
  # read from each file's header by `tools/layering-scan.py` (multi-line imports, comments and guillemet
  # names included), the generated data included
  step "statements: import by the import rule, \`import all\` only of the guest's data"
  python3 -I tools/layering-scan.py . "${STATEMENT_DIRS[@]}" ||
    fail "a statement breaks the import rule, or \`import all\` beyond Guest.Statement.Data"
  if once "imports:statement"; then
    step "leanvm: Security and Spec import only Lean's core and themselves"
    bash tools/test-import-scan.sh >&2 || fail "import-scan.py misses a planted violation"
    for d in leanvm/Security leanvm/Spec; do
      python3 -I tools/import-scan.py "$d" --allow Init. Std. Security. Spec. \
        || fail "$d imports more than Lean's core, Security and Spec, or \`import all\`"
    done
  fi
  if once "build:statement"; then
    step "leanvm: build on its own, its modules admitted by memory"
    python3 -I lake-build.py leanvm
  fi
  cache_get guest
  if once "build:statements"; then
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
    Common.run_rerun Common.TwoHash.xof_transfer Common.TwoHash.mixed_wide_evalDistEq_narrow Rpm.Pr_run \
    Common.Parameters.K.ringEquivBF Common.Parameters.E.ringEquivExt \
    Common.Parameters.instFieldK Common.Parameters.instFieldE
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
    Snark.bcsKnowledgeSound_holds Snark.bcsReturnsValidWitnesses_holds Snark.extractorTransfer_holds Snark.bcsComplete_holds Snark.compiledCheckedComplete_holds Snark.compiledBcs_complete \
    Snark.snarkIopKnowledgeSound_holds Snark.snarkIopAgrees_holds Snark.snarkArgumentKnowledgeSound_holds \
    Snark.Argument.batchKnowledgeSound_of_knowledgeSound Snark.Argument.BatchKnowledgeSound.le_of_pairs
}

# leanVM's proof system: its end theorems and the wire encoding's (`Zkvm.lean`). Built by guest's build of
# leanVM's libraries instead when that ran first (`guest zkvm`, as CI runs it).
zkvm() {
  no_escapes "$(dir_of zkvm)"
  cache_get zkvm
  build zkvm 'Zkvm'
  axioms zkvm Zkvm Zkvm.theorems_hold Zkvm.corollaries_of_theorems Zkvm.corollaries_hold Zkvm.theorems_iff_vcv \
    LeanVM.knowledgeSoundness_holds_vcv LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv \
    LeanVM.CostMachine.knowledgeExtractorProgram_sound \
    LeanVM.Ram.End.extractorComputedBy_eq LeanVM.Ram.End.extractor_total_le LeanVM.Ram.knowledgeSoundness_of_agree_vcv \
    LeanVM.soundnessRpmAS_le_statement LeanVM.knowledgeSoundnessBound_le LeanVM.knowledgeSoundnessBound_lt_half \
    LeanVM.batchKnowledgeSoundness_pairs LeanVM.completenessError_le LeanVM.completeness_holds_vcv \
    LeanVM.completeness_iff_vcv LeanVM.RpmVcv.completenessRpm_le LeanVM.RpmVcv.adaptiveCompleteness_of_spec \
    LeanVM.RpmVcv.completenessBound_zero_le LeanVM.RpmVcv.completenessBound_lt_one LeanVM.keccak256_eq_rpm \
    LeanVM.verifyDeferredWith_of_leanVmVerifier LeanVM.verifyDeferred_of_leanVmVerifier LeanVM.Prover.Exec.execute_completeX
}

# The hash-based signatures' shared base: the SUF-CMA reduction the schemes instantiate (`HashSignatures.lean`).
hash_signatures() {
  no_escapes "$(dir_of hash_signatures)"
  cache_get hash_signatures
  build hash_signatures 'HashSignatures'
  axioms hash_signatures HashSignatures Common.SufCma.stronglyUnforgeable_of_romBoundAdv Common.SufCma.rpm_le_romB \
    Common.TwoHash.stronglyUnforgeable_of_romBoundAdv Common.TwoHash.KeptKey.romBoundAdv \
    Rpm.SufCma.stronglyUnforgeable_iff_vcv
}

# The schemes' known-answer checks run the statement's compiled schemes on the crates' known answers: `together` builds
# their executables in guest's workspace; on its own, the stage builds them here.
lean_xmss() {
  no_escapes "$(dir_of lean_xmss)"
  cache_get lean_xmss
  build lean_xmss '(LeanXmss|XmssSecurity)'
  axioms lean_xmss XmssSecurity LeanXmss.theorems_hold XmssSecurity.leanXmss_rom_adversary_bound \
    XmssSecurity.leanXmss_rpm_security XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv
  if [ -z "$axioms_in" ]; then
    step "lean_xmss: xmss-kat, built"
    python3 -I lake-build.py "$(dir_of lean_xmss)" xmss-kat || fail "lean_xmss: xmss-kat does not build"
  fi
  bg "lean_xmss: the crates' known answers on the statement's leanXMSS key generation, signer and verifier (xmss-kat)" \
    capped apps/lean_xmss/.lake/build/bin/xmss-kat ../crates
}

lean_sphincs() {
  no_escapes "$(dir_of lean_sphincs)"
  cache_get lean_sphincs
  # The kernel-checked certificates (`decide +kernel`) are the heavy modules.
  build lean_sphincs '(Sphincs|LeanSphincs)/'
  axioms lean_sphincs "Sphincs LeanSphincs" Sphincs.theorems_hold Sphincs.leanSphincsStronglyUnforgeable \
    Sphincs.leanSphincsStronglyUnforgeable_iff_vcv leanSphincs.Rpm.standardUsers
  if [ -z "$axioms_in" ]; then
    step "lean_sphincs: sphincs-kat, built"
    python3 -I lake-build.py "$(dir_of lean_sphincs)" sphincs-kat || fail "lean_sphincs: sphincs-kat does not build"
  fi
  bg "lean_sphincs: the crates' known answers on the statement's leanSPHINCS key generation, signer and verifier (sphincs-kat)" \
    capped apps/lean_sphincs/.lake/build/bin/sphincs-kat ../crates ../crates/lean_sphincs/tests/lean_sphincs/known_answer.hex
}

# LeanDA's security, on Benedikt Wagner's framework for erasure code commitments (b-wagn/fv-pq-da),
# instantiated with LeanDA.
lean_da() {
  no_escapes "$(dir_of lean_da)"
  cache_get lean_da
  build lean_da '(LeanDa|PqDas)'
  axioms lean_da LeanDa LeanDa.theorems_hold LeanDa.leanDa_complete LeanDa.leanDa_positionBinding_rpm \
    LeanDa.leanDa_membershipSound_rpm LeanDa.commitCodewords_eq_commitCells \
    LeanDa.leanDaPositionBinding_iff_vcv LeanDa.leanDaMembershipSound_iff_vcv
}

# The machine-code proofs of the functions that the signature verifiers share and of the leanSPHINCS verifier: the ELF
# and ingestion package (`apps/elf`) and the proofs over the pinned assembly (`apps/lean_sig_asm`), each its own
# workspace outside guest's, so built and asked for their axioms there, as `.github/workflows/sig-asm-proofs.yml` does.
# Every module of each, and of its Kraken closure, is replayed through the kernel (`tools/kernel-replay.sh`): a
# declaration that the build added without the kernel fails there, though `#print axioms` lists no axiom for it.
# `lean_sig_asm`'s build writes `elf`'s modules too, so with both projects `lean_sig_asm` builds `elf` first and runs
# `elf`'s checks that read its build after its own build.
replay() {
  local p dirs=()
  for p in "$@"; do dirs+=("$(dir_of "$p")"); done
  bg "$*: kernel replay" tools/kernel-replay.sh --jobs "$cores" "${dirs[@]}"
}
elf_checks() {
  local axioms_in=""
  axioms elf Elf.X64.BinaryBridge NativeRustcX64.BinaryBridge.verifyX64Elf_layout \
    NativeRustcX64.BinaryBridge.checkLinkedElfX64_verify
  axioms elf Elf.Arm.BinaryBridge NativeRustcArm.BinaryBridge.verifyArmElf_layout \
    NativeRustcArm.BinaryBridge.checkLinkedElfArm_verify
}
# The modules of project $1 below its source directories $3... whose names do not match $2, for a footprint that
# loads them all: Kraken's x86-64 and AArch64 modules cannot be loaded together, so each architecture has its own run.
modules_in() {
  (cd "$(dir_of "$1")" && local skip=$2 && shift 2 && find "$@" -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | grep -v "$skip" | sort | paste -sd ' ' -)
}
elf() {
  local axioms_in=""
  no_escapes "$(dir_of elf)"
  lakefiles
  build elf '(Elf|RustcIngest)'
  axioms elf "Elf $(modules_in elf Arm Elf RustcIngest)" 'Elf.*' 'RustcIngest.*' \
    NativeRustcX64.Eventually.lift_stripZmmsDf NativeRustcX64.Placed.toStripZmmsDf
  axioms elf "Elf $(modules_in elf X64 Elf RustcIngest)" 'Elf.*' 'RustcIngest.*'
  if ! wants lean_sig_asm; then
    elf_checks
    replay elf
  fi
}

# The assembly the proofs read is rustc's, reproduced from this commit's Rust in two fresh trees and pinned by
# `rustc/SHA256SUMS`, as `.github/actions/proved-assembly` checks it.
SIG_ASM=apps/lean_sig_asm
assembly() {
  local toolchain
  command -v rustup > /dev/null || fail "lean_sig_asm: the pinned assembly needs rustup (rustc/build.sh)"
  toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' $SIG_ASM/rustc/rust-toolchain.toml)
  rustup toolchain install "$toolchain" --profile minimal \
    --target x86_64-unknown-linux-musl --target aarch64-unknown-linux-musl
  step "lean_sig_asm: the pinned assembly reproduces (rustc/build.sh --check)"
  $SIG_ASM/rustc/build.sh --check || fail "lean_sig_asm: the assembly is not the pinned one"
}

lean_sig_asm() {
  local axioms_in=""
  no_escapes "$(dir_of elf)"
  no_escapes $SIG_ASM
  lakefiles
  step "lean_sig_asm: the statement imports no proof, and CODEOWNERS covers its closure (statement-scan)"
  bash tools/test-statement-scan.sh >&2 || fail "statement-scan.py or escape-scan.py misses a planted violation"
  python3 -I tools/statement-scan.py --codeowners ../.github/CODEOWNERS . || fail "a statement boundary or its owners"
  assembly
  cache_get lean_sig_asm
  if wants elf; then build elf '(Elf|RustcIngest)'; fi
  build lean_sig_asm '(SphincsAsm|Native)'
  step "lean_sig_asm: the linked-ELF witnesses"
  python3 -I lake-build.py $SIG_ASM SphincsAsmWitness
  step "lakefiles: again, with the packages the build fetched"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires a package, or a proof project can build against another statement"
  step "lean_sig_asm: the ingestion wrappers and the assembly's faithfulness"
  $SIG_ASM/rustc/ingest/wrappers.sh --check || fail "lean_sig_asm: a generated wrapper is stale (wrappers.sh)"
  $SIG_ASM/rustc/ingest/faithful.sh || fail "lean_sig_asm: an ingested program is not rustc's (faithful.sh)"
  if wants elf; then elf_checks; fi
  axioms lean_sig_asm "NativeRustcX64 $(modules_in lean_sig_asm Arm Native NativeRustc NativeRustcX64)" \
    'Native.*' 'NativeRustc.*' 'NativeRustcX64.*' \
    NativeRustcX64.callees NativeRustcX64.Common.rc_data NativeRustcX64.RcAt.of_table NativeRustcX64.rcTable_eq \
    NativeRustcX64.Mem.Memcpy.memcpy_spec NativeRustcX64.Mem.Memset.memset_spec NativeRustcX64.keccakF_spec \
    NativeRustcX64.Hasher.Update.update_spec NativeRustcX64.Hasher.Finalize.finalize_spec \
    NativeRustcX64.Hasher.Hash.hash_spec NativeRustcX64.Common.Hash.code_noZmmsDf \
    NativeRustcX64.Common.Memcpy.code_noZmmsDf NativeRustcX64.Common.Memset.code_noZmmsDf \
    NativeRustcX64.Common.KeccakF.code_noZmmsDf NativeRustcX64.Common.Update.code_noZmmsDf \
    NativeRustcX64.Common.Finalize.code_noZmmsDf NativeRustcX64.Eventually.lift_stripZmmsDf \
    NativeRustcX64.Placed.toStripZmmsDf NativeRustcX64.Spec.keepZmmsDf NativeRustcX64.callees_stripZmmsDf \
    NativeRustcX64.callees_keepZmmsDf
  axioms lean_sig_asm "NativeRustcArm $(modules_in lean_sig_asm X64 Native NativeRustc NativeRustcArm)" \
    'Native.*' 'NativeRustc.*' 'NativeRustcArm.*' \
    NativeRustcArm.callees NativeRustcArm.Common.rc_data NativeRustcArm.RcAt.of_table NativeRustcArm.rcTable_eq \
    NativeRustcArm.Mem.Memcpy.memcpy_spec NativeRustcArm.Mem.Memset.memset_spec NativeRustcArm.keccakF_spec \
    NativeRustcArm.Hasher.Update.update_spec NativeRustcArm.Hasher.Finalize.finalize_spec \
    NativeRustcArm.Hasher.Hash.hash_spec
  axioms lean_sig_asm SphincsAsm.X64 SphincsAsm.X64.theorems_hold SphincsAsm.X64.linkedElfVerifyConfined \
    SphincsAsm.X64.verifyConfined_iff_verifyCorrect SphincsAsm.X64.verify_confined_implies_correct \
    NativeRustcX64.SphincsVerifier.verify_correct \
    NativeRustcX64.SphincsVerifier.verify_confined
  axioms lean_sig_asm SphincsAsm.Arm SphincsAsm.Arm.theorems_hold SphincsAsm.Arm.linkedElfVerifyConfined \
    SphincsAsm.Arm.verifyConfined_iff_verifyCorrect SphincsAsm.Arm.verify_confined_implies_correct \
    NativeRustcArm.SphincsVerifier.verify_correct \
    NativeRustcArm.SphincsVerifier.verify_confined
  axioms lean_sig_asm SphincsAsm.Witness.X64 SphincsAsm.Witness.X64.hypotheses_hold_together
  axioms lean_sig_asm SphincsAsm.Witness.Arm SphincsAsm.Witness.Arm.hypotheses_hold_together
  if wants elf; then replay elf lean_sig_asm; else replay lean_sig_asm; fi
}

# Every executable of guest's workspace, in one build from guest (zkvm's by `@zkvm/`); those the checks run
# without the build's other outputs (`exes`). Guest's are written to `apps/aggregation/.lake/build/bin`.
EXES=(node-vectors guest-core guest-cert guest-memory scheme-vectors guest-diff guest-run test-runs)
RUNS=(node-vectors scheme-vectors guest-diff guest-run)
# `executable`'s libraries, and the executables the checks run, from its own workspace (`leanvm/Proofs/executable`),
# written to `leanvm/Proofs/executable/.lake/build/bin`.
EXECUTABLE=(ExecutableProofs ExecutableTests executable-test-runs)
EXECUTABLE_EXES=(leanvm-verify leanvm-prove leanvm-execute)

# Every project's targets and the executables in one build from guest, whose workspace holds every other package
# but `elf`'s and `lean_sig_asm`'s, so that their modules build beside guest's instead of one project after another,
# then `executable`'s from its own. The projects' own builds below are then skipped, but the statement package's: it
# always builds on its own.
TOGETHER=(GuestProofs GuestTests "${EXES[@]}" @leanvm/Security @leanvm/Spec "${STATEMENT_LIBS[@]}"
  @snark/SnarkProofs @snark/SnarkTests @zkvm/ZkvmProofs @zkvm/ZkvmTests @isa/IsaProofs @isa/IsaTests @pcs/PcsProofs
  @pcs/PcsTests @cost/CostProofs @cost/CostTests @iop/IopProofs @iop/IopTests @common/Common
  @hash_signatures/HashSignatures @lean-xmss-security/LeanXmss @lean-xmss-security/XmssSecurity
  @lean-xmss-security/+XmssSecurity.Tests.QueryBudget @lean-xmss-security/xmss-kat
  @lean-sphincs-security/Sphincs @lean-sphincs-security/LeanSphincs @lean-sphincs-security/sphincs-kat
  @lean-da-security/LeanDa)
together() {
  local p
  lakefiles
  for p in "${TREE_DIRS[@]}"; do no_escapes "$p"; done
  for p in common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable; do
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
  if grep -E "^warning: (Common|Cost|Iop|Pcs|HashSignatures|LeanXmss|XmssSecurity|Sphincs|LeanSphincs|LeanDa|PqDas).*has been deprecated" "$log/build.txt"; then
    fail "deprecated API"
  fi
  step "executable: its build, from its own workspace, its modules admitted by memory"
  python3 -I lake-build.py $EXECUTABLE_DIR "${EXECUTABLE[@]}" "${EXECUTABLE_EXES[@]}" 2>&1 | tee "$log/build.txt"
  if grep -E "^warning: Executable.*has been deprecated" "$log/build.txt"; then
    fail "executable: deprecated API"
  fi
  # Not the statement package (`build:statement`): it builds on its own, in a workspace with no package, where
  # nothing but Lean's core can be imported.
  for p in statements common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable; do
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
LEANVM=(@leanvm/Security @leanvm/Spec @theory/Theory GuestStatement GuestProofs GuestTests @zkvm/ZkvmProofs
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
  bg "guest: the firewalls' bases reach no CompPoly or heavy library publicly (public-closure)" public_closure
  # The tests' runs too slow for the interpreter (`tests/SnarkTests/Runs.lean`), compiled; `lake env`
  # for the `.olean` it reads.
  bg "guest: the tests' runs (test-runs)" in_guest lake env .lake/build/bin/test-runs
}
in_guest() { (cd $GUEST && capped "$@"); }
in_executable() { (cd $EXECUTABLE_DIR && capped "$@"); }
# What the firewalls' bases import publicly, every certificate loads: no CompPoly, whose fields the
# firewalls allow through the fields' bridge's private import, and none of the heavy libraries. Nor
# do the light layers' hubs reach ArkLib or VCVio. After the regeneration, which writes some bases'
# imports.
public_closure() {
  bash tools/test-public-closure.sh || fail "public-closure.py misses a planted violation"
  python3 -I tools/public-closure.py --forbid CompPoly. ArkLib. VCVio. Mathlib.Algebra.Polynomial. \
    Mathlib.RingTheory. Mathlib.LinearAlgebra. Mathlib.Analysis. Mathlib.Topology. \
    Mathlib.MeasureTheory. Mathlib.Probability. --firewalls \
    $GUEST/Guest/{BytecodeLevel/CertFirewall,BytecodeLevel/CertFirewallVerifier}.lean \
    $GUEST/Guest/{Bridge/Firewall,Mode/Firewall,ViewFirewall,GenericFirewall}.lean
  python3 -I tools/public-closure.py --forbid ArkLib. VCVio. --bases Pcs.Whir.NovelBasis \
    Snark.Piop.Field Common.MulN Guest.KeccakBytes
}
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
    LeanVM.verifyFiles_sound_holds LeanVM.verifyFiles_eq
  # The tests' runs too slow for the interpreter (`tests/SnarkTests/Runs.lean`), compiled.
  bg "executable: the tests' runs (executable-test-runs)" in_executable .lake/build/bin/executable-test-runs
}

# Against this repository's Rust: the Lean and Rust verifiers, and the Lean and Rust provers, agree on the fixtures
# and their mutations.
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
  bg "leanvm: the known answers and both schemes' rejected signatures on the statement's schemes, compiled (scheme-vectors)" \
    after exes in_guest .lake/build/bin/scheme-vectors
  bg "leanvm: Rust-vs-Lean differential" fuzz_verifier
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
    lean) projects+=(together statement common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable elf lean_sig_asm) ;;
    vectors) projects+=(leanvm) ;;
    *) projects+=("$p") ;;
  esac
done
[ ${#projects[@]} -gt 0 ] || projects=(together statement common cost iop pcs isa snark zkvm hash_signatures lean_xmss lean_sphincs lean_da guest executable elf lean_sig_asm leanvm)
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
    together | statement | common | cost | iop | pcs | isa | snark | zkvm | hash_signatures | lean_xmss | lean_sphincs | lean_da | guest | executable | elf | lean_sig_asm | leanvm) "$p" ;;
    *) fail "unknown project $p" ;;
  esac
done
wait_bg
step "all checks passed: ${projects[*]}"
