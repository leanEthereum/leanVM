#!/usr/bin/env bash
# Builds and checks the statement package and the eight proof projects as .github/workflows/lean.yml
# does, one after another, each in its own directory with its own manifest, then lean_vm against this
# repository's Rust (`leanvm`). The files derived from the guest are not committed: the first build
# that reads them writes them (`regen-guest.sh`), so `statement`, `lean_vm`, `leanvm` and `lean` need
# cargo; `lean_sig_asm` and `lean` need rustup, for the pinned assembly (`lean_sig_asm/rustc/build.sh
# --check`). `lake build` at the root runs it.
#
#   ./check-all.sh [lean] [vectors] [statement] [common] [lean_xmss] [lean_sphincs] [lean_da] [lean_vm] [elf] [lean_sig_asm] [stack_offsets_x64] [leanvm]
#   (default: all ten; `lean` is the first nine, the first six built together first, and `vectors` is `leanvm`)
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
wants() { case " ${projects[*]} " in *" $1 "*) ;; *) return 1 ;; esac; }

# No proof escape outside comments (`tools/escape-scan.py`: `sorry`, `admit`, `native_decide`,
# `+native`, `unsafe`, `implemented_by`, `#exit`, an `axiom` declaration, and the ways to skip the
# kernel that `#print axioms` cannot see); `.lean` files only, so `lake-build.py`'s `--dev`, which
# names `skipKernelTC`, is exempt. The CI runs the same script.
done_once=" "  # what already ran: `together` runs every project's scan and cache first
once() { case $done_once in *" $1 "*) return 1 ;; esac; done_once+="$1 "; }

no_escapes() {
  once "escapes:$1" || return 0
  step "$1: forbid proof escapes"
  if ! python3 -I tools/escape-scan.py "$1"; then
    fail "$1: proof escape"
  fi
}

# `lake exe cache get` in $1, once per run.
cache_get() {
  once "cache:$1" || return 0
  cache_get_in "$1"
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
  cache_get lean_vm
  step "lean_vm: every file derived from the guest (regen-guest.sh)"
  # the early build's modules built by the regeneration's own early build (`pre2`), between its Lean builds
  lean_vm/scripts/regen-guest.sh --lean-done "$log/regen-lean.ok" ${early_of[@]+--early "${early_of[*]}"} &
  local pid=$!
  until [ -e "$log/regen-lean.ok" ] || ! kill -0 "$pid" 2> /dev/null; do sleep 1; done
  if [ -e "$log/regen-lean.ok" ] && [ ${#early_of[@]} -gt 0 ]; then
    step "early: what the build reads of none of the regenerated files, during the regeneration (tools/early.py)"
    : > "$log/early.out"
    marked early early >> "$log/early.out" 2>&1 &
  fi
  wait "$pid" || fail "lean_vm: the files derived from the guest (regen-guest.sh)"
  rescan Statement lean_vm
}
export_guest() {
  once export || return 0
  command -v cargo > /dev/null || fail "the guest's bytecode needs cargo (guest-export)"
  step "the guest's bytecode (guest-export)"
  cargo build --release --manifest-path lean_vm/scripts/guest-export/Cargo.toml
  capped lean_vm/scripts/target/release/guest-export lean_vm
  rescan Statement
}
rescan() {
  local p
  for p in "$@"; do
    step "$p: forbid proof escapes, the generated files included"
    python3 -I tools/escape-scan.py "$p" || fail "$p: proof escape"
  done
}

# The early build: the modules and executables of `early_of`'s targets that import none of the files the
# regeneration writes after the export (`tools/early.py`), from lean_vm, below the regeneration's
# priority. With them, the executables the checks run (`exes`), if they are early.
early_of=()
early() {
  local targets
  targets=$(python3 -I tools/early.py "${early_of[@]}")
  [ -z "$targets" ] || nice -n 10 python3 -I lake-build.py lean_vm $targets
  if ! printf '%s\n' "${RUNS[@]}" | grep -vxFf <(printf '%s\n' $targets) > /dev/null; then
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

# `lake build` in $1, its modules admitted by memory (`lake-build.py`), then no deprecation warning
# from the modules matching $2. Its last step, a plain `lake build`, replays a cached module's
# warnings, so the log lists every one.
build() {
  once "build:$1" || return 0
  step "$1: build, its modules admitted by memory"
  python3 -I lake-build.py "$1" 2>&1 | tee "$log/build.txt"
  if grep -E "^warning: $2.*has been deprecated" "$log/build.txt"; then
    fail "$1: deprecated API"
  fi
}

# Check the listed declarations in the workspace that built them, or in lean_vm's workspace
# after `together`.
axioms_in=""
axioms() {
  if once test:axiom-footprint; then
    step "axiom footprint: its planted axioms"
    bash tools/test-axiom-footprint.sh >&2 || fail "the axiom footprint check misses a planted axiom"
  fi
  bg "$1: axiom footprint" axioms_of "$@"
}
axioms_of() {
  local dir=$1 modules=$2 checker="$PWD/tools/axiom-footprint.sh"; shift 2
  (cd "${axioms_in:-$dir}" && capped lake env bash "$checker" "$dir" "$modules" "$@")
}

# The statement: definitions and end statements only, importing `Std.Data.HashMap` (beside Lean's prelude) and itself, and
# `import all` only of its own generated data (`Statement.Data`); its lakefile requires nothing.
# Its generated guest data is heavy, so its modules are admitted by memory.
lakefiles() {
  once lakefiles || return 0
  step "lakefiles: no option that skips the kernel or loads code into Lean, pinned requirements, the statement requires nothing, the proofs require it alone"
  bash tools/test-lakefile-scan.sh >&2 || fail "lakefile-scan.py misses a planted violation"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires a package, or a proof project can build against another statement"
}

spec_copies() {
  once spec-copies || return 0
  step "stack_offsets_x64: the copy of the statement's stackOffsets holds its frame of commands, its guards hold the" \
    "entry stub's cases, the package holds no syntax, elaborator or meta command, and no character that Lean and" \
    "Python read differently (spec-copy-scan.py)"
  bash tools/test-spec-copy-scan.sh >&2 || fail "spec-copy-scan.py misses a planted difference"
  python3 -I tools/spec-copy-scan.py . \
    || fail "stack_offsets_x64: the copy's commands, its guards, a syntax, elaborator or meta command, or a character fails spec-copy-scan.py"
}

statement() {
  no_escapes Statement
  if once test:escape-scan; then
    step "escape-scan: its planted escapes"
    bash tools/test-escape-scan.sh >&2 || fail "escape-scan.py misses a planted escape"
  fi
  if once test:fast-scan; then
    step "Statement/Fast: only proved fast forms"
    bash tools/test-fast-scan.sh >&2 || fail "fast-scan.py misses a planted violation"
    python3 -I tools/fast-scan.py Statement/Fast || fail "Statement/Fast holds more than proved fast forms"
  fi
  lakefiles
  export_guest
  if once "imports:Statement"; then
    step "Statement: imports only Std.Data.HashMap and itself, its generated data included"
    bash tools/test-import-scan.sh >&2 || fail "import-scan.py misses a planted violation"
    python3 -I tools/import-scan.py Statement --allow Std.Data.HashMap Statement. --allow-all Statement.Data. \
      || fail "Statement imports more than Lean core and itself, or \`import all\` beyond Statement.Data"
  fi
  if once "build:Statement"; then
    step "Statement: build, its modules admitted by memory"
    python3 -I lake-build.py Statement
  fi
}

common() {
  no_escapes common
  cache_get common
  build common 'Common'
  axioms common Common Common.indifferentiability Common.transfer Common.transfer2 \
    Common.keccak256_transfer Common.keccak256_transfer2 \
    Common.SufCma.rpm_le_romB Common.SufCma.stronglyUnforgeable_of_romBoundAdv \
    Common.SeedDuplex.duplex_le Rpm.Pr_run Rpm.SufCma.stronglyUnforgeable_iff_vcv \
    LeanVM.Parameters.K.ringEquivBF LeanVM.Parameters.E.ringEquivExt \
    LeanVM.Parameters.instFieldK LeanVM.Parameters.instFieldE
}

lean_xmss() {
  no_escapes lean_xmss
  cache_get lean_xmss
  build lean_xmss '(LeanXmss|XmssSecurity)'
  axioms lean_xmss XmssSecurity XmssSecurity.leanXmss_rom_adversary_bound \
    XmssSecurity.leanXmss_rpm_security XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv
}

lean_sphincs() {
  no_escapes lean_sphincs
  cache_get lean_sphincs
  # The kernel-checked certificates (`decide +kernel`) are the heavy modules.
  build lean_sphincs '(Sphincs|LeanSphincs)/'
  axioms lean_sphincs "Sphincs LeanSphincs" Sphincs.leanSphincsStronglyUnforgeable \
    Sphincs.leanSphincsStronglyUnforgeable_iff_vcv leanSphincs.Rpm.standardUsers
  # `together` builds it in lean_vm's workspace; on its own, the stage builds it here.
  if [ -z "$axioms_in" ]; then
    step "lean_sphincs: signature-kat, built"
    python3 -I lake-build.py lean_sphincs signature-kat || fail "lean_sphincs: signature-kat does not build"
  fi
  bg "lean_sphincs: the crates' known answers on the statement's leanSPHINCS key generation, signer and verifier, and leanXMSS's one-time signer (signature-kat)" \
    capped lean_sphincs/.lake/build/bin/signature-kat ../crates ../crates/lean_sphincs/tests/lean_sphincs/known_answer.hex
}

# LeanDA's security, on Benedikt Wagner's framework for erasure code commitments (b-wagn/fv-pq-da),
# instantiated with LeanDA.
lean_da() {
  no_escapes lean_da
  cache_get lean_da
  build lean_da '(LeanDa|PqDas)'
  axioms lean_da LeanDa LeanDa.leanDa_complete LeanDa.leanDa_positionBinding_rpm \
    LeanDa.leanDa_membershipSound_rpm LeanDa.commitCodewords_eq_commitCells \
    LeanDa.leanDaPositionBinding_iff_vcv LeanDa.leanDaMembershipSound_iff_vcv
}

# The machine-code proofs of the functions that the signature verifiers share and of the leanSPHINCS verifier: the ELF
# and ingestion package (`elf`) and the proofs over the pinned assembly (`lean_sig_asm`), each its own workspace outside
# lean_vm's, so built and asked for their axioms there, as `.github/workflows/sig-asm-proofs.yml` does. Every module of
# each, and of its Kraken closure, is replayed through the kernel (`tools/kernel-replay.sh`): a declaration that the
# build added without the kernel fails there, though `#print axioms` lists no axiom for it. `lean_sig_asm`'s build
# writes `elf`'s modules too, so with both projects `lean_sig_asm` builds `elf` first and runs `elf`'s checks that read
# its build after its own build.
replay() { bg "$*: kernel replay" tools/kernel-replay.sh --jobs "$cores" "$@"; }
elf_checks() {
  local axioms_in=""
  axioms elf Elf.X64.BinaryBridge NativeRustcX64.BinaryBridge.verifyX64Elf_layout \
    NativeRustcX64.BinaryBridge.checkLinkedElfX64_verify
  axioms elf Elf.Arm.BinaryBridge NativeRustcArm.BinaryBridge.verifyArmElf_layout \
    NativeRustcArm.BinaryBridge.checkLinkedElfArm_verify
}
# The modules of project $1 below its source directories $3... whose names do not match $2, for a footprint that
# loads them all: Kraken's x86-64 and AArch64 modules cannot be loaded together, so each architecture has its own run.
modules_in() { (cd "$1" && local skip=$2 && shift 2 && find "$@" -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | grep -v "$skip" | sort | paste -sd ' ' -); }
elf() {
  local axioms_in=""
  no_escapes elf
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
assembly() {
  local toolchain
  command -v rustup > /dev/null || fail "lean_sig_asm: the pinned assembly needs rustup (rustc/build.sh)"
  toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' lean_sig_asm/rustc/rust-toolchain.toml)
  rustup toolchain install "$toolchain" --profile minimal \
    --target x86_64-unknown-linux-musl --target aarch64-unknown-linux-musl
  step "lean_sig_asm: the pinned assembly reproduces (rustc/build.sh --check)"
  lean_sig_asm/rustc/build.sh --check || fail "lean_sig_asm: the assembly is not the pinned one"
}

lean_sig_asm() {
  local axioms_in=""
  no_escapes elf
  no_escapes lean_sig_asm
  lakefiles
  step "lean_sig_asm: the statement imports no proof, and CODEOWNERS covers its closure (statement-scan)"
  python3 -I tools/statement-scan.py --codeowners ../.github/CODEOWNERS . || fail "a statement boundary or its owners"
  assembly
  cache_get lean_sig_asm
  if wants elf; then build elf '(Elf|RustcIngest)'; fi
  build lean_sig_asm '(SphincsAsm|Native)'
  step "lean_sig_asm: the linked-ELF witnesses"
  python3 -I lake-build.py lean_sig_asm SphincsAsmWitness
  step "lakefiles: again, with the packages the build fetched"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires a package, or a proof project can build against another statement"
  step "lean_sig_asm: the ingestion wrappers and the assembly's faithfulness"
  lean_sig_asm/rustc/ingest/wrappers.sh --check || fail "lean_sig_asm: a generated wrapper is stale (wrappers.sh)"
  lean_sig_asm/rustc/ingest/faithful.sh || fail "lean_sig_asm: an ingested program is not rustc's (faithful.sh)"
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
    SphincsAsm.X64.verifyConfined_iff_verifyCorrect NativeRustcX64.SphincsVerifier.verify_correct \
    NativeRustcX64.SphincsVerifier.verify_confined
  axioms lean_sig_asm SphincsAsm.Arm SphincsAsm.Arm.theorems_hold SphincsAsm.Arm.linkedElfVerifyConfined \
    SphincsAsm.Arm.verifyConfined_iff_verifyCorrect NativeRustcArm.SphincsVerifier.verify_correct \
    NativeRustcArm.SphincsVerifier.verify_confined
  axioms lean_sig_asm SphincsAsm.Witness.X64 SphincsAsm.Witness.X64.hypotheses_hold_together
  axioms lean_sig_asm SphincsAsm.Witness.Arm SphincsAsm.Witness.Arm.hypotheses_hold_together
  if wants elf; then replay elf lean_sig_asm; else replay lean_sig_asm; fi
}

# The proofs of the x86-64 `stack_offsets` fixture over upstream Kraken (`stack_offsets_x64`): its own workspace,
# with its own Kraken pin, so built, asked for its axioms (every declaration's, and by name those of the results its
# README presents, so that a deleted or renamed result fails) and replayed through the kernel there. Its replays, which
# build their executables, run before those checks: the Lean stub bytes against the linked stub's digest, and the
# instruction encodings against GNU binutils.
stack_offsets_x64() {
  no_escapes stack_offsets_x64
  lakefiles
  spec_copies
  build stack_offsets_x64 '(StackOffsetsX64)'
  step "stack_offsets_x64: its copy of the statement's stackOffsets, log2Ceil and bitLength holds their kernel" \
    "declarations, the statement's layouts use them straight, and its end theorems state the golden statement, with no" \
    "macro, elaborator or parser of the package's but its tactic macros (spec-copy-check.sh)"
  (cd Statement && capped lake build -q Statement.Keccak Statement.Verifier.Layout) \
    || fail "Statement: Statement.Keccak and Statement.Verifier.Layout do not build"
  bash tools/test-spec-copy-check.sh >&2 || fail "SpecCopyCheck.lean misses a planted difference"
  bash tools/spec-copy-check.sh . \
    || fail "stack_offsets_x64's copy of the statement's stackOffsets differs from it as a kernel declaration, the statement's layouts do not use it straight, the end theorems state other than the golden statement, or the package registers syntax"
  step "lakefiles: again, with the packages the build fetched"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires a package, or a proof project can build against another statement"
  step "stack_offsets_x64: the stub bytes, the encodings, the stack table and the image ranges (replay-admission.sh," \
    "replay-body.sh, replay-div.sh, replay-panic.sh, replay-sort-entry.sh, replay-allocator-encoding.sh," \
    "replay-stack-table.sh, replay-image-ranges.sh)"
  stack_offsets_x64/replay/replay-admission.sh --encoding || fail "stack_offsets_x64: replay-admission.sh"
  stack_offsets_x64/replay/replay-body.sh || fail "stack_offsets_x64: replay-body.sh"
  stack_offsets_x64/replay/replay-div.sh || fail "stack_offsets_x64: replay-div.sh"
  stack_offsets_x64/replay/replay-panic.sh || fail "stack_offsets_x64: replay-panic.sh"
  stack_offsets_x64/replay/replay-sort-entry.sh || fail "stack_offsets_x64: replay-sort-entry.sh"
  stack_offsets_x64/replay/replay-allocator-encoding.sh || fail "stack_offsets_x64: replay-allocator-encoding.sh"
  stack_offsets_x64/replay/replay-stack-table.sh || fail "stack_offsets_x64: replay-stack-table.sh"
  stack_offsets_x64/replay/replay-image-ranges.sh || fail "stack_offsets_x64: replay-image-ranges.sh"
  step "stack_offsets_x64: the linked ranges' digests agree in check-image.py, the Lean replays and replay/README.md" \
    "(check-digests.py)"
  python3 -I stack_offsets_x64/replay/check-digests.py || fail "stack_offsets_x64: check-digests.py"
  axioms stack_offsets_x64 "StackOffsetsX64 $(modules_in stack_offsets_x64 '^$' StackOffsetsX64)" 'StackOffsetsX64.*' \
    StackOffsetsX64.Admission.stockStubFileEntryOutcome StackOffsetsX64.Admission.stockEntryOutcome \
    StackOffsetsX64.Admission.stockStubFileAdmissionOutcome StackOffsetsX64.Admission.stockAdmissionRunOutcome \
    StackOffsetsX64.Admission.stockStubFilePlacements StackOffsetsX64.Admission.stockStubTextAdmissionAvoidsFixture \
    StackOffsetsX64.Admission.stockFixtureEntryAbi StackOffsetsX64.Admission.stockEntrySatisfiable \
    StackOffsetsX64.Admission.stockEntryFileSatisfiable StackOffsetsX64.Admission.stockEntrySucceeds \
    StackOffsetsX64.Admission.stockHostAtSatisfiable StackOffsetsX64.Admission.hostSetupCallSatisfiable \
    StackOffsetsX64.Body.bodyTextAt StackOffsetsX64.Body.bodyStep StackOffsetsX64.Body.bodyBranchTargets \
    StackOffsetsX64.Body.bodyCallTargets StackOffsetsX64.Body.bodyBsrNonzero StackOffsetsX64.Body.bodyBsrZero \
    StackOffsetsX64.DivSteps.divlEsiStep StackOffsetsX64.DivSteps.divlEsiFault StackOffsetsX64.DivSteps.divqRsiStep \
    StackOffsetsX64.DivSteps.divqRsiFault StackOffsetsX64.DivSteps.allocatorDivlCursor \
    StackOffsetsX64.DivSteps.allocatorDivqZeroHigh StackOffsetsX64.DivSteps.sortDivqPow62 \
    StackOffsetsX64.PanicPaths.panicTextAt StackOffsetsX64.PanicPaths.panicCallTargets \
    StackOffsetsX64.PanicPaths.panicNounwindFmtReachesUd2 StackOffsetsX64.PanicPaths.panicBoundsCheckReachesUd2 \
    StackOffsetsX64.PanicPaths.capacityOverflowReachesUd2 StackOffsetsX64.PanicPaths.bodyBoundsCheckCallReachesUd2 \
    StackOffsetsX64.PanicPaths.bodyNounwindFmtCallReachesUd2 StackOffsetsX64.PanicPaths.bodyPanicTextAt \
    StackOffsetsX64.SortEntry.sortEntryTextAt StackOffsetsX64.SortEntry.sortEntryCallTargets \
    StackOffsetsX64.SortEntry.sortEntryBranchTargets StackOffsetsX64.SortEntry.driftsortMainEntersDriftSort \
    StackOffsetsX64.SortEntry.driftSortRunsDivide StackOffsetsX64.SortEntry.sortEntryRunsDivide \
    StackOffsetsX64.Allocator.rustAllocTextAt StackOffsetsX64.Allocator.rustAllocZeroedTextAt \
    StackOffsetsX64.Allocator.memsetTextAt StackOffsetsX64.Allocator.allocatorBranchTargets \
    StackOffsetsX64.Allocator.allocatorRipTargets StackOffsetsX64.Allocator.rustAllocReturns \
    StackOffsetsX64.Allocator.rustAllocZeroedReachesMemsetOrReturnsNull \
    StackOffsetsX64.Allocator.memsetQwordIteration StackOffsetsX64.Allocator.memsetFills \
    StackOffsetsX64.Allocator.allocatorTextAt StackOffsetsX64.Allocator.allocatorPremisesSatisfiable \
    StackOffsetsX64.Allocator.alignUp8Bounds StackOffsetsX64.Allocator.rustAllocZeroedReturns \
    StackOffsetsX64.Allocator.rustAllocZeroedPremisesSatisfiable StackOffsetsX64.BodyCalls.fixtureTextAt \
    StackOffsetsX64.BodyCalls.bodyAllocCallReturns StackOffsetsX64.BodyCalls.bodyZeroedCallReturns \
    StackOffsetsX64.BodyCalls.bodyAllocNullReachesUd2 StackOffsetsX64.BodyCalls.bodyZeroedNullReachesUd2 \
    StackOffsetsX64.BodyCalls.bodyCallPremisesSatisfiable StackOffsetsX64.Singleton.singletonOutcome \
    StackOffsetsX64.Singleton.singletonReturns StackOffsetsX64.Singleton.singletonPremisesSatisfiable \
    StackOffsetsX64.Singleton.singletonReturnsKeepsDf StackOffsetsX64.Singleton.emptyReturns \
    StackOffsetsX64.Singleton.emptyPremisesSatisfiable \
    StackOffsetsX64.Program.programTextWithoutSortAt \
    StackOffsetsX64.Program.ProgramWithoutSortAt.cliSelection \
    StackOffsetsX64.Program.ProgramWithoutSortAt.setupChecks \
    StackOffsetsX64.Program.ProgramWithoutSortAt.stackWindow \
    StackOffsetsX64.Program.ProgramWithoutSortAt.caseSelection \
    StackOffsetsX64.Program.ProgramWithoutSortAt.admission \
    StackOffsetsX64.Program.stockProgramWithoutSortFilePlacements \
    StackOffsetsX64.Admission.StockSmallCaseRunImage.entryImage \
    StackOffsetsX64.Admission.StockSmallCaseRunImage.nextWord \
    StackOffsetsX64.Admission.StockSmallCaseRunImage.memsetSlotWord \
    StackOffsetsX64.Admission.StockSmallCaseRunImage.smallCaseWord \
    StackOffsetsX64.Admission.StockSmallCaseRunImage.expectedOffsetsWord \
    StackOffsetsX64.Admission.StockSmallCaseRunImage.expectedLogWord \
    StackOffsetsX64.Admission.StockSmallCaseRunImage.resultPresent \
    StackOffsetsX64.Admission.stockSmallCaseRunImageSatisfiable \
    StackOffsetsX64.StockRun.stockSmallCaseRunFailsOrReachesCompare \
    StackOffsetsX64.StockRun.stockFileSmallCaseRunFailsOrReachesCompare \
    StackOffsetsX64.StockRun.stockSmallCaseRunPremisesSatisfiable \
    StackOffsetsX64.WordArrays.eq_mergeSort_of_perm_of_pairwise \
    StackOffsetsX64.SortContracts.insertionSortContractSatisfiable \
    StackOffsetsX64.SortContracts.driftsortMainContractSatisfiable \
    StackOffsetsX64.BodySorted.stackOffsetsOutcomeUnderSortContracts \
    StackOffsetsX64.BodySorted.stackOffsetsReturnsUnderSortContracts \
    StackOffsetsX64.BodySorted.sortedPremisesSatisfiable
  replay stack_offsets_x64
}

# Every lean_vm executable, in one build; those the checks run without the build's other outputs (`exes`).
EXES=(node-vectors guest-core guest-cert guest-memory scheme-vectors guest-diff leanvm-verify leanvm-prove leanvm-execute guest-run test-runs)
RUNS=(node-vectors scheme-vectors guest-diff leanvm-verify leanvm-prove leanvm-execute guest-run)

# The projects' targets (`Statement`'s through common's) and lean_vm's executables in one build from
# lean_vm, whose workspace holds the other five, so that their modules build beside lean_vm's instead of one
# project after another. The projects' own builds below are then skipped, but `Statement`'s: it always
# builds on its own.
TOGETHER=(LeanVM LeanVMTests "${EXES[@]}" @statement/Statement @common/Common
  @lean-xmss-security/LeanXmss @lean-xmss-security/XmssSecurity @lean-xmss-security/+XmssSecurity.Tests.QueryBudget
  @lean-sphincs-security/Sphincs @lean-sphincs-security/LeanSphincs @lean-sphincs-security/signature-kat
  @lean-da-security/LeanDa)
together() {
  local p
  lakefiles
  for p in Statement common lean_xmss lean_sphincs lean_da lean_vm; do
    no_escapes "$p"
  done
  # Mathlib's cache in lean_vm's workspace alone: the other projects build in it, from its packages, and their axioms
  # are asked there, so their own packages are never read.
  for p in common lean_xmss lean_sphincs lean_da; do once "cache:$p" || true; done
  cache_get lean_vm
  # the checks that need no build but their executables, during the regeneration
  if wants lean_vm; then lean_vm_runs; fi
  if wants leanvm; then vectors; fi
  regen
  early_wait
  step "all six projects: one build, its modules admitted by memory"
  python3 -I lake-build.py lean_vm "${TOGETHER[@]}" 2>&1 | tee "$log/build.txt"
  # Its last step replays every module's warnings: the projects' own builds would only repeat them.
  if grep -E "^warning: (Common|LeanXmss|XmssSecurity|Sphincs|LeanSphincs|LeanDa|PqDas).*has been deprecated" "$log/build.txt"; then
    fail "deprecated API"
  fi
  # Not `Statement`: it builds on its own, in a workspace with no package (`statement`), where nothing
  # but Lean core and `Std.Data.HashMap` can be imported.
  for p in common lean_xmss lean_sphincs lean_da lean_vm; do once "build:$p"; done
  axioms_in=lean_vm
}

executables() {
  once executables || return 0
  step "lean_vm: the executables"
  python3 -I lake-build.py lean_vm "${EXES[@]}"
  touch "$log/exes.ok"
}

lean_vm() {
  no_escapes lean_vm
  cache_get lean_vm
  # the checks that need no build but their executables, during the regeneration
  lean_vm_runs
  if wants leanvm; then vectors; fi
  regen
  early_wait
  # Fails on any warning and on an axiom footprint beyond Lean's three for the end theorems
  # (`LeanVM.lean`'s `#guard_msgs`).
  if once "build:lean_vm"; then
    step "lean_vm: build, its modules admitted by memory"
    python3 -I lake-build.py lean_vm LeanVM LeanVMTests
  fi
  # The end theorems, and the lean_vm theorems `lean_vm/axiom-pins.txt` lists.
  local pins
  pins=$(grep -v '^#' lean_vm/axiom-pins.txt)
  axioms lean_vm LeanVM $pins
  executables
  # `CHECK_ALL_BUILT`: a file touched once lean_vm's build is complete, for CI's cache, which keeps it whatever the
  # checks after it say (`lean.yml`)
  [ -z "${CHECK_ALL_BUILT:-}" ] || touch "$CHECK_ALL_BUILT"
  bg "lean_vm: the private-import firewall holds (firewall-canary)" python3 -I tools/firewall-canary.py
  bg "lean_vm: the firewalls' bases reach no CompPoly or heavy library publicly (public-closure)" public_closure
  # The tests' runs too slow for the interpreter (`tests/LeanVMTests/Runs.lean`), compiled; `lake env`
  # for the `.olean` it reads.
  bg "lean_vm: the tests' runs (test-runs)" in_lean_vm lake env .lake/build/bin/test-runs
}
in_lean_vm() { (cd lean_vm && capped "$@"); }
# What the firewalls' bases import publicly, every certificate loads: no CompPoly, whose fields the
# firewalls allow through the fields' bridge's private import, and none of the heavy libraries. Nor
# do the light layers' hubs reach ArkLib or VCVio. After the regeneration, which writes some bases'
# imports.
public_closure() {
  bash tools/test-public-closure.sh || fail "public-closure.py misses a planted violation"
  python3 -I tools/public-closure.py --forbid CompPoly. ArkLib. VCVio. Mathlib.Algebra.Polynomial. \
    Mathlib.RingTheory. Mathlib.LinearAlgebra. Mathlib.Analysis. Mathlib.Topology. \
    Mathlib.MeasureTheory. Mathlib.Probability. --firewalls \
    lean_vm/LeanVM/Guest/{B2C/CertFirewall,B2C/CertFirewallVerifier}.lean \
    lean_vm/LeanVM/Guest/{Bridge/Firewall,Mode/Firewall,ViewFirewall,GenericFirewall}.lean
  python3 -I tools/public-closure.py --forbid ArkLib. VCVio. --bases LeanVM.Protocol.Whir.NovelBasis \
    LeanVM.Protocol.Field LeanVM.Parameters.MulN LeanVM.Guest.KeccakBytes
}
# lean_vm's checks that read no build but their executable, once it is built (`exes`)
lean_vm_runs() {
  once lean_vm_runs || return 0
  bg "lean_vm: the Rust vectors' costly checks (node-vectors)" after exes in_lean_vm .lake/build/bin/node-vectors
}
# A private import stops a rebuild, as `tools/deps.py` assumes (`notes/per-function-cone.md`).

# Against this repository's Rust: the Lean and Rust verifiers agree on the fixtures and their mutations.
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
    marked fixtures lean_vm/scripts/export-verifier-fixtures-rust.sh lean_vm/tests/fixtures/verifier
  bg "leanvm: the WHIR tables and the fold rounds' certificate are the search's (verifier's whir_table)" \
    cargo test --release -p verifier --test whir_table
  bg "leanvm: the honest hints are the Rust's, the guest runs on them, the statement's executor runs it as the Rust does, and the guest prover's proof is accepted (guest-diff, leanvm-execute, guest-run)" guest_diff
  bg "leanvm: the known answers and both schemes' rejected signatures on the statement's schemes, compiled (scheme-vectors)" \
    after exes in_lean_vm .lake/build/bin/scheme-vectors
  bg "leanvm: Rust-vs-Lean differential" fuzz_verifier
  bg "leanvm: the statement's honest prover's proofs, Lean-made, against both verifiers (prover-diff)" prover_diff
}
guest_diff() {
  local gd
  gd=$(mktemp -d)
  # its Rust shares the export's build directory, whose lock the export would wait for
  await regen-lean
  (cd lean_vm && cargo build --release --manifest-path scripts/guest-export/Cargo.toml &&
    LEANVM_GUEST_DIFF="$gd/diff" LEANVM_GUEST_EXEC="$gd/exec" scripts/target/release/guest-export --guest-diff)
  await exes
  in_lean_vm .lake/build/bin/guest-diff "$gd"/diff/*.txt
  in_lean_vm .lake/build/bin/leanvm-execute "$gd"/exec/*/
  in_lean_vm .lake/build/bin/guest-run --rust "$gd/exec" --prove-case leaf "$gd"/diff/*.txt
  rm -rf "$gd"
}
fuzz_verifier() {
  cargo build --release --manifest-path lean_vm/scripts/rust-verifier-cli/Cargo.toml
  await fixtures
  await exes
  (cd lean_vm && python3 -I scripts/fuzz-verifier.py tests/fixtures/verifier --jobs "$par")
}
prover_diff() {
  local pd
  pd=$(mktemp -d)
  lean_vm/scripts/export-prover-traces-rust.sh "$pd" > /dev/null
  await exes
  in_lean_vm .lake/build/bin/leanvm-execute "$pd"/*/
  await fixtures
  (cd lean_vm && python3 -I scripts/prover-diff.py "$pd" --mutations 40 --jobs "$par" --identical \
    --expected tests/fixtures/verifier)
  rm -rf "$pd"
}

# `lean`: the nine Lean projects; `vectors`: the checks against leanVM's Rust.
projects=()
for p in "$@"; do
  case $p in
    lean) projects+=(together statement common lean_xmss lean_sphincs lean_da lean_vm elf lean_sig_asm stack_offsets_x64) ;;
    vectors) projects+=(leanvm) ;;
    *) projects+=("$p") ;;
  esac
done
[ ${#projects[@]} -gt 0 ] || projects=(together statement common lean_xmss lean_sphincs lean_da lean_vm elf lean_sig_asm stack_offsets_x64 leanvm)
# what the early build takes the early part of: the lean_vm builds and executables to come
for p in "${projects[@]}"; do
  case $p in
    together) early_of+=("${TOGETHER[@]}") ;;
    lean_vm) early_of+=(LeanVM LeanVMTests "${EXES[@]}") ;;
    leanvm) early_of+=("${EXES[@]}") ;;
  esac
done
for p in "${projects[@]}"; do
  case $p in
    together | statement | common | lean_xmss | lean_sphincs | lean_da | lean_vm | elf | lean_sig_asm | stack_offsets_x64 | leanvm) "$p" ;;
    *) fail "unknown project $p" ;;
  esac
done
wait_bg
step "all checks passed: ${projects[*]}"
