#!/usr/bin/env bash
# Builds and checks the statement's three packages, `Spec`, `Security` and `Bridge`, and the eight proof
# projects under `Proofs/` (`fast`, `common`, `lean_vm`, `elf`, `lean_sig_asm`, `lean_vm_asm`, `lean_prover_asm`,
# `prover_end`) as
# .github/workflows/lean.yml
# does, one after another, each in its own directory with its own manifest, then lean_vm against this
# repository's Rust (`leanvm`). The files derived from the guest are not committed: the first build that reads
# them writes them (`regen-guest.sh`), so
# `statement`, `lean_vm`, `leanvm` and `lean` need cargo; `lean_sig_asm`, `lean_vm_asm` and `lean` need rustup, for
# the pinned assembly (`Bridge/rustc/build.sh --check`, `Bridge/rustc_vm/build.sh --check`). `lake build` at the root runs it.
#
#   ./check-all.sh [lean] [vectors] [statement] [common] [lean_vm] [elf] [lean_sig_asm] [lean_vm_asm]
#     [lean_prover_asm] [prover_end] [leanvm]
#   (default: all nine; `lean` is the first eight, the first three built together first, and `vectors` is `leanvm`)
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
# CHECK_ALL_REPLAY=0 leaves out the kernel replays of `elf`, `lean_sig_asm`, `lean_vm_asm` and `lean_prover_asm`, and
# the build in `Bridge`'s workspace that only the replay of `lean_vm_asm` reads.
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

# The files derived from the guest (the root `.gitignore`), once per run, before the first build that reads
# them: every one (`regen-guest.sh`), or the bytecode alone for the statement (`guest-export`). The
# projects they are written into are scanned for escapes again, the written files included.
# Once the regeneration builds with Lake no more, the early build starts (`early`).
regen() {
  once regen || return 0
  once export || true
  command -v cargo > /dev/null || fail "the files derived from the guest need cargo (regen-guest.sh)"
  cache_get Proofs/lean_vm
  # The regenerated files of an earlier run with the same inputs (`regen-cache.py`): CI sets
  # `REGEN_CACHE_DIR` and `REGEN_CACHE` (`restore` or `save`); locally neither is set, so the
  # regeneration always runs. The key is computed first, so that `save` files the outputs under the inputs.
  local key=""
  if [ -n "${REGEN_CACHE_DIR:-}" ] && [ -d "$REGEN_CACHE_DIR" ]; then
    key=$(python3 -I Proofs/lean_vm/scripts/regen-cache.py key) || key=""
  fi
  if [ -n "$key" ] && [ "${REGEN_CACHE:-}" = restore ] &&
      python3 -I Proofs/lean_vm/scripts/regen-cache.py restore "$REGEN_CACHE_DIR" "$key"; then
    step "lean_vm: every file derived from the guest, restored ($key)"
    touch "$log/regen-lean.ok"
  else
    step "lean_vm: every file derived from the guest (regen-guest.sh)"
    # the early build's modules built by the regeneration's own early build (`pre2`), between its Lean builds
    Proofs/lean_vm/scripts/regen-guest.sh --lean-done "$log/regen-lean.ok" ${early_of[@]+--early "${early_of[*]}"} &
    local pid=$!
    until [ -e "$log/regen-lean.ok" ] || ! kill -0 "$pid" 2> /dev/null; do sleep 1; done
    if [ -e "$log/regen-lean.ok" ] && [ ${#early_of[@]} -gt 0 ]; then
      step "early: what the build reads of none of the regenerated files, during the regeneration (tools/early.py)"
      : > "$log/early.out"
      marked early early >> "$log/early.out" 2>&1 &
    fi
    wait "$pid" || fail "lean_vm: the files derived from the guest (regen-guest.sh)"
    if [ -n "$key" ] && [ "${REGEN_CACHE:-}" = save ]; then
      python3 -I Proofs/lean_vm/scripts/regen-cache.py save "$REGEN_CACHE_DIR" "$key" || echo "regen cache: not saved" >&2
    fi
  fi
  bg "Spec, Proofs/lean_vm: forbid proof escapes, the generated files included" rescan Spec Proofs/lean_vm
}
export_guest() {
  once export || return 0
  command -v cargo > /dev/null || fail "the guest's bytecode needs cargo (guest-export)"
  step "the guest's bytecode (guest-export)"
  cargo build --release --manifest-path Proofs/lean_vm/scripts/guest-export/Cargo.toml
  capped Proofs/lean_vm/scripts/target/release/guest-export Proofs/lean_vm
  rescan Spec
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
  [ -z "$targets" ] || nice -n 10 python3 -I lake-build.py Proofs/lean_vm $targets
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
axioms_test() {
  if once test:axiom-footprint; then
    step "axiom footprint: its planted axioms"
    bash tools/test-axiom-footprint.sh >&2 || fail "the axiom footprint check misses a planted axiom"
  fi
}
axioms() {
  axioms_test
  bg "$1: axiom footprint" axioms_of "$@"
}
axioms_of() {
  local dir=$1 modules=$2 checker="$PWD/tools/axiom-footprint.sh"; shift 2
  (cd "${axioms_in:-$dir}" && capped lake env bash "$checker" "$dir" "$modules" "$@")
}

# Each executable of project $1 reaches none of the statement's slow definitions, and each module below its source
# directories $2... that runs `#guard` or `#eval` imports their copies (`tools/fast-check.sh`), in the workspace that
# built them, as `axioms`.
fast_check() {
  if once test:fast-check; then
    step "fast-check: its planted slow runs"
    bash tools/test-fast-check.sh >&2 || fail "fast-check.sh misses a planted slow run"
  fi
  bg "$1: the compiled runs on the fast forms (fast-check)" fast_check_of "$@"
}
fast_check_of() {
  local dir=$1 checker="$PWD/tools/fast-check.sh" project="$PWD/$1"; shift
  (cd "${axioms_in:-$dir}" && capped lake env bash "$checker" "$project" ${1+--tests "$@"})
}

# The statement, two packages of definitions and end statements only: `Spec`, what an implementation
# computes, importing `Std.Data.HashMap` (beside Lean's prelude) and itself, and `import all` only of its
# own generated data (`Spec.Data`), its lakefile requiring nothing; and `Security`, what is proved of it,
# importing `Std.Data.HashMap`, `Spec` and itself, its lakefile requiring `Spec` alone. The generated guest
# data is heavy, so the modules are admitted by memory.
lakefiles() {
  once lakefiles || return 0
  step "lakefiles: no option that skips the kernel or loads code into Lean, pinned requirements, Spec requires nothing, Security Spec alone, the proofs the statement alone"
  bash tools/test-lakefile-scan.sh >&2 || fail "lakefile-scan.py misses a planted violation"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires more than Spec, or a proof project can build against another statement"
}

# The statements' import fences, the soundness statements without the honest prover, and CODEOWNERS over `Bridge`.
statement_scan() {
  once statement-scan || return 0
  step "statement-scan: the statements import no proof, the soundness statements no honest prover, and CODEOWNERS covers Bridge"
  python3 -I tools/statement-scan.py --codeowners ../.github/CODEOWNERS . || fail "a statement boundary or its owners"
}

statement() {
  no_escapes Spec
  no_escapes Security
  if once test:escape-scan; then
    step "escape-scan: its planted escapes"
    bash tools/test-escape-scan.sh >&2 || fail "escape-scan.py misses a planted escape"
  fi
  lakefiles
  statement_scan
  export_guest
  if once "imports:statement"; then
    step "Spec: imports only Std.Data.HashMap and itself, its generated data included; Security: only Std.Data.HashMap, Spec and itself"
    bash tools/test-import-scan.sh >&2 || fail "import-scan.py misses a planted violation"
    python3 -I tools/import-scan.py Spec --allow Std.Data.HashMap Spec. --allow-all Spec.Data. \
      || fail "Spec imports more than Lean core and itself, or \`import all\` beyond Spec.Data"
    python3 -I tools/import-scan.py Security --allow Std.Data.HashMap Spec. Security. \
      || fail "Security imports more than Lean core, Spec and itself, or \`import all\`"
  fi
  if once "build:Spec"; then
    step "Spec: build, its modules admitted by memory"
    python3 -I lake-build.py Spec
  fi
  if once "build:Security"; then
    step "Security: build, its modules admitted by memory"
    python3 -I lake-build.py Security
  fi
}

common() {
  no_escapes Proofs/fast
  no_escapes Proofs/common
  cache_get Proofs/common
  build Proofs/common 'Common'
  axioms Proofs/common Common Common.indifferentiability Common.transfer2 Common.keccak256_transfer2 \
    Rpm.Pr_run LeanDa.commitCodewords_eq_commitCells \
    LeanXmss.verify_eq_verifyWithKeccak Sphincs.verify_eq_verifyWithKeccak \
    LeanVM.Parameters.K.ringEquivBF LeanVM.Parameters.E.ringEquivExt \
    LeanVM.Parameters.instFieldK LeanVM.Parameters.instFieldE
}

# The machine-code proofs of the functions that the signature verifiers share and of the leanSPHINCS verifier: their
# statements, the ELF host and layout and the ingested assembly (`Bridge`), the ELF and ingestion proofs (`elf`) and the
# proofs over the pinned assembly (`lean_sig_asm`), each its own workspace outside lean_vm's, so built and asked for
# their axioms there, as `.github/workflows/sig-asm-proofs.yml` does. Every module of
# each, and of its Kraken closure, is replayed through the kernel (`tools/kernel-replay.sh`): a declaration that the
# build added without the kernel fails there, though `#print axioms` lists no axiom for it. `lean_sig_asm`'s build
# writes `elf`'s modules too, so with both projects `lean_sig_asm` builds `elf` first and runs `elf`'s checks that read
# its build after its own build.
replay() {
  if [ "${CHECK_ALL_REPLAY:-1}" = 0 ]; then step "$*: kernel replay left out (CHECK_ALL_REPLAY=0)"; return; fi
  bg "$*: kernel replay" tools/kernel-replay.sh --jobs "$cores" "$@"
}
elf_checks() {
  local axioms_in=""
  axioms Proofs/elf Bridge.Elf.X64.BinaryBridge NativeRustcX64.BinaryBridge.verifyX64Elf_layout \
    NativeRustcX64.BinaryBridge.checkLinkedElfX64_verify
  axioms Proofs/elf Bridge.Elf.Arm.BinaryBridge NativeRustcArm.BinaryBridge.verifyArmElf_layout \
    NativeRustcArm.BinaryBridge.checkLinkedElfArm_verify
}
# The modules of project $1 below its source directories $3... whose names do not match $2, for a footprint that
# loads them all: Kraken's x86-64 and AArch64 modules cannot be loaded together, so each architecture has its own run.
modules_in() { (cd "$1" && local skip=$2 && shift 2 && find "$@" -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | grep -v "$skip" | sort | paste -sd ' ' -); }
# `Bridge` in its own workspace, whose Kraken checkout the kernel replay reads. Lake names its files from its
# directory (`srcDir = ".."`): `../Bridge/Elf/Infix.lean`.
bridge() {
  no_escapes Bridge
  # Bridge's default targets read the prover pin's generated assembly and alignment table, which git ignores.
  once prover-pin && { step "Bridge: the prover pin's generated inputs (rustc_prover/pin.sh)"; Bridge/rustc_prover/pin.sh || fail "Bridge: the prover pin's assembly or alignment table"; }
  build Bridge '\.\./Bridge/(SphincsAsm|XmssAsm|VmAsm|ProverAsm|Elf|RustcIngest|Native)'
}
elf() {
  local axioms_in=""
  no_escapes Proofs/elf
  lakefiles
  bridge
  build Proofs/elf '(Elf|RustcIngest)'
  axioms Proofs/elf "Elf $(modules_in Proofs/elf Arm Elf RustcIngest) $(modules_in . Arm Bridge/Elf Bridge/RustcIngest)" \
    'Elf.*' 'RustcIngest.*' 'Bridge.Elf.*' 'Bridge.RustcIngest.*' NativeRustcX64.Eventually.lift_stripZmmsDf NativeRustcX64.Placed.toStripZmmsDf
  axioms Proofs/elf "Elf $(modules_in Proofs/elf X64 Elf RustcIngest) $(modules_in . X64 Bridge/Elf Bridge/RustcIngest)" \
    'Elf.*' 'RustcIngest.*' 'Bridge.Elf.*' 'Bridge.RustcIngest.*'
  if ! wants lean_sig_asm; then
    elf_checks
    replay Bridge Proofs/elf
  fi
}

# The assembly the proofs read is rustc's, reproduced from this commit's Rust in two fresh trees and pinned by
# `Bridge/rustc/SHA256SUMS`, as `.github/actions/proved-assembly` checks it: project $1's, by its script $2
# (`build.sh` for the signature verifiers, `build-transcript.sh` for the prover's transcript, pinned by
# `Bridge/rustc/SHA256SUMS-transcript`).
assembly() {
  local toolchain
  command -v rustup > /dev/null || fail "$1: the pinned assembly needs rustup (rustc/$2)"
  toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' Bridge/rustc/rust-toolchain.toml)
  rustup toolchain install "$toolchain" --profile minimal \
    --target x86_64-unknown-linux-musl --target aarch64-unknown-linux-musl
  step "$1: the pinned assembly reproduces (rustc/$2 --check)"
  "Bridge/rustc/$2" --check || fail "$1: the assembly is not the pinned one"
}

lean_sig_asm() {
  local axioms_in=""
  no_escapes Proofs/elf
  no_escapes Proofs/fast
  no_escapes Proofs/lean_sig_asm
  lakefiles
  bridge
  statement_scan
  assembly lean_sig_asm build.sh
  cache_get Proofs/lean_sig_asm
  if wants elf; then build Proofs/elf '(Elf|RustcIngest)'; fi
  build Proofs/lean_sig_asm '(SphincsAsm|XmssAsm|Native)'
  step "lean_sig_asm: the linked-ELF witnesses and the executables' roots"
  python3 -I lake-build.py Proofs/lean_sig_asm SphincsAsmWitness $(sed -n 's/^root = "\(.*\)"$/+\1/p' Proofs/lean_sig_asm/lakefile.toml)
  step "lean_sig_asm: leanXMSS's linked-ELF statement is not vacuous on a linked ELF's layout (XmssAsmWitness)"
  python3 -I lake-build.py Proofs/lean_sig_asm XmssAsmWitness || fail "lean_sig_asm: leanXMSS's non-vacuity witness"
  step "lean_sig_asm: leanXMSS's byte model and statement on its known answers (check-xmss-bytes-kat)"
  (cd Proofs/lean_sig_asm && lake build check-xmss-bytes-kat && capped .lake/build/bin/check-xmss-bytes-kat ../../../crates) ||
    fail "lean_sig_asm: leanXMSS's known answers"
  step "lakefiles: again, with the packages the build fetched"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires more than Spec, or a proof project can build against another statement"
  step "lean_sig_asm: the ingestion wrappers and the assembly's faithfulness"
  Proofs/lean_sig_asm/ingest/wrappers.sh --check || fail "lean_sig_asm: a generated wrapper is stale (wrappers.sh)"
  Proofs/lean_sig_asm/ingest/faithful.sh || fail "lean_sig_asm: an ingested program is not rustc's (faithful.sh)"
  step "lean_sig_asm: the leanXMSS gates fail on a real change (test-gates-mutation-xmss.sh)"
  Proofs/lean_sig_asm/run/test-gates-mutation-xmss.sh >&2 || fail "lean_sig_asm: a leanXMSS gate accepts a mutant"
  step "lean_sig_asm: leanXMSS on a linked ELF of the pinned assembly (xmss-check.sh)"
  Proofs/lean_sig_asm/run/xmss-check.sh >&2 || fail "lean_sig_asm: leanXMSS's linked-ELF checks"
  if wants elf; then elf_checks; fi
  axioms Proofs/lean_sig_asm "NativeRustcX64 $(modules_in Proofs/lean_sig_asm Arm Native NativeRustc NativeRustcX64) $(modules_in . Arm Bridge/Native Bridge/NativeRustcX64)" \
    'Native.*' 'NativeRustc.*' 'NativeRustcX64.*' 'Bridge.Native.*' 'Bridge.NativeRustcX64.*' \
    NativeRustcX64.callees NativeRustcX64.Common.rc_data NativeRustcX64.RcAt.of_table NativeRustcX64.rcTable_eq \
    NativeRustcX64.Mem.Memcpy.memcpy_spec NativeRustcX64.Mem.Memset.memset_spec NativeRustcX64.keccakF_spec \
    NativeRustcX64.Hasher.Update.update_spec NativeRustcX64.Hasher.Finalize.finalize_spec \
    NativeRustcX64.Hasher.Hash.hash_spec NativeRustcX64.Common.Hash.code_noZmmsDf \
    NativeRustcX64.Common.Memcpy.code_noZmmsDf NativeRustcX64.Common.Memset.code_noZmmsDf \
    NativeRustcX64.Common.KeccakF.code_noZmmsDf NativeRustcX64.Common.Update.code_noZmmsDf \
    NativeRustcX64.Common.Finalize.code_noZmmsDf NativeRustcX64.Eventually.lift_stripZmmsDf \
    NativeRustcX64.Placed.toStripZmmsDf NativeRustcX64.Spec.keepZmmsDf NativeRustcX64.callees_stripZmmsDf \
    NativeRustcX64.callees_keepZmmsDf \
    NativeRustcX64.XmssVerifier.verify_correct NativeRustcX64.XmssVerifier.verify_confined
  axioms Proofs/lean_sig_asm "NativeRustcArm $(modules_in Proofs/lean_sig_asm X64 Native NativeRustc NativeRustcArm) $(modules_in . X64 Bridge/Native Bridge/NativeRustcArm)" \
    'Native.*' 'NativeRustc.*' 'NativeRustcArm.*' 'Bridge.Native.*' 'Bridge.NativeRustcArm.*' \
    NativeRustcArm.callees NativeRustcArm.Common.rc_data NativeRustcArm.RcAt.of_table NativeRustcArm.rcTable_eq \
    NativeRustcArm.Mem.Memcpy.memcpy_spec NativeRustcArm.Mem.Memset.memset_spec NativeRustcArm.keccakF_spec \
    NativeRustcArm.Hasher.Update.update_spec NativeRustcArm.Hasher.Finalize.finalize_spec \
    NativeRustcArm.Hasher.Hash.hash_spec \
    NativeRustcArm.XmssVerifier.verify_correct NativeRustcArm.XmssVerifier.verify_confined
  axioms Proofs/lean_sig_asm SphincsAsm.X64 SphincsAsm.X64.theorems_hold SphincsAsm.X64.linkedElfVerifyConfined \
    SphincsAsm.X64.verifyConfined_iff_verifyCorrect NativeRustcX64.SphincsVerifier.verify_correct \
    NativeRustcX64.SphincsVerifier.verify_confined
  axioms Proofs/lean_sig_asm SphincsAsm.Arm SphincsAsm.Arm.theorems_hold SphincsAsm.Arm.linkedElfVerifyConfined \
    SphincsAsm.Arm.verifyConfined_iff_verifyCorrect NativeRustcArm.SphincsVerifier.verify_correct \
    NativeRustcArm.SphincsVerifier.verify_confined
  axioms Proofs/lean_sig_asm SphincsAsm.Witness.X64 SphincsAsm.Witness.X64.hypotheses_hold_together
  axioms Proofs/lean_sig_asm SphincsAsm.Witness.Arm SphincsAsm.Witness.Arm.hypotheses_hold_together
  axioms Proofs/lean_sig_asm XmssAsm.X64 XmssAsm.X64.theorems_hold XmssAsm.X64.linkedElfVerifyConfined
  axioms Proofs/lean_sig_asm XmssAsm.Arm XmssAsm.Arm.theorems_hold XmssAsm.Arm.linkedElfVerifyConfined
  axioms Proofs/lean_sig_asm XmssAsm.Witness.X64 XmssAsm.Witness.X64.hypotheses_hold_together
  axioms Proofs/lean_sig_asm XmssAsm.Witness.Arm XmssAsm.Witness.Arm.hypotheses_hold_together
  fast_check Proofs/lean_sig_asm
  if wants elf; then replay Bridge Proofs/elf Proofs/lean_sig_asm; else replay Bridge Proofs/lean_sig_asm; fi
}

# The machine-code proofs of `leanvm_verify`, including the linked ELF statements and witnesses. Its statements,
# ingested assembly and pinned assembly are `Bridge`'s (`Bridge/VmAsm`, `Bridge/rustc_vm`).
lean_vm_asm() {
  local axioms_in="" toolchain
  # Lake can rebuild local dependencies in place, so finish the checks of their previous builds first.
  if wants lean_vm || wants elf || wants lean_sig_asm; then wait_bg; fi
  no_escapes Proofs/lean_vm
  no_escapes Proofs/elf
  no_escapes Proofs/lean_sig_asm
  no_escapes Proofs/lean_vm_asm
  lakefiles
  bridge
  statement_scan
  command -v rustup > /dev/null || fail "lean_vm_asm: the pinned assembly needs rustup (rustc_vm/build.sh)"
  toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' Bridge/rustc_vm/rust-toolchain.toml)
  rustup toolchain install "$toolchain" --profile minimal \
    --target x86_64-unknown-none --target aarch64-unknown-none-softfloat
  step "lean_vm_asm: the pinned assembly reproduces (rustc_vm/build.sh --check)"
  Bridge/rustc_vm/build.sh --check || fail "lean_vm_asm: the assembly is not the pinned one"
  cache_get Proofs/lean_vm_asm
  build Proofs/lean_vm_asm '(VmAsm|NativeVm|NativeRustcVm)'
  # with the ingested verifier's libraries, whose modules the proofs do not all import
  step "lean_vm_asm: the linked-ELF checkers and witnesses, and the ingested verifier"
  python3 -I lake-build.py Proofs/lean_vm_asm VmAsmWitness check-linked-elf-vm-x64 check-linked-elf-vm-arm \
    @bridge/NativeRustcVmArmCode @bridge/NativeRustcVmX64Code
  # The replay of `Bridge` reads its own workspace, whose Kraken checkout must hold every Kraken module that
  # Bridge's modules import: `bridge` builds its default targets there, and the step below the leanVM verifier's
  # libraries, which they leave out. Before the checks that read the build start.
  if [ "${CHECK_ALL_REPLAY:-1}" != 0 ]; then
    step "Bridge: the leanVM verifier's libraries, in its own workspace, for the kernel replay"
    python3 -I lake-build.py Bridge BridgeNativeVm VmAsmStatement NativeRustcVmArmCode NativeRustcVmX64Code
  fi
  step "lakefiles: again, with the packages the build fetched"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires more than Spec, or a proof project can build against another statement"
  step "lean_vm_asm: the ingestion wrappers and the assembly's faithfulness"
  Proofs/lean_vm_asm/ingest/wrappers.sh --check || fail "lean_vm_asm: a generated wrapper is stale (wrappers.sh)"
  Proofs/lean_vm_asm/ingest/faithful.sh || fail "lean_vm_asm: an ingested program is not rustc's (faithful.sh)"
  axioms Proofs/lean_vm_asm NativeVm.Equiv.Verify NativeVm.Equiv.verify_eq
  axioms Proofs/lean_vm_asm VmAsm.X64 NativeRustcVmX64.VmVerifier.verify_correct NativeRustcVmX64.VmVerifier.verify_confined \
    VmAsm.X64.theorems_hold VmAsm.X64.linkedElfVerifyConfined \
    VmAsm.X64.verifyConfined_iff_verifyCorrect
  axioms Proofs/lean_vm_asm VmAsm.Arm NativeRustcVmArm.VmVerifier.verify_correct NativeRustcVmArm.VmVerifier.verify_confined \
    VmAsm.Arm.theorems_hold VmAsm.Arm.linkedElfVerifyConfined \
    VmAsm.Arm.verifyConfined_iff_verifyCorrect
  axioms Proofs/lean_vm_asm VmAsm.Witness.X64 VmAsm.Witness.X64.hypotheses_hold_together
  axioms Proofs/lean_vm_asm VmAsm.Witness.Arm VmAsm.Witness.Arm.hypotheses_hold_together
  replay Bridge Proofs/lean_vm_asm
}

# The machine-code proofs of the prover's transcript (`lean_prover_asm`, on its statements in `Bridge`), and the
# Rust-shaped models of the prover's components with their equivalences to `Spec/Prover` (`ProverAsm.Model`), a
# workspace of its own that requires `elf`, `lean_sig_asm` and `common`, whose modules its build writes too, so built
# and asked for its axioms there, as `.github/workflows/prover-asm-proofs.yml` does. Every module of it and of
# `Bridge` (which `lean_sig_asm` and `lean_vm_asm` replay when they run too), and of their Kraken closure, is replayed
# through the kernel.
#
# `field-sites.py --check` and `field-site-gen.py --check-known` read the pinned assembly that `build.sh` writes, so
# they run after it; they take seconds.
#
# Not run here: `Bridge/rustc/build-transcript.sh --check`, `scripts/transcript-kat.sh --check` and the pin part of
# `test-gates-mutation-transcript.sh`. They compile `crates/fiat_shamir_prover/src/state.rs`, the split of the
# prover's state that #1205 made and this tree does not have (its crate is `crates/prover/fiat_shamir_prover`); the
# committed `Bridge/rustc/asm/transcript-*.s`, which `faithful.sh` checks against `SHA256SUMS-transcript`, stays the
# proved assembly until the proofs move to the prover's own code.
lean_prover_asm() {
  local axioms_in=""
  # Lake can rebuild local dependencies in place, so finish the checks of their previous builds first.
  if wants common || wants lean_vm || wants elf || wants lean_sig_asm || wants lean_vm_asm; then wait_bg; fi
  no_escapes Proofs/elf
  no_escapes Proofs/fast
  no_escapes Proofs/lean_sig_asm
  no_escapes Proofs/lean_prover_asm
  lakefiles
  bridge
  statement_scan
  command -v rustup > /dev/null || fail "lean_prover_asm: the pinned assembly needs rustup (rustc_prover/build.sh)"
  toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' Bridge/rustc_prover/rust-toolchain.toml)
  rustup toolchain install "$toolchain" --profile minimal --target x86_64-unknown-linux-gnu
  step "lean_prover_asm: the pinned assembly reproduces (rustc_prover/build.sh --check)"
  Bridge/rustc_prover/build.sh --check || fail "lean_prover_asm: the assembly is not the pinned one"
  Bridge/rustc_prover/build.sh && git diff --quiet -- Bridge/rustc_prover/SHA256SUMS ||
    fail "lean_prover_asm: the assembly the proofs read is not the pinned one (rustc_prover/build.sh)"
  step "lean_prover_asm: the ingestion wrappers of the pinned assembly (rustc_prover/ingest/wrappers.sh --check)"
  Bridge/rustc_prover/ingest/wrappers.sh --check || fail "lean_prover_asm: a wrapper is stale (rustc_prover wrappers.sh)"
  cache_get Proofs/lean_prover_asm
  build Proofs/lean_prover_asm '(ProverAsm|NativeProver|NativeRustcProver)'
  step "lean_prover_asm: the ingested prover functions, built (Bridge's ProverX64V3ClmulCode), which faithful.sh prints"
  python3 -I lake-build.py Bridge ProverX64V3ClmulCode || fail "lean_prover_asm: the ingested prover functions do not build"
  step "lean_prover_asm: the ingested prover functions are rustc's (rustc_prover/ingest/faithful.sh)"
  Bridge/rustc_prover/ingest/faithful.sh --no-panic-skip || fail "lean_prover_asm: an ingested prover function is not rustc's (faithful.sh)"
  step "lean_prover_asm: the lists of the pinned functions and tables (rustc_prover/ingest/inventory.py --check)"
  Bridge/rustc_prover/ingest/inventory.py --check || fail "lean_prover_asm: a list of the pinned prover is stale (inventory.py)"
  step "lean_prover_asm: a second reader finds the same functions and tables (inventory-gen.py, ProverAsmInventory)"
  python3 -I Proofs/lean_prover_asm/scripts/inventory-gen.py || fail "lean_prover_asm: the pinned assembly (inventory-gen.py)"
  rescan Proofs/lean_prover_asm
  python3 -I lake-build.py Proofs/lean_prover_asm ProverAsmInventory ||
    fail "lean_prover_asm: a listed function or table is not the pinned assembly's (ProverAsmInventory)"
  python3 -I Proofs/lean_prover_asm/scripts/inventory-gen.py --check ||
    fail "lean_prover_asm: the modules that were built are not the script's (inventory-gen.py --check)"
  step "lean_prover_asm: the inventory's checks fail on a real change (test-inventory-gen.sh)"
  Proofs/lean_prover_asm/run/test-inventory-gen.sh >&2 || fail "lean_prover_asm: the inventory accepts a changed list"
  step "lean_prover_asm: the printers of the ingested programs and the known answers' checker"
  python3 -I lake-build.py Proofs/lean_prover_asm print-transcript-code-arm print-transcript-code-x64 \
    check-transcript-kat dump-tables || fail "lean_prover_asm: an executable"
  step "lakefiles: again, with the packages the build fetched"
  python3 -I tools/lakefile-scan.py . \
    || fail "a lakefile is Lean, skips the kernel, loads code into Lean or requires an unpinned package, the statement requires more than Spec, or a proof project can build against another statement"
  step "lean_prover_asm: Keccak-f's tables are the crates' (gen-rust-tables.py --check)"
  python3 -I Proofs/lean_prover_asm/scripts/gen-rust-tables.py --check ||
    fail "lean_prover_asm: RustTables.lean is stale (gen-rust-tables.py)"
  step "lean_prover_asm: the field sites of the pinned assembly (field-sites.py --check, field-site-gen.py --check-known)"
  python3 -I Proofs/lean_prover_asm/scripts/field-sites.py --check ||
    fail "lean_prover_asm: FieldLanes64/SITES.md is stale (field-sites.py)"
  python3 -I Proofs/lean_prover_asm/scripts/field-site-gen.py --check-known ||
    fail "lean_prover_asm: a committed module of FieldLanes64/Sites is not what field-site-gen.py writes"
  step "lean_prover_asm: the alignment files, the shared functions and the assembly's faithfulness"
  Proofs/lean_prover_asm/ingest/aligns.sh --check || fail "lean_prover_asm: an alignment file is stale (aligns.sh)"
  Proofs/lean_prover_asm/ingest/shared.sh || fail "lean_prover_asm: a shared function is not lean_sig_asm's (shared.sh)"
  Proofs/lean_prover_asm/ingest/faithful.sh || fail "lean_prover_asm: an ingested program is not rustc's (faithful.sh)"
  # The pinned prover assembly is not committed (`Bridge/rustc_prover/build.sh` writes it): the check runs when it is
  # there, and always with `RODATA_CLOSURE=1`.
  if [[ -f Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s || -n ${RODATA_CLOSURE:-} ]]; then
    step "lean_prover_asm: the contracts state the read-only data their entries read (rodata.sh --check: labels, alignments and bytes)"
    Bridge/rustc_prover/ingest/rodata.sh --check > /dev/null ||
      fail "lean_prover_asm: a contract expected clean misses a table its closure reads, or a table's bytes or alignment differ from the assembly's (Bridge/rustc_prover/ingest/rodata.sh)"
  fi
  step "lean_prover_asm: the gates fail on a real change (test-gates-mutation-transcript.sh, but its pin part)"
  Proofs/lean_prover_asm/run/test-gates-mutation-transcript.sh compare shared aligns kat statement >&2 ||
    fail "lean_prover_asm: a gate accepts a mutant"
  step "lean_prover_asm: the known answers, and the axioms of the end theorems and the witnesses (prover-check.sh)"
  LAKE_BUILD="python3 -I $PWD/lake-build.py ." Proofs/lean_prover_asm/run/prover-check.sh >&2 ||
    fail "lean_prover_asm: the known answers or an end theorem's axioms"
  step "lean_prover_asm: the pinned assembly runs to the known answers (empirical-check.sh)"
  Proofs/lean_prover_asm/run/empirical-check.sh >&2 || fail "lean_prover_asm: the pinned assembly on the known answers"
  # The package's declaration lists, which CI checks too (`run/axioms.sh`): a run per architecture, and the tier's
  # transcript, the models and the pool's trampolines in development mode, where `heavy_decide` is `native_decide`
  # (`ProverAsm.Heavy`).
  axioms_test
  local run
  for run in x64 arm tier models pool; do
    bg "Proofs/lean_prover_asm: axiom footprint ($run)" capped Proofs/lean_prover_asm/run/axioms.sh "$run"
  done
  fast_check Proofs/lean_prover_asm
  if wants lean_sig_asm || wants lean_vm_asm; then replay Proofs/lean_prover_asm; else replay Bridge Proofs/lean_prover_asm; fi
}
# The prover's end package (`prover_end`): the hypotheses of `lean_prover_asm`'s end theorems that `lean_vm` proves,
# discharged where both are in scope. Its workspace requires both by path and builds into their directories, so it runs
# after their builds and their checks; its modules import neither Kraken nor the executor's model, only the
# specification's side of `lean_prover_asm` (`ProverAsm/Model/End/Replay.lean`).
prover_end() {
  local axioms_in=""
  if wants together || wants lean_vm || wants lean_prover_asm; then wait_bg; fi
  no_escapes Proofs/prover_end
  lakefiles
  statement_scan
  cache_get Proofs/prover_end
  build Proofs/prover_end 'ProverEnd'
  axioms Proofs/prover_end ProverEnd.Replay ProverEnd.execKeccaks_eq ProverEnd.replayKeccaks_of_execute \
    ProverEnd.replayFactsOf
  axioms Proofs/prover_end ProverEnd.Opening ProverEnd.accepts_of_follows ProverEnd.accepts_opening \
    ProverEnd.accepts_opening_leanIsa ProverEnd.restClaims_eq
  axioms Proofs/prover_end ProverEnd.End ProverEnd.specSide
  axioms Proofs/prover_end ProverEnd.Complete ProverEnd.modelCompleteness ProverEnd.machineBytes_eq_proof
  axioms Proofs/prover_end ProverEnd.Choice ProverEnd.validChoice_of_execute
  axioms Proofs/prover_end ProverEnd.StackTree ProverEnd.treesAgree_stackTree
  replay Proofs/prover_end
}
# Every lean_vm executable, in one build; those the checks run without the build's other outputs (`exes`).
EXES=(node-vectors guest-core guest-cert guest-memory scheme-vectors guest-diff leanvm-verify leanvm-prove
  leanvm-execute guest-run aggregate-diff test-runs)
RUNS=(node-vectors scheme-vectors guest-diff leanvm-verify leanvm-prove leanvm-execute guest-run aggregate-diff)

# The projects' targets (the statement's through common's) and lean_vm's executables in one build from
# lean_vm, whose workspace holds the other four, so that their modules build beside lean_vm's instead of one
# project after another. The projects' own builds below are then skipped, but the statement's: `Spec` and
# `Security` always build on their own.
TOGETHER=(LeanVM LeanVMTests "${EXES[@]}" @spec/Spec @security/Security @fast/Fast @common/Common)
together() {
  local p
  lakefiles
  for p in Spec Security Proofs/fast Proofs/common Proofs/lean_vm; do
    no_escapes "$p"
  done
  # Mathlib's cache in lean_vm's workspace alone: the other projects build in it, from its packages, and their axioms
  # are asked there, so their own packages are never read.
  once "cache:Proofs/common" || true
  cache_get Proofs/lean_vm
  # the checks that need no build but their executables, during the regeneration
  if wants lean_vm; then lean_vm_runs; fi
  if wants leanvm; then vectors; fi
  regen
  early_wait
  step "the statement and the three proof projects: one build, its modules admitted by memory"
  python3 -I lake-build.py Proofs/lean_vm "${TOGETHER[@]}" 2>&1 | tee "$log/build.txt"
  # Its last step replays every module's warnings: the projects' own builds would only repeat them.
  if grep -E "^warning: Common.*has been deprecated" "$log/build.txt"; then
    fail "deprecated API"
  fi
  # Not `Spec` or `Security`: they build on their own, `Spec` in a workspace with no package (`spec`), where
  # nothing but Lean core and `Std.Data.HashMap` can be imported, `Security` in one with `Spec` alone.
  for p in fast common lean_vm; do once "build:Proofs/$p"; done
  axioms_in=Proofs/lean_vm
}

executables() {
  once executables || return 0
  step "lean_vm: the executables"
  python3 -I lake-build.py Proofs/lean_vm "${EXES[@]}"
  touch "$log/exes.ok"
}

lean_vm() {
  no_escapes Proofs/lean_vm
  cache_get Proofs/lean_vm
  # the checks that need no build but their executables, during the regeneration
  lean_vm_runs
  if wants leanvm; then vectors; fi
  regen
  early_wait
  # Fails on any warning and on an axiom footprint beyond Lean's three for the end theorems
  # (`LeanVM.lean`'s `#guard_msgs`).
  if once "build:Proofs/lean_vm"; then
    step "lean_vm: build, its modules admitted by memory"
    python3 -I lake-build.py Proofs/lean_vm LeanVM LeanVMTests
  fi
  # The end theorems, and the lean_vm theorems `Proofs/lean_vm/axiom-pins.txt` lists.
  local pins
  pins=$(grep -v '^#' Proofs/lean_vm/axiom-pins.txt)
  axioms Proofs/lean_vm LeanVM $pins
  executables
  fast_check Proofs/lean_vm tests
  # `CHECK_ALL_BUILT`: a file touched once lean_vm's build is complete, for CI's cache, which keeps it whatever the
  # checks after it say (`lean.yml`)
  [ -z "${CHECK_ALL_BUILT:-}" ] || touch "$CHECK_ALL_BUILT"
  bg "lean_vm: the private-import firewall holds (firewall-canary)" python3 -I tools/firewall-canary.py
  bg "lean_vm: the firewalls' bases reach no CompPoly or heavy library publicly (public-closure)" public_closure
  # The tests' runs too slow for the interpreter (`tests/LeanVMTests/Runs.lean`), compiled; `lake env`
  # for the `.olean` it reads.
  bg "lean_vm: the tests' runs (test-runs)" in_lean_vm lake env .lake/build/bin/test-runs
}
in_lean_vm() { (cd Proofs/lean_vm && capped "$@"); }
# What the firewalls' bases import publicly, every certificate loads: no CompPoly, whose fields the
# firewalls allow through the fields' bridge's private import, and none of the heavy libraries. Nor
# do the light layers' hubs reach ArkLib or VCVio. After the regeneration, which writes some bases'
# imports.
public_closure() {
  bash tools/test-public-closure.sh || fail "public-closure.py misses a planted violation"
  python3 -I tools/public-closure.py --forbid CompPoly. ArkLib. VCVio. Mathlib.Algebra.Polynomial. \
    Mathlib.RingTheory. Mathlib.LinearAlgebra. Mathlib.Analysis. Mathlib.Topology. \
    Mathlib.MeasureTheory. Mathlib.Probability. --firewalls \
    Proofs/lean_vm/LeanVM/Guest/{B2C/CertFirewall,B2C/CertFirewallVerifier}.lean \
    Proofs/lean_vm/LeanVM/Guest/{Bridge/Firewall,Mode/Firewall,ViewFirewall,GenericFirewall}.lean
  python3 -I tools/public-closure.py --forbid ArkLib. VCVio. --bases LeanVM.Protocol.Whir.NovelBasis \
    LeanVM.Protocol.Field Common.Generator.MulN LeanVM.Guest.KeccakBytes
}
# lean_vm's checks that read no build but their executable, once it is built (`exes`)
lean_vm_runs() {
  once lean_vm_runs || return 0
  bg "lean_vm: the Rust vectors' costly checks (node-vectors)" after exes in_lean_vm .lake/build/bin/node-vectors
}
# A private import stops a rebuild, as `tools/deps.py` assumes (`Proofs/lean_vm/LeanVM/Guest/PackHash.lean`).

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
    marked fixtures Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh Proofs/lean_vm/tests/fixtures/verifier
  bg "leanvm: the WHIR tables and the fold rounds' certificate are the search's (verifier's whir_table)" \
    cargo test --release -p verifier --test whir_table
  bg "leanvm: the honest hints are the Rust's, the guest runs on them, the statement's executor runs it as the Rust does, and the guest prover's proof is accepted, and the aggregation API makes the Rust's proofs (guest-diff, leanvm-execute, guest-run, aggregate-diff)" guest_diff
  bg "leanvm: the known answers and both schemes' rejected signatures on the statement's schemes, compiled (scheme-vectors)" \
    after exes in_lean_vm .lake/build/bin/scheme-vectors
  bg "leanvm: Rust-vs-Lean differential" fuzz_verifier
  bg "leanvm: the statement's honest prover's proofs, Lean-made, against both verifiers (prover-diff)" prover_diff
}
guest_diff() {
  local gd f name pids=() outs=() i rc=0 prove
  gd=$(mktemp -d)
  # its Rust shares the export's build directory, whose lock the export would wait for
  await regen-lean
  (cd Proofs/lean_vm && cargo build --release --manifest-path scripts/guest-export/Cargo.toml &&
    LEANVM_GUEST_DIFF="$gd/diff" LEANVM_GUEST_EXEC="$gd/exec" scripts/target/release/guest-export --guest-diff)
  await exes
  # each case's witness check, each case's run and the leaf's proof are independent processes
  [ -e "$gd/diff/leaf.txt" ] || fail "guest-diff: no leaf case to prove"
  for f in "$gd"/diff/*.txt; do
    name=$(basename "$f" .txt)
    in_lean_vm .lake/build/bin/guest-diff "$f" > "$gd/guest-diff.$name.out" 2>&1 &
    pids+=($!) outs+=("$gd/guest-diff.$name.out")
    prove=()
    [ "$name" != leaf ] || prove=(--prove-case leaf)
    in_lean_vm .lake/build/bin/guest-run --rust "$gd/exec" ${prove[@]+"${prove[@]}"} "$f" > "$gd/guest-run.$name.out" 2>&1 &
    pids+=($!) outs+=("$gd/guest-run.$name.out")
  done
  in_lean_vm .lake/build/bin/leanvm-execute "$gd"/exec/*/ > "$gd/leanvm-execute.out" 2>&1 &
  pids+=($!) outs+=("$gd/leanvm-execute.out")
  in_lean_vm .lake/build/bin/aggregate-diff --prove-case leaf "$gd"/diff/api/*.txt > "$gd/aggregate-diff.out" 2>&1 &
  pids+=($!) outs+=("$gd/aggregate-diff.out")
  for i in "${!pids[@]}"; do wait "${pids[$i]}" || rc=1; cat "${outs[$i]}"; done
  rm -rf "$gd"
  return "$rc"
}
fuzz_verifier() {
  cargo build --release --manifest-path Proofs/lean_vm/scripts/rust-verifier-cli/Cargo.toml
  await fixtures
  await exes
  (cd Proofs/lean_vm && python3 -I scripts/fuzz-verifier.py tests/fixtures/verifier --jobs "$par")
}
prover_diff() {
  local pd
  pd=$(mktemp -d)
  Proofs/lean_vm/scripts/export-prover-traces-rust.sh "$pd" > /dev/null
  await exes
  in_lean_vm .lake/build/bin/leanvm-execute "$pd"/*/
  await fixtures
  (cd Proofs/lean_vm && python3 -I scripts/prover-diff.py "$pd" --mutations 40 --jobs "$par" --identical \
    --expected tests/fixtures/verifier)
  rm -rf "$pd"
}

# `lean`: the ten Lean projects; `vectors`: the checks against leanVM's Rust.
projects=()
for p in "$@"; do
  case $p in
    lean) projects+=(together statement common lean_vm elf lean_sig_asm lean_vm_asm lean_prover_asm prover_end) ;;
    vectors) projects+=(leanvm) ;;
    *) projects+=("$p") ;;
  esac
done
[ ${#projects[@]} -gt 0 ] || projects=(together statement common lean_vm elf lean_sig_asm lean_vm_asm lean_prover_asm prover_end
  leanvm)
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
    together | statement | common | lean_vm | elf | lean_sig_asm | lean_vm_asm | lean_prover_asm | prover_end | leanvm)
      "$p" ;;
    *) fail "unknown project $p" ;;
  esac
done
wait_bg
step "all checks passed: ${projects[*]}"
