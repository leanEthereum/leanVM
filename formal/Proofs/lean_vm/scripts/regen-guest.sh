#!/usr/bin/env bash
# Regenerates every file written from the guest, in dependency order, after a change to the guest
# (`LeanVM/Guest/Program/`, its language `LeanVM/Dsl/`), to its placeholders or to its compiler:
#
#   scripts/regen-guest.sh                 # write
#   scripts/regen-guest.sh --check         # write nothing, fail if any file is stale
#   scripts/regen-guest.sh --from STEP     # resume at STEP: export programs core deployed changes vt cert bridge
#                                          # core-mode memory res whir count tables decoder backend traced pieces
#                                          # cpleval kernel
#   scripts/regen-guest.sh --jobs N        # the Lean builds' job cap (lake-build.py's --jobs)
#   scripts/regen-guest.sh --mem GB        # the Lean builds' memory budget (lake-build.py's --mem)
#   scripts/regen-guest.sh --lean-done F   # touch F once no Lean build of this run is left (check-all.sh's `early`)
#   scripts/regen-guest.sh --early 'T ...' # build the early part of targets T too (`tools/early.py`, with `pre2`)
#   scripts/regen-guest.sh --keep-going    # a function the core route or the counts cannot take is reported and left
#                                          # out, the run going on, then failing at its end (`genfiles.keep_going`)
#
# Run from anywhere; it works in lean_vm. Each step's generator reads only what the steps before it
# wrote, so a step that fails names what to fix before the rest can run, and `--from` resumes there.
# Writing, the parts whose inputs are written run at once (`after_<part>`, below).
# `--check` writes nothing, so every generator reads the tree as it is: the export and the Lean builds
# the checks need go first, then every check runs at once, each one's output printed when all are
# done, and every stale file is reported, not only the first.
# The `changes` step (`scripts/guest-changes`) lists the functions whose bodies changed, were added or
# were removed since the last export, with the hand-written modules that read them: the proofs to
# adapt. Not regenerated here: the verifier fixtures (`scripts/export-verifier-fixtures-rust.sh`,
# before the differential tests) and the WHIR levels' certificates (`scripts/whir-params/gen.py`, after a
# change to the WHIR parameters).
# The `export` step compiles the guest with the Lean back end at its fixed point (`scripts/guest-artifact`:
# `guests/lean_ethereum.compiled` and its committed core digest `guests/lean_ethereum.digest`), which guest-export then
# exports as the statement's program. The `programs` step writes the Lean back end's compilation of the test programs
# (`tests/LeanVMTests/Programs/`) and the aggregation tests' snippets, which the Rust tests, the benchmark and the
# fixtures load. The `deployed` step writes the Lean back end's tables of the guest, which the counts read
# (`guest-tables`: `Guest/Deployed/Data.lean`), and the decoder's places of its values (`guest-tables --decoder-inputs`,
# then `scripts/decoder-places`: `Guest/DecoderTables/GuestPlaces*`). The `backend` step writes the Lean back end's
# guest data: the soundness obligations' tables and evaluation modules (`guest-oblgen`); the `traced`, `pieces`,
# `cpleval` and `kernel` steps its kernel-checked compilation of the guest (`guest-traced`, `guest-pieces`,
# `guest-pieces test`), the completeness checks' evaluation modules (`guest-cpleval`) and the checked back end's checks
# (`guest-kernel`).
#
# MAIN'S ROUTE (the Python guest's, which the Lean back end replaces; deleted with it): the steps `cert`, `bridge` and
# `res`, the parts `emit_k`, `core_mode_glue`, `core_mode_callc`, `core_mode_loopcc`, `core_mode_heap`,
# `core_mode_heaploc` and `core_mode` (pairings, frame walks, route data; the back end's route has
# `scripts/core-mode/heapall.py --emit` instead, with `termcall.py`, `monocall.py` and `carry.py` as core-mode parts),
# the decoder's owner tables, and guest-export's Python source (`source.rs`). Every place that names them is marked
# `MAIN'S ROUTE` below.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
check=() from=export jobs=() lean_done= early_of=() keep_going=
while [ $# -gt 0 ]; do
  case $1 in
    --check) check=(--check) ;;
    --from) from=$2; shift ;;
    --jobs) jobs+=(--jobs "$2"); shift ;;
    --mem) jobs+=(--mem "$2"); shift ;;
    --lean-done) lean_done=$2; shift ;;
    --early) read -ra early_of <<< "$2"; shift ;;
    --keep-going) keep_going=1 ;;
    *) echo "usage: scripts/regen-guest.sh [--check] [--from STEP] [--jobs N] [--mem GB] [--lean-done FILE] [--early TARGETS] [--keep-going]" >&2; exit 2 ;;
  esac
  shift
done
# MAIN'S ROUTE: cert, bridge, res.
steps=(export programs core deployed changes vt cert bridge core-mode memory res whir count tables decoder backend
  traced pieces cpleval kernel)
case " ${steps[*]} " in *" $from "*) ;; *) echo "unknown step $from: one of ${steps[*]}" >&2; exit 2 ;; esac
step() { printf '\n==> [%dm%02ds] %s\n' $((SECONDS / 60)) $((SECONDS % 60)) "$*"; }
# `ended PART RC START`: the line that ends a part's output, when it ended and how long it took.
ended() {
  printf '==> [%dm%02ds] %s: %s after %ds\n' $((SECONDS / 60)) $((SECONDS % 60)) "$1" \
    "$([ "$2" -eq 0 ] && echo done || echo failed)" $((SECONDS - $3))
}
capped() { ([ "$(uname)" = Darwin ] || ulimit -v "${LEAN_VMEM_KB:-40000000}" || exit; exec "$@"); }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# The core IR's parse, shared by the core-mode generators; their pairings, computed once while what they
# read is unchanged (`scripts/core-mode/memo.py`).
export CORE_MODE_CACHE=$tmp/core-mode.pkl CORE_MEMO=$tmp/memo
# The count generators' parse of the core IR, shared (`scripts/count/core.py`).
export COUNT_CORE_CACHE=$tmp/count-core
# `--keep-going`: the generators list here what they left out (`scripts/genfiles.py`'s `keep_going`)
if [ -n "$keep_going" ]; then export REGEN_KEEP_GOING=$tmp/kept-going; : > "$REGEN_KEEP_GOING"; fi
# What `--keep-going` left out, printed; the run fails if anything was.
kept_going() {
  [ -n "${REGEN_KEEP_GOING:-}" ] && [ -s "$REGEN_KEEP_GOING" ] || return 0
  echo "error: left out (--keep-going):" >&2; sort -u "$REGEN_KEEP_GOING" >&2; return 1
}

# A Lean build: skipped under `--check`, which builds every target first (`prebuild`). One at a time
# (`$tmp/lake.lock`): the parts run at once, and a Lean run of built modules (`leanrun`) waits for no
# build to be writing them.
built=
# flock(1) on fd 9, which macOS lacks: the lock is on the shared open file, held until the subshell exits.
lock9() { python3 -I -c 'import fcntl; fcntl.flock(9, fcntl.LOCK_EX)'; }
lakebuild() { [ -n "$built" ] || (lock9; python3 -I ../../lake-build.py . "$@" ${jobs[@]+"${jobs[@]}"} ${keep_going:+--keep-going}) 9>"$tmp/lake.lock"; }
leanrun() { (lock9; capped lake env lean "$@") 9>"$tmp/lake.lock"; }

# The Lean generators import the data the export wrote, and no file a later step writes: writing, they are built
# as soon as the export has run (`exes`, `exes2`), and then only run.
gen() {
  local exe=$1; shift
  [ -e "$tmp/built-$exe" ] || lakebuild "$exe"
  capped ".lake/build/bin/$exe" "$@" ${check[@]+"${check[@]}"}
}

# A generator without a check mode of its own, run as one under `--check` (`scripts/check-in-place`).
in_place() {
  local name=$1; shift
  if [ ${#check[@]} -eq 0 ]; then "$@"; else python3 -I scripts/check-in-place "$name" "$@"; fi
}

# Each step's parts, and the Lean targets they run.
parts_export=(export) targets_export=()
parts_programs=(programs) targets_programs=(guest-backend)
parts_core=(core_ir core_vsat core_valnames) targets_core=(guest-core)
parts_deployed=(deployed) targets_deployed=(guest-tables)
parts_changes=(changes) targets_changes=()
parts_vt=(vt) targets_vt=()
# MAIN'S ROUTE: the steps `cert` and `bridge`; core-mode's parts from `core_mode_glue` on.
parts_cert=(cert cert_run emit_k) targets_cert=(guest-cert)
parts_core_mode=(core_mode_fnreg core_mode_anylink core_mode_sigc core_mode_pows core_mode_glue
  core_mode_callc core_mode_loopcc core_mode_heap core_mode_heaploc core_mode)
targets_core_mode=()
parts_bridge=(bridge_align bridge_checks) targets_bridge=()
parts_memory=(memory) targets_memory=(guest-memory)
# MAIN'S ROUTE.
parts_res=(res) targets_res=()
parts_whir=(whir_data whir_mat_plan walk_known whir_queries) targets_whir=(guest-core)
parts_count=(count_gen count_vsos count_loops) targets_count=()
parts_tables=(tables) targets_tables=(LeanVM.Guest.Fast.WhirTemplate LeanVM.Guest.B1.Opening.QueriesT
  LeanVM.Guest.Memory.GuestCallees LeanVM.Generated)
parts_decoder=(decoder) targets_decoder=(LeanVM.Guest.Glob LeanVM.Guest.DecoderTables.GuestTables
  LeanVM.Guest.Sites.Inventory)
parts_backend=(backend_obl) targets_backend=(guest-oblgen LeanVM.Guest.CoreData LeanVM.Guest.B1.Opening.QueriesLoops)
parts_traced=(traced) targets_traced=(guest-traced)
parts_pieces=(pieces pieces_test) targets_pieces=(guest-pieces)
parts_cpleval=(cpleval) targets_cpleval=(guest-cpleval)
parts_kernel=(kernel) targets_kernel=(guest-kernel)

part_export() {
  step "export: the compiled guest and its digest (guest-artifact), then bytecode, source, programs (guest-export)"
  # The core IR before the change, for the `changes` step.
  # None on a fresh checkout, where the generated files are not there yet.
  if [ ${#check[@]} -eq 0 ]; then
    rm -rf .lake/guest-before
    if compgen -G "LeanVM/Guest/Data/Core*.lean" > /dev/null; then
      mkdir -p .lake/guest-before/Data && cp LeanVM/Guest/Data/Core*.lean .lake/guest-before/Data/
      if [ -d LeanVM/Guest/Fn ]; then cp -R LeanVM/Guest/Fn .lake/guest-before/Fn; fi
      if [ -d LeanVM/Guest/Pack ]; then cp -R LeanVM/Guest/Pack .lake/guest-before/Pack; fi
    fi
  fi
  # The Lean back end compiles the guest at its fixed point (`guests/lean_ethereum.compiled`), which guest-export then
  # reads as the statement's program: under the Lake lock, as its Lean build may meet `pre`'s.
  (lock9; scripts/guest-artifact --digest ${check[@]+"${check[@]}"} ${jobs[@]+"${jobs[@]}"}) 9>"$tmp/lake.lock"
  # guest-export embeds the compiled guest (`include_str!`): built again, so that it reads the one just written.
  cargo build --release --manifest-path scripts/guest-export/Cargo.toml
  DBG_DISASM="$tmp/disasm.txt" capped scripts/target/release/guest-export . ${check[@]+"${check[@]}"}
  # The statement's code against the Rust compiler's own disassembly, independently of the exporter.
  python3 -I scripts/guest-export/roundtrip.py . "$tmp/disasm.txt"
}

part_programs() {
  # The test programs and the aggregation tests' snippets, as the Rust tests, the benchmark and the fixtures load them.
  step "programs: the test programs compiled (guest-backend export programs, export snippets)"
  lakebuild guest-backend
  capped .lake/build/bin/guest-backend export programs ../../../crates/zkdsl/tests/compiled ${check[@]+"${check[@]}"}
  capped .lake/build/bin/guest-backend export snippets ../../../crates/aggregation/snippets ${check[@]+"${check[@]}"}
}

part_core_ir() {
  step "core: the core IR (guest-core)"
  gen guest-core
}

part_core_valnames() {
  step "core: the value names the proofs cite (scripts/val-names/gen.py)"
  python3 -I scripts/val-names/gen.py ${check[@]+"${check[@]}"}
}

part_core_vsat() {
  step "core: where verify_sub's obligations sit (VsAt)"
  python3 -I scripts/vs-at ${check[@]+"${check[@]}"}
}

part_deployed() {
  step "deployed: the back end's tables (guest-tables), the decoder's places (--decoder-inputs, decoder-places)"
  gen guest-tables
  capped .lake/build/bin/guest-tables --decoder-inputs "$tmp/decoder-inputs.txt"
  python3 -I scripts/decoder-places --backend "$tmp/decoder-inputs.txt" ${check[@]+"${check[@]}"}
}

part_changes() {
  [ ${#check[@]} -eq 0 ] && [ -d .lake/guest-before ] || return 0
  step "changes: the functions whose bodies changed, and the modules that read them (guest-changes)"
  python3 -I scripts/guest-changes .lake/guest-before
}

part_vt() {
  step "vt: verify_tables' templates (scripts/b1c-vt/all.py)"
  python3 -I scripts/b1c-vt/all.py ${check[@]+"${check[@]}"}
}

# MAIN'S ROUTE.
# guest-cert computes each function's certificate in a task of its own: on at most `cert_threads` threads, each of
# which reserves about 1.3 GB of address space, within `capped`'s limit.
cert_threads=$(nproc 2>/dev/null || sysctl -n hw.ncpu)
cap_threads=$(( (${LEAN_VMEM_KB:-40000000} / 1000000 - 6) * 3 / 4 ))
[ "$cert_threads" -le "$cap_threads" ] || cert_threads=$cap_threads
[ "$cert_threads" -ge 1 ] || cert_threads=1

# The certificates and the files the verified emitter's modules read; then those modules (`scripts/emit/packs.py`): each
# function's choices and its kernel check in its pack (`Pack/*/Emit*`), its `EmitAt` (`Emit/Glue/Fn*`), every function's
# `RunSound` (`Emit/All`), after every function's conformance (the verified emitter, as `scripts/emit/emit.py`
# transcribes it, at the choices `scripts/emit/gen.py` reads off the code, gives every function's code, `Emit.emitOk`,
# `scripts/emit/conform.py`: a change to the compiler fails here). One run of guest-cert, part `cert_run`; part `cert`
# ends once guest-cert's own files are written, before the emitter's modules, so that what reads only them starts then.
part_cert() {
  step "cert: the certificates (guest-cert's own files)"
  # `cert_run.failed` too: a part it waits on that failed leaves guest-cert unrun
  until [ -e "$tmp/cert-files" ] || [ -e "$tmp/cert-run.end" ] || [ -e "$tmp/cert_run.failed" ]; do sleep 0.2; done
  [ -e "$tmp/cert-files" ]
}

part_cert_run() {
  step "cert: the certificates and the verified emitter's modules (guest-cert, scripts/emit/packs.py)"
  local rc=0
  LEAN_NUM_THREADS=$cert_threads gen guest-cert --files-done "$tmp/cert-files" || rc=$?
  touch "$tmp/cert-run.end"
  return "$rc"
}

# The kernel walk's statement handlers (`Emit/EmitK.lean`'s generated region), copied from the emitter's cases
# (`Emit/Emit.lean`), which they must equal (`walkL_eq`). It reads only `Emit.lean`.
part_emit_k() {
  step "cert: the kernel walk's statement handlers (scripts/emit/mkk.py)"
  python3 -I scripts/emit/mkk.py ${check[@]+"${check[@]}"}
}

# MAIN'S ROUTE.
# The core route (`LeanVM/Guest/CoreMode/Assemble.lean`): its functions' signatures, heap certificates, pairings, frame
# walks and route data. Every function keeps its signature (its contract, by hand in its rule file
# `scripts/core-mode/fn/<f>.py`, or as written) and its frame walk takes its facts from the frame layout and its own
# walk. A function's own routing rules are in its rule file (`scripts/core-mode/fnrules.py`).
# The first five read only the core IR, the compiled data and certificates, the alignment and the rule files, and
# write apart: they run at once, after `cert`, the glue after the bridge's alignment links (`Bridge/ProgAl/Link*`),
# which the pairings and the route data read too. The bodies with calls and the loop helpers then run at once, then
# the heap certificates two ways at once, then the rest in turn. `res` runs after fnreg,
# which parses the core IR for every later generator (`coreir.py`'s cache).
part_core_mode_fnreg() {
  step "core-mode: each function's own routing facts and families registered (scripts/core-mode/fnreg.py)"
  python3 -I scripts/core-mode/fnreg.py ${check[@]+"${check[@]}"}
}

part_core_mode_anylink() {
  step "core-mode: the claim list's callees linked to its table (scripts/core-mode/anylink.py)"
  python3 -I scripts/core-mode/anylink.py ${check[@]+"${check[@]}"}
}

part_core_mode_sigc() {
  step "core-mode: each function's signature (scripts/core-mode/sigc.py)"
  python3 -I scripts/core-mode/sigc.py ${check[@]+"${check[@]}"}
}

part_core_mode_pows() {
  step "core-mode: each function's powers of g (scripts/core-mode/pows.py)"
  python3 -I scripts/core-mode/pows.py ${check[@]+"${check[@]}"}
}

part_core_mode_glue() {
  step "core-mode: the functions' ties to their global index (scripts/core-mode/glue.py)"
  python3 -I scripts/core-mode/glue.py ${check[@]+"${check[@]}"}
}

part_core_mode_callc() {
  step "core-mode: bodies with calls (scripts/core-mode/callc.py)"
  python3 -I scripts/core-mode/callc.py --emit ${check[@]+"${check[@]}"}
}

part_core_mode_loopcc() {
  step "core-mode: loop helpers (scripts/core-mode/loopcc.py)"
  python3 -I scripts/core-mode/loopcc.py --emit ${check[@]+"${check[@]}"}
}

part_core_mode_heap() {
  step "core-mode: heap certificates (scripts/core-mode/heap.py)"
  python3 -I scripts/core-mode/heap.py --emit LeanVM/Guest/CoreMode/GenOk ${check[@]+"${check[@]}"}
}

part_core_mode_heaploc() {
  step "core-mode: heap certificates by lean items (scripts/core-mode/heaploc.py)"
  python3 -I scripts/core-mode/heaploc.py ${check[@]+"${check[@]}"}
}

part_core_mode() {
  step "core-mode: pairings (scripts/core-mode/pair.py)"
  python3 -I scripts/core-mode/pair.py --emit ${check[@]+"${check[@]}"}
  step "core-mode: frame walks (scripts/core-mode/frame_gen.py)"
  in_place core-mode/frame_gen.py python3 -I scripts/core-mode/frame_gen.py
  step "core-mode: route data (scripts/core-mode/core.py)"
  python3 -I scripts/core-mode/core.py ${check[@]+"${check[@]}"}
  step "core-mode: the core route's certificates, the end theorem's assembly (scripts/core-mode/certs.py)"
  python3 -I scripts/core-mode/certs.py ${check[@]+"${check[@]}"}
}

# MAIN'S ROUTE.
# What the core route reads of the bridge (`core-mode`'s glue, pairings and route data): its alignment.
part_bridge_align() {
  step "bridge: the hint bridge's alignment checks (scripts/bridge-cert/align.py)"
  python3 -I scripts/bridge-cert/align.py ${check[@]+"${check[@]}"}
  step "bridge: the program's alignment assembled (scripts/bridge-cert/progal.py)"
  python3 -I scripts/bridge-cert/progal.py ${check[@]+"${check[@]}"}
}

part_bridge_checks() {
  step "bridge: the jump cells, computed, witness and allocation hints checked (scripts/bridge-cert/checks.py)"
  python3 -I scripts/bridge-cert/checks.py ${check[@]+"${check[@]}"}
}

part_memory() {
  step "memory: the memory layer's checks (guest-memory)"
  gen guest-memory
}

# MAIN'S ROUTE.
part_res() {
  step "res: the monotone claim lists' callers (scripts/core-mode/monocall.py)"
  python3 -I scripts/core-mode/monocall.py ${check[@]+"${check[@]}"}
  step "res: facts carried down to callees (scripts/core-mode/carry.py)"
  python3 -I scripts/core-mode/carry.py ${check[@]+"${check[@]}"}
  step "res: check_opening_terminal's callers (scripts/core-mode/termcall.py)"
  python3 -I scripts/core-mode/termcall.py ${check[@]+"${check[@]}"}
  step "res: every family carried down to callees, in one walk (scripts/core-mode/down.py)"
  python3 -I scripts/core-mode/down.py ${check[@]+"${check[@]}"}
}

part_whir_data() {
  step "whir: the stacked opening's templates (whir-data)"
  python3 -I scripts/whir-data ${check[@]+"${check[@]}"}
}

part_whir_mat_plan() {
  step "whir: the matrices' plan (whir-mat-plan)"
  python3 -I scripts/whir-mat-plan ${check[@]+"${check[@]}"}
}

part_walk_known() {
  step "whir: the walks' obligations (walk-known-all)"
  python3 -I scripts/walk-known-all ${check[@]+"${check[@]}"}
}

part_whir_queries() {
  step "whir: the query walks and the opening's specializations (whir-queries)"
  in_place whir-queries python3 -I scripts/whir-queries/all.py .
}

part_count_gen() {
  step "count families (scripts/count/gen.py)"
  in_place count/gen.py python3 -I scripts/count/gen.py . all
}

part_count_vsos() {
  step "count families (scripts/count/vsos.py)"
  in_place count/vsos.py python3 -I scripts/count/vsos.py .
}

# After `count/gen.py`, which writes the `Memory/GuestCallees.lean` it reads.
part_count_loops() {
  step "count: the loop helpers' entries (scripts/core-mode/loopcheck.py)"
  python3 -I scripts/core-mode/loopcheck.py ${check[@]+"${check[@]}"}
}

part_tables() {
  step "tables: open_stacked's call tables (scripts/whir-tables.lean)"
  lakebuild "${targets_tables[@]}"
  leanrun --run scripts/whir-tables.lean ${check[@]+"${check[@]}"}
}

part_decoder() {
  # The tables are written from the guest's entries and the back end's return counts (the `deployed` step's
  # `--decoder-inputs`), the owner tables from the links' maps, and the chunks from the tables just written.
  step "decoder tables, the schemes' owner tables and the chunks"
  local d=$tmp/decoder
  mkdir -p "$d"
  if [ ! -s "$tmp/decoder-inputs.txt" ]; then
    lakebuild guest-tables
    capped .lake/build/bin/guest-tables --decoder-inputs "$tmp/decoder-inputs.txt"
  fi
  lakebuild LeanVM.Guest.Glob
  leanrun scripts/decoder-tables-entries.lean | sed -n "s/^entries: //p" > "$d/entries.txt"
  python3 -I scripts/decoder-tables --entries "$d/entries.txt" --backend "$tmp/decoder-inputs.txt" \
    ${check[@]+"${check[@]}"}
  # The owner tables read the schemes' links (`B1/Sig`); under `--keep-going` a part that fails is reported and the
  # rest runs, so the regeneration reaches its end while a scheme's links are being redone.
  decoder_part "the schemes' owner tables (B1/Sig links)" decoder_owners "$d" || return
  decoder_part "the decoder's tables' inputs" decoder_inputs "$d" || return
  [ -s "$d/in.txt" ] || return 0
  sed -n "s/^sites: //p" "$d/in.txt" > "$d/sites.txt"
  python3 -I scripts/decoder-table-chunks --site-cells "$d/sites.txt" ${check[@]+"${check[@]}"}
}

# MAIN'S ROUTE.
# Each scheme's owners, printed by its own script once its links are built: `scheme|script|targets`. Under
# `--keep-going` one scheme's failure is listed and the other's tables are still written.
owner_schemes=("leanXMSS|decoder-owners.lean|LeanVM.Guest.B1.Sig.XmssLinks LeanVM.Guest.Fast.Xmss"
  "leanSPHINCS|decoder-owners-sphincs.lean|LeanVM.Guest.B1.Sig.SphincsLinks LeanVM.Guest.B1.Sig.SpLayerLinks LeanVM.Guest.Fast.Sphincs")
decoder_owners() {
  local s scheme script targets ok=1
  : > "$1/owners.txt"
  for s in "${owner_schemes[@]}"; do
    IFS='|' read -r scheme script targets <<< "$s"
    decoder_part "$scheme's owner tables" owner_lines "$1/owners.txt" "$script" $targets || ok=0
  done
  [ "$ok" = 1 ] || return 1
  python3 -I scripts/decoder-owners --owners "$1/owners.txt" ${check[@]+"${check[@]}"}
}

# One scheme's owner lines, appended to $1: its script $2, after its links $3... are built.
owner_lines() {
  local out=$1 script=$2
  shift 2
  lakebuild "$@" && leanrun "scripts/$script" >> "$out"
}

decoder_inputs() {
  lakebuild LeanVM.Guest.DecoderTables.GuestTables LeanVM.Guest.Sites.Inventory &&
    leanrun scripts/decoder-tables-inputs.lean > "$1/in.txt"
}

# One part of the decoder step: its failure ends the step, or under `--keep-going` is listed and the step goes on.
decoder_part() {
  local what=$1; shift
  "$@" && return 0
  [ -n "$keep_going" ] || return 1
  echo "decoder: $what failed" >> "$REGEN_KEEP_GOING"
}

part_backend_obl() {
  # Reads the core data and B1's `openingQueriesLoops` from their `.olean`s, so under `lake env`.
  step "backend: the soundness obligations' guest tables and evaluation modules (guest-oblgen)"
  lakebuild "${targets_backend[@]}"
  capped lake env .lake/build/bin/guest-oblgen ${check[@]+"${check[@]}"}
}

part_traced() {
  step "traced: the guest's traced input to the back end (guest-traced)"
  gen guest-traced
}

part_pieces() {
  step "pieces: the kernel's checks of the guest's compilation (guest-pieces)"
  gen guest-pieces
}

part_pieces_test() {
  step "pieces: the compiled test program from its pieces (guest-pieces test)"
  lakebuild guest-pieces
  capped .lake/build/bin/guest-pieces test ${check[@]+"${check[@]}"}
}

part_cpleval() {
  step "cpleval: the completeness checks' evaluation modules (guest-cpleval)"
  gen guest-cpleval
}

part_kernel() {
  step "kernel: the checked back end's checks of the guest (guest-kernel)"
  gen guest-kernel
}

# A generated module git neither tracks nor ignores is no generator's, and the `LeanVM.*` glob would build it: removed
# first, reported under `--check` (`scripts/genfiles.py --orphans`).
[ ${#check[@]} -gt 0 ] || python3 -I scripts/genfiles.py --orphans

selected=() started=
for s in "${steps[@]}"; do
  [ "$s" = "$from" ] && started=1
  [ -n "$started" ] && selected+=("$s")
done

# Writing, each part starts once the parts whose output it reads are done (`after_<part>`, parts of the
# steps not selected counting as done), so independent parts run at once. The Lean builds, one at a time, go
# as early as what they read allows: while the export runs, what the Lean generators import of no generated
# file (`pre`); then guest-core (`exes`), then guest-cert and guest-memory (`exes2`), while guest-core runs; then
# what the tables' and the decoder's builds import of no file the regeneration writes after the export (`pre2`).
# A part's output is printed when it ends; a part whose inputs failed does not run.
after_pre=() after_exes=(export pre) after_exes2=(exes) after_pre2=(exes2)
after_programs=(export)
# MAIN'S ROUTE: `after_` of cert, cert_run, emit_k, bridge_align, bridge_checks, core_mode_glue, core_mode_callc,
# core_mode_loopcc, core_mode_heap, core_mode_heaploc, core_mode and res; the `cert` in the others' (their inputs are
# then the core IR's parts).
after_core_ir=(exes) after_core_vsat=(core_ir) after_core_valnames=(exes)
after_deployed=(core_ir)
after_changes=(core_ir)
after_vt=(core_ir core_valnames) after_cert=() after_cert_run=(exes2 core_vsat core_valnames changes vt)
after_memory=(exes2 core_ir core_valnames)
after_emit_k=()
after_bridge_align=(cert) after_bridge_checks=(bridge_align)
# anylink and sigc read the value names (`scripts/val-names/`): after `core_valnames` themselves, not only through `cert`.
after_core_mode_fnreg=(cert) after_core_mode_anylink=(cert core_valnames) after_core_mode_sigc=(cert core_valnames)
after_core_mode_pows=(cert)
after_core_mode_glue=(bridge_align)
after_core_mode_callc=(core_mode_fnreg core_mode_anylink core_mode_sigc) after_core_mode_loopcc=(core_mode_fnreg
  core_mode_anylink core_mode_sigc)
after_core_mode_heap=(core_mode_callc core_mode_loopcc bridge_align)
after_core_mode_heaploc=(core_mode_callc core_mode_loopcc bridge_align)
after_core_mode=(core_mode_heap core_mode_heaploc core_mode_pows core_mode_glue)
after_res=(core_mode_fnreg) after_whir_data=(cert) after_whir_mat_plan=(whir_data exes)
after_walk_known=(whir_mat_plan cert) after_whir_queries=(walk_known)
after_count_gen=(whir_queries memory cert deployed)
after_count_vsos=(count_gen) after_count_loops=(count_vsos) after_tables=(count_vsos)
# `Sites/Inventory.lean`, which the decoder builds, imports the fast path: the tables and the matrices' plan.
after_decoder=(cert tables deployed)
# The back end's guest data, once everything above is written.
after_backend_obl=(decoder) after_traced=(backend_obl) after_pieces=(traced) after_pieces_test=(pieces)
after_cpleval=(pieces_test) after_kernel=(pieces_test)
# `tools/early.py`'s modules of the targets given, then nothing written yet (`--before-export`) or the export only.
early_build() {
  local mods
  mods=$(python3 -I ../../tools/early.py "$@")
  [ -z "$mods" ] || lakebuild $mods
}
part_pre() {
  step "pre: what the Lean generators import of no generated file, while the export runs"
  early_build --before-export guest-core guest-cert guest-memory
}
part_exes() {
  step "exes: the core IR's generator (guest-core)"
  lakebuild guest-core
  touch "$tmp/built-guest-core"
}
# guest-cert and guest-memory import the export's files only: built while guest-core runs
part_exes2() {
  step "exes2: the certificates' and the memory layer's generators (guest-cert, guest-memory)"
  lakebuild guest-cert guest-memory
  touch "$tmp/built-guest-cert" "$tmp/built-guest-memory"
}
# with `--early`, the caller's early build too, while the generators run
part_pre2() {
  step "pre2: what the tables', the decoder's and \`--early\`'s builds import of no file written after the export"
  early_build $(printf '+%s\n' "${targets_tables[@]}" "${targets_decoder[@]}") ${early_of[@]+"${early_of[@]}"}
}

if [ ${#check[@]} -eq 0 ]; then
  # the generators built early only when they run
  todo=()
  # `core` and `whir` run guest-core (`whir-mat-plan` too), so every `--from` that reaches them builds it first
  case " ${selected[*]} " in *" core "*|*" whir "*) todo=(pre exes) ;; esac
  case " ${selected[*]} " in *" cert "*|*" memory "*) todo+=(exes2) ;; esac
  case " ${selected[*]} " in *" tables "*|*" decoder "*) todo+=(pre2) ;; esac
  for s in "${selected[@]}"; do eval "todo+=(\"\${parts_${s//-/_}[@]}\")"; done
  pids=() failed=()
  for p in "${todo[@]}"; do
    (
      # however the part ends, the parts waiting on it see it end
      trap '[ -e "$tmp/$p.ok" ] || touch "$tmp/$p.failed"' EXIT
      eval "deps=(\${after_$p[@]+\"\${after_$p[@]}\"})"
      for d in ${deps[@]+"${deps[@]}"}; do
        case " ${todo[*]} " in *" $d "*) ;; *) continue ;; esac
        until [ -e "$tmp/$d.ok" ] || [ -e "$tmp/$d.failed" ]; do sleep 0.2; done
        [ -e "$tmp/$d.ok" ] || exit 1
      done
      # not in an `if`'s condition, where `set -e` would not stop the part at its first failing command
      set +e
      start=$SECONDS
      (set -e; "part_$p") > "$tmp/$p.out" 2>&1
      rc=$?
      set -e
      ended "$p" "$rc" "$start" >> "$tmp/$p.out"
      if [ "$rc" -eq 0 ]; then touch "$tmp/$p.ok"; else exit 1; fi
    ) & pids+=($!)
  done
  # `--lean-done`: once every part that builds with Lake has ended (the rest only run Lean on built modules)
  watcher=
  if [ -n "$lean_done" ]; then
    (
      for p in export pre exes exes2 pre2 programs core_ir deployed cert_run memory tables decoder backend_obl traced \
        pieces pieces_test cpleval kernel; do
        case " ${todo[*]} " in *" $p "*) ;; *) continue ;; esac
        until [ -e "$tmp/$p.ok" ] || [ -e "$tmp/$p.failed" ]; do sleep 0.2; done
      done
      touch "$lean_done"
    ) & watcher=$!
  fi
  for i in "${!todo[@]}"; do
    wait "${pids[$i]}" || failed+=("${todo[$i]}")
    [ -e "$tmp/${todo[$i]}.out" ] && cat "$tmp/${todo[$i]}.out"
  done
  [ -z "$watcher" ] || wait "$watcher"
  if [ ${#failed[@]} -gt 0 ]; then
    echo "error: failed: ${failed[*]}" >&2
    kept_going || true
    exit 1
  fi
  kept_going
  step "done: adapt the proofs guest-changes listed, then python3 -I ../../lake-build.py . LeanVM LeanVMTests (formal/AGENTS.md, Changing the spec)"
  exit 0
fi

# The parts given, at once, each one's output printed in order when all are done; those that fail are
# added to `failed`.
failed=()
run_parts() {
  local p i pids=() names=("$@")
  for p in "${names[@]}"; do
    (
      start=$SECONDS
      # not in an `if`'s or `||`'s condition, where `set -e` would not stop the part at its first failing command
      set +e
      (set -e; "part_$p")
      rc=$?
      ended "$p" "$rc" "$start"
      exit "$rc"
    ) > "$tmp/$p.out" 2>&1 & pids+=($!)
  done
  for i in "${!names[@]}"; do
    wait "${pids[$i]}" || failed+=("${names[$i]}")
    cat "$tmp/${names[$i]}.out"
  done
}

# The export builds leanVM's Rust and no other check reads it: it goes first, alone.
if [ "${selected[0]}" = export ]; then
  run_parts export
  selected=("${selected[@]:1}")
fi
targets=() parts=()
for s in "${selected[@]}"; do
  v=${s//-/_}
  eval "targets+=(\${targets_$v[@]+\"\${targets_$v[@]}\"}); parts+=(\"\${parts_$v[@]}\")"
done
if [ ${#targets[@]} -gt 0 ]; then
  step "the checks' Lean builds: $(printf '%s\n' "${targets[@]}" | sort -u | tr '\n' ' ')"
  python3 -I ../../lake-build.py . $(printf '%s\n' "${targets[@]}" | sort -u) ${jobs[@]+"${jobs[@]}"}
fi
built=1
[ -z "$lean_done" ] || touch "$lean_done"
run_parts "${parts[@]}"
# every generated module but the export's marked (`LeanVM/Generated.lean`): no linter runs on it
step "marks: every generated module says generated_module (scripts/genfiles.py --unmarked)"
python3 -I scripts/genfiles.py --unmarked || failed+=(marks)
python3 -I scripts/genfiles.py --orphans --check || failed+=(orphans)
if [ ${#failed[@]} -gt 0 ]; then
  echo "error: stale or failed: ${failed[*]}" >&2
  exit 1
fi
step "done: every file derived from the guest is current"
