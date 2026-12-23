#!/usr/bin/env bash
# Regenerates every file written from the guest, in dependency order, after a change to the guest
# (`LeanVM/Guest/Program/`, its language `LeanVM/Dsl/`), to its placeholders or to its compiler:
#
#   scripts/regen-guest.sh                 # write
#   scripts/regen-guest.sh --check         # write nothing, fail if any file is stale
#   scripts/regen-guest.sh --from STEP     # resume at STEP: export programs core deployed changes vt core-mode
#                                          # memory whir count tables decoder backend traced pieces placed
#   scripts/regen-guest.sh --jobs N        # the job cap of the Lean builds (lake-build.py's --jobs) and of core-mode
#   scripts/regen-guest.sh --mem GB        # the Lean builds' memory budget (lake-build.py's --mem)
#   scripts/regen-guest.sh --lean-done F   # touch F once no Lean build of this run is left (check-all.sh's `early`)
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
# were removed since the last run that succeeded, with the hand-written modules that read them: the proofs to
# adapt. Not regenerated here: the verifier fixtures (`scripts/export-verifier-fixtures-rust.sh`,
# before the differential tests) and the WHIR levels' certificates (`scripts/whir-params/gen.py`, after a
# change to the WHIR parameters).
# The `export` step compiles the guest with the Lean back end at its fixed point (`scripts/guest-artifact`:
# `guests/lean_ethereum.compiled` and its committed digest `guests/lean_ethereum.digest`), which guest-export then
# exports as the statement's program. The `programs` step writes the Lean back end's compilation of the test programs
# (`tests/LeanVMTests/Programs/`) and the aggregation tests' snippets, which the Rust tests, the benchmark and the
# fixtures load. The `deployed` step writes the Lean back end's tables of the guest, which the counts read
# (`guest-tables`: `Guest/Deployed/Data.lean`), and the decoder's places of its values (`guest-tables --decoder-inputs`,
# then `scripts/decoder-places`: `Guest/DecoderTables/GuestPlaces*`). The `backend` step writes the Lean back end's
# guest data: the soundness obligations' tables and evaluation modules (`guest-oblgen`); the `traced`, `pieces`,
# `placed` steps the guest's compilation as data (`guest-traced`), the kernel's checks of its tables (`guest-pieces`), and
# the placed functions with the checks of their emission (`guest-placed`).
#
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
check=() from=export jobs=() lean_done= keep_going=
while [ $# -gt 0 ]; do
  case $1 in
    --check) check=(--check) ;;
    --from) from=$2; shift ;;
    --jobs) jobs+=(--jobs "$2"); export CORE_MODE_JOBS=$2; shift ;;
    --mem) jobs+=(--mem "$2"); shift ;;
    --lean-done) lean_done=$2; shift ;;
    --keep-going) keep_going=1 ;;
    *) echo "usage: scripts/regen-guest.sh [--check] [--from STEP] [--jobs N] [--mem GB] [--lean-done FILE] [--keep-going]" >&2; exit 2 ;;
  esac
  shift
done
steps=(export programs core deployed changes vt core-mode memory whir count tables decoder backend traced pieces placed)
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
# One regeneration at a time in a tree (`--check`s may share it): the lock is on fd 8, held until the run's last process
# ends.
mkdir -p .lake
exec 8>>.lake/regen.lock
python3 -I -c 'import fcntl, sys; fcntl.flock(8, (fcntl.LOCK_SH if sys.argv[1:] else fcntl.LOCK_EX) | fcntl.LOCK_NB)' \
  ${check[@]+"${check[@]}"} 2> /dev/null ||
  { echo "error: another regen-guest.sh, or what a killed one left, is running in $PWD: wait for it to end" >&2; exit 1; }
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
parts_core=(core_ir core_vsat core_valnames pows callees) targets_core=(guest-core guest-pows)
parts_deployed=(deployed) targets_deployed=(guest-tables)
parts_changes=(changes) targets_changes=()
parts_vt=(vt) targets_vt=()
parts_core_mode=(core_mode_pows core_mode_fnreg core_mode_fams core_mode_down core_mode_heap) targets_core_mode=()
parts_memory=(memory) targets_memory=(guest-memory)
parts_whir=(whir_data whir_mat_plan whir_queries) targets_whir=(guest-core)
parts_count=(count_gen count_vsos count_loops) targets_count=()
parts_tables=(tables) targets_tables=(LeanVM.Guest.Fast.WhirTemplate LeanVM.Guest.B1.Opening.QueriesT
  LeanVM.Guest.Memory.GuestCallees LeanVM.Generated)
parts_decoder=(decoder) targets_decoder=(LeanVM.Guest.CoreData LeanVM.Guest.DecoderTables.GuestTables
  LeanVM.Guest.Sites.Inventory)
parts_backend=(backend_obl) targets_backend=(guest-oblgen LeanVM.Guest.CoreData LeanVM.Guest.B1.Opening.QueriesLoops)
parts_traced=(traced) targets_traced=(guest-traced)
parts_pieces=(pieces) targets_pieces=(guest-pieces)
parts_placed=(placed) targets_placed=(guest-placed)

part_export() {
  step "export: the compiled guest and its digest (guest-artifact), then the bytecode (guest-export)"
  # The core IR before the change, for the `changes` step: that of the last run that succeeded, so kept (`pending`)
  # until a run succeeds with its changes listed. None on a fresh checkout, where the generated files are not there yet.
  if [ ${#check[@]} -eq 0 ] && [ ! -e .lake/guest-before/pending ]; then
    rm -rf .lake/guest-before
    if compgen -G "LeanVM/Guest/Data/Core*.lean" > /dev/null; then
      mkdir -p .lake/guest-before/Data && cp LeanVM/Guest/Data/Core*.lean .lake/guest-before/Data/
      if [ -d LeanVM/Guest/Fn ]; then cp -R LeanVM/Guest/Fn .lake/guest-before/Fn; fi
      if [ -d LeanVM/Guest/Pack ]; then cp -R LeanVM/Guest/Pack .lake/guest-before/Pack; fi
    fi
  fi
  # empty: the core this run writes is not yet compared with the baseline
  if [ ${#check[@]} -eq 0 ] && [ -d .lake/guest-before ]; then : > .lake/guest-before/pending; fi
  # The Lean back end compiles the guest at its fixed point (`guests/lean_ethereum.compiled`), which guest-export then
  # reads as the statement's program: under the Lake lock, as its Lean build may meet `pre`'s.
  (lock9; scripts/guest-artifact --digest ${check[@]+"${check[@]}"} ${jobs[@]+"${jobs[@]}"}) 9>"$tmp/lake.lock"
  # guest-export embeds the compiled guest (`include_str!`): built again, so that it reads the one just written.
  cargo build --release --manifest-path scripts/guest-export/Cargo.toml --target-dir scripts/target
  DBG_DISASM="$tmp/disasm.txt" capped scripts/target/release/guest-export . ${check[@]+"${check[@]}"}
  # The statement's code against `guest-export`'s disassembly, independently of the exporter.
  python3 -I scripts/guest-export/roundtrip.py . "$tmp/disasm.txt"
}

part_programs() {
  # The test programs and the aggregation tests' snippets, as the Rust tests, the benchmark and the fixtures load them.
  step "programs: the test programs compiled (guest-backend export programs, export snippets)"
  lakebuild guest-backend
  capped .lake/build/bin/guest-backend export programs ../../../crates/prover/lean_vm_core/tests/compiled ${check[@]+"${check[@]}"}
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

part_pows() {
  step "core: the powers of g the guest names and their checks (guest-pows)"
  gen guest-pows
}

# `Memory/GuestCallees.lean`, from the core IR alone: `guest-tables` imports it.
part_callees() {
  step "core: each function's callees' indices (scripts/count/gen.py callees)"
  in_place count/gen.py python3 -I scripts/count/gen.py . callees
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
  : > .lake/guest-before/pending  # a run `--from core` that fails keeps its baseline too
  step "changes: the functions whose bodies changed, and the modules that read them (guest-changes)"
  python3 -I scripts/guest-changes .lake/guest-before
  echo listed > .lake/guest-before/pending
}

part_vt() {
  step "vt: verify_tables' templates (scripts/b1c-vt/all.py)"
  python3 -I scripts/b1c-vt/all.py ${check[@]+"${check[@]}"}
}

# The core route's heap certificates (`CoreMode/Gen/`, `GenHL/`, `GenW/`, `GenWL/`): each function's powers of g,
# its own routing facts and families registered, the families `EndExecCoreNode` imports, then the certificates in one run
# (`scripts/core-mode/heapall.py --emit`), in that order.
part_core_mode_pows() {
  step "core-mode: each function's powers of g (scripts/core-mode/pows.py)"
  python3 -I scripts/core-mode/pows.py ${check[@]+"${check[@]}"}
}

part_core_mode_fnreg() {
  step "core-mode: each function's own routing facts and families registered (scripts/core-mode/fnreg.py)"
  python3 -I scripts/core-mode/fnreg.py ${check[@]+"${check[@]}"}
}

part_core_mode_fams() {
  local s
  for s in termcall monocall carry; do
    step "core-mode: the families' data (scripts/core-mode/$s.py)"
    python3 -I "scripts/core-mode/$s.py" ${check[@]+"${check[@]}"}
  done
}

part_core_mode_down() {
  step "core-mode: the facts carried to callees (scripts/core-mode/down.py)"
  python3 -I scripts/core-mode/down.py ${check[@]+"${check[@]}"}
}

part_core_mode_heap() {
  step "core-mode: the heap certificates (scripts/core-mode/heapall.py)"
  python3 -I scripts/core-mode/heapall.py --emit ${check[@]+"${check[@]}"}
}

part_memory() {
  step "memory: the memory layer's checks (guest-memory)"
  gen guest-memory
}

part_whir_data() {
  step "whir: the stacked opening's templates (whir-data)"
  python3 -I scripts/whir-data ${check[@]+"${check[@]}"}
}

part_whir_mat_plan() {
  step "whir: the matrices' plan (whir-mat-plan)"
  python3 -I scripts/whir-mat-plan ${check[@]+"${check[@]}"}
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

# It reads the `Memory/GuestCallees.lean` the `callees` part writes.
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
  lakebuild LeanVM.Guest.CoreData LeanVM.Guest.Data.Functions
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

part_placed() {
  step "placed: the guest's placed functions and their checks (guest-placed)"
  # A thread reserves address space, which `capped` limits: on a machine of many cores one a core would exceed it.
  LEAN_NUM_THREADS=16 gen guest-placed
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
# file (`pre`); then guest-core (`exes`), then guest-pows and guest-memory (`exes2`), while guest-core runs; then
# what the builds to come import of no file the regeneration writes after those generators and the value names
# (`pre2`: `tools/early.py`).
# A part's output is printed when it ends; a part whose inputs failed does not run.
after_pre=() after_exes=(export pre) after_exes2=(exes) after_exes3=(deployed) after_pre2=(memory pows callees)
after_programs=(export)
after_core_ir=(exes) after_core_vsat=(core_ir) after_core_valnames=(exes)
after_callees=(core_ir core_valnames) after_deployed=(pre2)
after_changes=(core_ir)
after_pows=(exes2)
after_vt=(core_ir core_valnames)
after_memory=(exes2 core_ir core_valnames)
# The heap certificates read the value names (`scripts/val-names/`).
# The memo of the heap certificates has all of `Data/` as input, so they start after `pows` has written its file there.
after_core_mode_pows=(core_ir) after_core_mode_fnreg=(core_ir core_valnames)
after_core_mode_fams=(core_mode_fnreg) after_core_mode_down=(core_mode_fams) after_core_mode_heap=(core_mode_pows core_mode_fams pows)
after_whir_data=(core_ir) after_whir_mat_plan=(whir_data exes) after_whir_queries=(whir_mat_plan)
after_count_gen=(whir_queries memory deployed)
after_count_vsos=(count_gen) after_count_loops=(count_vsos) after_tables=(count_vsos)
# `Sites/Inventory.lean`, which the decoder builds, imports the fast path: the tables and the matrices' plan.
after_decoder=(tables deployed)
after_backend_obl=(decoder core_vsat) after_traced=(pre2) after_pieces=(traced) after_placed=(exes3)
# `tools/early.py`'s modules of the targets given, then nothing written yet (`--before-export`) or its first
# generators' files (`FIRST`) only.
early_build() {
  local mods
  mods=$(python3 -I ../../tools/early.py "$@")
  [ -z "$mods" ] || lakebuild $mods
}
part_pre() {
  step "pre: what the Lean generators import of no generated file, while the export runs"
  early_build --before-export guest-core guest-pows guest-memory
}
part_exes() {
  step "exes: the core IR's generator (guest-core)"
  lakebuild guest-core
  touch "$tmp/built-guest-core"
}
# guest-pows and guest-memory import the export's files only: built while guest-core runs
part_exes2() {
  step "exes2: the powers' and the memory layer's generators (guest-pows, guest-memory)"
  lakebuild guest-pows guest-memory
  touch "$tmp/built-guest-pows" "$tmp/built-guest-memory"
}
# guest-placed imports the decoder's places, which the `deployed` step writes
part_exes3() {
  step "exes3: the placed functions' generator (guest-placed)"
  lakebuild guest-placed
  touch "$tmp/built-guest-placed"
}
# What fails here fails again in the part that needs it, which reports it.
part_pre2() {
  step "pre2: what the generators', the tables' and the decoder's builds import of no generated file still to be written"
  early_build "${targets_deployed[@]}" "${targets_traced[@]}" "${targets_pieces[@]}" "${targets_placed[@]}" guest-oblgen \
    $(printf '+%s\n' "${targets_tables[@]}" "${targets_decoder[@]}" ${owner_schemes[@]##*|}) || true
}

if [ ${#check[@]} -eq 0 ]; then
  # the generators built early only when they run
  todo=()
  # `core` and `whir` run guest-core (`whir-mat-plan` too), so every `--from` that reaches them builds it first
  case " ${selected[*]} " in *" core "*|*" whir "*) todo=(pre exes) ;; esac
  case " ${selected[*]} " in *" core "*|*" memory "*) todo+=(exes2) ;; esac
  todo+=(exes3 pre2)
  for s in "${selected[@]}"; do eval "todo+=(\"\${parts_${s//-/_}[@]}\")"; done
  # Waits for a part to end. A killed run's parts do not wait on, holding the lock; a part whose shell was killed (out
  # of memory) leaves no mark, and has failed.
  await() {
    until [ -e "$tmp/$1.ok" ] || [ -e "$tmp/$1.failed" ]; do
      kill -0 $$ 2> /dev/null || exit 1
      if [ -s "$tmp/$1.pid" ] && ! kill -0 "$(cat "$tmp/$1.pid")" 2> /dev/null && [ ! -e "$tmp/$1.ok" ]; then
        # said once, by the first part to see it
        ! (set -C; : > "$tmp/$1.failed") 2> /dev/null || echo "error: the shell of $1 was killed (out of memory?)" >&2
      fi
      sleep 0.2
    done
  }
  pids=() failed=() skipped=()
  for p in "${todo[@]}"; do
    (
      # however the part ends, the parts waiting on it see it end
      trap '[ -e "$tmp/$p.ok" ] || touch "$tmp/$p.failed"' EXIT
      eval "deps=(\${after_$p[@]+\"\${after_$p[@]}\"})"
      for d in ${deps[@]+"${deps[@]}"}; do
        case " ${todo[*]} " in *" $d "*) ;; *) continue ;; esac
        await "$d"
        [ -e "$tmp/$d.ok" ] || { touch "$tmp/$p.skipped"; exit 1; }
      done
      # not in an `if`'s condition, where `set -e` would not stop the part at its first failing command
      set +e
      start=$SECONDS
      (set -e; "part_$p") > "$tmp/$p.out" 2>&1
      rc=$?
      set -e
      ended "$p" "$rc" "$start" >> "$tmp/$p.out"
      if [ "$rc" -eq 0 ]; then touch "$tmp/$p.ok"; else exit 1; fi
    ) & pids+=($!); echo $! > "$tmp/$p.pid"
  done
  # `--lean-done`: once every part that builds with Lake has ended (the rest only run Lean on built modules)
  watcher=
  if [ -n "$lean_done" ]; then
    (
      for p in export pre exes exes2 exes3 pre2 programs core_ir pows deployed memory tables decoder backend_obl traced \
        pieces placed; do
        case " ${todo[*]} " in *" $p "*) ;; *) continue ;; esac
        await "$p"
      done
      touch "$lean_done"
    ) & watcher=$!
  fi
  for i in "${!todo[@]}"; do
    wait "${pids[$i]}" ||
      if [ -e "$tmp/${todo[$i]}.skipped" ]; then skipped+=("${todo[$i]}"); else failed+=("${todo[$i]}"); fi
    [ -e "$tmp/${todo[$i]}.out" ] && cat "$tmp/${todo[$i]}.out"
  done
  [ -z "$watcher" ] || wait "$watcher"
  if [ ${#failed[@]} -gt 0 ]; then
    echo "error: failed: ${failed[*]}${skipped[*]:+; not run: ${skipped[*]}}" >&2
    kept_going || true
    exit 1
  fi
  kept_going
  [ ! -s .lake/guest-before/pending ] || rm .lake/guest-before/pending
  step "done: commit what git status shows, adapt the proofs of the functions guest-changes listed, if any, then python3 -I ../../lake-build.py . LeanVM LeanVMTests (formal/AGENTS.md, Changing the spec)"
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
