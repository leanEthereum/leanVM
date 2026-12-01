#!/usr/bin/env bash
# Regenerates every file written from the guest, in dependency order, after a change to the guest
# (`guests/lean_ethereum.py`), to its placeholders or to its compiler:
#
#   scripts/regen-guest.sh                 # write
#   scripts/regen-guest.sh --check         # write nothing, fail if any file is stale
#   scripts/regen-guest.sh --from STEP     # resume at STEP: export programs core changes vt core-mode memory res deployed whir count tables decoder backend traced pieces cpleval kernel
#   scripts/regen-guest.sh --jobs N        # the Lean builds' job cap (lake-build.py's --jobs)
#   scripts/regen-guest.sh --lean-done F   # touch F once no Lean build of this run is left (check-all.sh's `early`)
#   scripts/regen-guest.sh --early 'T ...' # build the early part of targets T too (`tools/early.py`, with `pre2`)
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
# before the differential tests) and the fold rounds' table (`crates/verifier/tests/whir_table`, after a change to
# WHIR's folding). The `programs` step writes the Lean back end's compilation of the test programs
# (`tests/LeanVMTests/Programs/Sources.lean`) and of the aggregation tests' snippets, which the Rust tests, the Fibonacci
# benchmark and the fixtures load. The `deployed`, `backend`, `traced`, `pieces`, `cpleval` and `kernel` steps write the
# Lean back end's data of the guest: its tables (`guest-tables`), the soundness obligations' tables and evaluation
# modules (`guest-oblgen`), its kernel-checked compilation (`guest-traced`, `guest-pieces`), the completeness checks'
# evaluation modules (`guest-cpleval`) and the checked back end's checks (`guest-kernel`).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
check=() from=export jobs=() lean_done= early_of=()
while [ $# -gt 0 ]; do
  case $1 in
    --check) check=(--check) ;;
    --from) from=$2; shift ;;
    --jobs) jobs=(--jobs "$2"); shift ;;
    --lean-done) lean_done=$2; shift ;;
    --early) read -ra early_of <<< "$2"; shift ;;
    *) echo "usage: scripts/regen-guest.sh [--check] [--from STEP] [--jobs N] [--lean-done FILE] [--early TARGETS]" >&2; exit 2 ;;
  esac
  shift
done
steps=(export programs core changes vt core-mode memory res deployed whir count tables decoder backend traced pieces cpleval kernel)
case " ${steps[*]} " in *" $from "*) ;; *) echo "unknown step $from: one of ${steps[*]}" >&2; exit 2 ;; esac
step() { printf '\n==> [%dm%02ds] %s\n' $((SECONDS / 60)) $((SECONDS % 60)) "$*"; }
capped() { ([ "$(uname)" = Darwin ] || ulimit -v "${LEAN_VMEM_KB:-40000000}" || exit; exec "$@"); }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# The core IR's parse, shared by the core-mode generators; their heap certificates, computed once while what they
# read is unchanged (`scripts/core-mode/memo.py`).
export CORE_MODE_CACHE=$tmp/core-mode.pkl CORE_MEMO=$tmp/memo

# A Lean build: skipped under `--check`, which builds every target first (`prebuild`). One at a time
# (`$tmp/lake.lock`): the parts run at once, and a Lean run of built modules (`leanrun`) waits for no
# build to be writing them.
built=
# flock(1) on fd 9, which macOS lacks: the lock is on the shared open file, held until the subshell exits.
lock9() { python3 -I -c 'import fcntl; fcntl.flock(9, fcntl.LOCK_EX)'; }
lakebuild() { [ -n "$built" ] || (lock9; python3 -I ../lake-build.py . "$@" ${jobs[@]+"${jobs[@]}"}) 9>"$tmp/lake.lock"; }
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
parts_core=(core_ir core_vsat core_valnames core_gtab) targets_core=(guest-core)
parts_changes=(changes) targets_changes=()
parts_vt=(vt) targets_vt=()
parts_core_mode=(core_mode_fnreg core_mode_anylink core_mode_sigc core_mode_pows core_mode_heaploc core_mode)
targets_core_mode=()
parts_memory=(count_callees memory) targets_memory=(guest-memory)
parts_res=(res) targets_res=()
parts_deployed=(deployed) targets_deployed=(guest-tables)
parts_whir=(whir_data whir_mat_plan whir_queries) targets_whir=(guest-core)
parts_count=(count_gen count_vsos count_loops) targets_count=()
parts_tables=(tables) targets_tables=(LeanVM.Guest.Fast.WhirTemplate LeanVM.Guest.B1.Opening.QueriesT
  LeanVM.Guest.Memory.GuestCallees LeanVM.Generated)
parts_decoder=(decoder) targets_decoder=(LeanVM.Guest.Sites.Inventory)
parts_backend=(backend_obl) targets_backend=(guest-oblgen LeanVM.Guest.CoreData LeanVM.Guest.B1.Opening.QueriesLoops)
parts_traced=(traced) targets_traced=(guest-traced)
parts_pieces=(pieces pieces_test) targets_pieces=(guest-pieces)
parts_cpleval=(cpleval) targets_cpleval=(guest-cpleval)
parts_kernel=(kernel) targets_kernel=(guest-kernel)

part_export() {
  step "export: the compiled guest (guest-artifact), then bytecode (guest-export, from leanVM's sources)"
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
  # reads as the statement's program (`include_str!`: built again, so that it reads the one just written).
  scripts/guest-artifact ${check[@]+"${check[@]}"} ${jobs[@]+"${jobs[@]}"}
  cargo build --release --manifest-path scripts/guest-export/Cargo.toml
  capped scripts/target/release/guest-export . ${check[@]+"${check[@]}"}
}

part_programs() {
  step "programs: the test programs and the snippets compiled (guest-backend export programs, export snippets)"
  gen guest-backend export programs ../../crates/zkdsl/tests/compiled
  capped .lake/build/bin/guest-backend export snippets ../../crates/aggregation/snippets ${check[@]+"${check[@]}"}
}

part_core_ir() {
  step "core: the core IR (guest-core)"
  gen guest-core
}

part_core_valnames() {
  step "core: the value names the proofs cite (scripts/val-names/gen.py)"
  python3 -I scripts/val-names/gen.py ${check[@]+"${check[@]}"}
}

part_core_gtab() {
  step "core: the tables of powers of g (scripts/gtab)"
  python3 -I scripts/gtab ${check[@]+"${check[@]}"}
}

part_core_vsat() {
  step "core: where verify_sub's obligations sit (VsAt)"
  python3 -I scripts/vs-at ${check[@]+"${check[@]}"}
}

part_changes() {
  [ ${#check[@]} -eq 0 ] && [ -d .lake/guest-before ] || return 0
  step "changes: the functions whose bodies changed, and the modules that read them (guest-changes)"
  python3 -I scripts/guest-changes .lake/guest-before
}

part_vt() {
  step "vt: verify_tables' templates and their twins (scripts/b1c-vt/all.py)"
  python3 -I scripts/b1c-vt/all.py ${check[@]+"${check[@]}"}
}

# The core route (`formal/notes/core-mode.md`): its functions' own facts and families registered, their contracts
# checked against the core calling convention, their powers of `g`, the heap certificates by lean items
# (`heaploc.py`), and every function's heap certificate with its checks (`heapall.py --emit`). A function's own rules
# are in its rule file `scripts/core-mode/fn/<f>.py` (`scripts/core-mode/fnrules.py`). `res` runs after fnreg, which
# parses the core IR for every later generator (`coreir.py`'s cache).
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

part_core_mode_heaploc() {
  step "core-mode: heap certificates by lean items (scripts/core-mode/heaploc.py)"
  python3 -I scripts/core-mode/heaploc.py ${check[@]+"${check[@]}"}
}

part_core_mode() {
  step "core-mode: every function's heap certificate and its checks (scripts/core-mode/heapall.py --emit)"
  python3 -I scripts/core-mode/heapall.py --emit ${check[@]+"${check[@]}"}
}

part_count_callees() {
  step "memory: every function's callees (scripts/count/gen.py callees)"
  in_place count/gen.py python3 -I scripts/count/gen.py . callees
}

part_memory() {
  step "memory: the memory layer's checks (guest-memory)"
  gen guest-memory
}

part_deployed() {
  step "deployed: the back end's tables of the guest (guest-tables)"
  gen guest-tables
}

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
  # The decoder's tables and the table of places, from the back end's placement; the sites' codes off them.
  step "decoder tables, the table of places and the sites' place codes"
  local d=$tmp/decoder
  mkdir -p "$d"
  gen guest-tables --decoder
  lakebuild LeanVM.Guest.Sites.Inventory
  leanrun scripts/decoder-tables-inputs.lean > "$d/in.txt"
  sed -n "s/^sites: //p" "$d/in.txt" > "$d/sites.txt"
  sed -n "s/^splits: //p" "$d/in.txt" > "$d/splits.txt"
  python3 -I scripts/decoder-table-chunks --site-cells "$d/sites.txt" --site-splits "$d/splits.txt" \
    ${check[@]+"${check[@]}"}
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
  gen guest-pieces test
}

part_cpleval() {
  step "cpleval: the completeness checks' evaluation modules (guest-cpleval)"
  gen guest-cpleval
}

part_kernel() {
  step "kernel: the checked back end's checks of the guest (guest-kernel)"
  gen guest-kernel
}

selected=() started=
for s in "${steps[@]}"; do
  [ "$s" = "$from" ] && started=1
  [ -n "$started" ] && selected+=("$s")
done

# Writing, each part starts once the parts whose output it reads are done (`after_<part>`, parts of the
# steps not selected counting as done), so independent parts run at once. The Lean builds, one at a time, go
# as early as what they read allows: while the export runs, what the Lean generators import of no generated
# file (`pre`); then guest-core (`exes`), then guest-memory (`exes2`), while guest-core runs; then
# what the tables' and the decoder's builds import of no file the regeneration writes after the export (`pre2`).
# A part's output is printed when it ends; a part whose inputs failed does not run.
after_pre=() after_exes=(export pre) after_exes2=(exes) after_pre2=(exes2) after_programs=(export)
after_core_ir=(exes) after_core_vsat=(core_ir) after_core_valnames=(core_ir) after_core_gtab=()
after_changes=(core_ir) after_vt=(core_ir)
after_core_mode_fnreg=(core_ir) after_core_mode_anylink=(core_valnames) after_core_mode_sigc=(core_valnames)
after_core_mode_pows=(core_ir)
after_core_mode_heaploc=(core_mode_fnreg core_mode_anylink core_mode_sigc)
after_core_mode=(core_valnames core_mode_fnreg core_mode_anylink core_mode_sigc core_mode_pows)
after_count_callees=(vt) after_memory=(exes2 count_callees core_valnames)
after_res=(core_mode_fnreg) after_deployed=(core_ir)
after_whir_data=(core_ir) after_whir_mat_plan=(whir_data) after_whir_queries=(whir_mat_plan)
after_count_gen=(whir_queries memory deployed) after_count_vsos=(count_gen) after_count_loops=(count_vsos)
after_tables=(count_vsos core_gtab)
# `Sites/Inventory.lean`, which the decoder builds, imports the fast path: the tables and the matrices' plan.
after_decoder=(deployed tables)
# `guest-oblgen` reads the core data and B1's `openingQueriesLoops` (written by `whir-queries`).
after_backend_obl=(core_ir whir_queries)
# `guest-traced` and `guest-pieces` read the expanded guest and the exported functions; the pieces' modules
# import `Traced.lean`, which `guest-cpleval` and `guest-kernel` import with the pieces' layout and the
# back end's tables (`deployed`) and table of places (`decoder`).
after_traced=(export) after_pieces=(export) after_pieces_test=(pieces)
after_cpleval=(traced pieces deployed decoder) after_kernel=(traced pieces deployed decoder)
# `tools/early.py`'s modules of the targets given, then nothing written yet (`--before-export`) or the export only.
early_build() {
  local mods
  mods=$(python3 -I ../tools/early.py "$@")
  [ -z "$mods" ] || lakebuild $mods
}
part_pre() {
  step "pre: what the Lean generators import of no generated file, while the export runs"
  early_build --before-export guest-core guest-memory
}
part_exes() {
  step "exes: the core IR's generator (guest-core)"
  lakebuild guest-core
  touch "$tmp/built-guest-core"
}
# guest-memory imports the export's files only: built while guest-core runs
part_exes2() {
  step "exes2: the memory layer's generator (guest-memory)"
  lakebuild guest-memory
  touch "$tmp/built-guest-memory"
}
# with `--early`, the caller's early build too, while the generators run
part_pre2() {
  step "pre2: what the tables', the decoder's and \`--early\`'s builds import of no file written after the export"
  early_build $(printf '+%s\n' "${targets_tables[@]}" "${targets_decoder[@]}") ${early_of[@]+"${early_of[@]}"}
}

if [ ${#check[@]} -eq 0 ]; then
  # the generators built early only when they run
  todo=()
  case " ${selected[*]} " in *" core "*) todo=(pre exes) ;; esac
  case " ${selected[*]} " in *" memory "*) todo+=(exes2) ;; esac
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
      (set -e; "part_$p") > "$tmp/$p.out" 2>&1
      rc=$?
      set -e
      if [ "$rc" -eq 0 ]; then touch "$tmp/$p.ok"; else exit 1; fi
    ) & pids+=($!)
  done
  # `--lean-done`: once every part that builds with Lake has ended (the rest only run Lean on built modules)
  watcher=
  if [ -n "$lean_done" ]; then
    (
      for p in pre exes exes2 pre2 programs core_ir memory deployed tables decoder backend_obl traced pieces pieces_test \
          cpleval kernel; do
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
    exit 1
  fi
  step "done: adapt the proofs guest-changes listed, then python3 -I ../lake-build.py . LeanVM LeanVMTests (formal/AGENTS.md, Changing the spec)"
  exit 0
fi

# The parts given, at once, each one's output printed in order when all are done; those that fail are
# added to `failed`.
failed=()
run_parts() {
  local p i pids=() names=("$@")
  for p in "${names[@]}"; do
    ("part_$p") > "$tmp/$p.out" 2>&1 & pids+=($!)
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
  python3 -I ../lake-build.py . $(printf '%s\n' "${targets[@]}" | sort -u) ${jobs[@]+"${jobs[@]}"}
fi
built=1
[ -z "$lean_done" ] || touch "$lean_done"
run_parts "${parts[@]}"
# every generated module but the export's marked (`LeanVM/Generated.lean`): no linter runs on it
step "marks: every generated module says generated_module (scripts/genfiles.py --unmarked)"
python3 -I scripts/genfiles.py --unmarked || failed+=(marks)
if [ ${#failed[@]} -gt 0 ]; then
  echo "error: stale or failed: ${failed[*]}" >&2
  exit 1
fi
step "done: every file derived from the guest is current"
