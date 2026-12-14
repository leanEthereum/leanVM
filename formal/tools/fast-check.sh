#!/usr/bin/env bash
# `lake env bash tools/fast-check.sh PROJECT [--tests DIR...]`, in a workspace that built the proof project at the
# path PROJECT (`FastCheck.lean`): each executable of PROJECT's `lakefile.toml` reaches no slow leaf of the
# statement, from `main` or a constant evaluated when it starts, and each module below a source directory DIR of
# PROJECT that runs `#guard` or `#eval` reaches none from what they name and imports the copies, among PROJECT's (its
# modules outside `cli/` and the DIRs that run `fast_copy_modules`), of the fields' and Keccak's definitions it
# imports.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project_path=${LEAN_PATH:-}
unset LEAN_PATH
cd "$1"
shift
# The module of FILE below the source directory DIR.
module() { local m=${2#"$1"/}; m=${m#./}; echo "${m%.lean}" | tr / .; }
failed=0
roots=$(python3 -I -c 'import tomllib; print(" ".join(e["root"] for e in tomllib.load(open("lakefile.toml", "rb")).get("lean_exe", [])))')
for root in $roots; do
  lean --run "$here/FastCheck.lean" "$project_path" "$root" || failed=1
done
tests=() copies=()
if [ "${1:-}" = --tests ]; then
  shift
  excluded=(--exclude-dir=.lake --exclude-dir=cli --exclude-dir=scripts)
  for dir in "$@"; do
    excluded+=(--exclude-dir="$dir")
    while IFS= read -r file; do tests+=("$(module "$dir" "$file")=$file"); done \
      < <(grep -rlE --include='*.lean' '^[[:space:]]*#(guard|eval)([[:space:]]|$)' "$dir" | sort)
  done
  while IFS= read -r file; do copies+=("$(module . "$file")"); done \
    < <(grep -rlE --include='*.lean' "${excluded[@]}" '^fast_copy_modules' . | sort)
  lean --run "$here/FastCheck.lean" "$project_path" --tests ${tests[@]+"${tests[@]}"} \
    --copies ${copies[@]+"${copies[@]}"} || failed=1
fi
[ "$failed" -eq 0 ] || { echo "fast-check: a compiled run reaches a slow leaf of the statement" >&2; exit 1; }
echo "fast-check: $(echo $roots | wc -w | tr -d ' ') executables and ${#tests[@]} test modules run on the fast forms"
