#!/usr/bin/env bash
# Print a compact Markdown summary of the `formal/Proofs/lean_sig_asm` trusted surface and check status.
# Designed for `$GITHUB_STEP_SUMMARY` in `.github/workflows/sig-asm-proofs.yml` and local inspection.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
pkg=$(cd "$here/.." && pwd)
root=$(cd "$pkg/../../.." && pwd)

stmt_files=$(find "$pkg/../../Bridge/SphincsAsm/Statement" -name '*.lean' | wc -l | tr -d ' ')
ingest_lines=$(cat "$root"/formal/Bridge/RustcIngest/*.lean | wc -l | tr -d ' ')
pinned_asm=$(wc -l < "$pkg/../../Bridge/rustc/SHA256SUMS" | tr -d ' ')

check_cmd() {
  if "$@" >/dev/null 2>&1; then
    echo "pass"
  else
    echo "FAIL"
  fi
}

esc_status=$(check_cmd python3 -I "$root/formal/tools/escape-scan.py" "$root/formal/Bridge" "$root/formal/Proofs/elf" "$pkg")
lake_status=$(check_cmd python3 -I "$root/formal/tools/lakefile-scan.py" "$root/formal")
stmt_out=$(mktemp)
trap 'rm -f "$stmt_out"' EXIT
if python3 -I "$root/formal/tools/statement-scan.py" --codeowners "$root/.github/CODEOWNERS" --list-closure "$root/formal" >"$stmt_out" 2>/dev/null; then
  stmt_status="pass"
  guarded_files=$(wc -l < "$stmt_out" | tr -d ' ')
else
  stmt_status="FAIL"
  guarded_files=$(grep -vc ':' "$stmt_out" || true)
fi

axiom_summary() {
  local file=$1
  if [[ ! -f "$file" ]]; then
    echo "not recorded"
    return
  fi
  local total ok
  total=$(grep -c "depends on axioms:" "$file" || true)
  ok=$(grep -cF "depends on axioms: [propext, Classical.choice, Quot.sound]" "$file" || true)
  if [[ "$total" -gt 0 && "$total" -eq "$ok" ]]; then
    echo "$ok/$total standard"
  else
    echo "FAIL ($ok/$total standard)"
  fi
}

x64_ax=$(axiom_summary "${RUNNER_TEMP:-}/axioms_x64.txt")
arm_ax=$(axiom_summary "${RUNNER_TEMP:-}/axioms_arm.txt")

# `kernel-replay.sh`'s output, as the workflow records it, ends with `replayed N modules` only on success.
replay_file="${RUNNER_TEMP:-}/kernel_replay.txt"
if [[ ! -f "$replay_file" ]]; then
  replay_status="not recorded"
elif replayed=$(grep -E '^replayed [0-9]+ modules$' "$replay_file"); then
  replay_status="pass ($replayed)"
else
  replay_status="FAIL"
fi

cat <<EOF
### leanSPHINCS Assembly Formalization Summary

| Metric | Value |
| --- | --- |
| Proved functions (per architecture) | 6 core + 2 bindings wrappers |
| Statement modules (\`formal/Bridge/SphincsAsm/Statement/\`) | $stmt_files |
| Transitive guarded statement/TCB files (\`CODEOWNERS\`) | $guarded_files |
| Trusted assembly-ingestion meta code (\`formal/Bridge/RustcIngest/\`) | $ingest_lines lines |
| Pinned assembly snapshots (\`formal/Bridge/rustc/SHA256SUMS\`) | $pinned_asm |
| \`escape-scan.py\` (\`formal/Bridge\`, \`formal/Proofs/elf\`, \`formal/Proofs/lean_sig_asm\`) | $esc_status |
| \`lakefile-scan.py\` | $lake_status |
| \`statement-scan.py --codeowners\` | $stmt_status |
| End-theorem axioms (x86-64 / AArch64) | $x64_ax / $arm_ax |
| \`kernel-replay.sh\` (\`formal/Bridge\`, \`formal/Proofs/elf\`, \`formal/Proofs/lean_sig_asm\`) | $replay_status |

| Pinned assembly | SHA-256 (prefix) |
| --- | --- |
EOF

while read -r sha path; do
  [[ -n "${sha:-}" ]] || continue
  printf '| `%s` | `%s...` |\n' "$path" "${sha:0:16}"
done < "$pkg/../../Bridge/rustc/SHA256SUMS"
