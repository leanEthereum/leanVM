#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project_path=${LEAN_PATH:-}
unset LEAN_PATH
native_mode=strict
if [[ "$(pwd -P)" == "$(realpath "$here/..")/"* ]]; then
  if python3 -I "$here/escape-scan.py" --is-native-experiment "$here/../.."; then
    native_mode=draft-native
  fi
fi
exec lean --run "$here/AxiomFootprint.lean" "$project_path" "$native_mode" "$@"
