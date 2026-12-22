#!/usr/bin/env bash
# The axiom footprint of the package's declarations (`formal/tools/axiom-footprint.sh`), from a built package: the one
# list that `formal/check-all.sh`, `.github/workflows/prover-asm-proofs.yml` and `prover-asm-kernel.yml` check.
#
#   run/axioms.sh [--kernel] [RUN...]    RUN: x64, arm, models, or a model library (ProverAsmModel<X>); default: the first three
#
# - x64, arm: every declaration of the trees `NativeProver`, `NativeRustcProver{X64,Arm}`, `ProverAsm.Transcript` and
#   `ProverAsm.Witness`, and of `Bridge`'s `Bridge.NativeRustcProver{X64,Arm}` and `Bridge.ProverAsm`, the root theorems
#   and the witnesses among them. Kraken's x86-64 and AArch64 modules cannot be loaded together: a run each.
# - models: the models' end lemmas and `heavy_decide`'s test.
# - ProverAsmModel<X>: every declaration of `ProverAsm.Model.<X>`, the libraries that a pull request's narrowed job
#   builds (`.github/scripts/affected.py`, `prover_asm_targets`); one run for all those given.
#
# Each depends on Lean's three standard axioms at most. In development mode (the default) `heavy_decide` is
# `native_decide` (`ProverAsm/Heavy.lean`), so the models' runs also allow its auxiliary axioms (`--allow-native`).
# `--kernel` reads the kernel-mode build (`formal/lake-build.py --kernel-checks`, `.lake/lakefile.kernel.toml`), where no
# run allows them. Every run is made; the script fails if one does.
set -euo pipefail
package=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
formal=$(cd "$package/../.." && pwd)
lake=(lake) native=(--allow-native)
if [ "${1:-}" = --kernel ]; then
  lake=(lake -f .lake/lakefile.kernel.toml) native=()
  shift
fi
[ $# -gt 0 ] || set -- x64 arm models
cd "$formal"
modules_in() { (cd "$1" && local skip=$2 && shift 2 && find "$@" -name '*.lean' | sed 's/\.lean$//; s,/,.,g' | grep -v "$skip" | sort | paste -sd ' ' -); }
# `footprint [--allow-native] PROJECT MODULES DECLARATION...`, in the package's workspace.
footprint() {
  (cd "$package" && "${lake[@]}" env bash "$formal/tools/axiom-footprint.sh" "$@")
}
status=0 libraries=() roots=()
for run in "$@"; do
  case $run in
    x64|arm)
      if [ "$run" = x64 ]; then arch=X64 other=Arm; else arch=Arm other=X64; fi
      footprint Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm "$other" NativeProver "NativeRustcProver$arch" ProverAsm) $(modules_in . "$other" "Bridge/NativeRustcProver$arch" Bridge/ProverAsm)" \
        'NativeProver.*' "NativeRustcProver$arch.*" 'ProverAsm.Transcript.*' 'ProverAsm.Witness.*' \
        "Bridge.NativeRustcProver$arch.*" 'Bridge.ProverAsm.*' || status=1
      ;;
    models)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverAsm/Model) ProverAsm.HeavyTest" \
        ProverAsm.Model.Transcript.proveFrom_new ProverAsm.Model.Transcript.proveFrom_intoProof \
        ProverAsm.Model.Transcript.holds_grind ProverAsm.Model.Keccak.permute_vec \
        ProverAsm.Model.Keccak.permuteFirstRow_vec ProverAsm.Model.Keccak.keccakFMany_eq \
        ProverAsm.Model.Ntt.twiddle_eq ProverAsm.Model.Ntt.radix8_eq ProverAsm.Model.Ntt.runLayers_col \
        ProverAsm.Model.Ntt.stackCodes_eq ProverAsm.Model.Merkle.leafHash_eq ProverAsm.Model.Merkle.Builder.good_absorb \
        ProverAsm.Model.Merkle.Builder.finish_root ProverAsm.Model.Merkle.Builder.finish_levels \
        heavy_decide_sum heavy_decide_ne || status=1
      ;;
    ProverAsmModel?*)
      libraries+=("ProverAsm/Model/${run#ProverAsmModel}")
      roots+=("ProverAsm.Model.${run#ProverAsmModel}.*")
      ;;
    *)
      echo "axioms.sh: unknown run '$run' (x64, arm, models or ProverAsmModel<X>)" >&2
      exit 2
      ;;
  esac
done
if [ ${#libraries[@]} -gt 0 ]; then
  footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
    "$(modules_in Proofs/lean_prover_asm NONE "${libraries[@]}")" "${roots[@]}" || status=1
fi
exit "$status"
