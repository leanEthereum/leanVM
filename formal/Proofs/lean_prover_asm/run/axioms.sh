#!/usr/bin/env bash
# The axiom footprint of the package's declarations (`formal/tools/axiom-footprint.sh`), from a built package: the one
# list that `formal/check-all.sh`, `.github/workflows/prover-asm-proofs.yml` and `prover-asm-kernel.yml` check.
#
#   run/axioms.sh [--kernel] [RUN...]    RUN: x64, arm, tier, models, pool, or a model library (ProverAsmModel<X>);
#                                        default: the first five
#
# - x64, arm: every declaration of the trees `NativeProver`, `NativeRustcProver{X64,Arm}`, `ProverAsm.Transcript` and
#   `ProverAsm.Witness`, and of `Bridge`'s `Bridge.NativeRustcProver{X64,Arm}` and `Bridge.ProverAsm`, the root theorems
#   and the witnesses among them. Kraken's x86-64 and AArch64 modules cannot be loaded together: a run each. Only the
#   transcript has an AArch64 proof: the arm run loads the transcript's modules and witnesses, the x64 run every other
#   but the tier's (`ProverAsm.Transcript.X64Tier`, the tier run's).
# - tier: every declaration of the machine proofs of the x86v3clmul tier's transcript (`ProverAsm.Transcript.X64Tier.*`),
#   which close their walks' checks by `heavy_decide`. No module of the x64 run imports them.
# - models: every declaration of the models (`ProverAsm.Model.*`), of the runtime's lemmas (`ProverAsm.Runtime.*`) and
#   `heavy_decide`'s test.
# - pool: every declaration of the pool's trampolines' machine proofs (`ProverX64V3Clmul.Pool.*`) and of lane B's
#   machine proofs of `keccak_gkr::witness` (`ProverAsm.Witness.X64.*`, not the x64 run's: see there).
# - ProverAsmModel<X>: every declaration of `ProverAsm.Model.<X>`, the libraries that a pull request's narrowed job
#   builds (`.github/scripts/affected.py`, `prover_asm_targets`); one run for all those given.
#
# Each depends on Lean's three standard axioms at most. In development mode (the default) `heavy_decide` is
# `native_decide` (`ProverAsm/Heavy.lean`), so the tier's, the models' and the pool's runs also allow its auxiliary
# axioms (`--allow-native`).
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
[ $# -gt 0 ] || set -- x64 arm tier models pool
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
      if [ "$run" = x64 ]; then
        arch=X64 other=Arm own=(ProverAsm/Transcript ProverAsm/Witness) bridge=(Bridge/ProverAsm)
      else
        arch=Arm other=X64 own=(ProverAsm/Transcript ProverAsm/Witness/Arm.lean ProverAsm/Witness/Layout.lean)
        bridge=(Bridge/ProverAsm/Statement/Transcript)
      fi
      # Not `ProverAsm/Witness/X64/` (`BitNF`, `Lanes`, `Tramp`, `Transpose`): lane B's machine-code proofs of
      # `keccak_gkr::witness`, not inhabitation witnesses of the trusted statements, which are what this run holds to
      # Lean's three axioms. They are checked in the `pool` run, with the pool's trampolines, which allows `heavy_decide`'s
      # auxiliary axioms in development mode; the kernel-mode build (`--kernel`) allows none. (To be renamed under
      # `ProverX64V3Clmul.KeccakGkr.Witness`.)
      footprint Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm "$other\|^ProverAsm\.Witness\.X64\.\|^ProverAsm\.Transcript\.X64Tier\." NativeProver "NativeRustcProver$arch" "${own[@]}") $(modules_in . "$other" "Bridge/NativeRustcProver$arch" "${bridge[@]}")" \
        'NativeProver.*' "NativeRustcProver$arch.*" 'ProverAsm.Transcript.*' 'ProverAsm.Witness.*' \
        "Bridge.NativeRustcProver$arch.*" 'Bridge.ProverAsm.*' || status=1
      ;;
    tier)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverAsm/Transcript/X64Tier)" \
        'ProverAsm.Transcript.X64Tier.*' || status=1
      ;;
    models)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverAsm/Model ProverAsm/Runtime) ProverAsm.HeavyTest" \
        'ProverAsm.Model.*' 'ProverAsm.Runtime.*' \
        heavy_decide_sum heavy_decide_ne || status=1
      ;;
    pool)
      footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
        "$(modules_in Proofs/lean_prover_asm NONE ProverX64V3Clmul/Pool ProverAsm/Witness/X64)" \
        'ProverX64V3Clmul.Pool.*' 'ProverAsm.Witness.X64.*' || status=1
      ;;
    ProverAsmModel?*)
      libraries+=("ProverAsm/Model/${run#ProverAsmModel}")
      roots+=("ProverAsm.Model.${run#ProverAsmModel}.*")
      ;;
    *)
      echo "axioms.sh: unknown run '$run' (x64, arm, tier, models, pool or ProverAsmModel<X>)" >&2
      exit 2
      ;;
  esac
done
if [ ${#libraries[@]} -gt 0 ]; then
  footprint ${native[@]+"${native[@]}"} Proofs/lean_prover_asm \
    "$(modules_in Proofs/lean_prover_asm NONE "${libraries[@]}")" "${roots[@]}" || status=1
fi
exit "$status"
