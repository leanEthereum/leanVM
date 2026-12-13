import Lake
open Lake DSL

/-!
The root is no Lean project: the seventeen Lake packages are leanVM's (`leanvm`, its trees `Security` and `Spec`;
`leanvm/Theory`; and its proof projects `leanvm/Proofs/{common,cost,iop,pcs,isa,snark,zkvm,executable}`) and the
apps (`apps/{hash_signatures,aggregation,lean_xmss,lean_sphincs,lean_da,elf,lean_sig_asm}`), each built in its own
directory. `lake build` here runs `check-all.sh`, which builds and checks them as `.github/workflows/lean.yml` does.
-/

package leanerVM

/-- Every build and check of the packages; runs again on each `lake build`. -/
@[default_target]
target checkAll : Unit := Job.async do
  let child ← IO.Process.spawn {
    cmd := "bash", args := #[(__dir__ / "check-all.sh").toString], cwd := __dir__ }
  let code ← child.wait
  if code != 0 then
    error s!"check-all.sh failed with exit code {code}"
