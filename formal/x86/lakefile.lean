import Lake

open Lake DSL

/-!
The x86 proofs: the binary `build.sh` links, `fv_entry`, is the program Kraken's x86-64 semantics runs.
`lake exe ingest` reads the assembly the binary is linked from (`target/fv/fv_entry.s` in the repository root) and
writes the program as Lean, under `X86/Code/` (generated, not committed); `lake exe print-code` prints it back, which
`link_check.py` compares with the binary.
-/

package x86 where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    -- Kraken's `[Labels]` has no parameters; the program supplies its instance.
    ⟨`weak.linter.concreteInstances, false⟩]

require Kraken from git "https://github.com/TomWambsgans/kraken" @ "792d38f44382bc10b52e907ee800fddda3cc0943"

/-- The assembly's reader and the generator of `X86/Code/`. -/
lean_lib X86Ingest where
  roots := #[`X86.Ingest]

/-- The verified symbolic executor for Kraken's x86-64, after Kevaundray Wedderburn's (leanVM PR #837). -/
@[default_target]
lean_lib X86Sym where
  globs := #[.one `X86.Basic, .one `X86.ExtLocal, .one `X86.Tables, .one `X86.Infix, .one `X86.Labels,
    .submodules `X86.Spec, .one `X86.Model.Keccak, .one `X86.Model.Lanes, .one `X86.Model.Sponge,
    .andSubmodules `X86.Sym]

/-- The program, as `lake exe ingest` writes it. -/
lean_lib X86Code where
  globs := #[.andSubmodules `X86.Code]

/-- Proofs about the program, as `lake exe ingest` writes it, and the Rust models (`X86/Model/<Crate>`; the executor's
three models in `X86/Model` are `X86Sym`'s too). -/
lean_lib X86Pilot where
  globs := #[.submodules `X86.Pilot, .submodules `X86.Cfg, .submodules `X86.Auto, .submodules `X86.Std,
    .submodules `X86.Model]

lean_exe ingest where
  root := `cli.Ingest
  supportInterpreter := true

lean_exe «print-code» where
  root := `cli.PrintCode
