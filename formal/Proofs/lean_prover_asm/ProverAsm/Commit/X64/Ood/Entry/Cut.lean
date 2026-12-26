module

public import ProverAsm.Commit.X64.Ood.Cuts

/-!
# The way from `commit_keeping` to `ood_sample`: the cut

Four directives, 3673 to 3676 of `cpu::prove_execution` (pinned assembly lines 104003 to 104007): `add_root(960(%rsp),
2688(%rsp))` on the `ProverState` and the commitment's root. `add_root` returns to 3677, `ood_sample`'s start. The one
region is the frame, as in `ood_sample`'s cuts.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`commit_keeping`'s stop**; `add_root` returns to 3677. -/
def cA : Cut2 where
  i := 3673
  rs := rsF
  regs := keepR
  words := []
  ret := 3677

end

end ProverAsm.Commit.X64.Ood.Entry
