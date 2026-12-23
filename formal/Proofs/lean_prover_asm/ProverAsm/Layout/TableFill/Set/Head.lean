module

public import ProverAsm.Layout.TableFill.Set.Steps
public import ProverAsm.Layout.TableFill.FillDisp

/-!
# `SetTable::fill`: the facts at `__tls_get_addr`'s return the dispatch kit asks

-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverX64V3Clmul.Witness.TableFill (code)

@[expose] public section

end

end ProverAsm.Layout.TableFill.Set
