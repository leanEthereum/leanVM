module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: the entry's and the head's walks, `is_xor` `false`

The entry's walk to the head, the head's walk by `WinSite`'s checker.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

theorem W_okF : (W false).Ok = true := by decide +kernel

sym_walk wEF := run code jt cuts (entry false).i (entry false).S
theorem wEF_cov : [(0, 0, (O false).fsz)].all (covered (σE false) [] (entry false) (head false)) = true := by
  decide +kernel
theorem wEF_0 : edgeOk2 (σE false) (entry false) (head false) 8 wEF.S0 fr = true := by
  decide +kernel
sym_walk wHF := run code jt cuts (head false).i (head false).S
theorem headWalkF : (W false).HeadWalk code jt cuts := by
  rw [WinSite.HeadWalk, show (W false).head = head false from rfl, wHF]
  decide +kernel

end

end ProverAsm.Layout.TableFill.Arith
