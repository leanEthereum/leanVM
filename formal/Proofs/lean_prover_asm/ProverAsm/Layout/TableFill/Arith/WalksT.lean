module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: the entry's and the head's walks, `is_xor` `true`

The entry's walk to the head, the head's walk by `WinSite`'s checker.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

theorem W_okT : (W true).Ok = true := by decide +kernel

sym_walk wET := run code jt cuts (entry true).i (entry true).S
theorem wET_cov : [(0, 0, (O true).fsz)].all (covered (σE true) [] (entry true) (head true)) = true := by
  decide +kernel
theorem wET_0 : edgeOk2 (σE true) (entry true) (head true) 8 wET.S0 fr = true := by
  decide +kernel
sym_walk wHT := run code jt cuts (head true).i (head true).S
theorem headWalkT : (W true).HeadWalk code jt cuts := by
  rw [WinSite.HeadWalk, show (W true).head = head true from rfl, wHT]
  decide +kernel

end

end ProverAsm.Layout.TableFill.Arith
