module

public import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s tasks and dispatch: the walks

The walk from each cut of the tasks and the dispatch to the cuts it reaches (`cutsB`), but the
infeasible stops' and 2586's (the serial pass's).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk w2281 := run code jumpTargets cutsB c2281.i c2281.S
sym_walk w2339 := run code jumpTargets cutsB c2339.i c2339.S
sym_walk w2340 := run code jumpTargets cutsB c2340.i c2340.S
sym_walk w2372 := run code jumpTargets cutsB c2372.i c2372.S
sym_walk w2384 := run code jumpTargets cutsB c2384.i c2384.S
sym_walk w2385 := run code jumpTargets cutsB c2385.i c2385.S
sym_walk w2423 := run code jumpTargets cutsB c2423.i c2423.S
sym_walk w2424 := run code jumpTargets cutsB c2424.i c2424.S
sym_walk w2458 := run code jumpTargets cutsB c2458.i c2458.S
sym_walk w2459 := run code jumpTargets cutsB c2459.i c2459.S
sym_walk w2466 := run code jumpTargets cutsB c2466.i c2466.S
sym_walk w2476 := run code jumpTargets cutsB c2476.i c2476.S
sym_walk w2478 := run code jumpTargets cutsB c2478.i c2478.S
sym_walk w2488 := run code jumpTargets cutsB c2488.i c2488.S
sym_walk w2493 := run code jumpTargets cutsB c2493.i c2493.S
sym_walk w2510 := run code jumpTargets cutsB c2510.i c2510.S
sym_walk w2513 := run code jumpTargets cutsB c2513.i c2513.S
sym_walk w2514 := run code jumpTargets cutsB c2514.i c2514.S
sym_walk w2517 := run code jumpTargets cutsB c2517.i c2517.S
sym_walk w2527 := run code jumpTargets cutsB c2527.i c2527.S
sym_walk w2542 := run code jumpTargets cutsB c2542.i c2542.S
sym_walk w2547 := run code jumpTargets cutsB c2547.i c2547.S
sym_walk w2557 := run code jumpTargets cutsB c2557.i c2557.S
sym_walk w2564 := run code jumpTargets cutsB c2564.i c2564.S
sym_walk w2569 := run code jumpTargets cutsB c2569.i c2569.S
sym_walk w2585 := run code jumpTargets cutsB c2585.i c2585.S
sym_walk w3507 := run code jumpTargets cutsB c3507.i c3507.S
sym_walk w3511 := run code jumpTargets cutsB c3511.i c3511.S
sym_walk w3520 := run code jumpTargets cutsB c3520.i c3520.S
sym_walk w3529 := run code jumpTargets cutsB c3529.i c3529.S
sym_walk w3530 := run code jumpTargets cutsB c3530.i c3530.S
sym_walk w4107 := run code jumpTargets cutsB c4107.i c4107.S
sym_walk w4108 := run code jumpTargets cutsB c4108.i c4108.S
sym_walk w4174 := run code jumpTargets cutsB c4174.i c4174.S
sym_walk w4175 := run code jumpTargets cutsB c4175.i c4175.S
sym_walk w4179 := run code jumpTargets cutsB c4179.i c4179.S
sym_walk w4180 := run code jumpTargets cutsB c4180.i c4180.S
sym_walk w4215 := run code jumpTargets cutsB c4215.i c4215.S
sym_walk w4216 := run code jumpTargets cutsB c4216.i c4216.S
sym_walk w4242 := run code jumpTargets cutsB c4242.i c4242.S
sym_walk w4243 := run code jumpTargets cutsB c4243.i c4243.S
sym_walk w4252 := run code jumpTargets cutsB c4252.i c4252.S
sym_walk w4253 := run code jumpTargets cutsB c4253.i c4253.S

end

end ProverAsm.Bus.X64.Balance
