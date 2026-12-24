module

public import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public meta import ProverAsm.Bus.X64.Balance.LeafChk
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s tasks and dispatch: the walks

The walk from each cut of the tasks and the dispatch to the cuts it reaches (`cutsB`), but the
infeasible stops' and 2586's (the serial pass's); and what their leaves are (`walkB`).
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

theorem w2281_ok : (run code jumpTargets cutsB c2281.i c2281.S).all (walkB c2281
    [.edge c2458 7, .edge c2339 7, .edge c2339 7,
    .edge c2339 7, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop, .noTasks, .edge c2339 7,
    .stop]) = true := by
  rw [w2281]; decide +kernel

theorem w2339_ok : (run code jumpTargets cutsB c2339.i c2339.S).all (walkB c2339
    [.callTo { B := c2340, p := 7, res := [(.rax, 130)] }]) = true := by
  rw [w2339]; decide +kernel

theorem w2340_ok : (run code jumpTargets cutsB c2340.i c2340.S).all (walkB c2340
    [.edge c2384 7, .stop]) = true := by
  rw [w2340]; decide +kernel

theorem w2372_ok : (run code jumpTargets cutsB c2372.i c2372.S).all (walkB c2372
    [.edge c2384 7]) = true := by
  rw [w2372]; decide +kernel

theorem w2384_ok : (run code jumpTargets cutsB c2384.i c2384.S).all (walkB c2384
    [.callTo { B := c2385, p := 7, res := [] }]) = true := by
  rw [w2384]; decide +kernel

theorem w2385_ok : (run code jumpTargets cutsB c2385.i c2385.S).all (walkB c2385
    [.edge c2458 7, .edge c2372 7, .edge c2423 7,
    .edge c2423 7, .edge c2423 7, .edge c2423 7,
    .edge c2423 7, .edge c2423 7, .edge c2423 7,
    .edge c2423 7, .edge c2423 7, .edge c2423 7,
    .edge c2423 7, .edge c2423 7]) = true := by
  rw [w2385]; decide +kernel

theorem w2423_ok : (run code jumpTargets cutsB c2423.i c2423.S).all (walkB c2423
    [.callTo { B := c2424, p := 7, res := [] }]) = true := by
  rw [w2423]; decide +kernel

theorem w2424_ok : (run code jumpTargets cutsB c2424.i c2424.S).all (walkB c2424
    [.edge c2372 7]) = true := by
  rw [w2424]; decide +kernel

theorem w2458_ok : (run code jumpTargets cutsB c2458.i c2458.S).all (walkB c2458
    [.callTo { B := c2459, p := 8, res := [(.rax, 45)] }]) = true := by
  rw [w2458]; decide +kernel

theorem w2459_ok : (run code jumpTargets cutsB c2459.i c2459.S).all (walkB c2459
    [.stop, .wordIs 7 16 4 0, .edge c2466 9]) = true := by
  rw [w2459]; decide +kernel

theorem w2466_ok : (run code jumpTargets cutsB c2466.i c2466.S).all (walkB c2466
    [.edge c2586 11, .edge c2585 11, .edge c2586 11,
    .edge c2585 11, .wordIs 9 8 4 0, .edge c2476 11]) = true := by
  rw [w2466]; decide +kernel

theorem w2476_ok : (run code jumpTargets cutsB c2476.i c2476.S).all (walkB c2476
    [.edge c2478 8]) = true := by
  rw [w2476]; decide +kernel

theorem w2478_ok : (run code jumpTargets cutsB c2478.i c2478.S).all (walkB c2478
    [.panicked 11, .edge c2488 12, .wordIs 8 536 4 0]) = true := by
  rw [w2478]; decide +kernel

theorem w2488_ok : (run code jumpTargets cutsB c2488.i c2488.S).all (walkB c2488
    [.stop, .edge c2493 12]) = true := by
  rw [w2488]; decide +kernel

theorem w2493_ok : (run code jumpTargets cutsB c2493.i c2493.S).all (walkB c2493
    [.stop, .edge c3511 12, .edge c2510 12]) = true := by
  rw [w2493]; decide +kernel

theorem w2510_ok : (run code jumpTargets cutsB c2510.i c2510.S).all (walkB c2510
    [.edge c2513 12]) = true := by
  rw [w2510]; decide +kernel

theorem w2513_ok : (run code jumpTargets cutsB c2513.i c2513.S).all (walkB c2513
    [.callTo { B := c2514, p := 12, res := [] }]) = true := by
  rw [w2513]; decide +kernel

theorem w2514_ok : (run code jumpTargets cutsB c2514.i c2514.S).all (walkB c2514
    [.edge c2517 12]) = true := by
  rw [w2514]; decide +kernel

theorem w2517_ok : (run code jumpTargets cutsB c2517.i c2517.S).all (walkB c2517
    [.panicked 11, .edge c2542 12, .wordIs 8 544 4 0,
    .edge c2527 12, .edge c2517 12]) = true := by
  rw [w2517]; decide +kernel

theorem w2527_ok : (run code jumpTargets cutsB c2527.i c2527.S).all (walkB c2527
    [.edge c2527 12, .panicked 11, .edge c2542 12,
    .wordIs 8 544 4 0]) = true := by
  rw [w2527]; decide +kernel

theorem w2542_ok : (run code jumpTargets cutsB c2542.i c2542.S).all (walkB c2542
    [.stop, .edge c2547 12]) = true := by
  rw [w2542]; decide +kernel

theorem w2547_ok : (run code jumpTargets cutsB c2547.i c2547.S).all (walkB c2547
    [.edge c2557 12, .panicked 11, .edge c2557 12]) = true := by
  rw [w2547]; decide +kernel

theorem w2557_ok : (run code jumpTargets cutsB c2557.i c2557.S).all (walkB c2557
    [.wordIs 8 544 4 1, .edge c2569 12, .edge c2564 12]) = true := by
  rw [w2557]; decide +kernel

theorem w2564_ok : (run code jumpTargets cutsB c2564.i c2564.S).all (walkB c2564
    [.panicked 11, .edge c2569 12]) = true := by
  rw [w2564]; decide +kernel

theorem w2569_ok : (run code jumpTargets cutsB c2569.i c2569.S).all (walkB c2569
    [.wordIs 8 536 4 1, .edge c2586 11, .stop]) = true := by
  rw [w2569]; decide +kernel

theorem w2585_ok : (run code jumpTargets cutsB c2585.i c2585.S).all (walkB c2585
    [.callTo { B := c2586, p := 15, res := [] }]) = true := by
  rw [w2585]; decide +kernel

theorem w3507_ok : (run code jumpTargets cutsB c3507.i c3507.S).all (walkB c3507
    [.edge c2510 12, .edge c3511 12]) = true := by
  rw [w3507]; decide +kernel

theorem w3511_ok : (run code jumpTargets cutsB c3511.i c3511.S).all (walkB c3511
    [.edge c3507 12, .edge c3507 12, .edge c3520 12]) = true := by
  rw [w3511]; decide +kernel

theorem w3520_ok : (run code jumpTargets cutsB c3520.i c3520.S).all (walkB c3520
    [.edge c3507 12, .edge c3529 12]) = true := by
  rw [w3520]; decide +kernel

theorem w3529_ok : (run code jumpTargets cutsB c3529.i c3529.S).all (walkB c3529
    [.callTo { B := c3530, p := 12, res := [] }]) = true := by
  rw [w3529]; decide +kernel

theorem w3530_ok : (run code jumpTargets cutsB c3530.i c3530.S).all (walkB c3530
    [.edge c3507 12]) = true := by
  rw [w3530]; decide +kernel

end

end ProverAsm.Bus.X64.Balance
