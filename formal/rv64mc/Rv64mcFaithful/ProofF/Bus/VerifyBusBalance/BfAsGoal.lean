/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsGoal

  **Part B34 of `verify_bus_balance` as `TotalOfParts`' goal** (wave B2), labels 3014 to 3155: the call to
  `add_scaled` (`Vx.as_call`), the checks and the skip (`Vx.as_pre`), the loop over the point's first `log_rows`
  scalars (`Vx.as_loop`, by induction on the scalars left), from `AsForm` to `Pw`, the callees' contracts taken from
  `Callees`.

  ## Main results

  * `Vx.as_loop`: the loop from `Lh n` to `Pw`
  * `goalB34`: `GoalB34`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsIter

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
open Rv64mc.ProofF.Shared.Contracts (ClmulC)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The loop** (labels 3034 to 3152 and 3155): from `Lh n`, `log_rows - n` iterations, to `Pw`. -/
theorem Vx.as_loop (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC : Nat}
    (hC : ClmulC env p L.clmul.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm bfb : List Hole}
    {b : BusBlock} {fj : List (List Form)} {pr : E}
    (hkP : ∀ live' regs' m', Pw env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0
      fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6312 regs' m') :
    ∀ d n live regs m, b.logRows - n = d → Lh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt
      bfb B tb fp0 fp1 k fs ts S j b fj pr n → Run p i Q ret top rest m0 6068 regs m
  | 0, n, _, _, _, hd, h => absurd h.idx.2 (by omega)
  | d + 1, n, live, regs, m, hd, h =>
    Vx.as_iter V hC hnC n live regs m h (fun _ _ _ h' => Vx.as_loop V hC hnC hkP d (n + 1) _ _ _ (by omega) h') hkP

/-- **Part B34** (labels 3014 to 3155): `add_scaled`, the checks, the loop, with the callees' contracts from
`Callees`. -/
theorem goalB34 : GoalB34 := by
  intro env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 V hC _ bL wb bp bm bk bb B tb fp0 fp1 bfs bt k fs
    ts S j live regs m bfm bfb b fj pr h hk
  obtain ⟨_, hAS, hnA⟩ := hC.addScaled
  obtain ⟨_, hCl, hnC⟩ := hC.clmul
  exact Vx.as_call V hAS hnA j live regs m bfm bfb b fj pr h fun live' regs' m' bfm' ha =>
    Vx.as_pre V hC.panicBoundsCheck hC.sliceIndexFail j live' regs' m' bfm' bfb b fj pr ha
      (fun _ _ _ hl => Vx.as_loop V hCl hnC (hk · · · bfm') _ 0 _ _ _ rfl hl) (hk · · · bfm')

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Bf.Vx.as_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.as_loop

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Bf.goalB34' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms goalB34

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
