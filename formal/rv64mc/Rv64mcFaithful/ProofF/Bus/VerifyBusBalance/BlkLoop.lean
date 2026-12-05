/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkLoop

  **The side and block loops of `verify_bus_balance`, composed from their parts** (wave B2): each theorem takes the
  parts it chains as premises, in the shape a part theorem has (its entry cut, a continuation per exit, the run from
  the entry), so that the final composition instantiates them with the part theorems of B32 to B37.

  * The block loop (head 2930, back-edge through 2886): by induction on `n - j`, a block's body (B33 to B36, from
    `BInv j` to `BInv (j + 1)` or `BOut`) repeated from `BInv j` to `BOut`.
  * A block's body: B33 (`BInv j` to `AsForm`), B34 (`AsForm` to `Pw`), B35 (`Pw` to `EvCall`), B36 (`EvCall` to
    `BInv (j + 1)` or `BOut`).
  * A side's step: B32 (`SInv k` to `BInv 0` or, with no block, to `Sum`), the block loop, B37's first run (`BOut` to
    `Sum`), its second (`Sum` to `SInv (k + 1)` or `SOut`).
  * The side loop (head 2797, back-edges 3376 and 3386 to 2794): by induction on `3 - k`, from `SInv k` to `SOut`.

  The forms' blocks `bfm` change within a side (`add_scaled` grows the forms' terms); the records' blocks `bfs` and the
  totals' `bt` from one side to the next.

  ## Main results

  * `blk_loop`, `blk_body`, `side_step`, `side_loop`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkBase

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.VerifyBusBalance

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop}
  {ret top : Word} {rest : List Frame}
  {bL wb bp bm bk bb : List Hole} {V : Bcv} {tb : Model.TState} {fp0 fp1 : List E}

/-- **The block loop** (labels 2886 to 3312): from `BInv j`, each block's body in turn, to `BOut` at 3313. -/
theorem blk_loop {bfs : List (List Hole)} {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E}
    {S : SideVals}
    (body : ∀ j live regs m bfm fj pr, BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb
      fp0 fp1 k fs ts S j fj pr →
      (∀ live' regs' m' bfm' fj' pr', BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt V
        tb fp0 fp1 k fs ts S (j + 1) fj' pr' → Run p i Q ret top rest m0 5860 regs' m') →
      (∀ live' regs' m' bfm' fn pr', BOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt V
        tb fp0 fp1 k fs ts S fn pr' → Run p i Q ret top rest m0 6626 regs' m') →
      Run p i Q ret top rest m0 5860 regs m)
    (hk : ∀ live regs m bfm fn pr, BOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb
      fp0 fp1 k fs ts S fn pr → Run p i Q ret top rest m0 6626 regs m) :
    ∀ j live regs m bfm fj pr, BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0
      fp1 k fs ts S j fj pr → Run p i Q ret top rest m0 5860 regs m := by
  suffices H : ∀ d j live regs m bfm fj pr, min S.tsel.length (sideBlocks l k).length - j = d →
      BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts S j fj pr →
      Run p i Q ret top rest m0 5860 regs m from
    fun j live regs m bfm fj pr h => H _ j live regs m bfm fj pr rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro j live regs m bfm fj pr hd h
  have hj := h.n.2
  exact body j live regs m bfm fj pr h
    (fun live' regs' m' bfm' fj' pr' h' => ih _ (by omega) (j + 1) live' regs' m' bfm' fj' pr' rfl h') hk

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.blk_loop' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blk_loop

/-- **A block's body** (labels 2930 to 3312, then 2886 to 2929 or the exit to 3313): B33, B34, B35, B36. -/
theorem blk_body {bfs : List (List Hole)} {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E}
    {S : SideVals}
    (b33 : ∀ j live regs m bfm fj pr, BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb
      fp0 fp1 k fs ts S j fj pr →
      (∀ live' regs' m' bfm' bfb b, AsForm env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt
        bfb V tb fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6028 regs' m') →
      Run p i Q ret top rest m0 5860 regs m)
    (b34 : ∀ j live regs m bfm bfb b fj pr, AsForm env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm
      bt bfb V tb fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m' bfm', Pw env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt bfb V tb
        fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6312 regs' m') →
      Run p i Q ret top rest m0 6028 regs m)
    (b35 : ∀ j live regs m bfm bfb b fj pr, Pw env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt
      bfb V tb fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m', EvCall env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb V tb
        fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6506 regs' m') →
      Run p i Q ret top rest m0 6312 regs m)
    (b36 : ∀ j live regs m bfm bfb b fj pr, EvCall env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm
      bt bfb V tb fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m' bfm' fj' pr', BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt V
        tb fp0 fp1 k fs ts S (j + 1) fj' pr' → Run p i Q ret top rest m0 5860 regs' m') →
      (∀ live' regs' m' bfm' fn pr', BOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt V
        tb fp0 fp1 k fs ts S fn pr' → Run p i Q ret top rest m0 6626 regs' m') →
      Run p i Q ret top rest m0 6506 regs m) :
    ∀ j live regs m bfm fj pr, BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1
      k fs ts S j fj pr →
      (∀ live' regs' m' bfm' fj' pr', BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt V
        tb fp0 fp1 k fs ts S (j + 1) fj' pr' → Run p i Q ret top rest m0 5860 regs' m') →
      (∀ live' regs' m' bfm' fn pr', BOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt V
        tb fp0 fp1 k fs ts S fn pr' → Run p i Q ret top rest m0 6626 regs' m') →
      Run p i Q ret top rest m0 5860 regs m :=
  fun j _ _ _ _ fj pr h kB kO => b33 j _ _ _ _ fj pr h fun _ _ _ _ bfb b ha =>
    b34 j _ _ _ _ bfb b fj pr ha fun _ _ _ _ hw =>
      b35 j _ _ _ _ bfb b fj pr hw fun _ _ _ he => b36 j _ _ _ _ bfb b fj pr he kB kO

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.blk_body' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blk_body

/-- **A side's step** (labels 2797 to 3394): B32 to the block loop's head or, with no block, to `Sum`; the block loop;
B37 from `BOut` to `Sum`, then from `Sum` to the next side's head or `SOut`. -/
theorem side_step {k : Nat} {fs : List (List Form)} {ts : List E}
    (b32 : ∀ live regs m bfs bfm bt, SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb
      fp0 fp1 k fs ts →
      (∀ live' regs' m' bfs' S, BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs' bfm bt V tb fp0
        fp1 k fs ts S 0 fs 0 → Run p i Q ret top rest m0 5860 regs' m') →
      (∀ live' regs' m' bfs' S fn pr, Sum env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs' bfm bt V tb
        fp0 fp1 k fs ts S fn pr → Run p i Q ret top rest m0 6640 regs' m') →
      Run p i Q ret top rest m0 5594 regs m)
    (loop : ∀ bfs bt S, ∀ live regs m bfm, BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V
      tb fp0 fp1 k fs ts S 0 fs 0 →
      (∀ live' regs' m' bfm' fn pr, BOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt V tb
        fp0 fp1 k fs ts S fn pr → Run p i Q ret top rest m0 6626 regs' m') →
      Run p i Q ret top rest m0 5860 regs m)
    (b37a : ∀ live regs m bfs bfm bt S fn pr, BOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm
      bt V tb fp0 fp1 k fs ts S fn pr →
      (∀ live' regs' m', Sum env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs
        ts S fn pr → Run p i Q ret top rest m0 6640 regs' m') →
      Run p i Q ret top rest m0 6626 regs m)
    (b37b : ∀ live regs m bfs bfm bt S fn pr, Sum env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm
      bt V tb fp0 fp1 k fs ts S fn pr →
      (∀ live' regs' m' bfs' bfm' bt' fs' ts', SInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs'
        bfm' bt' V tb fp0 fp1 (k + 1) fs' ts' → Run p i Q ret top rest m0 5594 regs' m') →
      (∀ live' regs' m' bfm' bt' fs' ts', SOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfm' bt' V
        tb fp0 fp1 fs' ts' → Run p i Q ret top rest m0 6790 regs' m') →
      Run p i Q ret top rest m0 6640 regs m)
    {live : List Hole} {regs : Reg → Word} {m : MachineState} {bfs : List (List Hole)} {bfm bt : List Hole}
    (h : SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts)
    (kN : ∀ live' regs' m' bfs' bfm' bt' fs' ts', SInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb
      bfs' bfm' bt' V tb fp0 fp1 (k + 1) fs' ts' → Run p i Q ret top rest m0 5594 regs' m')
    (kO : ∀ live' regs' m' bfm' bt' fs' ts', SOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfm' bt'
      V tb fp0 fp1 fs' ts' → Run p i Q ret top rest m0 6790 regs' m') :
    Run p i Q ret top rest m0 5594 regs m :=
  b32 _ _ _ bfs bfm bt h
    (fun _ _ _ bfs' S h0 => loop bfs' bt S _ _ _ bfm h0 fun _ _ _ _ fn pr ho =>
      b37a _ _ _ bfs' _ bt S fn pr ho fun _ _ _ hs => b37b _ _ _ _ _ _ _ _ _ hs kN kO)
    fun _ _ _ _ _ _ _ hs => b37b _ _ _ _ _ _ _ _ _ hs kN kO

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.side_step' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms side_step

/-- **The side loop** (labels 2794 to 3394): from `SInv k`, each side's step (`step`, to `SInv (k + 1)` or `SOut`),
to `SOut` at 3395. -/
theorem side_loop
    (step : ∀ k live regs m bfs bfm bt fs ts, SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm
      bt V tb fp0 fp1 k fs ts →
      (∀ live' regs' m' bfs' bfm' bt' fs' ts', SInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs'
        bfm' bt' V tb fp0 fp1 (k + 1) fs' ts' → Run p i Q ret top rest m0 5594 regs' m') →
      (∀ live' regs' m' bfm' bt' fs' ts', SOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfm' bt' V
        tb fp0 fp1 fs' ts' → Run p i Q ret top rest m0 6790 regs' m') →
      Run p i Q ret top rest m0 5594 regs m)
    (hk : ∀ live regs m bfm bt fs ts, SOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfm bt V tb fp0
      fp1 fs ts → Run p i Q ret top rest m0 6790 regs m) :
    ∀ k live regs m bfs bfm bt fs ts, SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb
      fp0 fp1 k fs ts → Run p i Q ret top rest m0 5594 regs m := by
  suffices H : ∀ d k live regs m bfs bfm bt fs ts, 3 - k = d → SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp
      bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts → Run p i Q ret top rest m0 5594 regs m from
    fun k live regs m bfs bfm bt fs ts h => H _ k live regs m bfs bfm bt fs ts rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k live regs m bfs bfm bt fs ts hd h
  have hk3 := h.model.2
  exact step k live regs m bfs bfm bt fs ts h
    (fun live' regs' m' bfs' bfm' bt' fs' ts' h' => ih _ (by omega) (k + 1) live' regs' m' bfs' bfm' bt' fs' ts' rfl h')
    hk

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.side_loop' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms side_loop

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
