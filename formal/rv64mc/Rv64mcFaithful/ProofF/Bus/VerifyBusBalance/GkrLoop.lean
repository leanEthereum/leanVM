/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrLoop

  **The GKR loop of `verify_bus_balance`** (wave B2): parts B10 to B22 composed into one theorem by strong induction
  on the layer, then B23 and B9 around it.

  ## Main results

  * `Vx.gkr_loop`: from `GInv` at any layer `Ly`, to `GkrOut` or one of the layer's four `ErrL` exits (2355, 2603,
    2482, 2461). Each turn goes `b10`, `b11`, `b12`, `b13`, then `prod_loop` and `b20` (checked) or `b20u`
    (unchecked), `b21`, `b22`, whose `GInv` exit is at `Ly - layerStep Ly < Ly` (`heads_inv` gives `0 < Ly`).
  * `Vx.gkr_mem`: the loop then B23 (`b23f`), to `Mem` at 2121, `ErrFree 0` at 188, or an `ErrL`.
  * `gkr0_mem`: from `Gkr0` (B9's entry, `gkr0_ginv`) through the loop and B23 to the same exits.
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.GkrOut
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Gkr0

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (MultilinearEvalEC PolyEvalC)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The GKR loop** (labels 686 to 2070): from `GInv` at layer `Ly`, every layer's parts in turn, to `GkrOut` at
2071 or a layer's `Err` exit. -/
theorem gkr_loop {nD nP nA nS nN nDe nM nC : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hPE : PolyEvalC env p L.polyEval.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hRA : RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hSC : SumcheckC env p L.sumcheck.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    (hMl : MultilinearEvalEC env p L.multilinearEvalE.idx nM) (hnM : 0x5d0 + nM ≤ need)
    (hCV : ConcatVecEC env p L.sliceVecE_AsConcatE_Concat.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState}
    (hk : ∀ live' regs' m' vs pt tg, GkrOut env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc vs pt tg →
      Run p i Q ret top rest m0 4142 regs' m')
    (x1 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2355 bL wb w →
      Run p i Q ret top rest m0 4710 regs' m')
    (x2 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2603 bL wb w →
      Run p i Q ret top rest m0 5206 regs' m')
    (x3 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2482 bL wb w →
      Run p i Q ret top rest m0 4964 regs' m')
    (x4 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2461 bL wb w →
      Run p i Q ret top rest m0 4922 regs' m') :
    ∀ (Ly : Nat) {live : List Hole} {regs : Reg → Word} {m : MachineState} {vs pt : List E} {ti : Model.TState},
      GInv env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti →
      Run p i Q ret top rest m0 1372 regs m := by
  intro Ly
  induction Ly using Nat.strong_induction_on with
  | _ Ly ih =>
  intro live regs m vs pt ti h
  have hlt : Ly - layerStep Ly < Ly := by
    have := (heads_inv _ _ _ _ h.model.2).1
    have := (step_lt Ly).2.1
    omega
  have tail : ∀ live regs m c xs cl ch ys ty,
      Ys env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty →
      Run p i Q ret top rest m0 3686 regs m := fun _ _ _ _ _ _ _ _ _ hy =>
    V.b21 hMl hnM hRA hnA hy fun _ _ _ _ hv =>
      V.b22 hDe hnDe hCV hnC hv (fun _ _ _ hg => ih _ hlt hg) fun _ _ _ => hk _ _ _ _ _ _
  exact b10 V hD hnD hPE hnP hRA hnA hSC hnS h
    (fun _ _ _ _ _ _ hs => b11 V hNS hnN hs
      (fun _ _ _ _ _ hc => b12 V hRA hnA hNS hnN hc
        (fun _ _ _ _ _ hck => b13 V hRA hnA hdat hck
          (fun _ _ _ hp => V.prod_loop hp fun _ _ hps =>
            b20 V hPE hnP hDe hnDe hRA hnA hD hnD hps (fun _ _ _ _ _ hy => tail _ _ _ _ _ _ _ _ _ hy) (x4 _))
          (fun _ hck' hf r8 => b20u V hRA hnA hD hnD hck' hf r8 (fun _ _ _ _ _ hy => tail _ _ _ _ _ _ _ _ _ hy)))
        x3)
      x2)
    x1

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.gkr_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gkr_loop

/-- **The GKR loop and B23** (labels 686 to 2120, 2379 to 2402, 2083 to 2094): from `GInv` at layer `Ly`, to `Mem` at
2121, `ErrFree 0` at 188, or a layer's `Err` exit. -/
theorem gkr_mem {nD nP nA nS nN nDe nM nC : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hPE : PolyEvalC env p L.polyEval.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hRA : RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hSC : SumcheckC env p L.sumcheck.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    (hMl : MultilinearEvalEC env p L.multilinearEvalE.idx nM) (hnM : 0x5d0 + nM ≤ need)
    (hCV : ConcatVecEC env p L.sliceVecE_AsConcatE_Concat.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState}
    (hk : ∀ live' regs' m' bp pt vs tg, Mem env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp w b ct pt vs tg →
      Run p i Q ret top rest m0 4242 regs' m')
    (x0 : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 0 →
      Run p i Q ret top rest m0 376 regs' m')
    (x1 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2355 bL wb w →
      Run p i Q ret top rest m0 4710 regs' m')
    (x2 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2603 bL wb w →
      Run p i Q ret top rest m0 5206 regs' m')
    (x3 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2482 bL wb w →
      Run p i Q ret top rest m0 4964 regs' m')
    (x4 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2461 bL wb w →
      Run p i Q ret top rest m0 4922 regs' m')
    {Ly : Nat} {vs pt : List E} {ti : Model.TState}
    (h : GInv env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti) :
    Run p i Q ret top rest m0 1372 regs m :=
  V.gkr_loop hD hnD hPE hnP hRA hnA hSC hnS hNS hnN hDe hnDe hMl hnM hCV hnC hdat
    (fun _ _ _ _ _ _ ho => V.b23f hDe hnDe ho (fun _ _ => hk _ _ _ _ _ _ _) x0) x1 x2 x3 x4 Ly h

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.gkr_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gkr_mem

end Vx

/-- **From `Gkr0` through the GKR to its exit** (labels 619 to 2120, 2379 to 2402, 2083 to 2094): B9, the loop and
B23, to `Mem` at 2121, `ErrFree 0` at 188, or a layer's `Err` exit. -/
theorem gkr0_mem (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {nD nP nA nS nN nDe nM nC : Nat} (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    (hdat0 : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data)
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hPE : PolyEvalC env p L.polyEval.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hRA : RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hSC : SumcheckC env p L.sumcheck.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hnN : 0x5d0 + nN ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nDe) (hnDe : 0x5d0 + nDe ≤ need)
    (hMl : MultilinearEvalEC env p L.multilinearEvalE.idx nM) (hnM : 0x5d0 + nM ≤ need)
    (hCV : ConcatVecEC env p L.sliceVecE_AsConcatE_Concat.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState}
    (h : Gkr0 env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc)
    (hk : ∀ live' regs' m' bp pt vs tg, Mem env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp w b ct pt vs tg →
      Run p i Q ret top rest m0 4242 regs' m')
    (x0 : ∀ live' regs' m', ErrFree env l bc t live0 τ0 R0 m0 live' regs' m' 0 →
      Run p i Q ret top rest m0 376 regs' m')
    (x1 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2355 bL wb w →
      Run p i Q ret top rest m0 4710 regs' m')
    (x2 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2603 bL wb w →
      Run p i Q ret top rest m0 5206 regs' m')
    (x3 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2482 bL wb w →
      Run p i Q ret top rest m0 4964 regs' m')
    (x4 : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2461 bL wb w →
      Run p i Q ret top rest m0 4922 regs' m') :
    Run p i Q ret top rest m0 1238 regs m :=
  gkr0_ginv V hF hH hdat0 h fun _ _ _ hg =>
    V.gkr_mem hD hnD hPE hnP hRA hnA hSC hnS hNS hnN hDe hnDe hMl hnM hCV hnC hdat hk x0 x1 x2 x3 x4 hg

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.gkr0_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gkr0_mem

end Rv64mc.ProofF.Bus.VerifyBusBalance
