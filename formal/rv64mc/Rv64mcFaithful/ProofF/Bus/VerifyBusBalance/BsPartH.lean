/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartH

  **Part B26 of `verify_bus_balance`** (wave B2), labels 2293 to 2354 and B40's 3523 to 3537: from `Cl` (2293),
  `memory_index`, `bytecode_index`, `bytecode_share`, the bytecode sumcheck and `bytecode_value`, to `Bs` (2403), or
  to the claims' `Err` cuts `E57` (2357, the sumcheck's), `E60` (2360, the share's) and `E62` (2362, the value's,
  after the sumcheck's point is freed). `GoalB26`'s shape, given the four `None`s in the static data.

  ## Main results

  * `b26`: the part, over the callees' contracts
  * `b26c`: the part over `Callees`, in `GoalB26`'s shape with the static data's two facts
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartG
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl d_c96_2ea9ab91_words)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **Part B26**: from `Cl` at 2293 to `Bs` at 2403, `E57` at 2357, `E60` at 2360 or `E62` at 2362. -/
theorem b26 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nI nS nC nD : Nat}
    (hI : Contracts.IndexMleC env p L.indexMle.idx nI) (hnI : 0x5d0 + nI ≤ need)
    (hNS : NextScalarC env p L.nextScalar.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hSC : SumcheckC env p L.sumcheck.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hD : DataWords env L.d_c96_2ea9ab91.addr d_c96_2ea9ab91_words)
    (hNB : L.d_c96_2ea9ab91.addr.toNat + 96 ≤ env.stackLimit.toNat)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf : Model.TState}
    (h : Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf)
    (hB : ∀ live' regs' m' B tb, Bs env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk B tb →
      Run p i Q ret top rest m0 4806 regs' m')
    (h57 : ∀ live' regs' m', E57 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4714 regs' m')
    (h60 : ∀ live' regs' m', E60 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4720 regs' m')
    (h62 : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 4586 regs m :=
  s1 V hI hnI hNS hnS h (fun _ _ _ _ hS => s2a V hSC hnC hD hNB hS (fun _ _ _ _ _ _ hK => s2b0 V hK fun _ _ hv =>
      s2b1 V hNS hnS hv (fun _ _ _ _ hb => hB _ _ _ _ _ hb) fun _ _ _ _ hn => s2c0 V hn fun _ _ hf =>
        V.s2c1 hDe hnD hf h62) h57)
    (h60 _)

/-- **Part B26 over `Callees`**, in `GoalB26`'s shape, given the static data's four `None`s (`DataWords` at the
link's address) below the stack limit. -/
theorem b26c : ∀ ⦃env : EnvH⦄ ⦃p : Lprog (Op Reg) Reg⦄ ⦃i : Nat⦄ ⦃L : Link⦄ ⦃need : Nat⦄ ⦃Q : State rvIsa → Prop⦄
    ⦃ret top : Word⦄ ⦃rest : List Frame⦄ ⦃l : Model.LayoutRust⦄ ⦃bc : Model.BytecodeRust⦄ ⦃t : Model.TState⦄
    ⦃bs bl bbs live0 : List Hole⦄ ⦃τ0 : Nat⦄ ⦃R0 : Reg → Word⦄ ⦃m0 : MachineState⦄,
    Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 → Callees env p L need → EnvData env L →
    DataWords env L.d_c96_2ea9ab91.addr d_c96_2ea9ab91_words →
    L.d_c96_2ea9ab91.addr.toNat + 96 ≤ env.stackLimit.toNat →
    ∀ live regs m bL wb bp bm bk M tf, Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf →
    (∀ live' regs' m' bL' wb' bp' bm' bk' B tb,
      Bs env l t bs live0 R0 m0 τ0 live' regs' m' bc bL' wb' bp' bm' bk' B tb →
      Run p i Q ret top rest m0 4806 regs' m') →
    (∀ live' regs' m' bL' wb' w', E57 env l t live0 R0 m0 τ0 live' regs' m' bc bL' wb' w' →
      Run p i Q ret top rest m0 4714 regs' m') →
    (∀ live' regs' m' bL' wb' w', E60 env l t live0 R0 m0 τ0 live' regs' m' bc bL' wb' w' →
      Run p i Q ret top rest m0 4720 regs' m') →
    (∀ live' regs' m' bL' wb' w', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL' wb' w' →
      Run p i Q ret top rest m0 4724 regs' m') →
    Run p i Q ret top rest m0 4586 regs m := by
  intro env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 V hC _ hD hNB live regs m bL wb bp bm bk M tf
    h hB h57 h60 h62
  obtain ⟨nI, hI, hnI⟩ := hC.indexMle
  obtain ⟨nS, hNS, hnS⟩ := hC.nextScalar
  obtain ⟨nC, hSC, hnC⟩ := hC.sumcheck
  obtain ⟨nD, hDe, hnD⟩ := hC.dealloc
  exact b26 V hI hnI hNS hnS hSC hnC hDe hnD hD hNB h (fun _ _ _ _ _ => hB _ _ _ _ _ _ _ _ _ _)
    (fun _ _ _ => h57 _ _ _ _ _ _) (fun _ _ _ => h60 _ _ _ _ _ _) (fun _ _ _ => h62 _ _ _ _ _ _)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b26

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b26c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b26c
