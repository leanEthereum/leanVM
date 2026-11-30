/-
  Rv64mc.Proof.Bus.FrameworkB

  `verify_bus_balance::{closure#2}` (`bus.rs`'s `framework` closure) never aborts (`specB`) where `weights` has at
  least five elements and `memory` at least two (`LenOk`: the slicing `weights[..3]`, `weights[..5]` and the
  indexing `memory[0]`, `memory[1]` pass) and the heap at entry holds its one allocation, three `E`s and `alloc`'s
  rounding (`fwBudget`, `55`). The proof is `FrameworkT.total_raw`'s, with `alloc` through `AllocB.AllocSpecB` (its
  null branch to `handle_alloc_error` refuted by its post) and `dot` through `DotB.safeB`.

  ## Main definitions

  * `fwBudget`, `LenOk`, `PreB`, `specB`

  ## Main results

  * `total_rawB`, `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Bus.FrameworkT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Multilinear.DotB

namespace Rv64mc.Proof.Bus.FrameworkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Proof.Bus.FrameworkT (PreT PostT PostR Out postT_of_postR)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

/-- The closure's budget: its result's buffer, three `E`s, and `alloc`'s rounding. -/
def fwBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 55

/-- `weights` (its header at the first capture) has at least five elements, `memory` (at the third) two. -/
def LenOk (regs : Reg → Word) (m : MachineState) : Prop :=
  5 ≤ (m.getMem (m.getMem (regs .x11) + 16#64)).toNat ∧
    2 ≤ (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat

/-- The precondition with no abort: `PreT`, `LenOk` and `Fits` of `fwBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ LenOk regs m ∧ Fits env fwBudget regs m

/-- **`verify_bus_balance::{closure#2}` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) Out

-- `FrameworkT.total_raw`'s one straight-line run through five calls, with the precondition's added facts.
set_option maxHeartbeats 2700000 in
set_option rv_sym.heap true in
/-- The steps, to `PostR`, with no abort. -/
theorem total_rawB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needG needD needP needS needB : Nat} (hnA : 288 + needA ≤ need)
    (hnG : 288 + needG ≤ need) (hnD : 288 + needD ≤ need) (hnP : 288 + needP ≤ need) (hnS : 288 + needS ≤ need)
    (hnB : 288 + needB ≤ need) (hal : AllocSpecB env p L.alloc.idx needA)
    (hg : Layout.GpowT.specT env p L.gpow.idx needG)
    (hd : HoldsT env p L.dot.idx needD (Multilinear.DotSafeT.PreS env) (fun _ _ _ _ => True))
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) (hsf : Aborts env p L.sliceIndexFail.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) :
    HoldsT env p i need (PreB env) (PostR env) Out := by
  rv_autoT hp with [hL] using [hal, hg, hd, hpn, hsf, hpb]

/-- **`verify_bus_balance::{closure#2}` never aborts** under `PreB`. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needG needD needP needS needB : Nat} (hnA : 288 + needA ≤ need)
    (hnG : 288 + needG ≤ need) (hnD : 288 + needD ≤ need) (hnP : 288 + needP ≤ need) (hnS : 288 + needS ≤ need)
    (hnB : 288 + needB ≤ need) (hal : AllocSpecB env p L.alloc.idx needA)
    (hg : Layout.GpowT.specT env p L.gpow.idx needG)
    (hd : HoldsT env p L.dot.idx needD (Multilinear.DotSafeT.PreS env) (fun _ _ _ _ => True))
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) (hsf : Aborts env p L.sliceIndexFail.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) : specB env p i need :=
  Isa.TContract.mono (total_rawB env p i L hp hL hnA hnG hnD hnP hnS hnB hal hg hd hpn hsf hpb)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, postT_of_postR hP.1.2.1 hP.1.2.2.1 hq⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- An object in the caller's frame (at or above the stack pointer) is in a window at every lower heap end. -/
theorem inWin_frame {env : Env} {m : MachineState} {sp a hE : Word} {n : Nat} (h : InWin env a n)
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (hs : sp.toNat ≤ a.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : InWin (env.lowerHeap hE) a n :=
  Runtime.WinB.InWin.lower (m := m) h (.inr (by omega)) hn hle

/-- A buffer of a vector, empty or allocated before (`Live`), in a window at every lower heap end. -/
theorem buf_lower {env : Env} {m : MachineState} {a hE : Word} {k : Nat}
    (h : k = 0 ∨ env.Live m a (16 * k) ∧ InWin env a (16 * k) ∧ a.toNat % 8 = 0)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    k = 0 ∨ env.Live m a (16 * k) ∧ InWin (env.lowerHeap hE) a (16 * k) ∧ a.toNat % 8 = 0 :=
  h.imp id fun ⟨hl, hw, ha⟩ => ⟨hl, Runtime.WinB.InWin.lower hw (.inl hl) hn hle, ha⟩

/-- `PreB` at the heap end `hE = NEXT + 55`: the slot, the captures and the objects they point to are in the
    caller's frame; the two buffers are allocated before (`Live`). -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + fwBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨s0, w0, a0, s1, w1, a1, s2, w2, a2, b2, s3, w3, a3, s4, w4, a4, b4, s5, w5, a5,
    s6, w6, a6⟩, hc, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨s0, inWin_frame w0 hlim s0 hn hge, a0, s1, inWin_frame w1 hlim s1 hn hge, a1, s2,
    inWin_frame w2 hlim s2 hn hge, a2, buf_lower b2 hn hge, s3, inWin_frame w3 hlim s3 hn hge, a3, s4,
    inWin_frame w4 hlim s4 hn hge, a4, buf_lower b4 hn hge, s5, inWin_frame w5 hlim s5 hn hge, a5, s6,
    inWin_frame w6 hlim s6 hn hge, a6⟩, hc, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd (by omega)]
  exact Nat.le_of_eq hle

/-- **The closure's heap use**: `NEXT` at most `55` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + fwBudget regs m)
      Out :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.FrameworkB

/-- info: 'Rv64mc.Proof.Bus.FrameworkB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.FrameworkB.totalB
