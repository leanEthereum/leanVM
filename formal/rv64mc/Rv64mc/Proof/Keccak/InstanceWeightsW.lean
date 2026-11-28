/-
  Rv64mc.Proof.Keccak.InstanceWeightsW

  `verifier::keccak::instance_weights(s)` computes `Model.instanceWeightsRust s`: a functional total contract
  (`FnT`: precondition `InstanceWeightsT.PreT` and the first partial contract's `Pre`, postcondition
  `InstanceWeightsT.PostT` and the first contract's `Post`, the first contract's `Out`, or the run ends with `a0 = 2`),
  and from it the windowed partial contract (`specW`, `Spec.Keccak.InstanceWeights`'s `Pre`, `Post` and `Out` under
  the safety precondition and `Windows`, by `HoldsT.holds_abort_code`).

  The proof re-runs `InstanceWeightsT.total` with values: the prologue sets `powers` to `[ONE; 24]` (`Ones`,
  `PowW.init`), the powers' loop (`loopAW`), the block (`midW`), the weights' loop (`loopBW`), and the exit
  (`finW`), which reads the sixteen weights at the block (`WtW.elist`) behind the header copied into the slot.

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`

  ## Main results

  * `post_ok`, `finW`, `total`, `ofT`
-/

import Rv64mc.Proof.Keccak.InstanceWeightsW.LoopB
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Keccak.InstanceWeightsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Proof.Keccak.InstanceWeightsT
open Rv64mc.Gen.Verifier.Keccak.InstanceWeights (Link tmpl d_c64_a72ced70_words)

/-- The functional precondition: the safety one and the first contract's. -/
def PreF (env : Env) (s : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Keccak.InstanceWeights.Pre env s regs m

/-- The functional postcondition: the safety one and the first contract's. -/
def PostF (env : Env) (s : E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Keccak.InstanceWeights.Post env s regs m r' m'

/-- **The functional total contract of `instance_weights`**, for every `s`. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s, HoldsT env p i need (PreF env s) (PostF env s) Spec.Keccak.InstanceWeights.Out (Stop := AbortStop)

/-- **The windowed partial contract**: the first contract's, under the safety precondition. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s, HoldsW env p i need (PreF env s) (Spec.Keccak.InstanceWeights.Post env s) Spec.Keccak.InstanceWeights.Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun s => ((h s).holds_abort_code).mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩) (fun _ _ _ _ h => h)

/-- **The result's `Vec`**: the header `(16, q, 16)` stored at `a`, the sixteen weights at `q`, allocated since `m`. -/
theorem post_ok {env : Env} {s : E} {m M : MachineState} {a q : Word} (hw : InWin env a 24)
    (hWt : WtW s q 16 M) (hq1 : (env.next m).toNat ≤ q.toNat) (hq2 : q.toNat + 256 ≤ (env.next M).toNat)
    (hap : a.toNat + 24 ≤ q.toNat ∨ q.toNat + 256 ≤ a.toNat) :
    ∃ ptr cap, VecAt EListAt (((M.setMem a 16#64).setMem (a + 8#64) q).setMem (a + 16#64) 16#64) a ptr cap
        ((Model.instanceWeightsRust s).map Model.limbs) ∧
      env.Fresh m (((M.setMem a 16#64).setMem (a + 8#64) q).setMem (a + 16#64) 16#64) ptr
        (Layouts.E.byteSize * cap) := by
  have hlay := env.layout
  have hlt := hw.lt
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have n3 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  have hn : env.next (((M.setMem a 16#64).setMem (a + 8#64) q).setMem (a + 16#64) 16#64) = env.next M := by
    rw [Tactic.next_setMem (hw.ne_next_add (o := 16) (by omega)), Tactic.next_setMem (hw.ne_next_add (o := 8)
      (by omega)), Tactic.next_setMem (hw.ne_next (Nat.le_refl _) (by omega))]
  refine ⟨q, 16, ⟨?_, ?_, ?_, by rw [List.length_map, weights_length], by decide, ?_⟩, ⟨hq1, ?_⟩⟩
  · show MachineState.getMem _ (a + 8#64) = q
    rw [MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
  · show MachineState.getMem _ (a + 0#64) = 16#64
    rw [BitVec.add_zero, MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2,
      MachineState.getMem_setMem_eq]
  · rw [List.length_map, weights_length]
    show MachineState.getMem _ (a + 16#64) = 16#64
    rw [MachineState.getMem_setMem_eq]
  · refine WtW.elist (hWt.keep fun b h1 h2 => ?_) (by omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · rw [hn]; simp only [Layouts.E.byteSize]; omega

set_option rv_sym.heap true in
/-- **The exit with the values**: the slot gets the block's header, the block holding the sixteen weights. -/
theorem finW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 528 ≤ need) (s : E) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env s) Spec.Keccak.InstanceWeights.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) :
    ∀ q R M, FInv env ret top regs m q R M ∧ PowW s 23 top M ∧ WtW s q 16 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 224, ret, top⟩ :: rest, R, M⟩ := by
  intro q R M hinv
  obtain ⟨⟨-, -, -, -, h480, h488, ⟨b1, b2, b3, b4⟩, ⟨hF, -, -, -⟩⟩, -, hWt⟩ := id hinv
  have hlS := hwS.lt
  have hlay := env.layout
  have hnM := hF.1
  obtain ⟨ho1, -⟩ := hoS
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 528 ≤ top.toNat)]
  · have o : ∀ k : Nat, k < 24 →
        Spec.Keccak.InstanceWeights.Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  all_goals
    have hB : BufT env M (M.getMem (top + 18446744073709551480#64)) (M.getMem (top + 18446744073709551488#64)) 16 :=
      .inr ⟨by rw [h488]; omega, by unfold Env.Live; rw [h480, h488]; simp only [BitVec.toNat_ofNat]; omega,
        by rw [h488]; exact b4⟩
    have hc : (M.getMem (top + 18446744073709551480#64)).toNat * 16 < 2 ^ 63 := by rw [h480]; decide
    have hl : (16#64).toNat ≤ (M.getMem (top + 18446744073709551480#64)).toNat := by rw [h480]
  · exact (vecT_stores hwS haS hB hc hl).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hB hc hl).1.2.1.2.2.2
  · have hhe := hW.heapEnd_le
    rw [h480, h488]
    have hFe := hF.2.1
    exact post_ok hwS hWt b1 b3 (by rcases ho1 with h | h <;> omega)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Two words `top + c` apart, as numbers. -/
local macro "tne" : tactic =>
  `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`instance_weights` computes `Model.instanceWeightsRust`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c64_a72ced70, d_c64_a72ced70_words)])
    {need needU needA needH needR needS : Nat} (hnU : 528 + needU ≤ need) (hnA : 528 + needA ≤ need)
    (hnH : 528 + needH ≤ need) (hnR : 528 + needR ≤ need) (hnS : 528 + needS ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hsum : Field.ESumEmbedBitsW.SumFnT env p L.sumMapFilterRangeUsizeInHbf23f0ea.idx needS) :
    FnT env p i need := by
  intro s
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 528 ≤ top.toNat)]
  have hfin := finW env p i L hp (by omega : 528 ≤ need) s hk hpre_3 hpre_15 hpre_16 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have ha := loopAW env p i L hp hL hnU hmul s hpre_3 hpre_15 hpre_16
    (midW env p i L hp hL hnA hnH hnR hal hhe hres s hstop hpre_3 hpre_15 hpre_16
      fun q => loopBW env p i L hp hL hd hnS hsum s hstop hpre_3 hpre_15 hpre_16 (hfin q) 16)
  clear hfin
  rv_symT hp stop [128] with [hL, (by omega : env.stackLimit.toNat + 528 ≤ top.toNat)]
  refine ha 23 _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, rfl, by omega, by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, trivial⟩⟩, ?_, ?_, PowW.init ?ones⟩
  case ones =>
    iterate 24 refine Ones.step ?_ (by omega) (by tn) (by tne)
    exact Ones.zero _ _
  all_goals try rv_closeT
  simp only [Tactic.rf]
  tn

end Rv64mc.Proof.Keccak.InstanceWeightsW

/-- info: 'Rv64mc.Proof.Keccak.InstanceWeightsW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.InstanceWeightsW.total
