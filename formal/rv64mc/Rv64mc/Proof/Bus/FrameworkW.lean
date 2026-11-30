/-
  Rv64mc.Proof.Bus.FrameworkW

  `verify_bus_balance::{closure#2}` (`bus.rs`'s `framework` closure) computes `Model.frameworkRust` (`FnT`): from
  `FrameworkT.PreT`, the elements of `weights` (`ws`) and `memory` (`mem`) and the values `memory_index`,
  `bytecode_index`, `bytecode_share` its captures point to, it ends with `FrameworkT.PostT` and the three
  fingerprints `frameworkRust ws mem mi bi bs pc mc bc` (`some`, as the code checked `weights.len() ≥ 5` and
  `memory.len() ≥ 2`) at the result's pointer, `pc`, `memory_count`, `bytecode_count` the arguments in `a2` to
  `a7`; or the run ends with `a0 = 2`. Its windowed partial contract `specW` follows (`holds_abort_code`).

  The steps are `FrameworkT.total_raw`'s, with `dot`'s functional contract (`FrameworkW/Run`), to `FinR`, the
  fingerprints read from the entry memory (`FrameworkW/Vals`); `fwVals_eq` turns them into `frameworkRust`'s.

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`

  ## Main results

  * `elemsAt_take`, `fwVals_eq`, `total`, `ofT`
-/

import Rv64mc.Proof.Bus.FrameworkW.Run
import Rv64mc.Model.Bus
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.FrameworkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt)
open Rv64mc.Proof.Bus.FrameworkT (PreT PostT Out)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

/-- The functional precondition: `PreT`, the elements of `weights` and `memory` (the slices of the vectors the
    captures `a1`, `a1 + 16` point to), and the values at the captures `a1 + 8`, `a1 + 24`, `a1 + 32`. -/
def PreF (env : Env) (ws mem : List E) (mi bi bs : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧
    SliceArgs EListAt m (m.getMem (m.getMem (regs .x11) + 8#64)) (m.getMem (m.getMem (regs .x11) + 16#64))
      (ws.map Model.limbs) ∧
    SliceArgs EListAt m (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64))
      (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)) (mem.map Model.limbs) ∧
    EAt m (m.getMem (regs .x11 + 8#64)) (Model.limbs mi) ∧ EAt m (m.getMem (regs .x11 + 24#64)) (Model.limbs bi) ∧
    EAt m (m.getMem (regs .x11 + 32#64)) (Model.limbs bs)

/-- The functional postcondition: `PostT`, and `frameworkRust`'s fingerprints at the result's pointer. -/
def PostF (env : Env) (ws mem : List E) (mi bi bs : E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ∃ fp, Model.frameworkRust ws mem mi bi bs (Model.ofLimbsW (regs .x12, regs .x13))
    (Model.ofLimbsW (regs .x14, regs .x15)) (Model.ofLimbsW (regs .x16, regs .x17)) = some fp ∧
    EListAt m' (m'.getMem (regs .x10 + 8#64)) (fp.map Model.limbs)

/-- **The functional total contract of `verify_bus_balance::{closure#2}`.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws mem mi bi bs, HoldsT env p i need (PreF env ws mem mi bi bs) (PostF env ws mem mi bi bs) Out AbortStop

/-- **Its windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws mem mi bi bs, HoldsW env p i need (PreF env ws mem mi bi bs) (PostF env ws mem mi bi bs) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun ws mem mi bi bs => (h ws mem mi bi bs).holds_abort_code

/-- The words of element `j` of an `EListAt`. -/
theorem EListAt.words {m : MachineState} {W : Word} {xs : List E} (h : EListAt m W (xs.map Model.limbs)) {j : Nat}
    (hj : j < xs.length) :
    Model.ofLimbsW (m.getMem (W + BitVec.ofNat 64 (16 * j)), m.getMem (W + BitVec.ofNat 64 (16 * j) + 8#64)) =
      xs[j] := by
  have h2 := h.2 j (by simpa using hj)
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, BitVec.add_zero] at h2
  rw [h2.1, h2.2, Model.ofLimbsW_limbs]

/-- The first `n` elements at `W` are `xs.take n`. -/
theorem elemsAt_take {m : MachineState} {W : Word} {xs : List E} (h : EListAt m W (xs.map Model.limbs)) {n : Nat}
    (hn : n ≤ xs.length) : elemsAt m W n = xs.take n := by
  apply List.ext_getElem (by simp [Multilinear.DotSafeT.elemsAt_length]; omega)
  intro j h1 h2
  simp only [List.length_take] at h2
  simp only [elemsAt, List.getElem_ofFn, List.getElem_take]
  exact EListAt.words h (by omega)

/-- The value at a capture is its `E`. -/
theorem eAt_of {m : MachineState} {a : Word} {x : E} (h : EAt m a (Model.limbs x)) : eAt m a = x := by
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero] at h
  rw [eAt, h.1, h.2, Model.ofLimbsW_limbs]

/-- **`fwVals` is `frameworkRust`'s value**, past the code's checks on the lengths. -/
theorem fwVals_eq {env : Env} {ws mem : List E} {mi bi bs : E} {regs : Reg → Word} {m : MachineState}
    (hP : PreF env ws mem mi bi bs regs m) (hwl : 4 < (m.getMem (m.getMem (regs .x11) + 16#64)).toNat)
    (hml : 2 ≤ (m.getMem (m.getMem (regs .x11 + 16#64) + 16#64)).toNat) :
    Model.frameworkRust ws mem mi bi bs (Model.ofLimbsW (regs .x12, regs .x13)) (Model.ofLimbsW (regs .x14, regs .x15))
      (Model.ofLimbsW (regs .x16, regs .x17)) = some (fwVals regs m) := by
  obtain ⟨-, ⟨hwn, hw⟩, ⟨hmn, hm⟩, hmi, hbi, hbs⟩ := hP
  have hwlen : 5 ≤ ws.length := by
    have := hw.1; rw [hwn] at hwl
    simp only [List.length_map, Layouts.E.byteSize, BitVec.toNat_ofNat] at this hwl
    rw [Nat.mod_eq_of_lt (by omega)] at hwl; omega
  have hmlen : 2 ≤ mem.length := by
    have := hm.1; rw [hmn] at hml
    simp only [List.length_map, Layouts.E.byteSize, BitVec.toNat_ofNat] at this hml
    rw [Nat.mod_eq_of_lt (by omega)] at hml; omega
  have hm0 : eAt m (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64)) = mem.getD 0 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), ← EListAt.words hm (j := 0) (by omega)]
    simp only [eAt, Nat.mul_zero, BitVec.add_zero]
  have hm1 : eAt m (m.getMem (m.getMem (regs .x11 + 16#64) + 8#64) + 16#64) = mem.getD 1 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), ← EListAt.words hm (j := 1) (by omega)]
    simp only [eAt, Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [Model.frameworkRust, Model.dotRust_eq (show (ws.take 3).length = [1, Model.ofLimbsW (regs .x12, regs .x13),
      Model.gpowRust 0].length by simp; omega),
    Model.dotRust_eq (show (ws.take 5).length = [LeanVM.Protocol.Verifier.gen, mi,
      Model.ofLimbsW (regs .x14, regs .x15), mem.getD 0 0, mem.getD 1 0].length by simp; omega),
    Model.dotRust_eq (show (ws.take 3).length = [Model.sepBytecodeRust, bi,
      Model.ofLimbsW (regs .x16, regs .x17)].length by simp; omega)]
  simp only [fwVals, fw0, fw1, fw2, elemsAt_take hw (show 3 ≤ ws.length by omega),
    elemsAt_take hw (show 5 ≤ ws.length by omega), eAt_of hmi, eAt_of hbi, eAt_of hbs, hm0, hm1]
  rfl

/-- **`verify_bus_balance::{closure#2}` computes `frameworkRust`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needG needD needP needS needB : Nat} (hnA : 288 + needA ≤ need) (hnG : 288 + needG ≤ need)
    (hnD : 288 + needD ≤ need) (hnP : 288 + needP ≤ need) (hnS : 288 + needS ≤ need) (hnB : 288 + needB ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hg : Layout.GpowT.specT env p L.gpow.idx needG)
    (hd : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) (hsf : Aborts env p L.sliceIndexFail.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) : FnT env p i need := fun ws mem mi bi bs =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnG hnD hnP hnS hnB hal hg hd hpn hsf hpb)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP.1, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq, hF⟩, hc⟩ => by
      unfold FinR at hF
      obtain ⟨hwl, hml, hE⟩ := hF
      exact ⟨⟨ha, hf, hs, FrameworkT.postT_of_postR hP.1.2.1 hP.1.2.2.1 hq, _, fwVals_eq hP hwl hml, hE⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.FrameworkW

/-- info: 'Rv64mc.Proof.Bus.FrameworkW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.FrameworkW.total
