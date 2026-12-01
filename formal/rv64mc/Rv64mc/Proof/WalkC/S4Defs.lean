/-
  Rv64mc.Proof.WalkC.S4Defs

  The calls of `walk`'s combined part `S4C` (template labels 252 to 285), each through one contract with no abort and
  functional, sealed:

  * `dot` (`dotC`): `WalkB.s4X`'s no-abort contract (`DotSafeT.PreS`) and `WalkW.dotW` (its value, `DotQ`), joined by
    `HoldsT.and_both`;
  * `table_sumcheck` (`tsC`): `WalkB.tsSealedX` (over `H54Pt`) and `TableSumcheckBF.FnTF` (the functional contract
    with the rows' inner buffers fresh), joined by `HoldsT.and_both`. Its postcondition adds what the functional facts
    need to be kept across `dot`, the four stack stores and the call: the memory agrees with `S4`'s entry memory below
    `NEXT` and at and above `top` (`Agree`), and on every frame word from `sp + 0x20` on that the call does not
    write (`KW`: not the result's first 24 bytes, not the sponge, not the stream offset).

  ## Main definitions

  * `DotPreC`, `DotPostC`, `KW`, `TsPreC`, `PostM`, `RowsFr`, `TsPostC`

  ## Main results

  * `dotC`, `fresh_mono`, `rowsT_mono`, `frX_mono`, `tsC`
-/

import Rv64mc.Proof.WalkC.S3Defs
import Rv64mc.Proof.WalkB.S4X
import Rv64mc.Proof.WalkW.S4Model
import Rv64mc.Proof.Bus.TableSumcheckBF.Fn
import Rv64mc.Proof.Bus.BusBalW.FormsIdx

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.WalkT (Ctx sp tr Agree)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `dot` -/

/-- `dot`'s arguments, sealed: `s4X`'s and `dotW`'s. -/
@[irreducible] def DotPreC (env : Env) (xs ys : List E) (r : Reg → Word) (M : MachineState) : Prop :=
  Multilinear.DotSafeT.PreS env r M ∧ WalkW.DotPreW env xs ys r M

/-- `dot`'s postcondition, sealed: `s4X`'s and its value (`DotQ`). -/
@[irreducible] def DotPostC (env : Env) (xs ys : List E) (r : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  (True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) ∧ WalkW.DotQ xs ys r m r' m'

/-- **`dot` with no abort and its value.** -/
theorem dotC {p : Lprog (Op Reg) Reg} {j needD : Nat}
    (hdot : HoldsT env p j needD (Multilinear.DotSafeT.PreS env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hdotT : Multilinear.DotOwnT.specT env p j needD) (hne : Keccak.VerifyKeccakT.NeSpecT env p j needD)
    (xs ys : List E) : HoldsT env p j needD (DotPreC env xs ys) (DotPostC env xs ys) :=
  sealT (hdot.and_both (WalkW.dotW hdotT hne xs ys)) (fun _ _ h => by unfold DotPreC at h; exact h)
    fun _ _ _ _ h => by unfold DotPostC; exact h

/-! ## `table_sumcheck` -/

/-- **The frame words from `sp + 0x20` on that `table_sumcheck` does not write** are `M`'s in `M'`: not the result's
    first 24 bytes (from `sp + 0x2c0`), not the sponge (from `sp + 0x98`, 328 bytes), not the stream offset. -/
def KW (top : Word) (M M' : MachineState) : Prop :=
  ∀ b : Word, top.toNat ≤ b.toNat + 1232 → (b.toNat + 560 < top.toNat ∨ top.toNat ≤ b.toNat + 536) →
    (b.toNat + 1112 < top.toNat ∨ top.toNat ≤ b.toNat + 784) → b.toNat + 776 ≠ top.toNat → M'.getMem b = M.getMem b

/-- `table_sumcheck`'s arguments, sealed: `s4X`'s and the functional ones. -/
@[irreducible] def TsPreC (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (c18 c23 n : Word)
    (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form)) (cps fps eqp : List E)
    (target : E) (t : Model.TState) (r : Reg → Word) (M' : MachineState) : Prop :=
  WalkB.TsPreX env ret top regs m M c18 c23 n r M' ∧
    Bus.TableSumcheckW.PreB env tables heights forms cps fps eqp target t r M'

/-- **`table_sumcheck`'s functional postcondition at `walk`'s call**: the mirror's rows at the slot and its
    transcript at `tr`, or `Err`. -/
def PostM (env : Env) (top : Word) (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) (m' : MachineState) : Prop :=
  match (Model.tableSumcheckRust tables heights forms cps fps eqp target).run t with
  | some (rows, t') =>
    Spec.Bus.ResultEvaluationsAt env m' (WalkW.slot top) (some rows) ∧ TranscriptAt env m' (tr top) t'
  | none => Spec.Bus.ResultEvaluationsAt env m' (WalkW.slot top) none

/-- **The rows fresh since `M`**: unless `Err`, the rows' array (`RowsT`) and each row's inner buffers (`FrX`). -/
def RowsFr (env : Env) (top : Word) (M m' : MachineState) : Prop :=
  m'.getMem (WalkW.slot top) ≠ 18446744073709551615#64 →
    Bus.TableSumcheckT.RowsT env M m' (WalkW.slot top) ∧
      Bus.TableSumcheckB.BF.FrX env M m' (vecPtr m' (WalkW.slot top)) (vecLen m' (WalkW.slot top)).toNat

/-- `table_sumcheck`'s postcondition, sealed: `s4X`'s, the mirror's rows (`PostM`), the rows fresh since `S4`'s
    entry memory `M` (`RowsFr`), and the memory agreeing with `M` (`Agree`, `KW`). -/
@[irreducible] def TsPostC (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (c23 : Word)
    (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form)) (cps fps eqp : List E)
    (target : E) (t : Model.TState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  WalkB.TsPostX env ret top regs m M c23 r M' r' m' ∧
    (PostM env top tables heights forms cps fps eqp target t m' ∧ RowsFr env top M m') ∧
    Agree env top M m' ∧ KW top M m'

/-- **`Fresh` since a memory with `NEXT` no higher.** -/
theorem fresh_mono {m0 m m' : MachineState} {a : Word} {n : Nat} (h : env.Fresh m m' a n)
    (hn : (env.next m0).toNat ≤ (env.next m).toNat) : env.Fresh m0 m' a n :=
  ⟨le_trans hn h.1, h.2⟩

/-- **`RowsT` since a memory with `NEXT` no higher.** -/
theorem rowsT_mono {m0 m m' : MachineState} {a : Word} (h : Bus.TableSumcheckT.RowsT env m m' a)
    (hn : (env.next m0).toNat ≤ (env.next m).toNat) : Bus.TableSumcheckT.RowsT env m0 m' a :=
  ⟨h.1, h.2.1.imp id fun h' => fresh_mono h' hn, h.2.2⟩

/-- **`FrX` since a memory with `NEXT` no higher.** -/
theorem frX_mono {m0 m m' : MachineState} {a : Word} {n : Nat} (h : Bus.TableSumcheckB.BF.FrX env m m' a n)
    (hn : (env.next m0).toNat ≤ (env.next m).toNat) : Bus.TableSumcheckB.BF.FrX env m0 m' a n := fun j hj =>
  ⟨(h j hj).1.imp id fun h' => fresh_mono h' hn, (h j hj).2.imp id fun h' => fresh_mono h' hn⟩

/-- **`table_sumcheck` with no abort, functionally, its rows fresh**, at `walk`'s call. -/
theorem tsC {p : Lprog (Op Reg) Reg} {j n54 : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    {c18 c23 n : Word} (h54 : WalkB.H54Pt env p j n54) (hF : Bus.TableSumcheckB.BF.FnTF env p j n54)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) :
    HoldsT env p j n54 (TsPreC env ret top regs m M c18 c23 n tables heights forms cps fps eqp target t)
      (TsPostC env ret top regs m M c23 tables heights forms cps fps eqp target t) Bus.TableSumcheckT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have et : sp top + 24#64 = top + 18446744073709550376#64 := by simp only [sp, BitVec.add_assoc]; rfl
  have h := (WalkB.tsSealedX (ret := ret) (M := M) (c18 := c18) (c23 := c23) (n := n) h54 hC hlim htop hal).and_both
    ((hF tables heights forms cps fps eqp target t).mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim)
  refine Isa.TContract.mono h (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold TsPreC at hcp
    exact ⟨hcp.1, WalkB.preB_of hC hlim htop hal hcp.1, hcp.2⟩
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  unfold TsPreC WalkB.TsPreX WalkT.TsPreH at hcp
  obtain ⟨⟨⟨hT, -⟩, -⟩, -⟩ := hcp
  obtain ⟨hB4', kw0⟩ := WalkT.ts_mid hC hlim hT
  unfold WalkT.TsPre at hT
  obtain ⟨e2, e10, -, -, -, -, -, -, -, -, -, -, -, -, -, e24, hf0, hk0, -, -, hB4⟩ := hT
  have e2' : top' = sp top := he2.symm.trans e2
  subst e2'
  refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
  have etr : Bus.TableSumcheckT.tr M' (r .x2) = tr top := by unfold Bus.TableSumcheckT.tr; rw [e2, et, e24]
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB4.1.1.1.2.1
  have hnM' : (env.next M').toNat ≤ env.heapEnd.toNat := hB4'.1.1.1.2.1
  have htl := top.isLt
  have hO : ∀ a, Bus.TableSumcheckT.Out r M' a ↔ InRange (top + 18446744073709551056#64) 24 a ∨
      InRange (tr top) Layouts.Sponge.byteSize a ∨ a = tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset :=
    fun a => by unfold Bus.TableSumcheckT.Out; rw [etr, e10]
  have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
    simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
  have hoH : ∀ a, Bus.TableSumcheckT.Out r M' a → top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 104 < top.toNat ∧
      (top.toNat ≤ a.toNat + 560 ∨ a.toNat + 1120 < top.toNat ∨ top.toNat ≤ a.toNat + 1112 ∧
        a.toNat + 752 < top.toNat) := fun a h => by
    rcases (hO a).1 h with h | h | h
    · unfold InRange at h; rw [es] at h; omega
    · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; omega
    · rw [h, e336]; omega
  have hA1 : Agree env top M M' := WalkT.Agree.of_frame hf0 (by omega) (by omega) hnM fun a ha => by
    unfold InRange at ha; omega
  have hA2 : Agree env top M' m' := WalkT.Agree.of_frame hf (by omega) (by omega) hnM' fun a ha => by
    have := hoH a ha; omega
  have hA := hA1.trans hA2
  have htr : Spec.Bus.TableSumcheck.transcript r M' = tr top := by
    unfold Spec.Bus.TableSumcheck.transcript Spec.Bus.TableSumcheck.arg
    have e3 : sp top + BitVec.ofNat 64 (8 * 3) = top + 18446744073709550376#64 := by
      simp only [sp, BitVec.add_assoc]; rfl
    rw [e2, e3, e24]
  obtain ⟨hX, ⟨-, hRF⟩, ⟨-, -, -, hRT⟩, hPost⟩ := hP
  unfold TsPostC
  refine ⟨hX, ⟨?_, fun hne => ?_⟩, hA, fun b h1 h2 h3 h4 => ?_⟩
  · unfold Spec.Bus.TableSumcheck.Post at hPost
    unfold PostM
    rw [htr, e10] at hPost
    exact hPost
  · have hne' : m'.getMem (r .x10) ≠ 18446744073709551615#64 := by rw [e10]; exact hne
    have hn : (env.next M).toNat ≤ (env.next M').toNat := hA1.next
    have h1 := hRT hne'
    have h2 := hRF hne'
    rw [e10] at h1 h2
    exact ⟨rowsT_mono h1 hn, frX_mono h2 hn⟩
  have hspl : env.stackLimit.toNat ≤ (sp top).toNat := by omega
  have hsb' : (sp top).toNat ≤ b.toNat := by omega
  refine (hf.getMem_above hspl hsb' fun h => ?_).trans (kw0 b (by omega))
  rcases (hO b).1 h with h | h | h
  · unfold InRange at h; rw [es] at h; omega
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; omega
  · rw [h, e336] at h4; omega

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.tsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.tsC
