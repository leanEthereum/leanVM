/-
  Rv64mc.Proof.Whir.NovelBasisW

  `verifier::whir::novel_basis(what, count)` computes `Model.novelBasisRust` (`FnT`): from `NovelBasisT.PreT` and
  `Subspace.BasisPre` (`what` a live slice of `K`s), it ends with `NovelBasisT.PostT` and `Subspace.BasisPost` (the
  slot a fresh vector of the basis truncated to `count`, wherever the model has one), the model's answer existing and
  the vector's capacity nonzero (`PostW`), writing at most the slot, or the run ends with `a0 = 2`; and so its
  windowed partial contract (`specW`, by `holds_abort_code`). `NovelBasisT`'s parts re-run with values
  (`NovelBasisW/`): `what` and the basis carried through every part (`Cts`), the products' buffer filled one word a
  pass, the basis grown by `reserve` and the `memcpy` of the products.

  ## Main definitions

  * `PreF`, `FnT`, `specW`, `ExtraS`

  ## Main results

  * `words_pro`, `entry_c`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.NovelBasisW.Inner
import Rv64mc.Proof.Whir.NovelBasisW.App
import Rv64mc.Proof.Whir.NovelBasisW.Outer
import Rv64mc.Proof.Whir.NovelBasisW.Fin
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.NovelBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.NovelBasisT
open Rv64mc.Proof.Whir.VecWordT (shl3)
open Rv64mc.Gen.Verifier.Whir.NovelBasis (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **Words below the heap's end across the prologue's eleven stores**, and `NEXT` kept. -/
theorem words_pro {env : Env} {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 a : Word}
    {ws : List Word} (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (h : WordsAt m a ws)
    (hb : a.toNat + 8 * ws.length ≤ env.heapEnd.toNat) :
    WordsAt (((((((((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
      (top + 18446744073709551576#64) v5).setMem (top + 18446744073709551568#64) v6).setMem
      (top + 18446744073709551560#64) v7).setMem (top + 18446744073709551552#64) v8).setMem
      (top + 18446744073709551544#64) v9).setMem (top + 18446744073709551536#64) v10).setMem
      (top + 18446744073709551528#64) v11) a ws ∧
    env.next (((((((((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
      (top + 18446744073709551576#64) v5).setMem (top + 18446744073709551568#64) v6).setMem
      (top + 18446744073709551560#64) v7).setMem (top + 18446744073709551552#64) v8).setMem
      (top + 18446744073709551544#64) v9).setMem (top + 18446744073709551536#64) v10).setMem
      (top + 18446744073709551528#64) v11) = env.next m := by
  have hlay := env.layout
  refine ⟨h.keep fun b hbr => ?_, ?_⟩
  · unfold InRange at hbr
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  · repeat rw [Tactic.next_setMem (Tactic.ne_of_toNat (by tn))]

/-- **Words below `NEXT` across the entry**: `alloc` (`m1`), the basis's header stored at `top - 136` and its word
    at `q`, fresh. -/
theorem entry_c {env : Env} {P m1 : MachineState} {top q a : Word} {ws : List Word}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (h : WordsAt P a ws)
    (hl : a.toNat + 8 * ws.length ≤ (env.next P).toNat) (hnx : (env.next P).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame (top + 18446744073709551472#64) (fun _ => False) P m1) (hq : (env.next P).toNat ≤ q.toNat) :
    WordsAt ((((m1.setMem (top + 18446744073709551488#64) q).setMem (top + 18446744073709551480#64) 1#64).setMem
      (top + 18446744073709551496#64) 1#64).setMem q 1#64) a ws := by
  have hlay := env.layout
  have hn1 := hf.2.1
  have h1 := words_call h hf hnx hl fun _ _ h => h
  exact words_store (words_store (words_store (words_store h1 (.inr (by tn))) (.inr (by tn))) (.inr (by tn)))
    (.inr (by omega))

/-- The basis `[1]` and its header after the entry. -/
theorem entry_b {env : Env} {m1 : MachineState} {top q : Word} (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hq : q.toNat + 8 ≤ env.heapEnd.toNat) :
    let X := (((m1.setMem (top + 18446744073709551488#64) q).setMem (top + 18446744073709551480#64) 1#64).setMem
      (top + 18446744073709551496#64) 1#64).setMem q 1#64
    WordsAt X (X.getMem (top + 18446744073709551488#64)) (kWords [1]) ∧
      [(1 : K)].length = (X.getMem (top + 18446744073709551496#64)).toNat := by
  intro X
  have hlay := env.layout
  have e1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e2 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  have e3 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h => Tactic.ne_of_toNat h
  have r1 : X.getMem (top + 18446744073709551488#64) = q := by
    simp only [X]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  have r3 : X.getMem (top + 18446744073709551496#64) = 1#64 := by
    simp only [X]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  rw [r1, r3, kWords_one]
  refine ⟨⟨by simp; omega, fun k hk => ?_⟩, rfl⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simp [X]

/-- `novel_basis`'s partial precondition, sealed for the executor. -/
@[irreducible] def ExtraS (env : Env) (what : List K) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Whir.Subspace.BasisPre env what regs m

theorem extraS {env : Env} {what : List K} {regs : Reg → Word} {m : MachineState} :
    ExtraS env what regs m ↔ Spec.Whir.Subspace.BasisPre env what regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needA needH needB needM needP needQ : Nat} (hnR : 144 + needR ≤ need)
    (hnA : 144 + needA ≤ need) (hnH : 144 + needH ≤ need) (hnB : 144 + needB ≤ need) (hnM : 144 + needM ≤ need)
    (hnP : 144 + needP ≤ need) (hnQ : 144 + needQ ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) (hpf : Aborts env p L.panicFmt.idx needQ) (what : List K) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env what regs m) (PostW env what)
      (SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  obtain ⟨-, ⟨hlen12, hwords⟩, hlive⟩ := extraS.mp hpre_11
  have hwlt := hwords.1
  rw [kWords_length] at hwlt
  have hwn : what.length = (regs .x12).toNat := by
    rw [hlen12, kWords_length, BitVec.toNat_ofNat]; omega
  have hwl : (regs .x11).toNat + 8 * what.length ≤ (env.next m).toNat := by
    unfold Env.Live at hlive; simpa [Layouts.K.byteSize] using hlive
  have hfin := finW env p i L hp hL hnQ hpf hstop hk hpre_3 hpre_12 hpre_13 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hout := outerW env p i L hp hL hnR hnA hnH hres hac hhe hstop hpre_3 hpre_12 hpre_13 hwl hwn hfin
    fun k hl => innerW env p i L hp hL hnB hbm hpre_3 hpre_12 hpre_13 hwl
      (appW env p i L hp hL hnR hnM hres hcp hstop hpre_3 hpre_12 hpre_13 hwl hwn hfin hl)
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hnxm := hpre_5
  have hpr := words_pro (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
    (v6 := regs .x20) (v7 := regs .x21) (v8 := regs .x22) (v9 := regs .x23) (v10 := regs .x24) (v11 := regs .x25)
    hlim hwords (by rw [kWords_length]; omega)
  have hX : True → _ := fun _ => hpr
  clear hpr hwords hlive hpre_11 hlen12
  rv_symT hp stop [68, 162] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hac, hpn]
  all_goals
    have hlay := env.layout
    have hn1 := hret1_14.2.1
    have hn0 := hret1_14.1
    obtain ⟨hpw, hpn'⟩ := hX trivial
  all_goals
    have hB := entry_bv (by omega) hret1_16 (by have := hpre_13.next_ge; omega) hret1_17 hret1_18 hn1
    have hpn2 := congrArg BitVec.toNat hpn'
    have h18 := hret1_18
    simp only [BitVec.toNat_ofNat] at h18
    have hwE := entry_c (q := r1 .x10) hlim hpw (by rw [kWords_length]; omega) (by omega) hret1_14 (by omega)
    obtain ⟨hbE, hlE⟩ := entry_b (m1 := m1) (top := top) (q := r1 .x10) hlim (by omega)
  · refine hfin _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, hB⟩,
      [1], hbE, hlE, ?_⟩
    all_goals try rv_closeT
    have h0 : what.length = 0 := by
      rw [hwn]; have := congrArg BitVec.toNat hc; simpa using this
    rw [List.length_eq_zero_iff.mp h0]; rfl
  · have hw0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨hw, ha⟩ := hpre_10.resolve_left hw0
    have hwl' := hw.lt
    refine hout (regs .x12).toNat _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, hB⟩, ?_⟩, [1], hwE, hbE, hlE, ?_⟩
    all_goals try rv_closeT
    · rw [BitVec.toNat_add, shl3 (by omega)]; omega
    · rw [← hwn, Nat.sub_self, List.drop_zero]

/-- The precondition: `NovelBasisT.PreT` and `Subspace.BasisPre`. -/
def PreF (env : Env) (what : List K) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Whir.Subspace.BasisPre env what regs m

/-- **`novel_basis`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ what, HoldsT env p i need (PreF env what) (PostW env what) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)

/-- **`novel_basis`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ what, HoldsW env p i need (PreF env what) (PostW env what) (SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun what => (h what).holds_abort_code

/-- **`novel_basis` computes `Model.novelBasisRust`** into a fresh vector, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH needB needM needP needQ : Nat} (hnR : 144 + needR ≤ need) (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hnB : 144 + needB ≤ need) (hnM : 144 + needM ≤ need) (hnP : 144 + needP ≤ need)
    (hnQ : 144 + needQ ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) (hpf : Aborts env p L.panicFmt.idx needQ) :
    FnT env p i need := fun what =>
  Isa.TContract.mono
    (total_raw env p i L hp hL hnR hnA hnH hnB hnM hnP hnQ hres hal hhe hbm hcp hpn hpf what)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.NovelBasisW

/-- info: 'Rv64mc.Proof.Whir.NovelBasisW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.NovelBasisW.total
