/-
  Rv64mc.Proof.Layout.TablesB

  `verifier::layout::tables` (function 175) never aborts where the heap at entry holds `tB`
  (`TablesBudB.tB`, its callees' budgets summed in call order): `TablesBaseT.PostT` with no stopping set, under
  `Fits`. `totalBX` is the proof at variable budgets: `TablesT.total`'s entry run over the callees' no-abort
  contracts, with `NEXT` bounded through `flushes_keccak`, `from_elem`, `memset`, `keccak_f` and `memcpy`, then
  `TablesLoopB.loopB`, `TablesRoundsB.p55B` to `p145B` and `TablesTailB.p165B`, `p184B`. The entry run's abort is
  infeasible (`slice_index_fail` at label 31 needs `vecLen = 92` below `40`), as is `alloc`'s null in `p55B`.
  `totalB` closes the budgets, restating the callees' contracts by `TablesBudB`'s lemmas; `within` gives the heap use
  (`HoldsT.within`).

  ## Main definitions

  * `PreBX`, `PreB`, `SpecB`

  ## Main results

  * `totalBX`, `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.TablesLoopB
import Rv64mc.Proof.Layout.TablesRoundsB
import Rv64mc.Proof.Layout.TablesTailB
import Rv64mc.Proof.Runtime.MemsetKeccakB

namespace Rv64mc.Proof.Layout.TablesB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Proof.Layout.TablesT
open Rv64mc.Proof.Layout.TablesBudB
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

/-- A register of a call's register file. -/
local macro "rsimp" : tactic => `(tactic| simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])

/-- `PreT` and the heap at entry holding `T` bytes. -/
def PreBX (env : Env) (T : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => T) regs m

/-- **The precondition with no abort**: `PreT`, and the heap at entry holding `tB`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => tB) regs m

/-- **`tables` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

/-! The prefixes of `tBud`, over variables: `omega` over the closed constants of these sums hits maximum recursion
    depth. -/

section Le

variable {a b c d e f g : Nat}

theorem le1 : a ≤ a + b + c + d + e + f + g := by omega
theorem le2 : a + b ≤ a + b + c + d + e + f + g := by omega
theorem le3 : a + b + c ≤ a + b + c + d + e + f + g := by omega
theorem le4 : a + b + c + d ≤ a + b + c + d + e + f + g := by omega
theorem le5 : a + b + c + d + e ≤ a + b + c + d + e + f + g := by omega
theorem le6 : a + b + c + d + e + f ≤ a + b + c + d + e + f + g := by omega

end Le

/-- `NEXT` from the entry to the loop's head: `flushes_keccak`'s and `from_elem`'s use, `memset`, `keccak_f` and
    `memcpy` none. -/
theorem bndH {n0 e1 n1 n2 n3 n4 n6 X F : Nat} (he : e1 = n0) (h1 : n1 ≤ e1 + X) (h2 : n2 ≤ n1 + F)
    (h3 : n3 ≤ n2 + 0) (h4 : n4 ≤ n3 + 0) (h6 : n6 ≤ n4 + 0) : n6 ≤ n0 + (X + F) := by omega

theorem bndK {n0 e1 n1 X : Nat} (he : e1 = n0) (h1 : n1 ≤ e1 + X) : n1 ≤ n0 + X := by omega

theorem fitK0 {n0 e1 X T E : Nat} (he : e1 = n0) (hX : X ≤ T) (hE : n0 + T ≤ E) : e1 + X ≤ E := by omega

set_option rv_sym.heap true in
/-- **`tables` with no abort**, at the variable budgets of its callees. -/
theorem totalBX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needF needS needC needM needI needA needB needT needD needJ needP : Nat}
    (hnK : 928 + needK ≤ need) (hnF : 928 + needF ≤ need) (hnS : 928 + needS ≤ need) (hnC : 928 + needC ≤ need)
    (hnM : 928 + needM ≤ need) (hnI : 928 + needI ≤ need) (hnA : 928 + needA ≤ need) (hnB : 928 + needB ≤ need)
    (hnT : 928 + needT ≤ need) (hnD : 928 + needD ≤ need) (hnJ : 928 + needJ ≤ need) (hnP : 928 + needP ≤ need)
    {XK X0 X1 XS XD XJ : Nat}
    (hfk : HoldsT env p L.flushesKeccak.idx needK (fun regs m => FlushesSetT.PreT env regs m ∧ FitsK env XK regs m)
      (KPostK env XK) FlushesSetT.OutT)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (fun regs m => Runtime.FromElemT.FromElemPreT env regs m ∧
      BytecodeB.FitsS env Runtime.FromElemB.feBudget regs m) (EPostB env) SretVecOut)
    (hms : HoldsT env p L.memset.idx needS (Runtime.MemsetKeccakB.MemsetPreBP env)
      (fun r m r' m' => Runtime.MemsetT.MemsetPostT r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      CopyOut)
    (hkf : HoldsT env p L.keccakF.idx needC (Runtime.MemsetKeccakB.KeccakPreBP env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Hash.KeccakF.Out)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hsif : Runtime.Aborts env p L.sliceIndexFail.idx needI)
    (halloc : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ BytecodeB.FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m))
    (hfa0 : HoldsT env p L.flushesArith.idx needB
      (fun regs m => FlushesArithPartsT.PreT env regs m ∧ FitsA env 0#64 X0 regs m) (BPostK env X0)
      FlushesArithPartsT.OutT)
    (hfa1 : HoldsT env p L.flushesArith.idx needB
      (fun regs m => FlushesArithPartsT.PreT env regs m ∧ FitsA env 1#64 X1 regs m) (BPostK env X1)
      FlushesArithPartsT.OutT)
    (hfs : HoldsT env p L.flushesSet.idx needT (fun regs m => FlushesSetT.PreT env regs m ∧ FitsK env XS regs m)
      (BPostK env XS) FlushesSetT.OutT)
    (hfd : HoldsT env p L.flushesDeref.idx needD
      (fun regs m => FlushesDerefBaseT.PreT env regs m ∧ FitsK env XD regs m) (BPostK env XD)
      FlushesDerefBaseT.OutT)
    (hfj : HoldsT env p L.flushesJump.idx needJ (fun regs m => FlushesSetT.PreT env regs m ∧ FitsK env XJ regs m)
      (BPostK env XJ) FlushesSetT.OutT)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) :
    HoldsT env p i need (PreBX env (tBud XK X0 X1 XS XD XJ)) (PostT env) SretVecOut := by
  have hmcN := Runtime.MemcpyNextB.keepsNext hmc
  rv_autoT hp stop [94, 111] with [hL, hnK, hnF, hnS, hnC, hnM, hnI] using [hfk, hfe, hms, hkf, hmcN, hsif]
  all_goals
    replace hpre_9 : True → (env.next m).toNat + tBud XK X0 X1 XS XD XJ ≤ env.heapEnd.toNat := fun _ => hpre_9
    have hlim : env.stackLimit.toNat + 928 ≤ top.toNat :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 928 needK) hnK) _) hpre_3
    have htl := hpre_11.top_le
    have hlay := env.layout
    have e0 := (ent_ok (ret := ret) (regs := regs) hpre_11 hlim hpre_4 hpre_5).2
  · refine fitsK_of ?_
    show (env.next (ent m top ret regs)).toNat + XK ≤ env.heapEnd.toNat
    exact fitK0 (congrArg BitVec.toNat e0) (by unfold tBud; exact le1) (hpre_9 trivial)
  · exact fe_fits (n := 92) (by rsimp) (by decide)
      (TablesRoundsB.fitR (bndK (congrArg BitVec.toNat e0) (kPostK hret1_16).2) (by unfold tBud; exact le2)
        (hpre_9 trivial))
  all_goals
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    obtain ⟨H4, V2, l2, P2, n24⟩ := h29_of hpre_11 hlim hpre_10 hpre_4 hpre_5 hret1_14 rfl hret1_17 hret1_15
      (kPostK hret1_16).1 hret2_14 rfl rfl hret2_17 hret2_15 (ePostB_next (n := 92) hret2_16 (by rsimp) (by decide)).1
      hret3_14 rfl rfl hret3_18 hret3_15 hret4_14 rfl hret4_17 hret4_15
    have e48 : m2.getMem (top + 18446744073709551568#64) = 92#64 := by
      rw [← l2, vecLen_eq, BitVec.add_assoc]; rfl
  · exfalso
    rw [e48] at hc
    exact absurd hc (by decide)
  all_goals
    have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
    have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
    have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
    have hna := hpre_11.nextAddr_ge
  · rw [show (200#64 : Word).toNat = 200 from rfl]
    have q848 := top_sub (top := top) (c := 18446744073709550768#64) (k := 848) rfl (by omega)
    have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
    exact .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega), inWindow_iff.2 (.inr ⟨by omega, by omega⟩),
      .inr (by omega)⟩
  all_goals
    obtain ⟨H6, n46⟩ := pre94 hpre_11 hlim hpre_10 H4 hret6_14 rfl rfl hret6_20 hret6_15
    have e6 : env.next ((m6.setMem (top + 18446744073709551200#64) 0#64).setMem (top + 18446744073709551208#64)
        0#64) = env.next m6 := by
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
    have N6 : (env.next ((m6.setMem (top + 18446744073709551200#64) 0#64).setMem (top + 18446744073709551208#64)
        0#64)).toNat ≤ (env.next m).toNat + (XK + (64 * 92 + 160)) := by
      rw [e6]
      exact bndH (congrArg BitVec.toNat e0) (kPostK hret1_16).2
        (ePostB_next (n := 92) hret2_16 (by rsimp) (by decide)).2 hret3_17 hret4_16 hret6_19
    have h55 := TablesRoundsB.p55B hp hL hnA hnB hnF hnP halloc hfa0 hfe hpanic hpre_3 hpre_11 hpre_10
      (hpre_9 trivial) (by unfold tBud; exact le3) <|
      TablesRoundsB.p82B hp hL hnB hnF hfa1 hfe hpre_3 hpre_11 hpre_10 (hpre_9 trivial) (by unfold tBud; exact le4) <|
      TablesRoundsB.p105B hp hL hnT hnF hfs hfe hpre_3 hpre_11 hpre_10 (hpre_9 trivial) (by unfold tBud; exact le5) <|
      TablesRoundsB.p125B hp hL hnD hnF hfd hfe hpre_3 hpre_11 hpre_10 (hpre_9 trivial) (by unfold tBud; exact le6) <|
      TablesRoundsB.p145B hp hL hnJ hnF hfj hfe hpre_3 hpre_11 hpre_10 (hpre_9 trivial) (Nat.le_refl _) <|
      fun R M B r2 r8 r9 hH r18 hG _ => TablesTailB.p165B hp hL hnM hmc hpre_3 hpre_11 hpre_10
        (TablesTailB.p184B hp hL hnM hmc hk hpre_3 hpre_11 hpre_10 hP hpre_2) R M B r2 r8 r9 hH r18 hG
    have hHi : ∀ (a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a28 a29 a30 a31 : Word),
        Hi regs (Tactic.rf a0 a1 (top + 18446744073709550688#64) a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
          a17 a18 a19 (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26)
          (regs .x27) a28 a29 a30 a31) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 ..,
        Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
  · refine h55 _ _ _ ?_ ?_ (hHi ..) H6 N6
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
  · obtain ⟨b1, b2, b3⟩ := buf92 V2 l2
    have e56 : vecPtr m2 (top + 18446744073709551552#64) = m2.getMem (top + 18446744073709551560#64) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
    rw [e56] at b1 b2 b3 P2
    refine TablesLoopB.loopB hp hpre_11 hlim hpre_10 h55 25 _ _ ⟨(env.next m1).toNat,
      m2.getMem (top + 18446744073709551560#64), ?_, ?_, hHi .., H6, by omega, ?_, ?_, ?_, ?_, P2, by omega, b3⟩ N6
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x10, e48]; rfl
    · rw [Tactic.rf_get_x11, toNat_add_ofNat (by omega)]
    · rw [Tactic.rf_get_x9, q616]; omega

/-- **`tables` with no abort**, over its callees' no-abort contracts and heap use. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needF needS needC needM needI needA needB needT needD needJ needP : Nat}
    (hnK : 928 + needK ≤ need) (hnF : 928 + needF ≤ need) (hnS : 928 + needS ≤ need) (hnC : 928 + needC ≤ need)
    (hnM : 928 + needM ≤ need) (hnI : 928 + needI ≤ need) (hnA : 928 + needA ≤ need) (hnB : 928 + needB ≤ need)
    (hnT : 928 + needT ≤ need) (hnD : 928 + needD ≤ need) (hnJ : 928 + needJ ≤ need) (hnP : 928 + needP ≤ need)
    (hfk : HoldsT env p L.flushesKeccak.idx needK (FlushesKeccakC.PreC env)
      (fun regs m r' m' => FlushesKeccakF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesKeccakBudC.kTC FlushesKeccakBudB.bcK)
      FlushesSetT.OutT)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut)
    (hms : HoldsT env p L.memset.idx needS (Runtime.MemsetKeccakB.MemsetPreBP env)
      (fun r m r' m' => Runtime.MemsetT.MemsetPostT r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      CopyOut)
    (hkf : HoldsT env p L.keccakF.idx needC (Runtime.MemsetKeccakB.KeccakPreBP env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Hash.KeccakF.Out)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hsif : Runtime.Aborts env p L.sliceIndexFail.idx needI)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hfa : HoldsT env p L.flushesArith.idx needB (FlushesArithB.PreB env)
      (fun regs m r' m' => FlushesArithF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesArithB.arT (FlushesArithB.bcA (regs .x11)))
      FlushesArithPartsT.OutT)
    (hfs : HoldsT env p L.flushesSet.idx needT (FlushesSetB.PreB env)
      (fun regs m r' m' => FlushesSetF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesSetB.setB FlushesSetB.bcR FlushesSetB.mcR)
      FlushesSetT.OutT)
    (hfd : HoldsT env p L.flushesDeref.idx needD (FlushesDerefB.PreB env)
      (fun regs m r' m' => FlushesDerefF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          FlushesDerefTailB.DT (FlushesDerefB.dJ FlushesDerefB.cD FlushesDerefB.sD))
      FlushesDerefBaseT.OutT)
    (hfj : HoldsT env p L.flushesJump.idx needJ (FlushesJumpB.PreB env)
      (fun regs m r' m' => FlushesJumpF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          FlushesJumpTailB.JT (FlushesJumpB.jJ FlushesJumpB.aN1 FlushesJumpB.aN2 FlushesJumpB.aF1 FlushesJumpB.aF2))
      FlushesSetT.OutT)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) : SpecB env p i need :=
  totalBX env p i L hp hL hnK hnF hnS hnC hnM hnI hnA hnB hnT hnD hnJ hnP (kC hfk rfl) (feB hfe) hms hkf hmc hsif
    (by rw [BytecodeB.fitsS_eq]; exact halloc) (arB hfa rfl) (arB hfa rfl)
    (bldB (PreT := FlushesSetT.PreT) hfs fun _ _ _ _ h => h.1)
    (bldB (PreT := FlushesDerefBaseT.PreT) hfd fun _ _ _ _ h => h.1)
    (bldB (PreT := FlushesSetT.PreT) hfj fun _ _ _ _ h => h.1) hpanic

/-- **`PreB` at the heap end `NEXT + tB`**: `PreT` reads no heap. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + tB = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, -, ⟨hP, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + tB ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := hle ▸ hf'
  refine ⟨hP, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`tables`' heap use**: `NEXT` at most `tB` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + tB) SretVecOut :=
  HoldsT.within (Pre := fun e => PreB e) (B := fun _ _ => tB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.TablesB

/-- info: 'Rv64mc.Proof.Layout.TablesB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TablesB.totalB

/-- info: 'Rv64mc.Proof.Layout.TablesB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TablesB.within
