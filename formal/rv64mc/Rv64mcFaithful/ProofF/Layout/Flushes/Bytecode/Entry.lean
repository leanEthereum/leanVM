/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Entry

  **`bytecode`'s prologue, the head vector's buffer and `E::pow`** (labels 0 to 38): the registers saved, the
  one-`Form` buffer `q0` allocated (the inlined `allocate_first_fit`, halting on `Err`), `used` updated, then
  `E::pow(GEN, opcode)` (`EPowC`), to `S1` at label 39.

  ## Main definitions

  * `S1`

  ## Main results

  * `entry`, `toPow`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Defs
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocAt_frame keepA_out)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **The state after `E::pow`** (label 39): the head vector's buffer `⟨q0, 24⟩` allocated (`HC` at `24`),
`gpow(opcode)`'s limbs in `a0`, `a1`, the run's registers. -/
structure S1 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (q0 : Nat) (R : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  hc : HC env top ret R0 m0 live τ 24 [⟨q0, 24⟩] M g lv
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = R0 .x13
  r10 : R .x10 = (Model.ePow (2#64, 0#64) (R0 .x12)).1
  r11 : R .x11 = (Model.ePow (2#64, 0#64) (R0 .x12)).2
  r19 : R .x19 = R0 .x11
  r20 : R .x20 = R0 .x10
  r22 : R .x22 = BitVec.ofNat 64 q0
  r24 : R .x24 = 0xa0002008#64
  q8 : q0 % 8 = 0

set_option rv_sym.heap true in
/-- **`used` updated and `E::pow`** (labels 29 to 38), from the allocation's `Ok` to `S1`. -/
theorem toPow (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {R : Reg → Word} {M : MachineState} {g g' : LHeap} {q : Nat}
    (hN : AffNew env g live τ 24 8 q g' (top + 18446744073709551440#64).toNat 0xa0002008#64 M)
    (hf : FrameW (StepW env live top) m0 M) (hsv : Saved top ret R0 M) (hst : env.Static M)
    (hcode : M.code = m0.code)
    (h2 : R .x2 = top + 18446744073709551408#64) (h8 : R .x8 = 0xa0002010#64) (h9 : R .x9 = R0 .x13)
    (h18 : R .x18 = R0 .x12) (h19 : R .x19 = R0 .x11) (h20 : R .x20 = R0 .x10) (h24 : R .x24 = 0xa0002008#64)
    (hk : ∀ R' M' g'' lv', S1 env top ret R0 m0 live τ q R' M' g'' lv' → At p i Q ret top rest 78 R' M') :
    At p i Q ret top rest 58 R M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkP
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have hND := hN.done (top + 18446744073709551456#64) (by rw [e160, e176]; omega)
  have hq := hN.ptr (top + 18446744073709551440#64) rfl
  have a24 : alignSize 24 = 24 := by decide
  have eA : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have hWs : WindowsH env top M := hw.after hcode
  have hR := And.intro h2 (And.intro h8 (And.intro h18 h24))
  unfold At
  rv_introT hR
  rv_symTH hp stop [78] with [hL] using [F.hpow]
  have hsl := env.stackLimit.isLt
  have hFp : FrameW (fun a => StackW env (top + 18446744073709551408#64) (fun _ => False) a)
      (M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 + M.getMem (top + 18446744073709551456#64))) m1 :=
    hret1_14
  have hstkW : ∀ a : Word, StackW env (top + 18446744073709551408#64) (fun _ => False) a →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => by
    rcases ha with ha | ha
    · rw [eS] at ha; exact ⟨by omega, by omega⟩
    · exact ha.elim
  have hA2 : AllocAt env.alloc m1 g' (⟨q, 24⟩ :: live) := allocAt_keep (a24 ▸ hND.mem) hFp hstkW
  have hk1 : ∀ a : Word, ¬ StepW env live top a → m1.getMem a = m0.getMem a := fun a ha => by
    rw [hFp a fun h => ha (by
        rcases h with h | h
        · rw [eS] at h; exact StepW.stack h.1 (by omega)
        · exact h.elim),
      MachineState.getMem_setMem_ne (fun h => ha (by subst h; exact StepW.static (by rw [eA]) (by rw [eA]; omega))),
      hf a ha]
  have hql : q < 2 ^ 64 := by have := hND.hi; omega
  refine hk _ m1 g' (⟨q, 24⟩ :: live)
    { hc := { mem := hA2, perm := List.Perm.refl _, new := ?_, hi := a24 ▸ hND.top, frame := hk1,
              saved := saved_keep (by omega) hsv fun a h1 h2 => ?_, static := hret1_15,
              code := by rw [hret1_18, MachineState.code_setMem, hcode] }
      r2 := Tactic.rf_get_x2 .., r8 := Tactic.rf_get_x8 .., r9 := (Tactic.rf_get_x9 ..).trans h9,
      r10 := Tactic.rf_get_x10 .., r11 := Tactic.rf_get_x11 .., r19 := (Tactic.rf_get_x19 ..).trans h19,
      r20 := (Tactic.rf_get_x20 ..).trans h20,
      r22 := (Tactic.rf_get_x22 ..).trans (BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)),
      r24 := Tactic.rf_get_x24 .., q8 := hND.al8 }
  · simp only [List.mem_singleton]
    rintro b rfl
    exact ⟨a24 ▸ hND.fresh, by
      have := hND.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..); have := hND.top; rw [a24] at *; omega⟩
  · rw [hFp a fun h => by
        rcases h with h | h
        · rw [eS] at h; omega
        · exact h.elim,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]

set_option rv_sym.heap true in
/-- **The prologue and the head vector's buffer** (labels 0 to 28): the registers saved, the arguments moved, the
inlined `allocate_first_fit` of 24 bytes (`Err`: halt, no room), then `toPow`. -/
theorem entry (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) (he : R0 .x1 = ret) (hst : env.Static m0)
    (hk : ∀ q R' M' g'' lv', S1 env top ret R0 m0 live τ q R' M' g'' lv' → At p i Q ret top rest 78 R' M') :
    At p i Q ret top rest 0 R0 m0 := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkP
  have hae := F.hae
  have hw := F.win
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  obtain ⟨g, hA, -, hτ⟩ := F.hheap
  have hA8 := F.hA
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA' : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have ha := F.haff.site hae (g := g) (lv := live) hτ eA'
  have hA' := AllocAtS.intro hA
  have hH := F.hhalt
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨hfP, hsvP⟩ := memP_ok (env := env) (top := top) (m0 := m0) (ret := ret) (R0 := R0) (by omega)
  have hsl := env.stackLimit.isLt
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have s8 : (top + 18446744073709551440#64 + 8).toNat = top.toNat - 168 := by
    rw [BitVec.toNat_add, e176]; simp; omega
  have s16 : (top + 18446744073709551440#64 + 16).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, e176]; simp; omega
  have hR := And.intro he F.hsp
  unfold Stop PF at hstop
  unfold At
  rv_introT hR
  rv_symTH hp stop [58] with [hL] using [ha, hH]
  -- `Err`: no room
  · have hn : galloc g 24 8 = none := AffErr.of_eq hret1_16 (w := top + 18446744073709551448#64)
      (by rw [e168, e176]; omega) hc
    intro hr
    refine galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn ?_
    unfold Room bytecodeP at hr
    unfold Room
    simp only [GenF.Layouts.Form.byteSize] at hr
    omega
  -- `Ok`: the head vector's buffer
  · obtain ⟨q, g', hNw⟩ :=
      AffNew.of_ne hret1_16 (w := top + 18446744073709551448#64) (by rw [e168, e176]; omega) hc
    have hW : ∀ a : Word, top.toNat - 104 ≤ a.toNat → ¬(StepW env live (top + 18446744073709551408#64) a ∨
        a = top + 18446744073709551440#64 ∨ a = top + 18446744073709551440#64 + 8 ∨
        a = top + 18446744073709551440#64 + 16) := fun a h1 => by
      rintro (h | rfl | rfl | rfl)
      · rcases h with h | h | h | h
        · rw [eS] at h; omega
        · exact h
        · omega
        · omega
      · rw [e176] at h1; omega
      · rw [s8] at h1; omega
      · rw [s16] at h1; omega
    have hf : FrameW (StepW env live top) m0 m1 := fun a ha => by
      refine (hret1_14 a ?_).trans (hfP a fun h => ha (StepW.stack h.1 h.2))
      rintro (h | rfl | rfl | rfl)
      · exact ha (h.mono (fun b hb => hb) (by rw [eS]; omega))
      · exact ha (StepW.stack (by rw [e176]; omega) (by rw [e176]; omega))
      · exact ha (StepW.stack (by rw [s8]; omega) (by rw [s8]; omega))
      · exact ha (StepW.stack (by rw [s16]; omega) (by rw [s16]; omega))
    have hsv : Saved top ret R0 m1 := saved_keep (by omega) hsvP fun a h1 _ => hret1_14 a (hW a h1)
    have hcode : m1.code = m0.code := hret1_17.trans (by simp only [MachineState.code_setMem])
    exact toPow F hNw hf hsv hret1_15 hcode (Tactic.rf_get_x2 ..) (by rw [Tactic.rf_get_x8, hA8]; rfl)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      (by rw [Tactic.rf_get_x24, hA8]) (hk q)

end Rv64mc.ProofF.Layout.Flushes.Bytecode
