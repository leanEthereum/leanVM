/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Bits

  **Part B3 of `verify_bus_balance`** (wave B2), labels 98 to 185: from `Bits` (the push depth `d`, `0 < d < 64`,
  checked), `bus_grinding_bits(d)` computed (`d - 3`, saturating: the bit length of `2^d - 1` as a `u128`, through
  its two words' leading zeros), and `grind_check`: `Ok` to `Grd` (label 71), `Err` to `ErrOut` (label 186), its
  panic to the stop.

  `GrindCheckC`'s `Err` post says nothing of the transcript and its frame holds the transcript's proof reference
  (`0x148`), so `ErrOut`'s `Fr.proof` does not follow: the `Err` exit hands on `ErrOut` given that reference kept.

  ## Main definitions

  * `Bits`: the cut at label 98

  ## Main results

  * `run_none`, `grd_some`, `grd_err`: `grdRun` and the contract's Model
  * `bits_eq`: the code's bit count is `Model.busGrindingBitsRust d`
  * `bits_grind`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Common
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ## The Model -/

/-- A `require` that fails, or passes to a `g` that fails, fails whatever follows. -/
theorem run_none {α : Type} {P : Prop} [Decidable P] {g : Model.TM Unit} {k : Unit → Model.TM α} {t : Model.TState}
    (h : (Model.TM.require P >>= fun _ => g).run t = none) :
    (Model.TM.require P >>= fun _ => g >>= k).run t = none := by
  have e : (Model.TM.require P).run t = if P then some ((), t) else none := rfl
  by_cases hp : P
  · rw [StateT.run_bind, e, ite_eq_left hp] at h ⊢
    change StateT.run g t = none at h
    change StateT.run (g >>= k) t = none
    rw [StateT.run_bind, h]; rfl
  · rw [StateT.run_bind, e, ite_eq_right hp]; rfl

/-- **`grdRun` after the grind's `Ok`.** -/
theorem grd_some {tg : Model.TState} (hd : busDepth l < 64)
    (h : (Model.TM.grindCheck (Model.busGrindingBitsRust (busDepth l))).run t = some ((), tg)) :
    (grdRun l).run t = some ((), tg) := by
  have e : (Model.TM.require (busDepth l < 64)).run t = some ((), t) := by
    simp [StateT.run, Model.TM.require, hd]
  unfold grdRun
  rw [StateT.run_bind, e]
  exact h

/-- **The contract's Model after the grind's `Err`**: `none`, and no panic. -/
theorem grd_err (hd : busDepth l < 64)
    (h : (Model.TM.grindCheck (Model.busGrindingBitsRust (busDepth l))).run t = none)
    (hf : ¬ grindFail (Model.busGrindingBitsRust (busDepth l)) t) :
    (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t := by
  unfold busDepth at hd h hf
  have e : (Model.TM.require ((Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth < 64)).run t =
      some ((), t) := by
    simp [StateT.run, Model.TM.require, hd]
  refine ⟨run_none (by rw [StateT.run_bind, e]; exact h), fun ⟨_, hF⟩ => ?_⟩
  rcases hF with hF | ⟨a, t', ha, -⟩
  · exact hf hF
  · exact absurd ha (by rw [h]; simp)

/-! ## The cut -/

/-- **`Bits`, label 98**: the push depth `d` checked (`0 < d < 64`) and saved at `sp + 0x158`, in `x12`; `x10` all
ones, `x14` all ones shifted left by `d`, `x15` `d - 64`; the layouts owning `bL`, the transcript at `t`. -/
structure Bits (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (τ0 : Nat)
    (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL : List Hole) :
    Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  alloc : regs .x26 = allocW env
  words : LayoutRegs l R0 m0 regs
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  pos : 0 < busDepth l
  lt : busDepth l < 64
  d12 : regs .x12 = BitVec.ofNat 64 (busDepth l)
  d10 : regs .x10 = 18446744073709551615#64
  d14 : regs .x14 = 18446744073709551615#64 <<< busDepth l
  d15 : regs .x15 = BitVec.ofNat 64 (busDepth l) + 18446744073709551552#64
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m bL (layoutsP l)
  transcript : TranscriptAtH env m (R0 .x12) t bs

/-- **`BitsCall`, label 181**: `Bits` with the bit count `bus_grinding_bits(d)` in `x11`. -/
structure BitsCall (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (τ0 : Nat)
    (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bL : List Hole) : Prop where
  fr : Fr env live0 R0 m0 regs m
  ta : regs .x9 = R0 .x12
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  lm : regs .x23 = BitVec.ofNat 64 l.logMemory
  lb : regs .x8 = BitVec.ofNat 64 l.logBytecode
  alloc : regs .x26 = allocW env
  words : LayoutRegs l R0 m0 regs
  depth : m.getMem (spOf R0 + 0x158#64) = BitVec.ofNat 64 (busDepth l)
  lt : busDepth l < 64
  bits : regs .x11 = BitVec.ofNat 64 (Model.busGrindingBitsRust (busDepth l))
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m bL (layoutsP l)
  transcript : TranscriptAtH env m (R0 .x12) t bs

/-! ## Part B3 -/

set_option maxHeartbeats 400000 in
/-- **Labels 98 to 180**: the bit count. -/
theorem bits_val (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL : List Hole}
    (h : Bits env l t bs live0 τ0 R0 m0 live regs m bL)
    (hk : ∀ regs', BitsCall env l t bs live0 τ0 R0 m0 live regs' m bL → Run p i Q ret top rest m0 362 regs' m) :
    Run p i Q ret top rest m0 196 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hR : regs .x12 = BitVec.ofNat 64 (busDepth l) ∧ regs .x10 = 18446744073709551615#64 ∧
      regs .x14 = 18446744073709551615#64 <<< busDepth l ∧
      regs .x15 = BitVec.ofNat 64 (busDepth l) + 18446744073709551552#64 :=
    ⟨h.d12, h.d10, h.d14, h.d15⟩
  have hpos := h.pos
  have hlt := h.lt
  generalize hd : busDepth l = d at hR hpos hlt
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [362] with [hL]
  -- `x16`, the high word of `2^d - 1`, is zero
  · exfalso
    clear hR_1 hR_2 hR_3 hR_4 hd
    revert hc
    revert hpos
    revert hlt
    revert d
    decide +kernel
  · refine hk _ ⟨{ h.fr with sp := (Tactic.rf_get_x2 ..).trans h.fr.sp }, (Tactic.rf_get_x9 ..).trans h.ta,
      (Tactic.rf_get_x25 ..).trans h.res, (Tactic.rf_get_x27 ..).trans h.la, (Tactic.rf_get_x23 ..).trans h.lm,
      (Tactic.rf_get_x8 ..).trans h.lb, (Tactic.rf_get_x26 ..).trans h.alloc,
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩,
      h.depth, h.lt, ?_, h.layouts, h.heap, h.transcript⟩ hcd
    rw [Tactic.rf_get_x11, hd]
    clear hR_1 hR_2 hR_3 hR_4 hd hc
    revert hpos
    revert hlt
    revert d
    decide +kernel

set_option maxHeartbeats 400000 in
/-- **Labels 181 to 185**: `grind_check`, `Ok` to `Grd`, `Err` to `ErrOut` (given the proof's reference kept). -/
theorem grind_call (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nG : Nat}
    (hG : GrindCheckC env p L.grindCheck.idx nG) (hnG : 0x5d0 + nG ≤ need) {bL : List Hole}
    (h : BitsCall env l t bs live0 τ0 R0 m0 live regs m bL)
    (hk71 : ∀ regs' m' tg, Grd env l t bs live0 R0 m0 τ0 live regs' m' bL tg → Run p i Q ret top rest m0 142 regs' m')
    (hk186 : ∀ regs' m', (proofAddr m' (R0 .x12) = proofAddr m0 (R0 .x12) →
      ErrOut env l t live0 R0 m0 τ0 live regs' m' bc bL) → Run p i Q ret top rest m0 372 regs' m') :
    Run p i Q ret top rest m0 362 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hstk := V.stk
  have hs := V.sp_toNat
  have hlim := V.lim
  have hpre := V.pre.2.1.2.1
  have htp : TranscPre env (top + 18446744073709550128#64) (R0 .x12) t bs m :=
    ⟨h.transcript, hpre.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega),
      by rw [h.fr.proof]; exact hpre.2.2.1.of_sp_le (by rw [V.x2, ← V.sp_eq]; omega), hpre.2.2.2⟩
  have hbn : Model.busGrindingBitsRust (busDepth l) < 64 := by
    have := h.lt
    generalize busDepth l = d at this ⊢
    revert d
    decide +kernel
  have hbt : (BitVec.ofNat 64 (Model.busGrindingBitsRust (busDepth l))).toNat =
      Model.busGrindingBitsRust (busDepth l) := by
    rw [BitVec.toNat_ofNat]; omega
  have hb32 : (BitVec.ofNat 64 (Model.busGrindingBitsRust (busDepth l))).toNat < 2 ^ 32 := by omega
  have hsp : (top + 18446744073709550128#64).toNat ≤ (spOf R0).toNat := by rw [V.sp_eq]
  have e158 : (spOf R0 + 0x158#64).toNat = (spOf R0).toNat + 0x158 := toNat_add_ofNat (by have := V.win.top_le; omega)
  have hlv : layoutsP l ≤ vbbP l bc := by have := vbbPSplit l bc; dsimp only [gkrTop] at this; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 ∧
      regs .x11 = BitVec.ofNat 64 (Model.busGrindingBitsRust (busDepth l)) :=
    ⟨h.fr.sp.trans V.sp_eq, h.ta, h.bits⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [142, 372] with [hL, hnG] using [hG t bs]
  all_goals subst hP
  · exact V.static h.fr.frame
  · exact htp.1
  · exact htp.2.2.1
  · exact htp.2.2.2
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.al; omega
  · exact (V.win.after hcd).callee (by rw [toNat_neg (k := 1488) rfl (by omega)]; omega)
  · intro fr st r' m' ⟨h2, hf⟩ hacc
    exact V.hstop fr st r' m' ⟨h2, .inr ⟨h.lt, .inl (hbt ▸ hf)⟩⟩ hacc
  all_goals
    have hf : FrameW (Vx.TrW env R0 (top + 18446744073709550128#64)) m m1 := hret1_14
    rcases hgg : StateT.run (Model.TM.grindCheck (BitVec.ofNat 64 (Model.busGrindingBitsRust (busDepth l))).toNat) t
      with _ | ⟨⟨⟩, tg⟩ <;> rw [hgg] at hret1_16
  -- `Ok`: to `Grd`
  · exact absurd hc (GrindCheckC.err_ne_ok hret1_16.1)
  · obtain ⟨-, hT1, hq1⟩ := hret1_16
    refine hk71 _ _ tg ⟨V.fr_call h.fr hf hsp ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) hq1,
      Tactic.rf_get_x9 .., (Tactic.rf_get_x25 ..).trans h.res, (Tactic.rf_get_x27 ..).trans h.la,
      (Tactic.rf_get_x23 ..).trans h.lm, (Tactic.rf_get_x8 ..).trans h.lb, (Tactic.rf_get_x26 ..).trans h.alloc,
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩,
      by rw [V.call_frame hf hsp (by omega) (by omega)]; exact h.depth,
      V.layouts_call h.heap h.layouts hf hsp, V.heap_call h.heap hf, hT1, grd_some h.lt (hbt ▸ hgg)⟩
      (hret1_17.trans hcd)
  -- `Err`: to `ErrOut`
  · have hh := V.heap_call h.heap hf
    obtain ⟨τ, hτa, hτ⟩ := hh.budget
    refine hk186 _ _ (fun hpa => ⟨⟨V.fr_call h.fr hf hsp ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (hpa.trans h.fr.proof.symm), grd_err h.lt (hbt ▸ hgg) (hbt ▸ hret1_16.2), (Tactic.rf_get_x26 ..).trans h.alloc,
      V.layouts_call h.heap h.layouts hf hsp⟩, (Tactic.rf_get_x25 ..).trans h.res, Tactic.rf_get_x11 ..,
      GrindCheckC.err_lt hret1_16.1, ⟨hh.perm, hh.allocator, ⟨τ, hτa, by omega⟩⟩⟩) (hret1_17.trans hcd)
  · exact absurd hret1_16.1 hc

/-- **Part B3** (labels 98 to 185): `bits_val`, then `grind_call`. -/
theorem bits_grind (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nG : Nat}
    (hG : GrindCheckC env p L.grindCheck.idx nG) (hnG : 0x5d0 + nG ≤ need) {bL : List Hole}
    (h : Bits env l t bs live0 τ0 R0 m0 live regs m bL)
    (hk71 : ∀ regs' m' tg, Grd env l t bs live0 R0 m0 τ0 live regs' m' bL tg → Run p i Q ret top rest m0 142 regs' m')
    (hk186 : ∀ regs' m', (proofAddr m' (R0 .x12) = proofAddr m0 (R0 .x12) →
      ErrOut env l t live0 R0 m0 τ0 live regs' m' bc bL) → Run p i Q ret top rest m0 372 regs' m') :
    Run p i Q ret top rest m0 196 regs m :=
  bits_val V h fun _ h' => grind_call V hG hnG h' hk71 hk186

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.bits_grind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.bits_grind
