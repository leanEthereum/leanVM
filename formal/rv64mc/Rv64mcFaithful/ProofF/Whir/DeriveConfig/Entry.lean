/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Entry

  `derive_config`'s prologue and window test (labels 0 to 25): the thirteen saves, then `log_inv_rate - 1 ≤ 3`,
  `16 ≤ log_n` and `log_n - 16 ≤ 14`; outside the window `Err(WhirShape)` into the slot (labels 22 to 25) and the
  epilogue (`fin`), which is the Model's `none` (`queries_none`); inside it, label 41 (`S41`).

  ## Main definitions

  * `S41`

  ## Main results

  * `kp_pro`, `entry`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Fin
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (allocAt_above getMem_setMem_lt)

/-- **Label 41** (program counter 82): inside the window, rate `b + 1` and size `a + 16`; the frame's `sp`, the
arguments in `a0` to `a2`, `log_n - 16` in `a3`, the saves, the heap as at the entry. -/
def S41 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (b a : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    R .x13 = regs .x11 + 0xfffffffffffffff0#64 ∧ b < 4 ∧ a < 15 ∧ (regs .x12).toNat = b + 1 ∧
    (regs .x11).toNat = a + 16 ∧ Kp env live top ret regs m M ∧ HeapPre env.alloc live [] τ M

/-- The memory after the prologue's saves. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
    (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)

/-- **The prologue keeps everything below the stack top's frame**, and the code. -/
theorem pro_below {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hstk : env.stackLimit.toNat + 208 ≤ top.toNat) :
    ∀ a : Word, a.toNat < env.stackLimit.toNat → (pro m top ret regs).getMem a = m.getMem a := fun a ha => by
  unfold pro
  simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [getMem_setMem_lt]

/-- **What the prologue's memory keeps**: the saves, the frame, the static data, the code, the heap. -/
theorem kp_pro {env : EnvH} {live : List Hole} {τ : Nat} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hstk : env.stackLimit.toNat + 208 ≤ top.toNat) (hsp : regs .x2 = top) (hw : WindowsH env top m)
    (hst : env.Static m) (hH : HeapPre env.alloc live [] τ m) :
    Kp env live top ret regs m (pro m top ret regs) ∧ HeapPre env.alloc live [] τ (pro m top ret regs) := by
  have hlay := env.layout
  have ht := hw.top_le
  have hbelow := pro_below (ret := ret) (regs := regs) (m := m) hstk
  obtain ⟨g, hA, ho, hτ⟩ := hH
  refine ⟨⟨?_, fun a ha => ?_, env.static_frame m _ (fun a _ h2 => hbelow a (by omega)) hst,
    by simp only [pro, MachineState.code_setMem]⟩, g, allocAt_above hA hbelow, ho, hτ⟩
  · unfold Sv pro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := (apply Tactic.ne_of_toNat; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
  · have hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h => ha (HeapW.stack h.1 (hsp ▸ h.2))
    unfold pro
    simp (disch := (apply Tactic.ne_of_toNat; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
      [MachineState.getMem_setMem_ne]

/-- A word plus a constant, as numbers. -/
theorem toNat_addK {x c : Word} {k : Nat} (hc : c.toNat = k) : (x + c).toNat = (x.toNat + k) % 2 ^ 64 := by
  rw [BitVec.toNat_add, hc]

/-- **`Err` into the slot** outside the window: the epilogue's entry, the Model's `none`. -/
theorem err_fin {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m)
    (hq : Model.whirQueriesRust (regs .x11).toNat (regs .x12).toNat = none) {R : Reg → Word}
    (h2 : R .x2 = top + 0xffffffffffffff30#64) :
    FinS env live τ top ret regs m R
      (((pro m top ret regs).setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) 16#64) := by
  have hw := E.win
  have hstk := E.stk
  have hsl := hw.stackLimit_ge
  obtain ⟨-, -, hs1, hs2⟩ := E.pre
  rw [E.sp] at hs1
  simp only [GenF.Layouts.ResultWhirConfig.byteSize] at hs2
  obtain ⟨hK, g, hA, -, hτ⟩ := kp_pro (ret := ret) (by omega) E.sp hw E.st E.heap
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have hd : Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat = none := by
    unfold Model.deriveConfigRust; rw [hq]; rfl
  refine ⟨h2, (hK.store (W0.slot le_rfl (by omega)) (by omega) (by omega) (.inr hs1)).store
    (W0.slot (by omega) (by omega)) (by omega) (by omega) (.inr (by omega)), g, live,
    allocAt_store (allocAt_store hA (by omega)) (by omega), PostRel.refl _ _ _ _, ?_⟩
  simp only [ConfigPost, hd, and_true]
  refine ⟨?_, ?_⟩
  · rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.tagOffset = regs .x10 from BitVec.add_zero _,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [ErrWordOk, GenF.Layouts.ResultWhirConfig.Err.f0, MachineState.getMem_setMem_eq]
    decide

set_option rv_sym.heap true in
/-- **The prologue and the window test**: outside the window `Err` and the epilogue, inside it label 41. -/
theorem entry {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m)
    (hk : ∀ b a R M, S41 env live τ top ret regs m b a R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  have hK := kp_pro (ret := ret) (by omega) E.sp hw E.st E.heap
  have hR := And.intro E.sp E.ra
  rv_introT hR
  rv_symTH hp stop [52, 82] with [hL]
  · refine fin E _ _ (err_fin E (queries_none fun h => ?_) rfl)
    have := BitVec.lt_def.1 hc
    rw [toNat_addK (k := 18446744073709551615) rfl] at this
    simp only [show (3#64 : Word).toNat = 3 from rfl] at this
    omega
  · refine fin E _ _ (err_fin E (queries_none fun h => ?_) rfl)
    have := BitVec.lt_def.1 hc
    simp only [show (16#64 : Word).toNat = 16 from rfl] at this
    omega
  · have h1 := BitVec.le_def.1 hc_1
    have h2 := BitVec.le_def.1 hc_2
    have h3 := BitVec.le_def.1 hc
    rw [toNat_addK (k := 18446744073709551615) rfl] at h1
    rw [toNat_addK (k := 18446744073709551600) rfl] at h3
    simp only [show (3#64 : Word).toNat = 3 from rfl, show (16#64 : Word).toNat = 16 from rfl,
      show (14#64 : Word).toNat = 14 from rfl] at h1 h2 h3
    have hx11 := (regs .x11).isLt
    have hx12 := (regs .x12).isLt
    exact hk ((regs .x12).toNat - 1) ((regs .x11).toNat - 16) _ _ ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      by omega, by omega, hK.1, hK.2⟩
  · refine fin E _ _ (err_fin E (queries_none fun h => ?_) rfl)
    have h1 := BitVec.lt_def.1 hc
    rw [toNat_addK (k := 18446744073709551600) rfl] at h1
    simp only [show (14#64 : Word).toNat = 14 from rfl] at h1
    have h2 := BitVec.le_def.1 hc_2
    simp only [show (16#64 : Word).toNat = 16 from rfl] at h2
    omega

end Rv64mc.ProofF.Whir.DeriveConfig
