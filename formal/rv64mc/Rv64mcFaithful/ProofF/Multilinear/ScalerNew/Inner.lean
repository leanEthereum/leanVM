/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Inner

  **The inner loop** (labels 227 to 239): entry `32 + low` of a table is entry `low` plus the table's power
  `x^5 p` (`tabVal_hi`), stored at `a4 + (low << 4 | 0x200)`. One pass goes back to label 227 (`I227` at
  `low + 1`) or, after entry 63, out to label 240 (`I240`).

  ## Main results

  * `off_toNat`, `post227`, `step227`, `loop227`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eZero eAdd timesX ltimesX)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- The store's offset, `low << 4 | 0x200`, is `512 + 16 low`. -/
theorem off_toNat {low : Nat} (hl : low < 32) : (BitVec.ofNat 64 low <<< 4 ||| 512#64).toNat = 512 + 16 * low := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have := Nat.two_pow_add_eq_or_of_lt (i := 9) (b := low * 2 ^ 4) (by omega) 1
  simp only [Nat.mul_one] at this
  rw [Nat.or_comm, show (512#64).toNat = 2 ^ 9 from rfl, ← this]; omega

/-- **One pass's two stores**: entry `64 q + 32 + low` written, `St` and the limb's locals kept. -/
theorem post227 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j low : Nat}
    {R : Reg → Word} {M : MachineState} (hI : I227 env top live τ regs m0 P r t j low R M) (h2 : regs .x2 = top)
    {w w8 : Word} (hw : w.toNat = (R .x14).toNat + 512 + 16 * low)
    (hw8 : w8.toNat = (R .x14).toNat + 512 + 16 * low + 8) :
    let M' := (M.setMem w (M.getMem (R .x13 + 0xfffffffffffffff8#64) ^^^ (pw r t (6 * j + 5)).1)).setMem w8
      (M.getMem (R .x13) ^^^ (pw r t (6 * j + 5)).2)
    (∀ R' : Reg → Word, R' .x2 = top + 0xffffffffffffff30#64 → St env top live τ regs m0 P R' M') ∧
      (M'.getMem (top + 0xffffffffffffff70#64)).toNat = P + 11264 * (t + 1) ∧
      M'.getMem (top + 0xffffffffffffff68#64) = (pw r t 0).2 ∧
      M'.getMem (top + 0xffffffffffffff60#64) = (pw r t 0).1 ∧
      (M'.getMem (top + 0xffffffffffffff58#64)).toNat = P + 8 + 11264 * t ∧
      M'.getMem (top + 0xffffffffffffff50#64) = BitVec.ofNat 64 (11264 * (t + 1)) ∧
      TabAt M' P r (64 * (11 * t + j) + 32 + low + 1) := by
  intro M'
  obtain ⟨ht, hj, hl, hB, hS, h14, h15, h13, -, -, -, -, -, -, l40, l38, l30, l28, l20, hT⟩ := hI
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hF : FrameW (fun a => a = w ∨ a = w8) M M' :=
    ((FrameW.refl _ M).setMem (Or.inl rfl)).setMem (Or.inr rfl)
  have kp : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 208 →
      M'.getMem (top + c) = M.getMem (top + c) := fun c k hc hk => hF _ fun hx => by
    have ec := toNat_neg (t := top) hc (by omega)
    rcases hx with hx | hx <;> (have := congrArg BitVec.toNat hx; omega)
  have hK : 64 * (11 * t + j) + 32 + low < 1408 := by omega
  have e13 : (R .x13 + 0xfffffffffffffff8#64).toNat = (R .x13).toNat - 8 := toNat_neg rfl (by omega)
  obtain ⟨v0, v1⟩ := hT.read (i := 64 * (11 * t + j) + low) (by omega) (by omega)
    (w := R .x13 + 0xfffffffffffffff8#64)
    (w8 := R .x13) (by omega) (by omega)
  have hval := tabVal_hi r (q := 11 * t + j) (k := 5) (low := low) (by omega) (by omega)
  rw [show (11 * t + j) / 11 = t by omega, show (11 * t + j) % 11 = j by omega] at hval
  refine ⟨fun R' r2 => hS.keep hB F.win (by omega) h2 hF (fun a hx => Or.inr ?_) (by simp [M']) ?_ r2
    (by rw [kp _ 208 rfl (by omega)]; exact hS.2.2.1) (by rw [kp _ 184 rfl (by omega)]; exact hS.2.2.2.1)
    (by rw [kp _ 192 rfl (by omega)]; exact hS.2.2.2.2.1) (by rw [kp _ 200 rfl (by omega)]; exact hS.2.2.2.2.2.1),
    by rw [kp _ 144 rfl (by omega)]; exact l40, by rw [kp _ 152 rfl (by omega)]; exact l38,
    by rw [kp _ 160 rfl (by omega)]; exact l30, by rw [kp _ 168 rfl (by omega)]; exact l28,
    by rw [kp _ 176 rfl (by omega)]; exact l20, ?_⟩
  · rcases hx with rfl | rfl <;> omega
  · exact EnvH.static_setMem (EnvH.static_setMem hS.2.2.2.2.2.2.2.1 (.inl (by have := env.layout; omega)))
      (.inl (by have := env.layout; omega))
  · refine hT.store (w := w) (w8 := w8) (by omega) (by omega) ?_ ?_
    · rw [v0, show 64 * (11 * t + j) + 32 + low = 64 * (11 * t + j) + (2 ^ 5 + low) by omega, hval]; rfl
    · rw [v1, show 64 * (11 * t + j) + 32 + low = 64 * (11 * t + j) + (2 ^ 5 + low) by omega, hval]; rfl

set_option rv_sym.heap true in
/-- **One pass of the inner loop** (label 227): back to its head, or out to label 240. -/
theorem step227 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j low : Nat}
    (h2r : regs .x2 = top)
    (ih : ∀ R' M', I227 env top live τ regs m0 P r t j (low + 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R', M'⟩)
    (hx : ∀ R' M', I240 env top live τ regs m0 P r t j R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 480, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I227 env top live τ regs m0 P r t j low R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  have hI' := hI
  obtain ⟨ht, hj, hl, hB, hS, h14, h15, h13, h17, h10, h11, h24, h22, h12, l40, l38, l30, l28, l20, -⟩ := hI'
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hSt : env.Static M := hS.2.2.2.2.2.2.2.1
  have hWM : WindowsH env top M := hW.after hS.2.2.2.2.2.2.2.2.1
  have hX := off_toNat hl
  have ew : (R .x14 + (BitVec.ofNat 64 low <<< 4 ||| 512#64)).toNat = (R .x14).toNat + 512 + 16 * low := by
    rw [BitVec.toNat_add, hX]; omega
  have ew8 : (R .x14 + (BitVec.ofNat 64 low <<< 4 ||| 512#64) + 8#64).toNat = (R .x14).toNat + 512 + 16 * low + 8 := by
    rw [BitVec.toNat_add, ew]; simp; omega
  have hP := post227 F hI h2r ew ew8
  have hR := And.intro hS.1 (And.intro h17 (And.intro h10 (And.intro h11 (And.intro h24 (And.intro h22 h12)))))
  rv_introT hR
  rv_symTH hp stop [480]
  · have hl1 : low + 1 < 32 := by
      by_contra hc'
      exact hc (by rw [show low = 31 by omega]; rfl)
    obtain ⟨hS', p40, p38, p30, p28, p20, hT'⟩ := hP
    refine ih _ _ ⟨ht, hj, hl1, hB, hS' _ rfl, h14, h15, ?_, ?_, rfl, rfl, rfl, rfl, rfl, p40, p38, p30, p28,
      p20, by rw [← Nat.add_assoc]; exact hT'⟩
    · rw [Tactic.rf_get_x13, BitVec.toNat_add, h13]; simp only [BitVec.toNat_ofNat]; omega
    · rw [Tactic.rf_get_x17]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · have hl1 : low = 31 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    subst hl1
    obtain ⟨hS', p40, p38, p30, p28, p20, hT'⟩ := hP
    exact hx _ _ ⟨ht, hj, hB, hS' _ rfl, h14, h15, rfl, rfl, rfl, rfl, rfl, p40, p38, p30, p28, p20, hT'⟩

/-- **The inner loop**: from label 227 with `k + 1` entries left, out to label 240. -/
theorem loop227 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    (h2r : regs .x2 = top)
    (hx : ∀ R' M', I240 env top live τ regs m0 P r t j R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 480, ret, top⟩ :: rest, R', M'⟩) :
    ∀ k low R M, low + k = 31 → I227 env top live τ regs m0 P r t j low R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 454, ret, top⟩ :: rest, R, M⟩
  | 0, _, R, M, _, hI => step227 F h2r (fun _ _ h => absurd h.2.2.1 (by omega)) hx R M hI
  | k + 1, low, R, M, hk, hI =>
    step227 F h2r (fun R' M' h => loop227 F h2r hx k (low + 1) R' M' (by omega) h) hx R M hI

end Rv64mc.ProofF.Multilinear.ScalerNew
