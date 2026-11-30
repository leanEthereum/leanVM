module

public import X86.Pilot.AHxLimbPut

/-!
# `apply_hint`, arm 13: the leaves' conditions and the frame in the windows

`tag_eval`, `run_eval`, `oom_eval`, `cS_eval`: `w480`'s and `wB`'s terms and branch conditions as the contract's facts.
`frN`, `frW`: a frame byte is in the arm's window, below the pushes in `put`'s window at the entry.
-/

namespace X86.Pilot.AHxLimb

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.PushKit
open X86.Pilot.PBits (MemAt WinN putsF putsF_le putsF_succ winN_call memEff_trans cstk8 effOf putOk)

@[expose] public section

/-- `fp + base + len`, the walks' term. -/
def runS : Sym := .bin .add .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.un .trunc .W32 (.reg .r12)))

theorem tag_eval [Labels] {E : Env} {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2)
    (hw : word d a = BitVec.ofNat 64 v) (h : (Sym.load 0 72 4).eval E = wordN d a 4) :
    (SBool.cmp .eq .W32 (.load 0 72 4) (.lit 1)).eval E = decide (v = 1) := by
  show CmpOp.apply .eq .W32 ((Sym.load 0 72 4).eval E) (BitVec.ofNat 64 1) = _
  rw [h, GrowAmortized.wordN4 hm hv hw]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem run_eval [Labels] {E : Env} {m : MachineData} (hbx : E.regs .rbx = lenW m) (h15 : E.regs .r15 = baseOf m)
    (h12 : E.regs .r12 = BitVec.ofNat 64 (fpOf m)) (hl : lenOf m < 2 ^ 32) (hbs : (baseOf m).toNat < 2 ^ 32)
    (hf : fpOf m < 2 ^ 32) : runS.eval E = BitVec.ofNat 64 (runE m) := by
  show BinOp.apply .add .W64 (E.regs .rbx) (BinOp.apply .add .W64 (E.regs .r15) (UnOp.apply .trunc .W32
    (E.regs .r12))) = _
  rw [hbx, h15, h12, Store.trunc32]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold runE lenOf at *
  omega

theorem oom_eval [Labels] {E : Env} {c : Nat} (hc : c < 2 ^ 34) (h : runS.eval E = BitVec.ofNat 64 c) :
    (SBool.and (.not (.cmp .ult .W64 runS (.lit 268435456))) (.not (.cmp .eq .W64 runS (.lit 268435456)))).eval E =
      decide (2 ^ 28 < c) := by
  show (!(CmpOp.apply .ult .W64 (runS.eval E) (BitVec.ofNat 64 268435456)) &&
    !(CmpOp.apply .eq .W64 (runS.eval E) (BitVec.ofNat 64 268435456))) = _
  rw [h]
  have hc' : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, hc']
  by_cases h28 : 2 ^ 28 < c
  · rw [decide_eq_true h28]
    have e1 : decide (c < 268435456 % 2 ^ 64) = false := decide_eq_false (by omega)
    have e2 : (BitVec.ofNat 64 c == BitVec.ofNat 64 268435456) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, hc'] at this
      omega
    rw [e1, e2]; rfl
  · rw [decide_eq_false h28]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h28) with h1 | h1
    · rw [decide_eq_true (by omega : c < 268435456 % 2 ^ 64)]; rfl
    · subst h1
      decide

theorem cS_eval [Labels] {E : Env} {m : MachineData} (h12 : E.regs .r12 = BitVec.ofNat 64 (fpOf m))
    (h15 : E.regs .r15 = baseOf m) (hc : cB m < 2 ^ 32) : cS.eval E = BitVec.ofNat 64 (cB m) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W32 (E.regs .r12) (E.regs .r15)).toNat = _
  rw [add32_nat, h12, h15, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hf : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold cB at *
  omega

theorem add_lit_eval [Labels] {E : Env} {x : Sym} {c j : Nat} (h : x.eval E = BitVec.ofNat 64 c)
    (hc : c + j < 2 ^ 32) : (Sym.bin .add .W32 x (.lit j)).eval E = BitVec.ofNat 64 (c + j) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W32 (x.eval E) (BitVec.ofNat 64 j)).toNat = _
  rw [add32_nat, h, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable [AllocModel] {m : MachineData}

/-- A frame byte is a byte of the arm's window. -/
theorem frN (h : MemAt N m (MOf m)) {q : BitVec 64} (h1 : (R 208 m).toNat ≤ q.toNat)
    (h2 : q.toNat < (R 208 m).toNat + 216) : WinN N m q := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : N = 4296 := rfl
  unfold WinN
  rw [X86.Sym.inRange_iff g4]
  omega_only [g1, g2, g3, h1, h2, hc]

/-- A frame byte below the pushes is a byte of `put`'s window at the entry. -/
theorem frW (h : MemAt N m (MOf m)) {q : BitVec 64} (h1 : (R 208 m).toNat ≤ q.toNat)
    (h2 : q.toNat < (R 208 m).toNat + 216) : Win m q := by
  have hM := mem8 h
  obtain ⟨g1, g2, g3⟩ := geo8 hM
  obtain ⟨-, e2, e3, -⟩ := geo h
  have hc : N = 4296 := rfl
  have wn : NoWrap (W (cStk - 8) m) (stack + cStk) := by have h := hM.stk.wNw; rwa [cstk8] at h
  have hc' : cStk = 4096 := rfl
  unfold Win
  rw [X86.Sym.inRange_iff wn]
  omega_only [g1, g2, e2, e3, h1, h2, hc, hc']

end

end X86.Pilot.AHxLimb
