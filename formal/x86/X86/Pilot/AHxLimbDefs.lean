module

public import X86.Pilot.AHxLimbWalks
public import X86.Pilot.AHxInvDefs
public import X86.Pilot.PBitsDefs

/-!
# `cpu::execute::apply_hint`, arm 13 (`FieldLimbs`): the contract

`RHint::FieldLimbs { value, base, len }` (the `u32`s at `h + 4`, `h + 8`, `h + 12`): `assert!(1 <= len <= 2)`,
`limbs = word_at(m, fp, value)?.to_limbs()`, `base = run_at(fp, base, len)?` (`Fault::OutOfMemory` past `MAX_CELLS`),
then `m.put(base + j, F128::new(limbs[j], 0))?` for `j < len`. `word_at`'s cell and word are arm 14's (`AHxInv.c1`,
`AHxInv.vE`: `value` at `h + 4` there too). The `put`s run at RSP `R 208 m`, so the arm needs `N = cStk + 200` bytes of
stack (`MemAt N`). The precondition `BP`: the hint, `1 <= len <= 2`, the `Mem`, `word_at`'s cell (`AHxInv.CellE`),
the run of `put`s defined and succeeding. `Q`: a box holding `Fault::OutOfMemory` past `MAX_CELLS`, else `Ok` and the
model's `Mem` after the run (`PBits.putsF`); the callee-saved registers and DF kept.
-/

namespace X86.Pilot.AHxLimb

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Pilot.AHxInv X86.Pilot.PushKit X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN putsF putsF_le putsF_succ winN_call memEff_trans cstk8 effOf putOk)

@[expose] public section

def baseOf (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def lenW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 12) 4
def lenOf (m : MachineData) : Nat := (lenW m).toNat
/-- `run_at`'s end, `fp + base + len`. -/
def runE (m : MachineData) : Nat := fpOf m + (baseOf m).toNat + lenOf m
/-- The run's first cell, `fp + base`. -/
def cB (m : MachineData) : Nat := fpOf m + (baseOf m).toNat

/-- The stack the arm needs: its frame and `put`'s. -/
def N : Nat := cStk + 200

section
variable [XHostV]

/-- Limb `j` of the word, low first. -/
def limb (m : MachineData) (j : Nat) : BitVec 64 := if j = 0 then (vE m).1 else (vE m).2

/-- The `j`th `put`: cell `fp + base + j`, the limb as an `F128`. -/
def fL (m : MachineData) (j : Nat) : Nat × W2 := (cB m + j, (limb m j, 0#64))

/-- The model's run. -/
def R0 (m : MachineData) : Option MemW := putsF (fL m) (memOf m.dmem (MOf m)) (lenOf m)

variable [AllocModel]

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 16
  hNw : NoWrap (reg m .rdi) 16
  fh : Apart (R 208 m) 216 (reg m .rdi) 16
  hM : Apart (reg m .rdi) 16 (MOf m) 144
  len1 : 1 ≤ lenOf m
  len2 : lenOf m ≤ 2
  mem : MemAt N m (MOf m)
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  cell : c1 m < 2 ^ 28 → CellE m
  fit : c1 m < 2 ^ 28 → runE m ≤ 2 ^ 28 → (R0 m).isSome

/-- A fresh block of 56 bytes at `b` with tag `t`, in the registry; every byte outside it, the registry and the
arm's window as at the entry. -/
def BoxN (m d : MachineData) (b : BitVec 64) (t : Nat) : Prop :=
  b ≠ 0 ∧ b.toNat % 16 = 0 ∧ Fresh m.dmem d.dmem b 56 ∧ Adds m.dmem d.dmem b 56 ∧
    wordN d.dmem b 4 = BitVec.ofNat 64 t ∧
    SameOutside m.dmem d.dmem (fun q => InRange b 56 q ∨ InRange base size q ∨ WinN N m q)

/-- The postcondition: see the module doc. -/
def Q (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ c1 m → BoxN m m' (reg m' .rax) 6) ∧
    (c1 m < 2 ^ 28 → 2 ^ 28 < runE m → BoxN m m' (reg m' .rax) 6) ∧
    (c1 m < 2 ^ 28 → runE m ≤ 2 ^ 28 → ∀ mw, R0 m = some mw →
      reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (MOf m) (WinN N m) mw) ∧ Regs m m'

end

section
variable [AllocModel] {m : MachineData}

/-- `word_at`'s and the tail's facts: the `Mem` with `cStk - 8` bytes of stack. -/
theorem mem8 (h : MemAt N m (MOf m)) : MemAt (cStk - 8) m (MOf m) :=
  h.sub (d1 := m) h.refl (X := fun _ => False) rfl (BitVec.sub_zero _).symm (k := 0)
    (by unfold N; omega) (by decide)

/-- `Mem::put`'s window at the entry lies in the arm's. -/
theorem win_n (h : MemAt N m (MOf m)) {q : BitVec 64} (hq : Win m q) : WinN N m q :=
  h.winSub (d1 := m) (k := 0) (n' := cStk - 8) (BitVec.sub_zero _).symm (by unfold N; omega)
    (by rw [winN_call]; exact hq)

theorem BoxW.toN (hM : MemAt N m (MOf m)) {d : MachineData} {b : BitVec 64} {t : Nat} (hb : BoxW m d b t) :
    BoxN m d b t := by
  obtain ⟨h0, h16, hF, hA, h4, hfr⟩ := hb
  exact ⟨h0, h16, hF, hA, h4, hfr.mono fun q h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (win_n hM h))⟩

/-- The stack as numbers. -/
theorem geo (h : MemAt N m (MOf m)) :
    (W N m).toNat = (rspOf m).toNat - (stack + N) ∧ (R 208 m).toNat = (rspOf m).toNat - 208 ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 := by
  have hs := h.stk
  have hsp := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  have hc : N = 4296 := rfl
  exact ⟨h1, toNat_below (by omega_only [hsp, hc]), hsp, w⟩

/-- A frame byte is a window byte. -/
theorem fr_win (h : MemAt N m (MOf m)) {t : Nat} (ht : t < 216) : WinN N m (R 208 m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : N = 4296 := rfl
  have e : (R 208 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 208 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, hc]), g2]
  unfold WinN
  rw [X86.Sym.inRange_iff g4, e]
  omega_only [g1, g3, ht, hc]

/-- The frame, data memory at an effect from the entry. -/
theorem fr_map (h : MemAt N m (MOf m)) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem (MOf m))) :
    Mapped d (R 208 m) 216 ∧ NoWrap (R 208 m) 216 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : N = 4296 := rfl
  exact ⟨mapped_sub (h.winMap hk) h.stk.wNw (by rw [g1, g2]; omega_only [g3, hc])
    (by rw [g1, g2]; omega_only [g3, hc]), by unfold NoWrap; rw [g2]; omega_only [g3, g4, g1, hc]⟩

/-- `put`'s window, called at RSP `R 208 m`, misses the frame above its return slot. -/
theorem notWin (h : MemAt N m (MOf m)) {d1 : MachineData} (hr : rspOf d1 = R 208 m) {t : Nat} (h1 : 8 ≤ t)
    (h2 : t < 216) : ¬Win d1 (R 208 m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : cStk = 4096 := rfl
  have hN : N = 4296 := rfl
  have e1 : (W (cStk - 8) d1).toNat = (rspOf m).toNat - 208 - (stack + 4088) := by
    unfold W
    rw [hr, toNat_below (by rw [g2]; omega_only [g3, hc, hN]), g2, hc]
  have e2 : (R 208 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 208 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2, hN]), g2]
  unfold Win
  rw [X86.Sym.inRange_iff (by rw [e1]; omega_only [g1, g3, g4, hc, hN]), e1, e2]
  omega_only [g3, h1, hc, hN]

end

end

end X86.Pilot.AHxLimb
