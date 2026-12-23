module

public import NativeRustcVmArm.Field.LinSound
public import NativeRustcVmArm.Field.EWSquare

/-!
# Xor-linear forms with the sign mask (AArch64)

`Scaled::fill` multiplies by `x` (`times_x`) as `(27 & (a asr 63)) ^ (a << 1)`; its values are
xor-linear in its argument's three limbs. `linS` is `Lin.lin` without products, with the arithmetic
shift by 63 (every bit the sign bit, `sarF`); `linS_sound`: its form is the value's (`Lin.Sound`
over no products). `timesXF`: the form of `times_x` (`sound_timesX`).
-/

namespace NativeRustcVmArm.Field.LinS

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Field.Lin

@[expose] public section

/-- Every bit the sign bit's. -/
def sarF (f : Form) : Form := List.replicate 64 (f.getD 63 0)

/-- The form of a symbolic value, `fuel` bounding its depth. -/
def linS : Nat → Sym → Option Form
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | .lit n => some (litF n)
    | .reg r => some (atomF (r.idx + 1))
    | .bin .and .W64 a (.lit n) => (linS fuel a).map (andCF n)
    | .bin .and .W64 (.lit n) a => (linS fuel a).map (andCF n)
    | .bin .eor .W64 a b =>
      match linS fuel a, linS fuel b with
      | some fa, some fb => some (xorF fa fb)
      | _, _ => none
    | .un (.shift .LSL k) .W64 a => if k ≤ 64 then (linS fuel a).map (shlF k) else none
    | .un (.shift .ASR 63) .W64 a => (linS fuel a).map sarF
    | .un (.ubfm immr imms) .W64 a =>
      if imms + 1 = immr ∧ immr < 64 then (linS fuel a).map (shlF (64 - immr)) else none
    | _ => none

/-- `times_x`'s form. -/
def timesXF (f : Form) : Form := xorF (shlF 1 f) (andCF 27 (sarF f))

/-- `s` has the form `f`. -/
def checkF (fuel : Nat) (s : Sym) (f : Form) : Bool := linS fuel s == some f

end

public section

theorem length_sarF (f : Form) : (sarF f).length = 64 := List.length_replicate

theorem getD_sarF (f : Form) {i : Nat} (hi : i < 64) : (sarF f).getD i 0 = f.getD 63 0 := by
  rw [sarF, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi, Option.getD_some]

variable [Labels] {env : Env}

theorem sound_sar {x : BitVec 64} {f : Form} (hx : Sound env [] x f) :
    Sound env [] (if x.msb then BitVec.allOnes 64 else 0) (sarF f) :=
  ⟨length_sarF f, fun i hi ↦ by
    rw [getD_sarF f hi, ← hx.bit (by native_decide)]
    have hm : x.msb = x.getLsbD 63 := BitVec.msb_eq_getLsbD_last x
    by_cases h : x.msb
    · rw [ite_eq_left h, BitVec.getLsbD_allOnes, ← hm, h]; simp [hi]
    · rw [ite_eq_right h, ← hm]; simpa using h⟩

/-- **`linS` is sound.** -/
theorem linS_sound (env : Env) :
    ∀ (fuel : Nat) (s : Sym) (f : Form), linS fuel s = some f → Sound env [] (s.eval env) f := by
  intro fuel
  induction fuel with
  | zero => intro s f h; simp [linS] at h
  | succ fuel ih =>
    intro s f h
    simp only [linS] at h
    split at h
    · cases h; exact sound_lit _
    · rename_i r
      cases h
      show Sound env [] (env.regs r) _
      rw [← keyVal_reg (tbl := []) r]
      exact sound_atom _
    · rename_i a n
      obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [eval_and]; exact (ih a fa ha).and n
    · rename_i n a _
      obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [eval_and']; exact (ih a fa ha).and n
    · rename_i a b
      split at h
      · rename_i fa fb ha hb
        cases h
        show Sound env [] (BinOp.apply .eor .W64 (a.eval env) (b.eval env)) _
        rw [eor_apply]
        exact (ih a fa ha).xor (ih b fb hb)
      · cases h
    · rename_i k a
      split at h
      · rename_i hk
        obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        show Sound env [] (UnOp.apply (.shift .LSL k) .W64 (a.eval env)) _
        rw [lsl_apply]; exact (ih a fa ha).shl hk
      · cases h
    · rename_i a
      obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      show Sound env [] (UnOp.apply (.shift .ASR 63) .W64 (a.eval env)) _
      rw [EWSquare.asr63_apply]
      exact sound_sar (ih a fa ha)
    · rename_i immr imms a
      split at h
      · rename_i hc
        obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        show Sound env [] (UnOp.apply (.ubfm immr imms) .W64 (a.eval env)) _
        rw [ubfm_lsl _ hc.1 hc.2]; exact (ih a fa ha).shl (by omega)
      · cases h
    · cases h

/-- A value `checkF` accepts has the form. -/
theorem sound_of_checkF {fuel : Nat} {s : Sym} {f : Form} (h : checkF fuel s f = true) :
    Sound env [] (s.eval env) f :=
  linS_sound env fuel s f (by simpa [checkF] using h)

/-- **`times_x`'s form.** -/
theorem sound_timesX {x : BitVec 64} {f : Form} (hx : Sound env [] x f) :
    Sound env [] (NativeRustcVm.Field.timesX x) (timesXF f) := by
  have hs : (0#64 - (x >>> 63)) = if x.msb then BitVec.allOnes 64 else 0 := by
    rw [EWSquare.shr63]
    cases x.msb <;> rfl
  rw [NativeRustcVm.Field.timesX, hs]
  exact (hx.shl (by native_decide)).xor ((sound_sar hx).and 27)

end

end NativeRustcVmArm.Field.LinS
