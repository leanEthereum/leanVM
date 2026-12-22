module

public import NativeRustcVmX64.Field.LinSound
public import NativeRustcVm.Field.Rust
import NativeRustcVmX64.Field.EWSquare

/-!
# Xor-linear forms with the sign mask (x86-64)

`Scaled::fill` multiplies by `x` (`times_x`) as `(a + a) ^ (a >>ₛ 63 & 27)`, rustc taking the sign
of `a + a` for that of `times_x a` where the two agree; its values are xor-linear in its argument's
two limbs. `linS` is `Lin.lin` without products, with the arithmetic shift by 63 (every bit the sign
bit, `sarF`) and the 32-bit mask by a literal below `2 ^ 32`; `linS_sound`: its form is the value's
(`Lin.Sound` over no products). `timesXF`: the form of `times_x` (`sound_timesX`).
-/

namespace NativeRustcVmX64.Field.LinS

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field.Lin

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
    | .bin .xor .W64 a b =>
      match linS fuel a, linS fuel b with
      | some fa, some fb => some (xorF fa fb)
      | _, _ => none
    | .bin .add .W64 a b =>
      match linS fuel a, linS fuel b with
      | some fa, some fb =>
        if orOk fa fb then some (xorF fa fb) else if fa == fb then some (shlF 1 fa) else none
      | _, _ => none
    | .bin .mul .W64 a (.lit n) =>
      if 2 ^ n.log2 = n ∧ n.log2 < 64 then (linS fuel a).map (shlF n.log2) else none
    | .bin .and .W64 a (.lit n) => (linS fuel a).map (andCF n)
    | .bin .and .W32 a (.lit n) => if n < 2 ^ 32 then (linS fuel a).map (andCF n) else none
    | .bin .sar .W64 a (.lit 63) => (linS fuel a).map sarF
    | _ => none

/-- `times_x`'s form. -/
def timesXF (f : Form) : Form := xorF (shlF 1 f) (andCF 27 (sarF f))

/-- `s` has the form `f`. -/
def checkF (fuel : Nat) (s : Sym) (f : Form) : Bool := linS fuel s == some f

end

public section

variable [Labels] {env : Env}

omit [Labels] in
theorem length_sarF (f : Form) : (sarF f).length = 64 := List.length_replicate

omit [Labels] in
theorem getD_sarF (f : Form) {i : Nat} (hi : i < 64) : (sarF f).getD i 0 = f.getD 63 0 := by
  rw [sarF, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi, Option.getD_some]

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
    · rename_i a b
      split at h
      · rename_i fa fb ha hb
        cases h
        show Sound env [] (BinOp.apply .xor .W64 (a.eval env) (b.eval env)) _
        rw [xor_apply]
        exact (ih a fa ha).xor (ih b fb hb)
      · cases h
    · rename_i a b
      split at h
      · rename_i fa fb ha hb
        show Sound env [] (BinOp.apply .add .W64 (a.eval env) (b.eval env)) _
        rw [add_apply]
        split at h
        · rename_i hok
          cases h
          exact (ih a fa ha).add (ih b fb hb) hok
        · split at h
          · rename_i heq
            cases h
            have hsa := ih a fa ha
            have hsb := ih b fb hb
            rw [beq_iff_eq] at heq
            subst heq
            rw [← hsa.eq hsb, add_self]
            exact hsa.shl (by native_decide)
          · cases h
      · cases h
    · rename_i a n
      split at h
      · rename_i hc
        obtain ⟨hpow, h64⟩ := hc
        obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        show Sound env [] (BinOp.apply .mul .W64 (a.eval env) ((Sym.lit n).eval env)) _
        rw [mul_apply, two_pow_log2 hpow env, mul_two_pow _ _]
        exact (ih a fa ha).shl (by omega)
      · cases h
    · rename_i a n
      obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      show Sound env [] (BinOp.apply .and .W64 (a.eval env) (BitVec.ofNat 64 n)) _
      rw [and_apply]; exact (ih a fa ha).and n
    · rename_i a n
      split at h
      · rename_i hn
        obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        show Sound env [] (BinOp.apply .and .W32 (a.eval env) (BitVec.ofNat 64 n)) _
        rw [and32_apply _ hn]; exact (ih a fa ha).and n
      · cases h
    · rename_i a
      obtain ⟨fa, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      show Sound env [] (BinOp.apply .sar .W64 (a.eval env) (BitVec.ofNat 64 63)) _
      have hs (x : BitVec 64) :
          BinOp.apply .sar .W64 x (BitVec.ofNat 64 63) =
            if x.msb then BitVec.allOnes 64 else 0 := by
        change x.sshiftRight 63 = if x.msb then BitVec.allOnes 64 else 0
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hbit : (if 63 + i < 64 then x.getLsbD (63 + i) else x.msb) = x.msb := by
          split
          · rw [show 63 + i = 63 by omega]
            exact (BitVec.msb_eq_getLsbD_last x).symm
          · rfl
        rw [BitVec.getLsbD_sshiftRight, hbit, decide_eq_false (by omega : ¬64 ≤ i)]
        cases x.msb
        · simp
        · change true = (BitVec.allOnes 64).getLsbD i
          rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
      rw [hs]
      exact sound_sar (ih a fa ha)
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

end NativeRustcVmX64.Field.LinS
