module

public import ProverAsm.Bus.X64.FoldWindow.J5

/-!
# `fold_scalar`'s window: a slot's head

`h7_step`: the slot of the rows `k ..`: its scalars `min 8 (4 (n - k))`, its address and the next
slot's, the stage zeroed; to the first half's head `h8` with no row staged.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (add64 sub64 ult64)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

public section

/-- The executor's `min x c`. -/
theorem minLit (x : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 c) = true then x else BitVec.ofNat 64 c).toNat = min x.toNat c := by
  have e : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [ult64]
  by_cases h : x.toNat < c
  · simp only [e, h, decide_true, ite_true]; omega
  · simp only [e, h, decide_false, Bool.false_eq_true, ite_false]; omega

/-- A word compared to a literal. -/
theorem beq_lit (x : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) : (x == BitVec.ofNat 64 c) = decide (x.toNat = c) := by
  by_cases h : x.toNat = c
  · simp only [h, decide_true, beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc])
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h; rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-- Three times `s`, eight bytes each: `24 s`. -/
theorem mul24 (s : BitVec 64) : (s + s * 2#64) * 8#64 = BitVec.ofNat 64 (24 * s.toNat) := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

@[expose] public section

/-- A half's head: some slot `k0`, `j` of its rows staged, the iterator's flag `fl`. -/
def Q8 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0 j, QH n id values r base m0 k0 j (flag (g 34)) g d

end

public section

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- **A slot's head**: its first half's head, no row staged. -/
theorem h7_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH h7 (fun g d => Bs S n m0 g d ∧ Q7 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH h8 (fun g d => Bs S n m0 g d ∧ Q8 n identity values r base m0 g d) g' st' ∧
      (g' 33).toNat + 4 ≤ (g 33).toNat) st := by
  obtain ⟨hB, hb1, kk, hk, h33, h32, hdone, hit⟩ := hA.p
  have hf := hA.fixed
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wH7 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := h7.envAt k g st.data
  have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σH8.lookup j == none) = true := by decide
  have h18 := edgeOk2_low eH7
  obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σH8) (env := env) rfl h18 hkp
  have hw : writesWithin wH7.S0 limF = true := by
    have := eH7; simp only [edgeOk2, Bool.and_eq_true] at this; exact this.1.1.2
  have hso := hm.sameOutside_within hA.wf hw
  have g17 : gOf σH8 env 17 = g 17 := gOf_low h18 (by decide)
  have e45 : (gOf σH8 env 45).toNat = min (4 * (n - kk)) 8 := by
    rw [← h33]; exact minLit (g 33) (by decide)
  have e44 : gOf σH8 env 44 = gOf σH8 env 45 := rfl
  have e43 : gOf σH8 env 43 = g 32 := rfl
  have e33 : (gOf σH8 env 33).toNat = 4 * (n - kk) - (gOf σH8 env 44).toNat := by
    show (BinOp.apply .sub .W64 (g 33) (gOf σH8 env 45)).toNat = _
    rw [sub64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e45, h33]; omega), h33, e44]
  have e32 : gOf σH8 env 32 = gOf σH8 env 43 + BitVec.ofNat 64 (24 * (gOf σH8 env 44).toNat) := by
    show BinOp.apply .add .W64 (g 32) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σH8 env 45)
      (BinOp.apply .mul .W64 (gOf σH8 env 45) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, add64, mul64, mul24, e43, e44]
  have e46 : gOf σH8 env 46 = g 17 + BitVec.ofNat 64 (96 + 96 * 0) := by
    show env.base 0 + BitVec.ofInt 64 96 = _
    rw [base_rs (rs := rs1) rfl (by decide)]; rfl
  refine .done _ ⟨_, fstep hI hS hA rfl rfl rfl rfl hm hpc (A := h7) (B := h8) (σ := σH8) (p := 12)
    (Q' := Q8 n identity values r base m0) eH7 hkp (fun a h => .inl h) (fresh2_none (by decide))
    (fun _ => al0_ok rfl h27) (fun q hq => by cases hq) ⟨kk, 0, ?_⟩, by rw [e33, e44, e45, h33]; omega⟩
  have hkeep : ∀ j ∈ itG ++ b1G ++ [34], gOf σH8 env j = g j := gOf_keepAll rfl (by decide)
  have f34 : gOf σH8 env 34 = g 34 := hkeep 34 (by decide)
  rw [f34]
  refine ⟨hb1.congr fun j hj => hkeep j (by simp [hj]), ⟨hk, e43.trans h32, e45.trans (Nat.min_comm _ _),
      e33, e32⟩, Nat.add_zero _, by rw [e45]; have := hk; omega, e46.trans (congrArg (· + _) g17.symm),
    done_keep hI (by omega) (fun a ha => hso a fun h => ha (frame_lim hI (by omega) rfl hf h)) hk.le hdone,
    esAt_nil _ _, by rw [Nat.add_zero]; exact hit.congr fun j hj => hkeep j (by simp [hj])⟩

end

end

end ProverAsm.Bus.X64.FoldWindow
