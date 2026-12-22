module

public import ProverX64V3Clmul.Calib.Frobenius
public import ProverAsm.FieldE.F64

/-!
# `gf2_64::frobenius` against `ProverAsm.FieldE`'s model (x86-64)

`frobenius64_spec`: rustc's `primitives::field::gf2_64::frobenius`, placed anywhere in the
program, returns `frobenius64 v tbl` (`ProverAsm.FieldE.F64`), for a table `tbl` of 256 words at
RSI (`TableOf tbl`). It is the calibration's `frobenius_spec` (`Calib.Frobenius`, over the Rust's
`[[u64; 16]; 16]` as a `Vector`) through `frobenius_eq_frobenius64`.

`kOf_frobenius64_table`: on `FROBENIUS[_]` (`frobeniusTable k`) the result is `v^(2^k)` in `K`.
-/

namespace ProverX64V3Clmul.Field.Frobenius

open NativeRustcX64 ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Calib.Frobenius (TableAt FrobeniusPre frobeniusStack nibble)

@[expose] public section

/-- The 256 words of `tbl` as the Rust's flattened table. -/
def tableVec (tbl : Nat → BitVec 64) : Vector UInt64 256 :=
  Vector.ofFn fun i ↦ UInt64.ofBitVec (tbl i)

/-- `frobenius`'s precondition on a table `tbl`: its stack, and `tbl`'s 256 words at RSI. -/
abbrev FrobPre (tbl : Nat → BitVec 64) : MachineData → Prop := FrobeniusPre (tableVec tbl)

/-- `frobenius`'s postcondition on a table `tbl`: `frobenius64` of RDI in RAX, memory the same
outside the 88 bytes below RSP, `Saved`, the direction flag kept. -/
def FrobPost (tbl : Nat → BitVec 64) (m m' : MachineData) : Prop :=
  reg m' .rax = frobenius64 (reg m .rdi) tbl ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m frobeniusStack) frobeniusStack) ∧
    Saved m m' ∧ m'.df = m.df

end

public section

theorem getElem!_tableVec (tbl : Nat → BitVec 64) {i : Nat} (hi : i < 256) :
    (tableVec tbl)[i]! = UInt64.ofBitVec (tbl i) := by
  rw [getElem!_pos (tableVec tbl) i hi, tableVec, Vector.getElem_ofFn]

/-- `frobenius64`'s index of nibble `p` is the calibration's. -/
theorem index_eq (v : BitVec 64) (p : Nat) :
    (v >>> (4 * p)).toNat &&& 15 = nibble (UInt64.ofBitVec v) p := by
  rw [nibble, BitVec.toNat_ushiftRight, UInt64.toNat_ofBitVec,
    show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A fold carried through a map `φ` that commutes with its steps on the list's elements. -/
theorem foldl_hom_mem {α γ β : Type} (φ : α → γ) (f : α → β → α) (g : γ → β → γ) :
    ∀ (l : List β) (a : α), (∀ x ∈ l, ∀ a, φ (f a x) = g (φ a) x) →
      φ (l.foldl f a) = l.foldl g (φ a)
  | [], _, _ => rfl
  | x :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, ← h x List.mem_cons_self a]
    exact foldl_hom_mem φ f g l _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- The calibration's loop step, on the Rust's table. -/
abbrev rustStep (v : UInt64) (flat : Vector UInt64 256) (acc : UInt64 × UInt64) (p : Nat) :
    UInt64 × UInt64 :=
  let x := flat[16 * p + nibble v p]!
  if p % 2 = 0 then (acc.1 ^^^ x, acc.2) else (acc.1, acc.2 ^^^ x)

/-- `frobenius64`'s loop step. -/
abbrev modelStep (v : BitVec 64) (tbl : Nat → BitVec 64) (acc : BitVec 64 × BitVec 64) (p : Nat) :
    BitVec 64 × BitVec 64 :=
  let x := tbl (16 * p + ((v >>> (4 * p)).toNat &&& 15))
  if p &&& 1 = 0 then (acc.1 ^^^ x, acc.2) else (acc.1, acc.2 ^^^ x)

/-- **The calibration's model is `frobenius64`.** -/
theorem frobenius_eq_frobenius64 (v : BitVec 64) (tbl : Nat → BitVec 64) :
    (Calib.Frobenius.frobenius (UInt64.ofBitVec v) (tableVec tbl)).toBitVec =
      frobenius64 v tbl := by
  let φ : UInt64 × UInt64 → BitVec 64 × BitVec 64 := fun a ↦ (a.1.toBitVec, a.2.toBitVec)
  have h := foldl_hom_mem φ (rustStep (UInt64.ofBitVec v) (tableVec tbl)) (modelStep v tbl)
    (List.range 16) (0, 0) fun p hp a ↦ by
      have hlt : 16 * p + nibble (UInt64.ofBitVec v) p < 256 := by
        have := Calib.Frobenius.nibble_lt (UInt64.ofBitVec v) p
        have := List.mem_range.mp hp
        omega
      simp only [rustStep, modelStep, getElem!_tableVec tbl hlt, index_eq, Nat.and_one_is_mod, φ]
      split <;> simp
  unfold Calib.Frobenius.frobenius frobenius64
  simp only [UInt64.toBitVec_xor]
  exact congrArg (fun q : BitVec 64 × BitVec 64 ↦ q.1 ^^^ q.2) h

/-- `frobenius64` reads `tbl` below 256 only. -/
theorem frobenius64_congr (v : BitVec 64) {f g : Nat → BitVec 64} (h : ∀ i < 256, f i = g i) :
    frobenius64 v f = frobenius64 v g := by
  have := foldl_hom_mem id (modelStep v f) (modelStep v g) (List.range 16) (0#64, 0#64)
    fun p hp a ↦ by
      have hlt : 16 * p + ((v >>> (4 * p)).toNat &&& 15) < 256 := by
        have := Nat.and_le_right (n := (v >>> (4 * p)).toNat) (m := 15)
        have := List.mem_range.mp hp
        omega
      simp only [modelStep, h _ hlt, id]
  unfold frobenius64
  exact congrArg (fun q : BitVec 64 × BitVec 64 ↦ q.1 ^^^ q.2) this

/-- **On `FROBENIUS[_]`, `frobenius64` is `v^(2^k)`.** -/
theorem kOf_frobenius64_table {tbl : Nat → BitVec 64} {k : Nat}
    (h : ∀ i < 256, tbl i = frobeniusTable k i) (v : BitVec 64) :
    kOf (frobenius64 v tbl) = kOf v ^ 2 ^ k := by
  rw [frobenius64_congr v h, kOf_frobenius64]

variable [Host] {k : Nat}

/-- **`frobenius` meets its contract on `frobenius64`.** -/
theorem frobenius64_spec (hp : Placed Gf264Frobenius.code k) (tbl : Nat → BitVec 64) :
    Spec (Kraken.Labels.label! ProverX64V3Clmul.Field.Gf264Frobenius.entryLabel) (FrobPre tbl)
      (FrobPost tbl) := by
  intro m hP
  refine Eventually.mono (Calib.Frobenius.frobenius_spec hp (tableVec tbl) m hP) ?_
  rintro st ⟨hpc, hsp, hrax, hso, hsv, hdf⟩
  refine ⟨hpc, hsp, ?_, hso, hsv, hdf⟩
  rw [hrax, frobenius_eq_frobenius64]

end

end ProverX64V3Clmul.Field.Frobenius
