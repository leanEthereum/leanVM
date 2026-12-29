module

public import ProverX64V3Clmul.Execute.FormatContract
public import ProverAsm.Model.Shim.Basic

/-!
# The decimal text of a number, digit by digit from the right

`displayUsize`'s bytes (`text`), as the code that writes them needs them: `dig v` is the text of a positive `v` and
nothing for `0`, and each of its last digits comes off by a division.
-/

namespace ProverAsm.Runtime.X64.Fmt.Num

open ProverAsm.Model.Layout.Verifier (decimalDigits displayUsize)

@[expose] public section

/-- A number's decimal text. -/
def text (n : Nat) : List UInt8 := (displayUsize n).toUTF8.toList

/-- The text of the digits not yet written: none for `0`. -/
def dig (v : Nat) : List UInt8 := if v = 0 then [] else text v

end

public section

/-- The digits do not depend on the fuel. -/
private theorem digits_fuel (n : Nat) : ∀ f, n < f → decimalDigits f n = decimalDigits (n + 1) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold decimalDigits
    split
    · rfl
    · rw [ih (n / 10) (by omega) f (by omega), ih (n / 10) (by omega) n (by omega)]

private theorem utf8_append (a b : String) : (a ++ b).toUTF8.toList = a.toUTF8.toList ++ b.toUTF8.toList := by
  simp only [ProverAsm.Model.Shim.ByteArray.toList_eq, String.toUTF8_eq_toByteArray, String.toByteArray_append,
    ByteArray.toList_data_append]

private theorem utf8_digit : ∀ c < 10,
    (String.ofList [Char.ofNat (48 + c)]).toUTF8.toList = [UInt8.ofNat (48 + c)] := by
  decide +kernel

theorem text_lt {n : Nat} (h : n < 10) : text n = [UInt8.ofNat (48 + n)] := by
  unfold text displayUsize decimalDigits
  rw [ite_eq_left h, utf8_digit n h]

theorem dig_zero : dig 0 = [] := rfl

theorem dig_pos {v : Nat} (h : 0 < v) : dig v = text v := ite_eq_right (by omega)

/-- The last digit. -/
theorem dig_step {v : Nat} (h : 0 < v) : dig v = dig (v / 10) ++ [UInt8.ofNat (48 + v % 10)] := by
  rw [dig_pos h]
  rcases Nat.lt_or_ge v 10 with hv | hv
  · rw [text_lt hv, show v / 10 = 0 by omega, dig_zero, Nat.mod_eq_of_lt hv]
    rfl
  · rw [dig_pos (by omega)]
    unfold text displayUsize
    conv_lhs => unfold decimalDigits
    rw [ite_eq_right (by omega), String.ofList_append, utf8_append, digits_fuel (v / 10) v (by omega),
      utf8_digit _ (Nat.mod_lt _ (by decide))]

/-- The last two digits. -/
theorem dig_two {v : Nat} (h : 10 ≤ v) :
    dig v = dig (v / 100) ++ [UInt8.ofNat (48 + v % 100 / 10), UInt8.ofNat (48 + v % 100 % 10)] := by
  rw [dig_step (by omega), dig_step (v := v / 10) (by omega), List.append_assoc]
  rw [show v / 10 / 10 = v / 100 by omega, show v / 10 % 10 = v % 100 / 10 by omega,
    show v % 100 % 10 = v % 10 by omega]
  rfl

/-- The last four digits. -/
theorem dig_four {v : Nat} (h : 1000 ≤ v) :
    dig v = dig (v / 10000) ++ ([UInt8.ofNat (48 + v % 10000 / 100 / 10), UInt8.ofNat (48 + v % 10000 / 100 % 10)] ++
      [UInt8.ofNat (48 + v % 10000 % 100 / 10), UInt8.ofNat (48 + v % 10000 % 100 % 10)]) := by
  rw [dig_two (v := v) (by omega), dig_two (v := v / 100) (by omega), List.append_assoc]
  rw [show v / 100 / 100 = v / 10000 by omega, show v / 100 % 100 = v % 10000 / 100 by omega,
    show v % 10000 % 100 = v % 100 by omega]

/-- The digit pairs' table. -/
theorem table_pair : ∀ i < 100, fmtDigits[2 * i]? = some (UInt8.ofNat (48 + i / 10)) ∧
    fmtDigits[2 * i + 1]? = some (UInt8.ofNat (48 + i % 10)) := by decide +kernel

end

end ProverAsm.Runtime.X64.Fmt.Num
