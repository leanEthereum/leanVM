module

public import ProverX64V3Clmul.Shim.Start.Statics

/-!
# `UTF8_CHAR_WIDTH`, byte by byte

`utf8WidthBytes`' byte `n` is `widthN n`: `1` below `0x80`, `0` to `0xC1`, `2` to `0xDF`, `3` to
`0xEF`, `4` to `0xF4`, `0` after (`width_table`, all 256 bytes by `decide +kernel`).
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8


@[expose] public section

/-- The width table's byte `n`. -/
def widthN (n : Nat) : Nat :=
  if n < 0x80 then 1 else if n < 0xC2 then 0 else if n < 0xE0 then 2 else if n < 0xF0 then 3
  else if n < 0xF5 then 4 else 0

theorem width_len : utf8WidthBytes.length = 256 := by decide +kernel

/-- **The width table**, byte by byte. -/
theorem width_table : ∀ n < 256, (utf8WidthBytes[n]?).map UInt8.toNat = some (widthN n) := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
