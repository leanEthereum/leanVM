module

public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Cuts
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Table

/-!
# `from_utf8`'s branch conditions, by the bytes' values

The conditions of the walks' leaves (`Sym.SBool` as the executor forms them from the code's `cmp`,
`test` and `jcc`), each its meaning on the value `n` of the byte it reads (`w` the first byte at
offset `0`, `x` the second at `1`, the byte at offset `o` for the continuation checks, the width
`widthN w` the table gives through `loadx`), proved for all 256 values by `decide +kernel`; the
bound checks `i + k < len` (`availN`), `i < len` (`belowN`), the word loop's bound (`blkN`), and
the tests of the bytes' values.
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

theorem zext_ofNat {w : Nat} (hw : w < 256) :
    (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 w)).toNat = w := by
  revert w
  decide +kernel

theorem pow63_add {n k : Nat} (hn : n < 2 ^ 63) (hk : k ≤ 3) : n + k < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hn hk) (by decide)

theorem toNat_add_lit {i k : Nat} (h : i + k < 2 ^ 64) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 k).toNat = i + k := by
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

variable [Kraken.Labels]

/-- `i + k ≥ len`: `cmpq %rdx, %r14; jae` with `r14 = i + k`. -/
abbrev availN (k : Nat) : SBool :=
  .not (.cmp .ult .W64 (.bin .add .W64 (.var 19) (.lit k)) (.var 3))

theorem availN_eval {env : Env} {i n k : Nat} (h19 : env.vars 19 = BitVec.ofNat 64 i)
    (h3 : env.vars 3 = BitVec.ofNat 64 n) (hk : k ≤ 3) (hn : n < 2 ^ 63) (hi : i < n) :
    (availN k).eval env = decide (n ≤ i + k) := by
  have hb : i + k < 2 ^ 64 := pow63_add (Nat.lt_trans hi hn) hk
  have hn' : n < 2 ^ 64 := Nat.lt_trans hn (by decide)
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h19, h3]
  rw [BitVec.ult, toNat_add_lit hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']
  simp only [← Nat.not_lt, decide_not]

/-- `i ≥ len`: `cmpq %rdx, %rax; jae`. -/
abbrev belowN : SBool := .not (.cmp .ult .W64 (.var 19) (.var 3))

theorem belowN_eval {env : Env} {i n : Nat} (h19 : env.vars 19 = BitVec.ofNat 64 i)
    (h3 : env.vars 3 = BitVec.ofNat 64 n) (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    belowN.eval env = decide (n ≤ i) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h19, h3]
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn]
  simp only [← Nat.not_lt, decide_not]

abbrev t4 : SBool :=
  SBool.cmp .eq (.W32) (Sym.un (.zext (.W8)) (.W32) (Sym.loadx 1 0 (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) 1)) (Sym.lit 4)

theorem t4_eval {env : Env} {w : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 w)
    (hw : w < 256) (ht : env.load 1 w 1 = BitVec.ofNat 64 (widthN w)) :
    t4.eval env = decide (0xF0 ≤ w ∧ w < 0xF5) := by
  simp only [SBool.eval, Sym.eval, hx, zext_ofNat hw, Nat.zero_add, ht]
  clear hx ht
  revert w
  decide +kernel

abbrev wHigh : SBool :=
  SBool.msb (.W8) (Sym.bin .and (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)))

theorem wHigh_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : wHigh.eval env = decide (128 ≤ n) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev x90BF : SBool :=
  SBool.cmp .ult (.W8) (Sym.bin .merge (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.bin .add (.W8) (Sym.lit 112) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)))) (Sym.lit 48)

theorem x90BF_eval {env : Env} {n : Nat} (hx : env.load 2 1 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : x90BF.eval env = decide ((n + 112) % 256 < 48) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev w240 : SBool :=
  SBool.cmp .eq (.W64) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.lit 240)

theorem w240_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : w240.eval env = decide (n = 240) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

/-- `notCont`, the byte at offset `o`. -/
abbrev notCont (o : Nat) : SBool :=
  SBool.and (SBool.not (SBool.cmp .eq (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551551))) (SBool.beq (SBool.msb (.W8) (Sym.bin .sub (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551551))) (SBool.cmp .subV (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551551)))

theorem notCont_eval {env : Env} {o n : Nat} (hx : env.load 2 o 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : (notCont o).eval env = decide (¬ (0x80 ≤ n ∧ n < 0xC0)) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

/-- `contL`, the byte at offset `o`. -/
abbrev contL (o : Nat) : SBool :=
  SBool.not (SBool.beq (SBool.msb (.W8) (Sym.bin .sub (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551552))) (SBool.cmp .subV (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551552)))

theorem contL_eval {env : Env} {o n : Nat} (hx : env.load 2 o 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : (contL o).eval env = decide (0x80 ≤ n ∧ n < 0xC0) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev wF1F3 : SBool :=
  SBool.and (SBool.not (SBool.cmp .ult (.W8) (Sym.bin .add (.W32) (Sym.lit 15) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1))) (Sym.lit 2))) (SBool.not (SBool.cmp .eq (.W8) (Sym.bin .add (.W32) (Sym.lit 15) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1))) (Sym.lit 2)))

theorem wF1F3_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : wF1F3.eval env = decide (¬ (n + 15) % 256 ≤ 2) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev wNe244 : SBool :=
  SBool.not (SBool.cmp .eq (.W32) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.lit 244))

theorem wNe244_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : wNe244.eval env = decide (n ≠ 244) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev xNotCont : SBool :=
  SBool.beq (SBool.msb (.W8) (Sym.bin .sub (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551552))) (SBool.cmp .subV (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551552))

theorem xNotCont_eval {env : Env} {n : Nat} (hx : env.load 2 1 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : xNotCont.eval env = decide (¬ (0x80 ≤ n ∧ n < 0xC0)) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev x808F : SBool :=
  SBool.or (SBool.not (SBool.beq (SBool.msb (.W8) (Sym.bin .sub (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551503))) (SBool.cmp .subV (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551503)))) (SBool.cmp .eq (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551503))

theorem x808F_eval {env : Env} {n : Nat} (hx : env.load 2 1 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : x808F.eval env = decide (0x80 ≤ n ∧ n < 0x90) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev t3 : SBool :=
  SBool.cmp .eq (.W32) (Sym.un (.zext (.W8)) (.W32) (Sym.loadx 1 0 (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) 1)) (Sym.lit 3)

theorem t3_eval {env : Env} {w : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 w)
    (hw : w < 256) (ht : env.load 1 w 1 = BitVec.ofNat 64 (widthN w)) :
    t3.eval env = decide (0xE0 ≤ w ∧ w < 0xF0) := by
  simp only [SBool.eval, Sym.eval, hx, zext_ofNat hw, Nat.zero_add, ht]
  clear hx ht
  revert w
  decide +kernel

abbrev xA0BF : SBool :=
  SBool.cmp .eq (.W8) (Sym.bin .merge (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.bin .and (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551584))) (Sym.lit 18446744073709551520)

theorem xA0BF_eval {env : Env} {n : Nat} (hx : env.load 2 1 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : xA0BF.eval env = decide (0xA0 ≤ n ∧ n < 0xC0) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev w224 : SBool :=
  SBool.cmp .eq (.W32) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.lit 224)

theorem w224_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : w224.eval env = decide (n = 224) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev wE1EC : SBool :=
  SBool.cmp .ult (.W8) (Sym.un .trunc (.W32) (Sym.bin .add (.W64) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.lit 31))) (Sym.lit 12)

theorem wE1EC_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : wE1EC.eval env = decide ((n + 31) % 256 < 12) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev wNe237 : SBool :=
  SBool.not (SBool.cmp .eq (.W32) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.lit 237))

theorem wNe237_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : wNe237.eval env = decide (n ≠ 237) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev wNeEE : SBool :=
  SBool.not (SBool.cmp .eq (.W8) (Sym.bin .merge (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.bin .and (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) (Sym.lit 18446744073709551614))) (Sym.lit 18446744073709551598))

theorem wNeEE_eval {env : Env} {n : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : wNeEE.eval env = decide (¬ (n = 0xEE ∨ n = 0xEF)) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev x809F : SBool :=
  SBool.or (SBool.not (SBool.beq (SBool.msb (.W8) (Sym.bin .sub (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551519))) (SBool.cmp .subV (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551519)))) (SBool.cmp .eq (.W8) (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 1 1)) (Sym.lit 18446744073709551519))

theorem x809F_eval {env : Env} {n : Nat} (hx : env.load 2 1 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : x809F.eval env = decide (0x80 ≤ n ∧ n < 0xA0) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

abbrev tNe2 : SBool :=
  SBool.not (SBool.cmp .eq (.W32) (Sym.un (.zext (.W8)) (.W32) (Sym.loadx 1 0 (Sym.un (.zext (.W8)) (.W32) (Sym.load 2 0 1)) 1)) (Sym.lit 2))

theorem tNe2_eval {env : Env} {w : Nat} (hx : env.load 2 0 1 = BitVec.ofNat 64 w)
    (hw : w < 256) (ht : env.load 1 w 1 = BitVec.ofNat 64 (widthN w)) :
    tNe2.eval env = decide ¬(0xC2 ≤ w ∧ w < 0xE0) := by
  simp only [SBool.eval, Sym.eval, hx, zext_ofNat hw, Nat.zero_add, ht]
  clear hx ht
  revert w
  decide +kernel

/-- `cont`, the byte at offset `o`. -/
abbrev cont (o : Nat) : SBool :=
  SBool.or (SBool.not (SBool.beq (SBool.msb (.W8) (Sym.bin .sub (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551551))) (SBool.cmp .subV (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551551)))) (SBool.cmp .eq (.W8) (Sym.load 2 o 1) (Sym.lit 18446744073709551551))

theorem cont_eval {env : Env} {o n : Nat} (hx : env.load 2 o 1 = BitVec.ofNat 64 n)
    (hn : n < 256) : (cont o).eval env = decide (0x80 ≤ n ∧ n < 0xC0) := by
  simp only [SBool.eval, Sym.eval, hx]
  clear hx
  revert n
  decide +kernel

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
