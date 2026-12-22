module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius

/-!
# `frobenius`'s blocks, run by the symbolic executor (x86-64)

rustc unrolls the loop: `b0` (the prologue, `flat`'s pointer and length through `black_box`'s
stack slot) and `b1` to `b15` each compute one nibble's index (`idxS p`, `16 p + nibble p`) and
branch to a panic when it is not below the length 256 (`condS p`); `b16` loads the 16 words, XORs
them (`raxS`, the odd nibbles' words then the even ones') and returns.

Region 0 is the frame (the 88 bytes below the entry's RSP and the return address), region 1 the
table at RSI, 2048 bytes. `lookup` runs `b0` to `b15` as a chain (`pathPart`), `finish` runs
`b16` with the 16 indices bounded by 256.
-/

namespace ProverX64V3Clmul.Calib.Frobenius

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field ProverX64V3Clmul.Field.Gf264Frobenius

@[expose] public section

/-- At the entry: RSP at the frame's offset 88, RSI the table. -/
def entryS : SState := init [96, 2048] [(.rsp, .ptr 0 88), (.rsi, .ptr 1 0)]

/-- The low 32 bits of `v` (RDI). -/
def low32 : Sym := .un .trunc .W32 (.reg .rdi)

/-- Nibble `p` shifted down, from the low 32 bits for the first eight nibbles, from RDI for the
others. -/
def shiftS (p : Nat) : Sym :=
  if p < 8 then .bin .shr .W32 low32 (.lit (4 * p)) else .bin .shr .W64 (.reg .rdi) (.lit (4 * p))

/-- Nibble `p`'s index, `16 p | (v >> 4 p) & 15`. -/
def midS (p : Nat) : Sym := .bin .or .W64 (.bin .and .W32 (shiftS p) (.lit 15)) (.lit (16 * p))

/-- Nibble `p`'s index as rustc computes it: `midS p`, but without the `| 0` of nibble 0 and the
`& 15` of the top nibble of each half. -/
def idxS : Nat → Sym
  | 0 => .bin .and .W32 low32 (.lit 15)
  | 7 => .bin .or .W64 (.bin .shr .W32 low32 (.lit 28)) (.lit 112)
  | 15 => .bin .or .W64 (.bin .shr .W64 (.reg .rdi) (.lit 60)) (.lit 240)
  | p => midS p

/-- The bounds check of nibble `p`'s lookup: the branch to the panic, taken when the index is not
below 256. -/
def condS (p : Nat) : SBool := .not (.cmp .ult .W64 (idxS p) (.lit 256))

/-- Nibble `p`'s word of the table. -/
def wordS (p : Nat) : Sym := .loadx 1 0 (.bin .mul .W64 (idxS p) (.lit 8)) 8

/-- RAX at the return, the XOR tree rustc builds. -/
def raxS : Sym :=
  let x (a b : Sym) : Sym := .bin .xor .W64 a b
  x (x (x (x (x (wordS 11) (wordS 9)) (wordS 13)) (x (x (wordS 7) (wordS 5)) (x (wordS 3) (wordS 1))))
      (wordS 15))
    (x (x (x (x (wordS 10) (wordS 8)) (wordS 12)) (x (x (wordS 6) (wordS 4)) (x (wordS 2) (wordS 0))))
      (wordS 14))

/-- The lookups' blocks. -/
def lookups : List (List Directive) :=
  [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]

end

set_option Elab.async false

sym_part lookup := pathPart (chain lookups) entryS
sym_part finish := exec b16 (withBounds idxS 256 (List.range 16) lookup.out)

public section

theorem lookups_in_code : lookups.flatten.IsInfixAt Gf264Frobenius.code 0 := by
  unfold List.IsInfixAt; decide +kernel

theorem lookups_length : lookups.flatten.length = b16Offset := by decide +kernel

theorem lookup_exit : lookup.exit = .cond (condsB ((List.range 16).map fun p ↦ (condS p, false))) "" := by
  decide +kernel

theorem finish_rax : finish.out.reg .rax = some raxS := by decide +kernel

theorem finish_exit : finish.exit = .ret (.load 0 88 8) := by decide +kernel

theorem finish_rsp : finish.out.reg .rsp = some (.ptr 0 ((88 + 8 : Nat) : Int)) := by decide +kernel

theorem finish_keeps : keeps entryS finish.out = true := by decide +kernel

theorem finish_mem : ∀ w ∈ finish.out.mem, w.r = 0 ∧ w.off + w.n ≤ 88 := by decide +kernel

end

end ProverX64V3Clmul.Calib.Frobenius
