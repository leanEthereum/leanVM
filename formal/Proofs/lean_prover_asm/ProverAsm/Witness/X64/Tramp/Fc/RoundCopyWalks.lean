module

public import ProverAsm.Witness.X64.Tramp.Fc.CopyLoop
public meta import ProverAsm.Witness.X64.Tramp.Fc.CopyLoop
public import ProverAsm.Witness.X64.Lanes.CommitFacts

/-!
# A round's stream copy: the walks around the loop

In a round of `from_committed`'s trampoline, after `linear` (directive `730`), `store(round, &u)`
copies `u`'s 102400 bytes into the slot's round at `D = base + 8·stride·r` (`r` = R14, `base` and
`stride` the frame words `48` and `80`): `memcpy` of the `h` bytes up to the next 64-byte boundary
`A = D + h`, the loop of non-temporal stores (`CopyLoop`) over `rbOf h` bytes, `memcpy` of the rest.

- `wR1`: from `730` to the first `memcpy` call (the frame from 8 bytes below RSP, `memcpy`'s GOT
  slot); it writes the frame words `256` (`r + 1`), `288` (`102400 - h`) and `320` (`D`);
- `wR2`: from its return (`752`) to the loop's head (RAX `0`);
- `wR3`: from the loop's exit (`765`) to the second `memcpy` call, the tail's.

The leaves' values (`rdS` the destination, `rhS` its distance `h` to the next 64-byte boundary,
`rbS` the loop's bound) and their arithmetic: `h = hOf D`, `rbOf h = (102400 - h) / 64 · 64`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (Tpl hOf hOf_lt hOf_eq hOf_mod and_m64 M64 or_eq_add)

@[expose] public section

/-- The first `memcpy`'s return, and the second's. -/
def rc1Ret : Nat := 752
def rc2Ret : Nat := 774

/-- The round copy's start, after `linear`'s return. -/
def rcAt : Nat := 730

/-- The frame region's size: the frame and the 8 bytes below. -/
def rfSize : Nat := 1416

/-- `memcpy`'s GOT slot's label. -/
def rGotMemcpy : Label := "memcpy@GOTPCREL"

def r1T : Tpl where
  sizes := [rfSize, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.label rGotMemcpy, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def r2T : Tpl where
  sizes := []
  regs := [(.rbx, .var 70), (.r12, .var 72), (.r15, .var 61)]

def r3T : Tpl where
  sizes := [rfSize, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 73), (.r15, .var 61)]
  aliases := [(.label rGotMemcpy, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

/-- The destination: the frame word `48` plus eight times R14 times the frame word `80`. -/
def rdS : Sym :=
  .bin .add .W64 (.load 0 56 8) (.bin .mul .W64 (.bin .mul .W64 (.reg .r14) (.load 0 88 8)) (.lit 8))

/-- The destination's distance to the next 64-byte boundary. -/
def rhS : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) rdS) (.lit M64)) rdS

/-- The aligned destination: the frame word `96` rounded down to 64. -/
def raS : Sym := .bin .and .W64 (.load 0 104 8) (.lit M64)

/-- The tail's word, `102400 - h`. -/
def rtS : Sym := .bin .sub .W64 (.lit 102400) rhS

/-- The loop's bound. -/
def rbS : Sym := .bin .and .W32 rtS (.lit 106432)

/-- The loop's bound for a distance `h`. -/
def rbOf (h : Nat) : Nat := (102400 - h) / 64 * 64

end

set_option Elab.async false

public section

sym_walk wR1 := run code (jumpTable code) [] rcAt r1T.S

sym_walk wR2 := run code (jumpTable code) [rlAt] rc1Ret r2T.S

sym_walk wR3 := run code (jumpTable code) [] rlOut r3T.S

end

public section

theorem wR1_leaf : run code (jumpTable code) [] rcAt r1T.S =
    some [⟨[], wR1.S0, .call "memcpy" rc1Ret⟩] := wR1

theorem wR1_regs : wR1.S0.reg .rdi = some rdS ∧ wR1.S0.reg .rsi = some (.load 0 32 8) ∧
    wR1.S0.reg .rdx = some rhS ∧ wR1.S0.reg .rbx = some raS ∧
    wR1.S0.reg .r12 = some (.bin .add .W64 (.load 0 200 8) raS) ∧ wR1.S0.reg .r13 = some rhS ∧
    wR1.S0.reg .r15 = some rbS ∧ wR1.S0.reg .rsp = some (.ptr 0 0) ∧
    wR1.S0.reg .rbp = some (.reg .rbp) ∧ wR1.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

theorem wR1_mem : wR1.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 328, 8, rdS⟩, ⟨0, 296, 8, rtS⟩,
    ⟨0, 264, 8, .bin .add .W64 (.reg .r14) (.lit 1)⟩] := by
  decide +kernel

theorem wR1_w328 : ∀ i < 8, findWrite 0 (320 + 8 + i) wR1.S0.mem = some (rdS, i) := by
  decide +kernel

theorem wR1_w296 : ∀ i < 8, findWrite 0 (288 + 8 + i) wR1.S0.mem = some (rtS, i) := by
  decide +kernel

theorem wR2_leaf : run code (jumpTable code) [rlAt] rc1Ret r2T.S =
    some [⟨[], wR2.S0, .at rlAt⟩] := wR2

theorem wR2_regs : wR2.S0.reg .rax = some (.lit 0) ∧ wR2.S0.mem = [] ∧
    ∀ r ∈ allRegs, r ≠ .rax → wR2.S0.reg r = r2T.S.reg r := by
  decide +kernel

theorem wR2_keep : wR2.S0.reg .rbx = some (.var 70) ∧ wR2.S0.reg .r12 = some (.var 72) ∧
    wR2.S0.reg .r15 = some (.var 61) ∧
    ∀ r ∈ [Reg64.rsp, .rbp, .r13, .r14], wR2.S0.reg r = some (.reg r) := by
  decide +kernel

theorem wR3_leaf : run code (jumpTable code) [] rlOut r3T.S =
    some [⟨[], wR3.S0, .call "memcpy" rc2Ret⟩] := wR3

/-- `B | h`, the tail's offset. -/
@[expose] public def roS : Sym := .bin .or .W64 (.var 61) (.var 73)

theorem wR3_regs : wR3.S0.reg .rdi = some (.bin .add .W64 roS (.load 0 328 8)) ∧
    wR3.S0.reg .rsi = some (.bin .add .W64 (.load 0 32 8) roS) ∧
    wR3.S0.reg .rdx = some (.bin .and .W32 (.load 0 296 8) (.lit 63)) ∧
    wR3.S0.reg .rsp = some (.ptr 0 0) ∧ wR3.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], wR3.S0.reg r = some (.reg r) := by
  decide +kernel

/-! ## Arithmetic -/

theorem rbOf_le (h : Nat) : rbOf h ≤ 102400 - h := by unfold rbOf; omega

theorem rbOf_ge {h : Nat} (hh : h < 64) : 102336 ≤ rbOf h := by unfold rbOf; omega

theorem rbOf_mod (h : Nat) : rbOf h % 64 = 0 := by unfold rbOf; omega

theorem rbOf_tail {h : Nat} (hh : h < 64) : (102400 - h) % 64 = 102400 - h - rbOf h := by
  unfold rbOf; omega

/-- The code's mask of the bound, on the tails of a distance below 64. -/
theorem and_106432 : ∀ h < 64,
    (BitVec.ofNat 32 (102400 - h) &&& 106432#32).toNat = (102400 - h) / 64 * 64 := by
  decide

section
variable [Kraken.Labels] {env : Env}

/-- **The distance**: `rhS` is `hOf D`, `D` the destination, when its bytes do not wrap. -/
theorem eval_rhS {D : BitVec 64} (hd : rdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    rhS.eval env = BitVec.ofNat 64 (hOf D.toNat) := by
  simp only [rhS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hd]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 63 + D).toNat = D.toNat + 63 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 := and_m64 (BitVec.ofNat 64 63 + D)
  rw [h1, hOf_eq] at h2
  rw [BitVec.toNat_sub, h2, BitVec.toNat_ofNat]
  have := hOf_lt D.toNat
  have := D.isLt
  simp only [Width.bits] at *
  omega

/-- **The tail's word**: `rtS` is `102400 - h`. -/
theorem eval_rtS {D : BitVec 64} (hd : rdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    rtS.eval env = BitVec.ofNat 64 (102400 - hOf D.toNat) := by
  simp only [rtS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show (rhS.eval env) = _ from eval_rhS hd hnw]
  apply BitVec.eq_of_toNat_eq
  have := hOf_lt D.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

/-- **The loop's bound**: `rbS` is `rbOf h`. -/
theorem eval_rbS {D : BitVec 64} (hd : rdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    rbS.eval env = BitVec.ofNat 64 (rbOf (hOf D.toNat)) := by
  simp only [rbS, Sym.eval, BinOp.apply]
  rw [show (rtS.eval env) = _ from eval_rtS hd hnw]
  have hh := hOf_lt D.toNat
  apply BitVec.eq_of_toNat_eq
  rw [Sym.ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hl : Sym.low .W32 (BitVec.ofNat 64 (102400 - hOf D.toNat)) = BitVec.ofNat 32 (102400 - hOf D.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  have hm : Sym.low .W32 (BitVec.ofNat 64 106432) = 106432#32 := by decide
  rw [hl, hm, and_106432 _ hh]
  unfold rbOf
  omega

end

end

end ProverAsm.Witness.X64.Tramp.Fc
