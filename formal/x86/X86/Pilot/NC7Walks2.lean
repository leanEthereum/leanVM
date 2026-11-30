module

public import X86.Pilot.NC7Walks
public import X86.Sym.Div
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `New_call_7`'s walks past its three `DIV`s

`divl %ecx` at 274 (`24 / depth`, the output's segment count when not `keep`), `divq %rcx` at 544 and `divl %ecx`
at 589 (`r / depth`, the round against the segment length, by width as `r | depth` fits in 32 bits). Each walk
starts at the state `divState` gives from the leaf that stops at the `DIV` (`div_ok`). Also the divisions' values.
-/

namespace X86.Pilot.NC7Walks2

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

@[expose] public section

/-! ## The walks -/

/-- Past `divl %ecx` at 274 (leaf 2 of `wO`). -/
def SV : SState := (divState .W32 .rcx (leafState (run code jumps [274, 314] 238 SF) 2 SF)).getD SF
/-- Past `divq %rcx` at 544 (leaf 3 of `wM`). -/
def SMq : SState := (divState .W64 .rcx (leafState (run code jumps [306, 544, 548, 589] 533 SF) 3 SF)).getD SF
/-- Past `divl %ecx` at 589 (leaf 2 of `wM`). -/
def SMl : SState := (divState .W32 .rcx (leafState (run code jumps [306, 544, 548, 589] 533 SF) 2 SF)).getD SF

/-- The leaves at the `DIV`s, computed from the walks (a walk state of another module does not unfold). -/
def LO2 : SState := leafState (run code jumps [274, 314] 238 SF) 2 SF
def LM3 : SState := leafState (run code jumps [306, 544, 548, 589] 533 SF) 3 SF
def LM2 : SState := leafState (run code jumps [306, 544, 548, 589] 533 SF) 2 SF

theorem dV_some : (divState .W32 .rcx LO2).isSome = true := by decide +kernel
theorem dMq_some : (divState .W64 .rcx LM3).isSome = true := by decide +kernel
theorem dMl_some : (divState .W32 .rcx LM2).isSome = true := by decide +kernel

theorem getD_of_isSome {o : Option SState} {d : SState} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o with
  | none => cases h
  | some _ => rfl

/-! ## The `DIV`s' inputs and the walks past them, decided -/

/-- `24 / depth` segments of 12800 words each. -/
def segS : Sym := .bin .udiv .W32 (.lit 24) (.load 0 112 8)

/-- `r10 % depth` by `divl`. -/
def modlS : Sym := .bin .umod .W32 (.un .trunc .W32 (.reg .r10)) (.load 0 112 8)

/-! ## The values -/

/-- The 32-bit quotient of operands below `2 ^ 32` is the 64-bit one. -/
theorem div32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ext .W32 (low .W32 x / low .W32 y) = x / y := by
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_udiv, Width.bits]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

/-- The 32-bit remainder of operands below `2 ^ 32` is the 64-bit one. -/
theorem mod32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ext .W32 (low .W32 x % low .W32 y) = x % y := by
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_umod, Width.bits]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))

variable [Labels] {E : Env}

theorem segS_eval (hd : ((Sym.load 0 112 8).eval E).toNat < 2 ^ 32) :
    segS.eval E = BitVec.ofNat 64 24 / (Sym.load 0 112 8).eval E := by
  simp only [segS, Sym.eval, BinOp.apply]
  exact div32 (by decide) hd

theorem modlS_eval (hr : (E.regs .r10).toNat < 2 ^ 32) (hd : ((Sym.load 0 112 8).eval E).toNat < 2 ^ 32) :
    modlS.eval E = E.regs .r10 % (Sym.load 0 112 8).eval E := by
  simp only [modlS, Sym.eval, BinOp.apply, UnOp.apply, low_ext]
  exact mod32 hr hd

end

end X86.Pilot.NC7Walks2
