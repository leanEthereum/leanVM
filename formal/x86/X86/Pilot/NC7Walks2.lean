module

public import X86.Pilot.NC7Walks
public import X86.Sym.Div
public meta import X86.Code.F.New_call_7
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

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

/-! ## The walks -/

/-- Past `divl %ecx` at 274 (leaf 2 of `wO`). -/
def SV : SState := (divState .W32 .rcx (leafState (run code jumps [274, 314] 238 SF) 2 SF)).getD SF
/-- Past `divq %rcx` at 544 (leaf 3 of `wM`). -/
def SMq : SState := (divState .W64 .rcx (leafState (run code jumps [306, 544, 548, 589] 533 SF) 3 SF)).getD SF
/-- Past `divl %ecx` at 589 (leaf 2 of `wM`). -/
def SMl : SState := (divState .W32 .rcx (leafState (run code jumps [306, 544, 548, 589] 533 SF) 2 SF)).getD SF

sym_walk wV := run code jumps [314] 275 SV
sym_walk wMq := run code jumps [306, 548] 545 SMq
sym_walk wMl := run code jumps [306, 548] 590 SMl

/-- The leaves at the `DIV`s, computed from the walks (a walk state of another module does not unfold). -/
def LO2 : SState := leafState (run code jumps [274, 314] 238 SF) 2 SF
def LM3 : SState := leafState (run code jumps [306, 544, 548, 589] 533 SF) 3 SF
def LM2 : SState := leafState (run code jumps [306, 544, 548, 589] 533 SF) 2 SF

theorem lO2 : LO2 = wO.S2 := by rw [LO2, wO]; rfl
theorem lM3 : LM3 = wM.S2 := by rw [LM3, wM]; rfl
theorem lM2 : LM2 = wM.S1 := by rw [LM2, wM]; rfl

theorem dV_some : (divState .W32 .rcx LO2).isSome = true := by decide +kernel
theorem dMq_some : (divState .W64 .rcx LM3).isSome = true := by decide +kernel
theorem dMl_some : (divState .W32 .rcx LM2).isSome = true := by decide +kernel

theorem getD_of_isSome {o : Option SState} {d : SState} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o with
  | none => cases h
  | some _ => rfl

theorem dV : divState .W32 .rcx wO.S2 = some SV := by
  rw [← lO2]; exact getD_of_isSome dV_some
theorem dMq : divState .W64 .rcx wM.S2 = some SMq := by
  rw [← lM3]; exact getD_of_isSome dMq_some
theorem dMl : divState .W32 .rcx wM.S1 = some SMl := by
  rw [← lM2]; exact getD_of_isSome dMl_some

/-! ## The `DIV`s' inputs and the walks past them, decided -/

/-- At 274: `24 / depth`, RDX zero. -/
theorem wO_2 : (LO2.reg .rax == some (.lit 24) && LO2.reg .rdx == some (.lit 0) &&
    LO2.reg .rcx == some (.load 0 112 8) && LO2.reg .rsp == some (.ptr 0 8)) = true := by decide +kernel

/-- At 544 and 589: `r10 / depth`, RDX zero. -/
theorem wM_2 : (LM3.reg .rax == some (.reg .r10) && LM3.reg .rdx == some (.lit 0) &&
    LM3.reg .rcx == some (.load 0 112 8) && LM3.reg .rsp == some (.ptr 0 8)) = true := by decide +kernel
theorem wM_1 : (LM2.reg .rax == some (.un .trunc .W32 (.reg .r10)) && LM2.reg .rdx == some (.lit 0) &&
    LM2.reg .rcx == some (.load 0 112 8) && LM2.reg .rsp == some (.ptr 0 8)) = true := by decide +kernel

/-- `24 / depth` segments of 12800 words each. -/
def segS : Sym := .bin .udiv .W32 (.lit 24) (.load 0 112 8)

/-- The output's `calloc(102400 (24 / depth), 1)`: its length in words at frame word 32, `24 - depth` at 64. -/
theorem wV_0 : (wV.S0.reg .rdi == some (.bin .mul .W64 segS (.lit 102400)) && wV.S0.reg .rsi == some (.lit 1) &&
    wV.S0.reg .rsp == some (.ptr 0 0) && wV.S0.reg .rbx == some (.lit 0) &&
    wV.S0.reg .rbp == some (.ptr 0 21216) && wV.S0.reg .r12 == some (.load 0 72 8) &&
    wV.S0.reg .r15 == some (.lit mag5) &&
    [Reg64.r13, .r14].all (fun q => wV.S0.reg q == some (.reg q)) &&
    loadSym wV.S0.mem 0 0 8 == .retAddr && loadSym wV.S0.mem 0 32 8 == .bin .mul .W64 segS (.lit 12800) &&
    loadSym wV.S0.mem 0 64 8 == .bin .sub .W64 (.lit 24) (.load 0 112 8) &&
    writesWithin wV.S0 [(0, 0, 8), (0, 32, 40), (0, 64, 72)] && wV.S0.regions == [41720]) = true := by
  decide +kernel

/-- `r10 % depth` by `divq`: the round's latch (306) or the output (548). -/
theorem wMq_0 : (wMq.S0.reg .rdx == some (.bin .umod .W64 (.reg .r10) (.load 0 112 8)) &&
    wMq.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].all
      (fun q => wMq.S0.reg q == some (.reg q)) &&
    wMq.S0.mem == [] && wMq.S0.regions == [41720]) = true := by decide +kernel

/-- `r10 % depth` by `divl`. -/
def modlS : Sym := .bin .umod .W32 (.un .trunc .W32 (.reg .r10)) (.load 0 112 8)

theorem wMl_0 : (wMl.S0.reg .rdx == some modlS && wMl.S0.reg .rsp == some (.ptr 0 8) &&
    [Reg64.rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].all
      (fun q => wMl.S0.reg q == some (.reg q)) &&
    wMl.S0.mem == [] && wMl.S0.regions == [41720]) = true := by decide +kernel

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
