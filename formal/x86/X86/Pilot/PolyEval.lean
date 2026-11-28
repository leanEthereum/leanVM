module

public import X86.Sym
public import X86.Sym.LaneSimp
public import X86.Spec.Mem
public import X86.Code.F.Multilinear_poly_eval
public meta import X86.Code.F.Multilinear_poly_eval
public meta import X86.Sym

/-!
# Pilot: `multilinear::poly_eval`, a loop

`poly_eval(coeffs, point)` (`crates/stable_prover/primitives/src/multilinear.rs`): Horner's rule over the
coefficients, constant first, in `F128`, its multiplication `lanes::mul` inlined.
-/

namespace X86.Pilot.PolyEval

open X86.Sym

@[expose] public section

/-! ## The model: the Rust, intrinsic by intrinsic -/

/-- An `__m128i`. -/
abbrev V := BitVec 128

/-- `_mm_clmulepi64_si128::<IMM>`. -/
def clmul (imm : Nat) (a b : V) : V := BitVec.clmulLanes a b (BitVec.ofNat 8 imm)
/-- `_mm_shuffle_epi32::<0x4E>`, the qwords swapped. -/
def shuffle4E (a : V) : V := a.shuffleDwords (BitVec.ofNat 8 0x4E)
/-- `_mm_slli_epi64::<N>`. -/
def slli64 (n : Nat) (a : V) : V := a.mapLanes 64 fun v => if n < 64 then v <<< n else 0#64
/-- `_mm_srli_epi64::<N>`. -/
def srli64 (n : Nat) (a : V) : V := a.mapLanes 64 fun v => if n < 64 then v >>> n else 0#64
/-- `_mm_slli_si128::<8>`. -/
def slli128_8 (a : V) : V := a.shiftBytesLeft 8
/-- `_mm_unpacklo_epi64`, `_mm_unpackhi_epi64`. -/
def unpacklo (a b : V) : V := BitVec.unpackLanes 64 false a b
def unpackhi (a b : V) : V := BitVec.unpackLanes 64 true a b
/-- `_mm_shuffle_epi8(t, m)`. -/
def shuffleEpi8 (t m : V) : V := t.shuffleBytes m

/-- `lanes::mul(a, b)` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`), `g` the table `G_SPILL`. -/
def mulF128 (g a b : V) : V :=
  let sum := fun x => x ^^^ shuffle4E x
  let p0 := clmul 0x00 a b
  let p1 := clmul 0x11 a b
  let p01 := clmul 0x00 (sum a) (sum b)
  let timesX := slli64 1 p1 ||| slli128_8 (srli64 63 p1)
  let d0 := p0 ^^^ p1
  let d1 := (p01 ^^^ d0) ^^^ timesX
  let lo := unpacklo d0 d1
  let hi := unpackhi d0 d1
  let z := hi ^^^ slli64 1 hi
  let gSpill := shuffleEpi8 g (srli64 60 hi)
  (lo ^^^ z) ^^^ (slli64 3 z ^^^ gSpill)

/-- `poly_eval(coeffs, point)`: Horner's rule, constant first. -/
def polyEval (g : V) (coeffs : List V) (point : V) : V :=
  coeffs.foldr (fun c acc => mulF128 g acc point ^^^ c) 0

/-! ## The blocks -/

/-- The entry block's state: the constant table `G_SPILL` at its label, region 0. -/
def S0 : SState := (init [16] [] [(".LCPI319_0", 0)]).withAlign 0 4

sym_block entry := exec X86.Code.F.Multilinear_poly_eval.b0 S0

/-- The loop body's state: the coefficient it reads, 16 bytes ending at RDI + RSI, region 0. -/
def SL : SState := init [16] [] [] [] [(.bin .add .W64 (.reg .rdi) (.reg .rsi), 0, 16)]

sym_block body := exec X86.Code.F.Multilinear_poly_eval.b1 SL

/-! ## One iteration -/

set_option hygiene false in
/-- The machine's value of one iteration as the model's, its carry-less products' halves abstracted so that the XOR
normalization runs on atoms. -/
macro "iteration" h:ident ht:ident : tactic => `(tactic| (
  rw [body] at $h:ident
  simp only [Option.some.injEq, Prod.mk.injEq] at $h:ident
  obtain ⟨h1, -⟩ := $h:ident
  subst h1
  simp only [SState.reg, Option.getD_some, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Reg64.idx] at $ht:ident
  subst $ht:ident
  simp only [Sym.eval, VSym.eval, VUn.apply, VBin.apply, BinOp.apply, low_W64, ext_W64, mulF128, clmul, shuffle4E,
    slli64, srli64, slli128_8, unpacklo, unpackhi, shuffleEpi8, vlow_vext, BitVec.zeroExtend_eq_setWidth]
  rw [hg]
  conv => lhs; rw [BitVec.shuffleBytes_lanes]
  conv => rhs; rw [BitVec.shuffleBytes_lanes]
  lane_simp
  rw [hA0, hA1, hx0, hx1, hs]
  generalize BitVec.extractLsb' 0 64 ((BitVec.extractLsb' 0 64 A).clmul (BitVec.extractLsb' 0 64 X)) = p0l
  generalize BitVec.extractLsb' 64 64 ((BitVec.extractLsb' 0 64 A).clmul (BitVec.extractLsb' 0 64 X)) = p0h
  generalize BitVec.extractLsb' 0 64 ((BitVec.extractLsb' 64 64 A).clmul (BitVec.extractLsb' 64 64 X)) = p1l
  generalize BitVec.extractLsb' 64 64 ((BitVec.extractLsb' 64 64 A).clmul (BitVec.extractLsb' 64 64 X)) = p1h
  generalize BitVec.extractLsb' 64 64 ((BitVec.extractLsb' 0 64 A ^^^ BitVec.extractLsb' 64 64 A).clmul
    (BitVec.extractLsb' 0 64 X ^^^ BitVec.extractLsb' 64 64 X)) = p01h
  generalize BitVec.extractLsb' 0 64 ((BitVec.extractLsb' 0 64 A ^^^ BitVec.extractLsb' 64 64 A).clmul
    (BitVec.extractLsb' 0 64 X ^^^ BitVec.extractLsb' 64 64 X)) = p01l
  simp only [BitVec.or_zero, BitVec.zero_or, BitVec.xor_assoc, BitVec.xor_comm, BitVec.xor_left_comm']
  try ac_rfl))

variable [Labels] {env : Env} {S' : SState} {x : Exit} (G A X : V)
  (hA0 : env.regs .rax = A.extractLsb' 0 64) (hA1 : env.regs .rdx = A.extractLsb' 64 64)
  (hx0 : (env.zmms .mm0).extractLsb' 0 64 = X.extractLsb' 0 64)
  (hx1 : (env.zmms .mm0).extractLsb' 64 64 = X.extractLsb' 64 64)
  (hs : (env.zmms .mm1).extractLsb' 0 64 = X.extractLsb' 0 64 ^^^ X.extractLsb' 64 64)
  (hg : vlow .W128 (env.zmms .mm2) = G)
include hA0 hA1 hx0 hx1 hs hg

/-- **One iteration's RAX**: the low half of the accumulator times the point, plus the coefficient's. -/
theorem body_rax (h : exec X86.Code.F.Multilinear_poly_eval.b1 SL = some (S', x)) {t : Sym}
    (ht : S'.reg .rax = some t) : t.eval env = (mulF128 G A X).extractLsb' 0 64 ^^^ env.load 0 0 8 := by
  iteration h ht

set_option maxHeartbeats 4000000 in
/-- **One iteration's RDX**: the high half. -/
theorem body_rdx (h : exec X86.Code.F.Multilinear_poly_eval.b1 SL = some (S', x)) {t : Sym}
    (ht : S'.reg .rdx = some t) : t.eval env = (mulF128 G A X).extractLsb' 64 64 ^^^ env.load 0 8 8 := by
  iteration h ht

end

end X86.Pilot.PolyEval
