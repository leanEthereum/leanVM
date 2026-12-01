module

public import X86.Sym
public import X86.Sym.LaneSimp
public import X86.Sym.XorNorm
public import X86.Model.Lanes
public import X86.Spec.Mem
public import X86.Spec.Word
public import X86.Code.F.Multilinear_poly_eval_b6010970
public meta import X86.Code.F.Multilinear_poly_eval_b6010970
public meta import X86.Sym

/-!
# Pilot: `multilinear::poly_eval`, a loop

`poly_eval(coeffs, point)` (`crates/stable_prover/primitives/src/multilinear.rs`): Horner's rule over the
coefficients, constant first, in `F128`, its multiplication `lanes::mul` inlined (`X86.Model.mulF128`).
-/

namespace X86.Pilot.PolyEval

open X86.Sym X86.Model

@[expose] public section

/-- `poly_eval(coeffs, point)`: Horner's rule, constant first. -/
def polyEval (g : V) (coeffs : List V) (point : V) : V :=
  coeffs.foldr (fun c acc => mulF128 g acc point ^^^ c) 0

/-! ## The blocks -/

/-- The entry block's state: the constant table `G_SPILL` at its label, region 0. -/
def S0 : SState := (init [16] [] [(".LCPI.Leaves_4f5325c5.5", 0)]).withAlign 0 4

sym_block entry := exec X86.Code.F.Multilinear_poly_eval_b6010970.b0 S0

/-- The loop body's state: the coefficient it reads, 16 bytes ending at RDI + RSI, region 0. -/
def SL : SState := init [16] [] [] [] [(.bin .add .W64 (.reg .rdi) (.reg .rsi), 0, 16)]

sym_block body := exec X86.Code.F.Multilinear_poly_eval_b6010970.b1 SL

/-- The `ret` block's state: the return address at RSP, region 0. -/
def SR : SState := init [8] [(.rsp, .ptr 0 0)]

sym_block exit := exec X86.Code.F.Multilinear_poly_eval_b6010970.b2 SR

/-! ## One iteration -/

set_option hygiene false in
/-- The machine's value of one iteration as the model's: lanes to scalars, then XORs to a normal form. -/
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
  simp only [BitVec.or_zero, BitVec.zero_or, xorNorm]))

section
variable [Labels] {env : Env} {S' : SState} {x : Exit} (G A X : V)
  (hA0 : env.regs .rax = A.extractLsb' 0 64) (hA1 : env.regs .rdx = A.extractLsb' 64 64)
  (hx0 : (env.zmms .mm0).extractLsb' 0 64 = X.extractLsb' 0 64)
  (hx1 : (env.zmms .mm0).extractLsb' 64 64 = X.extractLsb' 64 64)
  (hs : (env.zmms .mm1).extractLsb' 0 64 = X.extractLsb' 0 64 ^^^ X.extractLsb' 64 64)
  (hg : vlow .W128 (env.zmms .mm2) = G)
include hA0 hA1 hx0 hx1 hs hg

end


/-! ## The loop -/

open X86.Code.F.Multilinear_poly_eval_b6010970

section
variable [XHostV]

/-- Where `G_SPILL` is. -/
def tableAddr : BitVec 64 := (Labels.label ".LCPI.Leaves_4f5325c5.5").toBitVec

/-- The coefficients, RSI of them from RDI. -/
def coeffs (m : MachineData) : List V :=
  (List.range (reg m .rsi).toNat).map fun i => word128 m.dmem (reg m .rdi + BitVec.ofNat 64 (16 * i))

/-- The point, RDX then RCX. -/
def point (m : MachineData) : V := reg m .rcx ++ reg m .rdx

/-- The accumulator once the coefficients from `j` are read. -/
def acc (m : MachineData) (j : Nat) : V := polyEval (word128 m.dmem tableAddr) ((coeffs m).drop j) (point m)

/-- The precondition: `n ≥ 1` coefficients, mapped from RDI; `G_SPILL` mapped and 16-byte aligned; the return
address mapped; none wrapping around. -/
def Pre (m : MachineData) : Prop :=
  let n := (reg m .rsi).toNat
  1 ≤ n ∧ 16 * n < 2 ^ 64 ∧ Mapped m.dmem (reg m .rdi) (16 * n) ∧ NoWrap (reg m .rdi) (16 * n) ∧
  Mapped m.dmem tableAddr 16 ∧ NoWrap tableAddr 16 ∧ tableAddr.toNat % 2 ^ 4 = 0 ∧
  Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8

/-- The invariant at the loop's head, `j` coefficients still to read. -/
def Inv (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b1Offset) ∧ 1 ≤ j ∧ j ≤ (reg m .rsi).toNat ∧
  reg st.data .rsi = BitVec.ofNat 64 (16 * j) ∧ reg st.data .rdi = reg m .rdi ∧ rspOf st.data = rspOf m ∧
  st.data.dmem = m.dmem ∧ reg st.data .rax = (acc m j).extractLsb' 0 64 ∧
  reg st.data .rdx = (acc m j).extractLsb' 64 64 ∧
  (st.data.zmms.get512 .mm0).extractLsb' 0 64 = (point m).extractLsb' 0 64 ∧
  (st.data.zmms.get512 .mm0).extractLsb' 64 64 = (point m).extractLsb' 64 64 ∧
  (st.data.zmms.get512 .mm1).extractLsb' 0 64 = (point m).extractLsb' 0 64 ^^^ (point m).extractLsb' 64 64 ∧
  vlow .W128 (st.data.zmms.get512 .mm2) = word128 m.dmem tableAddr

/-- Where the loop leaves: at `ret`, the result in RAX and RDX. -/
def AtRet (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b2Offset) ∧ rspOf st.data = rspOf m ∧ st.data.dmem = m.dmem ∧
  reg st.data .rax = (acc m 0).extractLsb' 0 64 ∧ reg st.data .rdx = (acc m 0).extractLsb' 64 64

/-- One step of Horner's rule. -/
theorem acc_pred (m : MachineData) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ (reg m .rsi).toNat) :
    acc m (j - 1) = mulF128 (word128 m.dmem tableAddr) (acc m j) (point m) ^^^
      word128 m.dmem (reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))) := by
  have hl : j - 1 < (coeffs m).length := by simp [coeffs]; omega
  unfold acc
  rw [List.drop_eq_getElem_cons hl, show j - 1 + 1 = j by omega]
  simp [polyEval, coeffs]

/-- The coefficient iteration `j` reads: mapped, apart from wrapping around. -/
theorem coeff_mapped {m : MachineData} (hpre : Pre m) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ (reg m .rsi).toNat) :
    Mapped m.dmem (reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))) 16 ∧
      NoWrap (reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))) 16 := by
  obtain ⟨-, hn, hmap, hnw, -⟩ := hpre
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← add_ofNat_add]
    exact hmap _ (by omega)
  · unfold NoWrap at hnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The postcondition: RAX and RDX the halves of `poly_eval(coeffs, point)`. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = (acc m 0).extractLsb' 0 64 ∧ reg m' .rdx = (acc m 0).extractLsb' 64 64

end

end

end X86.Pilot.PolyEval
