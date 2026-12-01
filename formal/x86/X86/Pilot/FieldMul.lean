module

public import X86.Sym
public import X86.Sym.LaneSimp
public import X86.Sym.XorNorm
public import X86.Model.Lanes
public import X86.Spec.Mem
public import X86.Sym.Jump
public import X86.Code.F.Field_mul_34eb0621
public import X86.Code.F.X86_mul_b93ad682
public meta import X86.Code.F.X86_mul_b93ad682
public meta import X86.Sym

/-!
# Pilot: `field::mul`

`field::mul(a, b)` (`crates/stable_prover/primitives/src/field/mod.rs`), a tail jump to `lanes::x86::mul`: `a` in
RSI:RDI, `b` in RCX:RDX, the product in RDX:RAX. `specX`: `lanes::x86::mul` returns the model's product
(`X86.Model.mulF128`), leaves data memory as it was and keeps the callee-saved registers: what a caller needs to go on.
`spec`: the same at `field::mul`.
-/

namespace X86.Pilot.FieldMul

open X86.Sym X86.Model X86.Code.F.X86_mul_b93ad682

@[expose] public section

/-- The state at the entry: the constant table `G_SPILL` at its label, region 0, 16-byte aligned; the return
address at RSP, region 1. -/
def S0 : SState := (init [16, 8] [(.rsp, .ptr 1 0)] [(".LCPI.X86_mul_b93ad682.0", 0)]).withAlign 0 4

sym_block run := exec b0 S0

set_option hygiene false in
/-- The machine's value as the model's: lanes to scalars, then XORs to a normal form. -/
macro "product" h:ident ht:ident : tactic => `(tactic| (
  rw [run] at $h:ident
  simp only [Option.some.injEq, Prod.mk.injEq] at $h:ident
  obtain ⟨h1, -⟩ := $h:ident
  subst h1
  simp only [SState.reg, Option.getD_some, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Reg64.idx] at $ht:ident
  subst $ht:ident
  simp only [Sym.eval, VSym.eval, VUn.apply, VBin.apply, BinOp.apply, low_W64, ext_W64, mulF128, clmul, shuffle4E,
    slli64, srli64, slli128_8, unpacklo, unpackhi, shuffleEpi8, vlow_vext, BitVec.zeroExtend_eq_setWidth, gOf, pair]
  conv => lhs; rw [BitVec.shuffleBytes_lanes]
  conv => rhs; rw [BitVec.shuffleBytes_lanes]
  lane_simp
  simp only [BitVec.or_zero, BitVec.zero_or, xorNorm]))

/-- The table, as the block reads it. -/
def gOf [Labels] (env : Env) : V := env.load 0 8 8 ++ env.load 0 0 8

/-- `a`, RSI:RDI. -/
def aOf [Labels] (env : Env) : V := pair (env.regs .rsi) (env.regs .rdi)

/-- `b`, RCX:RDX. -/
def bOf [Labels] (env : Env) : V := pair (env.regs .rcx) (env.regs .rdx)

section
variable [Labels] {env : Env} {S' : SState} {x : Exit}

/-- **RAX**: the product's low half. -/
theorem run_rax (h : exec b0 S0 = some (S', x)) {t : Sym} (ht : S'.reg .rax = some t) :
    t.eval env = (mulF128 (gOf env) (aOf env) (bOf env)).extractLsb' 0 64 := by
  simp only [aOf, bOf]
  product h ht

/-- **RDX**: the product's high half. -/
theorem run_rdx (h : exec b0 S0 = some (S', x)) {t : Sym} (ht : S'.reg .rdx = some t) :
    t.eval env = (mulF128 (gOf env) (aOf env) (bOf env)).extractLsb' 64 64 := by
  simp only [aOf, bOf]
  product h ht

end

/-! ## The contract -/

section
variable [XHostV]

/-- Where `G_SPILL` is. -/
def tableAddr : BitVec 64 := (Labels.label ".LCPI.X86_mul_b93ad682.0").toBitVec

/-- `a`, RSI:RDI, and `b`, RCX:RDX, at the entry. -/
def a (m : MachineData) : V := pair (reg m .rsi) (reg m .rdi)
def b (m : MachineData) : V := pair (reg m .rcx) (reg m .rdx)

/-- The product. -/
def prod (m : MachineData) : V := mulF128 (word128 m.dmem tableAddr) (a m) (b m)

/-- The precondition: `G_SPILL` mapped and 16-byte aligned, the return address mapped, apart, neither wrapping
around. -/
def Pre (m : MachineData) : Prop :=
  Mapped m.dmem tableAddr 16 ∧ NoWrap tableAddr 16 ∧ tableAddr.toNat % 2 ^ 4 = 0 ∧
  Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8 ∧ Apart tableAddr 16 (rspOf m) 8

/-- The postcondition: the product in RDX:RAX, data memory as it was, the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = (prod m).extractLsb' 0 64 ∧ reg m' .rdx = (prod m).extractLsb' 64 64 ∧ m'.dmem = m.dmem ∧
    Saved m m'

/-- **The contract**: placed anywhere, `lanes::x86::mul` returns the product. -/
theorem specX {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hmT, hnT, haT, hmS, hnS, hTS⟩ := hpre
  let R : List (BitVec 64 × Nat) := [(tableAddr, 16), (rspOf m, 8)]
  have hwf : (Env.ofMachine m R).WF :=
    Env.wf_of ⟨⟨hmT, hnT⟩, ⟨hmS, hnS⟩, trivial⟩ (by simp [R, List.pairwise_cons, hTS])
  have hm0 : Match (Env.ofMachine m R) (init [16, 8] [(.rsp, .ptr 1 0)] [(".LCPI.X86_mul_b93ad682.0", 0)]) m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm.trans rfl, trivial⟩ ⟨rfl, trivial⟩ trivial
      trivial
  have hm : Match (Env.ofMachine m R) S0 m := hm0.withAlign (r := 0) haT
  have hk := hp.block b0_in_code (List.cons_ne_nil _ _)
  have hg : gOf (Env.ofMachine m R) = word128 m.dmem tableAddr := by
    unfold gOf word128
    rw [load_eq (r := 0) rfl hmT (by decide), load_eq (r := 0) rfl hmT (by decide), BitVec.add_zero]
  refine exec_then hk (fun _ hj => ExtOkAt.of_code hk (by decide +kernel) hj) run hwf (fun l h => by cases h) hm
    fun st hm' hpc => .done _ ⟨?_, ?_, ?_⟩
  · -- `ret` to the address at RSP.
    simp only [PcOk, Sym.eval] at hpc
    rw [hpc, load_eq (r := 1) rfl hmS (by decide), BitVec.add_zero]
    rfl
  · exact (hm'.regs .rsp _ rfl).trans rfl
  · have hd : st.data.dmem = m.dmem := Match.dmem_eq hm' hwf rfl
    refine ⟨?_, ?_, hd, fun r hr => ?_, fun p h => by rw [hd]; exact h, hm'.df⟩
    · rw [prod, ← hg]
      exact (hm'.regs .rax _ rfl).trans (run_rax run rfl)
    · rw [prod, ← hg]
      exact (hm'.regs .rdx _ rfl).trans (run_rdx run rfl)
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr <;> exact (hm'.regs _ _ rfl).trans rfl

/-- **The contract** at `field::mul`, a tail jump to `lanes::x86::mul`, both placed anywhere. -/
theorem spec {k k' : Nat} (hp : Placed X86.Code.F.Field_mul_34eb0621.code k) (hx : Placed code k') :
    Spec (Host.addrOf k) Pre Post := by
  have hs := specX hx
  rw [← Nat.add_zero k', ← hx.label entry_at] at hs
  have hk := hp.1
  rw [show X86.Code.F.Field_mul_34eb0621.code = (.label X86.Code.F.Field_mul_34eb0621.sym : Directive) ::
    Sym.jmpD sym :: [] from rfl] at hk
  exact Sym.Spec.of_tail hk hs

end

end

end X86.Pilot.FieldMul
