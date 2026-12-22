module

public import ProverAsm.Bus.X64.LayoutTables.EMul.Calls
public import Elf.X64.Sym.LinSpec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.EMul.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MulMul

/-!
# `<E as Mul>::mul`: the reductions and the return

The walk from `c6` (`w6`) sums the products' words, reduces the three pairs, two in vector lanes,
stores the limbs at `out` and returns. Each stored word is `redS` of its pair (`limb0_check` to
`limb2_check`, by `Lin.check`), `reduce` without the high word's top bit, which a carry-less
product of words leaves clear (`eval_redS`, `clmul_high63`); the pairs are Karatsuba's
(`limbs_mul`). `emul_spec`: `<E as Mul>::mul` meets `EMulSpec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.EMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.MulMul
open NativeRustcVm.Field (reduce)

set_option Elab.async false

@[expose] public section

sym_walk w6 := run code (jumpTable code) cuts c6.i c6.S

/-- `a ^^^ b`. -/
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `reduce lo hi` for `hi` with its top bit clear: `v = hi + (hi >> 61) + (hi >> 60)`, then
`lo + v + (v << 1) + (v << 3) + (v << 4)`. -/
def redS (lo hi : Sym) : Sym :=
  let v := xorS hi (xorS (.bin .shr .W64 hi (.lit 61)) (.bin .shr .W64 hi (.lit 60)))
  xorS (xorS (xorS (xorS lo v) (.bin .shl .W64 v (.lit 1))) (.bin .shl .W64 v (.lit 3)))
    (.bin .shl .W64 v (.lit 4))

/-- The word the walk stores at `out`'s offset `off`. -/
def storeT (off : Nat) : Sym := ((findWrite 1 off w6.S0.mem).map (·.1)).getD (.lit 0)

theorem store0 : ∀ t < 8, findWrite 1 (0 + t) w6.S0.mem = some (storeT 0, t) := by decide +kernel

theorem store1 : ∀ t < 8, findWrite 1 (8 + t) w6.S0.mem = some (storeT 8, t) := by decide +kernel

theorem store2 : ∀ t < 8, findWrite 1 (16 + t) w6.S0.mem = some (storeT 16, t) := by decide +kernel

/-- **Limb 0**: `p0 + p1 + p2 + e3`, reduced. -/
theorem limb0_check :
    Lin.check 64 (storeT 0) (redS (xorS (xorS (xorS (.var 24) (.var 26)) (.var 28)) (.var 34))
      (xorS (xorS (xorS (.var 25) (.var 27)) (.var 29)) (.var 35))) = true := by
  decide +kernel

/-- **Limb 1**: `p0 + e1 + e3`, reduced. -/
theorem limb1_check :
    Lin.check 64 (storeT 8) (redS (xorS (xorS (.var 24) (.var 30)) (.var 34))
      (xorS (xorS (.var 25) (.var 31)) (.var 35))) = true := by
  decide +kernel

/-- **Limb 2**: `p0 + p1 + e2`, reduced. -/
theorem limb2_check :
    Lin.check 64 (storeT 16) (redS (xorS (xorS (.var 24) (.var 26)) (.var 32))
      (xorS (xorS (.var 25) (.var 27)) (.var 33))) = true := by
  decide +kernel

/-- The return: to the return address, the callee-saved registers restored, the writes `out`'s. -/
theorem exit_ok : exitOk 128 c6.toCut w6.S0 (.var 16) [(1, 0, 24)] = true := by decide +kernel

/-- `redS` is `reduce` when the high word's top bit is clear. -/
theorem eval_redS [Kraken.Labels] (env : Env) (lo hi : Sym) (h : hi.eval env >>> 63 = 0#64) :
    (redS lo hi).eval env = reduce (lo.eval env) (hi.eval env) := by
  simp only [redS, xorS, Sym.eval, Lin.xor_apply, Lin.shr_apply _ (show 61 < 64 by decide),
    Lin.shr_apply _ (show 60 < 64 by decide), Lin.shl_apply _ (show 1 < 64 by decide),
    Lin.shl_apply _ (show 3 < 64 by decide), Lin.shl_apply _ (show 4 < 64 by decide), reduce, h,
    BitVec.zero_xor]

section
variable [Host] {k S Sc : Nat} {m0 : MachineData} {x y : E}

/-- A stored limb: its eight bytes at `out`'s offset `8j`. -/
theorem limb_at {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    (hr1 : env.regions[1]? = some (reg m0 .rdi, 24)) {j : Fin 3} {v : Sym} {w : BitVec 64}
    (hw : ∀ t < 8, findWrite 1 (8 * j.val + t) Sy.mem = some (v, t)) (hv : v.eval env = w) :
    UsizeAt d.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * j.val)) w.toNat := by
  refine usizeAt_of_bytes fun t ht => ?_
  rw [word_at hm hr1 (by omega) hw t ht, hv]

/-- **From `c6` to the return**: `x * y` at `out`. -/
theorem c6_step (hp : Placed code k) (hpre : EMulPre S x y m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 128 (Out S m0) NoH c6 (PAt S m0 x y 6) g st) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EMulPost S x y m0 st.data) st := by
  obtain ⟨⟨hdf, hsame⟩, hl, hpr⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w6 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := c6.envAt k g st.data
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc exit_ok
  have hoO := hpre.2.2.2.2.2.2.1
  have hr1 : env.regions[1]? = some (reg m0 .rdi, 24) := by
    have hr : env.regions[1]? = (c6.rs[1]?).map fun p => (g p.1, p.2) := Cut.regions_get _ _ 1
    rw [hr]
    show some (g 5, 24) = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have hw : writesWithin w6.S0 [(1, 0, 24)] = true := by
    have h := exit_ok
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hlimbs := limbs_mul hl hpr
  have hz : ∀ j < 6, g (25 + 2 * j) >>> 63 = 0#64 := fun j hj => by
    rw [(hpr j hj).2]
    exact clmul_high63 _ _
  have hv0 : (storeT 0).eval env = (x * y).c0.lane.toBitVec := by
    rw [Lin.eval_eq_of_check limb0_check env, eval_redS]
    · simp only [xorS, Sym.eval, Lin.xor_apply]
      exact hlimbs.1
    · simp only [xorS, Sym.eval, Lin.xor_apply, BitVec.ushiftRight_xor_distrib]
      rw [show env.vars 25 = g 25 from rfl, show env.vars 27 = g 27 from rfl, show env.vars 29 = g 29 from rfl,
        show env.vars 35 = g 35 from rfl, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 5 (by decide)]
      rfl
  have hv1 : (storeT 8).eval env = (x * y).c1.lane.toBitVec := by
    rw [Lin.eval_eq_of_check limb1_check env, eval_redS]
    · simp only [xorS, Sym.eval, Lin.xor_apply]
      exact hlimbs.2.1
    · simp only [xorS, Sym.eval, Lin.xor_apply, BitVec.ushiftRight_xor_distrib]
      rw [show env.vars 25 = g 25 from rfl, show env.vars 31 = g 31 from rfl, show env.vars 35 = g 35 from rfl,
        hz 0 (by decide), hz 3 (by decide), hz 5 (by decide)]
      rfl
  have hv2 : (storeT 16).eval env = (x * y).c2.lane.toBitVec := by
    rw [Lin.eval_eq_of_check limb2_check env, eval_redS]
    · simp only [xorS, Sym.eval, Lin.xor_apply]
      exact hlimbs.2.2
    · simp only [xorS, Sym.eval, Lin.xor_apply, BitVec.ushiftRight_xor_distrib]
      rw [show env.vars 25 = g 25 from rfl, show env.vars 27 = g 27 from rfl, show env.vars 33 = g 33 from rfl,
        hz 0 (by decide), hz 1 (by decide), hz 4 (by decide)]
      rfl
  refine .done _ ⟨h1, h2, h3, esAt_of_limbs hoO.1 fun j => ?_, ?_, (hm.df).trans hdf⟩
  · match j with
    | 0 => exact limb_at hm hr1 (j := 0) store0 hv0
    | 1 => exact limb_at hm hr1 (j := 1) store1 hv1
    | 2 => exact limb_at hm hr1 (j := 2) store2 hv2
  · refine (hsame.trans (hm.sameOutside_within hA.wf hw)).mono fun a h => h.elim .inr fun h => .inl ?_
    obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hoO.1
    unfold NoWrap at hnw
    simp only at ha1 ha2
    rw [inRange_iff hnw]
    omega

/-- **`<verifier::field::E as Mul>::mul` meets its contract**, with `clmul`'s for `Sc` bytes of
stack and `Sc + 128` bytes for the product. -/
theorem emul_spec (hp : Placed code k) (hc : ClmulSpec Sc) (hS : Sc + 128 ≤ S) : EMulSpec S := by
  intro x y m0 hpre
  have hl : Kraken.label! eMulLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hc hpre hS) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c1_step hp hc hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c2_step hp hc hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c3_step hp hc hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c4_step hp hc hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (c5_step hp hc hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact c6_step hp hpre hA

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.EMul.emul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emul_spec

end ProverAsm.Bus.X64.LayoutTables.EMul
