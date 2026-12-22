module

public import NativeRustcVmArm.Field.EWMul.Exec
public import NativeRustcVmArm.Field.EWMem
public import NativeRustcVmArm.Field.RustSym
public import NativeRustcVm.Field.EW
public meta import NativeRustcVmArm.Field.RustSym

/-! # Folding and reducing the six carry-less products -/

namespace NativeRustcVmArm.Field.EWMul

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWMul
open NativeRustcVm.Field NativeVm.Model
open NativeRustcVm (EWAt)

@[expose] public section

abbrev lane (m : MachineData) (r : XReg) : BitVec 64 := (m.regs.getXReg r).toBitVec

/-- The diagonal and mixed products, in call order. -/
abbrev P0 (a b : EW) := clmul a.c0.toBitVec b.c0.toBitVec
abbrev P1 (a b : EW) := clmul a.c1.toBitVec b.c1.toBitVec
abbrev P2 (a b : EW) := clmul a.c2.toBitVec b.c2.toBitVec
abbrev E1 (a b : EW) := clmul (a.c0.toBitVec ^^^ a.c1.toBitVec) (b.c0.toBitVec ^^^ b.c1.toBitVec)
abbrev E2 (a b : EW) := clmul (a.c0.toBitVec ^^^ a.c2.toBitVec) (b.c0.toBitVec ^^^ b.c2.toBitVec)
abbrev E3 (a b : EW) := clmul (a.c1.toBitVec ^^^ a.c2.toBitVec) (b.c1.toBitVec ^^^ b.c2.toBitVec)

/-- The low halves that remain spilled at the start of the final block. -/
abbrev Spill (m0 m : MachineData) (i : Nat) (w : BitVec 64) : Prop :=
  NativeRustcVm.WordAt m.dmem (stackBelow m0 128 + BitVec.ofNat 64 i) (UInt64.ofBitVec w)

end

/-- The high word of a 64 by 64 carry-less product has 63 bits. -/
private theorem high63 (a b : BitVec 64) : (clmul a b).2 >>> 63 = 0#64 := by
  change ((clmulLow a.reverse b.reverse).reverse >>> 1) >>> 63 = 0#64
  rw [← BitVec.shiftRight_add, BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 1 + 63)]

private theorem reduce63 (lo hi : BitVec 64) (h : hi >>> 63 = 0#64) :
    let v := hi ^^^ (hi >>> 61 ^^^ hi >>> 60)
    lo ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4) = reduce lo hi := by
  simp only [reduce, h, BitVec.zero_xor]

/-- rustc's order of the XORs and shifts in a limb reduction. -/
private def red (first rest hi : Sym) (swap : Bool) : Sym :=
  let v := xorS (xorS (.un (.ubfm 60 63) .W64 hi) (shrS hi 61)) hi
  let x := xorS (xorS first (shlS v (if swap then 3 else 1))) (shlS v (if swap then 1 else 3))
  xorS (xorS x (shlS v 4)) (xorS rest v)

private def x3 (x y z : Sym) : Sym := xorS (xorS x y) z
private def x4 (x y z w : Sym) : Sym := xorS (x3 x y z) w
private def p0l : Sym := .load 0 24 8
private def p1l : Sym := .load 0 16 8
private def p2l : Sym := .load 0 8 8
private def e1l : Sym := .load 0 0 8
private def p0h : Sym := .reg .X22
private def p1h : Sym := .reg .X29
private def p2h : Sym := .reg .X21
private def e1h : Sym := .reg .X20
private def e2l : Sym := .reg .X25
private def e2h : Sym := .reg .X26
private def e3l : Sym := .reg .X0
private def e3h : Sym := .reg .X1

private def res0 : Sym := red p2l (x3 p0l p1l e3l) (x4 p0h p2h p1h e3h) true
private def res1 : Sym := red e1l (xorS p0l e3l) (x3 p0h e1h e3h) false
private def res2 : Sym := red e2l (xorS p0l p1l) (x3 p0h p1h e2h) false

private theorem eval_red [Labels] (env : Env) (first rest hi : Sym) (swap : Bool)
    (h : hi.eval env >>> 63 = 0#64) :
    (red first rest hi swap).eval env = reduce (first.eval env ^^^ rest.eval env) (hi.eval env) := by
  rw [← reduce63 _ _ h]
  have hv : (hi.eval env >>> 60 ^^^ hi.eval env >>> 61) ^^^ hi.eval env =
      hi.eval env ^^^ (hi.eval env >>> 61 ^^^ hi.eval env >>> 60) := by ac_rfl
  cases swap <;>
    simp only [red, xorS, shlS, shrS, Sym.eval, eor_apply, lsl_apply, lsr_apply, ite_true, Bool.false_eq_true,
      ite_false, ubfm_lsr _ 60 (by native_decide)] <;>
    rw [hv] <;> ac_rfl

private theorem xor3_63 (a b c : BitVec 64) (ha : a >>> 63 = 0#64) (hb : b >>> 63 = 0#64)
    (hc : c >>> 63 = 0#64) : (a ^^^ b ^^^ c) >>> 63 = 0#64 := by
  simp only [BitVec.ushiftRight_xor_distrib, ha, hb, hc, BitVec.zero_xor]

private theorem xor4_63 (a b c d : BitVec 64) (ha : a >>> 63 = 0#64) (hb : b >>> 63 = 0#64)
    (hc : c >>> 63 = 0#64) (hd : d >>> 63 = 0#64) : (a ^^^ b ^^^ c ^^^ d) >>> 63 = 0#64 := by
  simp only [BitVec.ushiftRight_xor_distrib, ha, hb, hc, hd, BitVec.zero_xor]

/-- The reduction block writes the product of the original operands. -/
public theorem reduced [Labels] {m0 m m' : MachineData} {base : BitVec 64} {s : SState}
    {a b : EW} (he : exec b6 (loadS .X19) = some (s, .ret))
    (hm : Match (dataEnv m0 m 128 base 24) s m')
    (hp0l : Spill m0 m 24 (P0 a b).1) (hp1l : Spill m0 m 16 (P1 a b).1)
    (hp2l : Spill m0 m 8 (P2 a b).1) (he1l : Spill m0 m 0 (E1 a b).1)
    (hp0h : lane m .X22 = (P0 a b).2) (hp1h : lane m .X29 = (P1 a b).2)
    (hp2h : lane m .X21 = (P2 a b).2) (he1h : lane m .X20 = (E1 a b).2)
    (he2l : lane m .X25 = (E2 a b).1) (he2h : lane m .X26 = (E2 a b).2)
    (he3l : lane m .X0 = (E3 a b).1) (he3h : lane m .X1 = (E3 a b).2) :
    EWAt m'.dmem base (a * b) := by
  let env := dataEnv m0 m 128 base 24
  have eres (r : XReg) : env.regs r = lane m r := rfl
  have p0 := load_word (env := env) (r := 0) hp0l
  have p1 := load_word (env := env) (r := 0) hp1l
  have p2 := load_word (env := env) (r := 0) hp2l
  have e1 := load_word (env := env) (r := 0) he1l
  have h0 := wordAt_write hm (r := 1) (o := 0) (v := res0) rfl (by native_decide)
    (by rw [run_b6] at he; cases he; native_decide)
  have h1 := wordAt_write hm (r := 1) (o := 8) (v := res1) rfl (by native_decide)
    (by rw [run_b6] at he; cases he; native_decide)
  have h2 := wordAt_write hm (r := 1) (o := 16) (v := res2) rfl (by native_decide)
    (by rw [run_b6] at he; cases he; native_decide)
  have vz0 : (x4 p0h p2h p1h e3h).eval env >>> 63 = 0#64 := by
    simp only [x3, x4, xorS, p0h, p2h, p1h, e3h, Sym.eval, eor_apply, eres, hp0h, hp2h, hp1h, he3h]
    exact xor4_63 _ _ _ _ (high63 _ _) (high63 _ _) (high63 _ _) (high63 _ _)
  have vz1 : (x3 p0h e1h e3h).eval env >>> 63 = 0#64 := by
    simp only [x3, xorS, p0h, e1h, e3h, Sym.eval, eor_apply, eres, hp0h, he1h, he3h]
    exact xor3_63 _ _ _ (high63 _ _) (high63 _ _) (high63 _ _)
  have vz2 : (x3 p0h p1h e2h).eval env >>> 63 = 0#64 := by
    simp only [x3, xorS, p0h, p1h, e2h, Sym.eval, eor_apply, eres, hp0h, hp1h, he2h]
    exact xor3_63 _ _ _ (high63 _ _) (high63 _ _) (high63 _ _)
  have ev0 : res0.eval env = reduce ((P0 a b).1 ^^^ (P1 a b).1 ^^^ (P2 a b).1 ^^^ (E3 a b).1)
      ((P0 a b).2 ^^^ (P1 a b).2 ^^^ (P2 a b).2 ^^^ (E3 a b).2) := by
    rw [res0, eval_red _ _ _ _ _ vz0]
    simp only [x3, x4, xorS, p2l, p0l, p1l, e3l, p0h, p2h, p1h, e3h, Sym.eval, eor_apply,
      p0, p1, p2, eres, he3l, hp0h, hp1h, hp2h, he3h]
    have hlo (p q r s : BitVec 64) : r ^^^ (p ^^^ q ^^^ s) = p ^^^ q ^^^ r ^^^ s := by ac_rfl
    have hhi (p q r s : BitVec 64) : p ^^^ r ^^^ q ^^^ s = p ^^^ q ^^^ r ^^^ s := by ac_rfl
    rw [hlo, hhi (P0 a b).2 (P1 a b).2 (P2 a b).2 (E3 a b).2]
  have ev1 : res1.eval env = reduce ((P0 a b).1 ^^^ (E1 a b).1 ^^^ (E3 a b).1)
      ((P0 a b).2 ^^^ (E1 a b).2 ^^^ (E3 a b).2) := by
    rw [res1, eval_red _ _ _ _ _ vz1]
    simp only [x3, xorS, e1l, p0l, e3l, p0h, e1h, e3h, Sym.eval, eor_apply,
      p0, e1, eres, he3l, hp0h, he1h, he3h]
    congr 1
    ac_rfl
  have ev2 : res2.eval env = reduce ((P0 a b).1 ^^^ (P1 a b).1 ^^^ (E2 a b).1)
      ((P0 a b).2 ^^^ (P1 a b).2 ^^^ (E2 a b).2) := by
    rw [res2, eval_red _ _ _ _ _ vz2]
    simp only [x3, xorS, e2l, p0l, p1l, p0h, p1h, e2h, Sym.eval, eor_apply,
      p0, p1, eres, he2l, hp0h, hp1h, he2h]
    congr 1
    ac_rfl
  have hword := ewMul_eq a.c0.toBitVec a.c1.toBitVec a.c2.toBitVec b.c0.toBitVec b.c1.toBitVec b.c2.toBitVec
  simp only [UInt64.ofBitVec_toBitVec] at hword
  change ewMul _ _ _ _ _ _ = ((a * b).c0.toBitVec, (a * b).c1.toBitVec, (a * b).c2.toBitVec) at hword
  have hsimple (p q r s t u : BitVec 64) :
      (p ^^^ q ^^^ r ^^^ u, p ^^^ s ^^^ u, p ^^^ q ^^^ t) =
      (p ^^^ (u ^^^ q ^^^ r), (s ^^^ p ^^^ q) ^^^ (u ^^^ q ^^^ r) ^^^ r,
        (t ^^^ p ^^^ r ^^^ q) ^^^ r) := by
    simp only [Prod.mk.injEq]
    refine ⟨by ac_rfl, ?_, ?_⟩
    · have h : (s ^^^ p ^^^ q) ^^^ (u ^^^ q ^^^ r) ^^^ r =
          (p ^^^ s ^^^ u) ^^^ (q ^^^ q) ^^^ (r ^^^ r) := by ac_rfl
      rw [h, BitVec.xor_self, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_zero]
    · have h : (t ^^^ p ^^^ r ^^^ q) ^^^ r = (p ^^^ q ^^^ t) ^^^ (r ^^^ r) := by ac_rfl
      rw [h, BitVec.xor_self, BitVec.xor_zero]
  have hfold : (reduce ((P0 a b).1 ^^^ (P1 a b).1 ^^^ (P2 a b).1 ^^^ (E3 a b).1)
        ((P0 a b).2 ^^^ (P1 a b).2 ^^^ (P2 a b).2 ^^^ (E3 a b).2),
      reduce ((P0 a b).1 ^^^ (E1 a b).1 ^^^ (E3 a b).1)
        ((P0 a b).2 ^^^ (E1 a b).2 ^^^ (E3 a b).2),
      reduce ((P0 a b).1 ^^^ (P1 a b).1 ^^^ (E2 a b).1)
        ((P0 a b).2 ^^^ (P1 a b).2 ^^^ (E2 a b).2)) =
      ((a * b).c0.toBitVec, (a * b).c1.toBitVec, (a * b).c2.toBitVec) := by
    rw [← hword]
    have hl := hsimple (P0 a b).1 (P1 a b).1 (P2 a b).1 (E1 a b).1 (E2 a b).1 (E3 a b).1
    have hh := hsimple (P0 a b).2 (P1 a b).2 (P2 a b).2 (E1 a b).2 (E2 a b).2 (E3 a b).2
    simp only [Prod.mk.injEq] at hl hh
    rw [hl.1, hh.1, hl.2.1, hh.2.1, hl.2.2, hh.2.2]
    rfl
  simp only [Prod.mk.injEq] at hfold
  change NativeRustcVm.WordAt m'.dmem (base + 0#64) (UInt64.ofBitVec (res0.eval env)) at h0
  change NativeRustcVm.WordAt m'.dmem (base + 8#64) (UInt64.ofBitVec (res1.eval env)) at h1
  change NativeRustcVm.WordAt m'.dmem (base + 16#64) (UInt64.ofBitVec (res2.eval env)) at h2
  rw [BitVec.add_zero, ev0, hfold.1, UInt64.ofBitVec_toBitVec] at h0
  rw [ev1, hfold.2.1, UInt64.ofBitVec_toBitVec] at h1
  rw [ev2, hfold.2.2, UInt64.ofBitVec_toBitVec] at h2
  exact NativeRustcVm.ewAt_iff.mpr ⟨h0, h1, h2⟩

end NativeRustcVmArm.Field.EWMul
