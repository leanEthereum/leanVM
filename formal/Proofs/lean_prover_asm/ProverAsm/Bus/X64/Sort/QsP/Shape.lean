module

public import ProverAsm.Bus.X64.Sort.QsP.Facts
public import ProverAsm.Bus.X64.Sort.QsL.PivStep

/-!
# `quicksort<(usize, Placement)>` as a Lomuto `quicksort`

- `sP`: the shape of `QsL`'s cuts for this function, from the registers and words of `QsP.Cuts`.
- `EP`: its element, `TripleAt`, 24 bytes, the key `index` the word at `16`.
- `sP_ok`: the shape's facts: the copy's alignment (`bd0_ok`), the code's addresses of the median's candidates, of the
  element at the left count and of the one at the count.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- The shape. -/
def sP : QsL.Shape where
  sz := 24
  ko := 16
  vBOf := vBOf
  vCOf := vCOf
  leftA := leftA
  cntA := cntA
  nSz := .bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8))
    (.lit 2))
  cntOf := QsL.carryCnt
  bounds := bd0
  iLp := 50
  iM3 := 86
  iAn := 90
  iPl := 94
  iPe := 193
  iMl := 124
  iMe := 223
  iTl := 148
  iTe := 247
  iFs := 163
  iRq := 188
  iFe := 29
  lpR := loopR ++ [(.r13, .var 23)]
  m3R := loopR ++ [(.r13, .var 23), (.rax, .var 28)]
  anR := loopR ++ [(.r13, .var 23), (.rax, .var 24)]
  plR := loopR ++ [(.r13, .var 23), (.rax, .var 24)]
  mlR := loopR ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 32), (.rdx, .var 33), (.r11, .var 34),
    (.r10, .var 35)]
  meR := loopR ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 32), (.rsi, .var 33), (.r11, .var 34),
    (.r10, .var 35)]
  tlR := loopR ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 37), (.rdx, .var 33), (.r8, .var 38),
    (.r9, .var 39)]
  teR := loopR ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 37), (.rsi, .var 33), (.r8, .var 38),
    (.r9, .var 39)]
  fsR := loopR ++ [(.rsi, .var 30)]
  rqR := [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.rbp, .var 22), (.r13, .var 41), (.r15, .var 42), (.rbx, .var 43)]
  feR := loopR ++ [(.rax, .var 30)]
  mlW := ancW ++ QsL.copyW 3
  meW := QsL.pushW ++ QsL.copyW 3
  fsW := ancW

/-- The element, by `index`. -/
def EP : QsL.Elem T sP.sz sP.ko where
  At := TripleAt
  key := fun x => x.2.2
  moves := tripleAt_moves
  mapped := tripleAt_mapped
  hkey := fun _ _ _ h => h.2.2
  hko := by decide

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_x3 {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) :
    (x3 a).eval E = BitVec.ofNat 64 (3 * m) := by
  show BinOp.apply .add .W64 (a.eval E) (BinOp.apply .mul .W64 (a.eval E) (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem ev_shl5 {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y) (hy : 32 * y < 2 ^ 64) :
    (Sym.bin .shl .W64 a (.lit 5)).eval E = BitVec.ofNat 64 (32 * y) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 5) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 5#64).toNat &&& 63 = 5 by decide, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]
  congr 1
  omega

/-- The second candidate's address, `v[4 (n / 8)]`. -/
theorem ev_vB {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vBOf v n).eval E = w + BitVec.ofNat 64 (24 * (4 * (N / 8))) := by
  have hq : (q8Of n).eval E = BitVec.ofNat 64 (N / 8) := QsL.ev_q8 hn (by omega)
  have h3 := ev_x3 hq
  rw [vBOf, ev_add, hv, ev_shl5 h3 (by omega)]
  congr 2
  omega

/-- The third candidate's address, `v[7 (n / 8)]`. -/
theorem ev_vC {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vCOf v n).eval E = w + BitVec.ofNat 64 (24 * (7 * (N / 8))) := by
  have hq : (q8Of n).eval E = BitVec.ofNat 64 (N / 8) := QsL.ev_q8 hn (by omega)
  rw [vCOf, ev_add, hv]
  show w + BinOp.apply .mul .W64 ((q8Of n).eval E) (BitVec.ofNat 64 168) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hq, ← BitVec.ofNat_mul]
  congr 2
  omega

theorem ev_mul8x3 {a : Sym} {k : Nat} (ha : a.eval E = BitVec.ofNat 64 k) :
    (Sym.bin .mul .W64 (x3 a) (.lit 8)).eval E = BitVec.ofNat 64 (24 * k) := by
  show BinOp.apply .mul .W64 ((x3 a).eval E) (BitVec.ofNat 64 8) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ev_x3 ha, ← BitVec.ofNat_mul]
  congr 1
  omega

end

/-- **The shape's facts.** -/
theorem sP_ok : QsL.ShapeOk sP where
  hbd env b hb hal hnw := bd0_ok hb hal hnw
  hvB env v n w N hv hn hN := ev_vB hv hn hN
  hvC env v n w N hv hn hN := ev_vC hv hn hN
  hleft env k h30 hk := by
    show (Sym.bin .add .W64 vb (.bin .mul .W64 (x3 (.var 30)) (.lit 8))).eval env = _
    rw [ev_add, ev_mul8x3 (a := .var 30) h30, show vb.eval env = env.vars 20 + BitVec.ofNat 64 24 from ev_add _ _,
      BitVec.add_assoc,
      ← BitVec.ofNat_add]
    congr 2
    show 24 + 24 * k = 24 * (k + 1)
    omega
  hcnt env k h30 hk := by
    show (Sym.bin .add .W64 (.var 20) (.bin .mul .W64 (x3 (.var 30)) (.lit 8))).eval env = _
    rw [ev_add, ev_mul8x3 (a := .var 30) h30]
    rfl
  hcntOf := QsL.ev_carryCnt
  hnSz env N h21 hN := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.vars 21) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.vars 21) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h21, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    show N * 8 + N * 8 * 2 = 24 * N
    omega
  sz8 := by decide
  sz_w := by decide
  ko_w := by decide
  subst_ok := by decide
  cnt_ne := by decide
  hal := by decide

end

end ProverAsm.Bus.X64.Sort.QsP
