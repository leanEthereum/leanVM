module

public import ProverAsm.Bus.X64.Sort.HeapK.Spec
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Coarsen.Facts
public import ProverAsm.Contract.Sort.Unstable
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure04
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.HeapK.Code
public meta import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure04

/-!
# `heapsort<(usize, F192)>`

`transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key(|&(p, _)| p)`, as the ingested code
`ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure04.code`: 32-byte elements compared by the `usize`,
the word at `0`; no push, the turn's swap through the 32 bytes `40` below RSP (`vmovups`), the node in RCX, the heap's
length in RDX, the child picked in R8.
-/

namespace ProverAsm.Bus.X64.Sort.HeapK.UE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Sort
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure04

set_option Elab.async false

@[expose] public section

/-- The shape. -/
def shape : Shape where
  sz := 32
  F := 40
  sp := 40
  pushW := []
  saved := [(.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  rN := .rcx
  rM := .rdx
  rP := .r8
  elemAt x := .bin .add .W64 (.var 5) (.bin .shl .W64 x (.lit 5))
  iTop := 9
  iSw := 14
  iSf := 32
  iSf2 := 36
  iC7 := 42

/-- The order: by the `usize`. -/
abbrev LeUE (x y : Nat × LeanVM.Parameters.E) : Prop := x.1 ≤ y.1

/-- The node's key below the child's. -/
def ltC : SBool := .cmp .ult .W64 (.load 1 0 8) (.load 2 0 8)

/-- The left child, or the right when the left's key is below the right's. -/
def pickS : Sym := .bin .add .W64 (.var 23) (.ite ltC (.lit 1) (.lit 0))

sym_walk wE := run code (jumpTable code) (cuts shape) 0 (entry shape).S

sym_walk wTop := run code (jumpTable code) (cuts shape) shape.iTop (top shape).S

sym_walk wSw := run code (jumpTable code) (cuts shape) shape.iSw (sw shape).S

sym_walk wSw0 := run code (jumpTable code) (cuts shape) shape.iSw (sw0 shape).S

sym_walk wSf := run code (jumpTable code) (cuts shape) shape.iSf (sf shape).S

sym_walk wSf2 := run code (jumpTable code) (cuts shape) shape.iSf2 (sf2 shape).S

sym_walk wC7 := run code (jumpTable code) (cuts shape) shape.iC7 (c7 shape).S

/-! ## The checks, by the kernel on the walks' states -/

theorem okE : edgeOk2 σE (entry shape) (top shape) 1 wE.S0 (frW shape) = true := by decide +kernel

theorem okT0 : retOk shape (top shape) wTop.S0 (frW shape) = true := by decide +kernel
theorem okT1 : edgeOk2 σTT (top shape) (top shape) 1 wTop.S1 (frW shape) = true := by decide +kernel
theorem okT2 : edgeOk2 σTS (top shape) (sf shape) 1 wTop.S2 (frW shape) = true := by decide +kernel
theorem okT3 : edgeOk2 (σTW shape) (top shape) (sw shape) 1 wTop.S3 (frW shape) = true := by decide +kernel
theorem okT3' : edgeOk2 σTT (top shape) (sw0 shape) 1 wTop.S3 (frW shape) = true := by decide +kernel

theorem okW0 : retOk shape (sw shape) wSw.S0 (swW shape) = true := by decide +kernel
theorem okW1 : edgeOk2 [] (sw shape) (top shape) 1 wSw.S1 (swW shape) = true := by decide +kernel
theorem okW2 : edgeOk2 σWS (sw shape) (sf shape) 1 wSw.S2 (swW shape) = true := by decide +kernel
theorem swW0 : swapOk shape.sz wSw.S0 = true := by decide +kernel
theorem swW1 : swapOk shape.sz wSw.S1 = true := by decide +kernel
theorem swW2 : swapOk shape.sz wSw.S2 = true := by decide +kernel

theorem okV0 : retOk shape (sw0 shape) wSw0.S0 (sw0W shape) = true := by decide +kernel
theorem okV1 : edgeOk2 [] (sw0 shape) (top shape) 1 wSw0.S1 (sw0W shape) = true := by decide +kernel
theorem okV2 : edgeOk2 σWS (sw0 shape) (sf shape) 1 wSw0.S2 (sw0W shape) = true := by decide +kernel
theorem swV0 : swap0Ok shape.sz wSw0.S0 = true := by decide +kernel
theorem swV1 : swap0Ok shape.sz wSw0.S1 = true := by decide +kernel
theorem swV2 : swap0Ok shape.sz wSw0.S2 = true := by decide +kernel

theorem okF0 : edgeOk2 (σ7 shape (.var 23)) (sf shape) (c7 shape) 1 wSf.S0 (frW shape) = true := by decide +kernel
theorem okF1 : edgeOk2 (σF2 shape) (sf shape) (sf2 shape) 1 wSf.S0 (frW shape) = true := by decide +kernel

theorem okG0 : edgeOk2 (σ7 shape pickS) (sf2 shape) (c7 shape) 1 wSf2.S0 (frW shape) = true := by decide +kernel

theorem okC0 : retOk shape (c7 shape) wC7.S0 (frW shape) = true := by decide +kernel
theorem okC1 : edgeOk2 [] (c7 shape) (top shape) 1 wC7.S1 (frW shape) = true := by decide +kernel
theorem okC2 : edgeOk2 σ7S (c7 shape) (sf shape) 1 wC7.S2 (swW shape) = true := by decide +kernel
theorem okC3 : retOk shape (c7 shape) wC7.S3 (swW shape) = true := by decide +kernel
theorem okC4 : edgeOk2 [] (c7 shape) (top shape) 1 wC7.S4 (swW shape) = true := by decide +kernel
theorem swC2 : swapOk shape.sz wC7.S2 = true := by decide +kernel
theorem swC3 : swapOk shape.sz wC7.S3 = true := by decide +kernel
theorem swC4 : swapOk shape.sz wC7.S4 = true := by decide +kernel

/-- `x << 5`. -/
theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x 5#64 = x <<< 5 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

/-- Element `x`'s address, `v + (x << 5)`. -/
theorem helem [Kraken.Labels] (E : Env) (x : Sym) :
    (shape.elemAt x).eval E = E.vars 5 + BitVec.ofNat 64 (shape.sz * (x.eval E).toNat) := by
  show BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 5)) = _
  rw [Coarsen.add64, shl5]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, show shape.sz = 32 from rfl]
  congr 1
  omega

/-- An element's key, as a load of its word at `0`. -/
theorem key [Kraken.Labels] {E : Env} {r : Nat} {b : BitVec 64} {n : Nat} {x : Nat × LeanVM.Parameters.E}
    (hb : E.regions[r]? = some (b, n)) (h : UsizeEAt E.mem0 b x) : E.load r 0 8 = BitVec.ofNat 64 x.1 :=
  Coarsen.load_usize hb (by rw [BitVec.add_zero]; exact h.1)

theorem hlt [Kraken.Labels] (E : Env) (x y : Nat × LeanVM.Parameters.E) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : E.regions[1]? = some (b1, n1)) (h2 : E.regions[2]? = some (b2, n2)) (hx : UsizeEAt E.mem0 b1 x)
    (hy : UsizeEAt E.mem0 b2 y) : ltC.eval E = decide (¬LeUE y x) := by
  show CmpOp.apply .ult .W64 (E.load 1 0 8) (E.load 2 0 8) = _
  rw [key h1 hx, key h2 hy, Coarsen.ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1]
  exact decide_eq_decide.2 Nat.not_le.symm

theorem hpick [Kraken.Labels] (E : Env) (x y : Nat × LeanVM.Parameters.E) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : E.regions[1]? = some (b1, n1)) (h2 : E.regions[2]? = some (b2, n2)) (hx : UsizeEAt E.mem0 b1 x)
    (hy : UsizeEAt E.mem0 b2 y) :
    pickS.eval E = E.vars 23 + BitVec.ofNat 64 (if LeUE y x then 0 else 1) := by
  show BinOp.apply .add .W64 (E.vars 23) (if ltC.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hlt E x y h1 h2 hx hy, Coarsen.add64]
  by_cases h : LeUE y x <;> simp [h]

/-- **The code**, by its walks. -/
def C : Code shape UsizeEAt LeUE where
  code := code
  jt := jumpTable code
  l := heapsortUsizeELabel
  ltC := ltC
  pickS := pickS
  sz_pos := by decide
  F_al := by decide
  helem := helem
  hk2 E := Coarsen.add64 (BitVec.ofNat 64 2) (E.vars 24)
  hal2 _ _ _ _ := (BitVec.add_zero _).symm
  hlt := hlt
  hpick := hpick
  wE := ⟨_, wE, okE⟩
  wTop := ⟨_, _, _, _, wTop, okT0, okT1, okT2, okT3, okT3'⟩
  wSw := ⟨_, _, _, wSw, okW0, okW1, okW2, swW0, swW1, swW2⟩
  wSw0 := ⟨_, _, _, wSw0, okV0, okV1, okV2, swV0, swV1, swV2⟩
  wSf := ⟨_, _, wSf, okF0, okF1⟩
  wSf2 := ⟨_, wSf2, okG0⟩
  wC7 := ⟨_, _, _, _, _, wC7, okC0, okC1, okC2, okC3, okC4, swC2, swC3, swC4⟩

/-- **`heapsort<(usize, F192)>` meets its contract** from one element on, with 40 bytes of stack. -/
theorem heapsort_spec [Host] {rt : Runtime} {S n1 k : Nat} (hp : Placed code k) (hS : 40 ≤ S) :
    UnstableSpec heapsortUsizeELabel rt S UsizeEAt 32 1 n1 LeUE :=
  HeapK.heapsort_spec C hp (hp.label (j := 0) rfl) hS usizeEAt_local usizeEAt_mapped usizeEAt_moves
    (fun _ _ => Nat.le_total _ _) (fun h1 h2 => Nat.le_trans h1 h2)

end

#guard_axioms heapsort_spec

end ProverAsm.Bus.X64.Sort.HeapK.UE
