module

public import ProverAsm.Bus.X64.Sort.HeapK.Spec
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Coarsen.Facts
public import ProverAsm.Contract.Sort.Unstable
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure04
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.HeapK.Code
public meta import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure04

/-!
# `heapsort<(usize, Placement)>`

`split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`, as the ingested code
`ProverX64V3Clmul.Witness.SplitStackClosure1Closure04.code`: 24-byte elements compared by `index`, the word at `16`;
no push, the node in RDX, the heap's length in RCX, the child picked in R8.
-/

namespace ProverAsm.Bus.X64.Sort.HeapK.P

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure04

set_option Elab.async false

@[expose] public section

/-- The shape. -/
def shape : Shape where
  sz := 24
  F := 24
  pushW := []
  saved := [(.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  rN := .rdx
  rM := .rcx
  rP := .r8
  elemAt x := .bin .add .W64 (.var 5) (.bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 8))
  iTop := 9
  iSw := 14
  iSf := 37
  iSf2 := 41
  iC7 := 46

/-- The order: by `index`. -/
abbrev LeP (x y : Nat × Nat × Nat) : Prop := x.2.2 ≤ y.2.2

/-- The node's key below the child's. -/
def ltC : SBool := .cmp .ult .W64 (.load 1 16 8) (.load 2 16 8)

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

/-- Element `x`'s address, `v + 8 (x + 2 x)`. -/
theorem helem [Kraken.Labels] (E : Env) (x : Sym) :
    (shape.elemAt x).eval E = E.vars 5 + BitVec.ofNat 64 (shape.sz * (x.eval E).toNat) := by
  show BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (x.eval E)
    (BinOp.apply .mul .W64 (x.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [Coarsen.add64, Coarsen.add64, mul64, mul64, show shape.sz = 24 from rfl, BitVec.ofNat_mul,
    BitVec.ofNat_toNat, BitVec.setWidth_eq,
    show (BitVec.ofNat 64 24 : BitVec 64) = BitVec.ofNat 64 8 * (1 + BitVec.ofNat 64 2) by decide]
  ring

/-- An element's key, as a load of its word at `16`. -/
theorem key [Kraken.Labels] {E : Env} {r : Nat} {b : BitVec 64} {n : Nat} {x : Nat × Nat × Nat}
    (hb : E.regions[r]? = some (b, n)) (h : TripleAt E.mem0 b x) : E.load r 16 8 = BitVec.ofNat 64 x.2.2 :=
  Coarsen.load_usize hb h.2.2

theorem hlt [Kraken.Labels] (E : Env) (x y : Nat × Nat × Nat) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : E.regions[1]? = some (b1, n1)) (h2 : E.regions[2]? = some (b2, n2)) (hx : TripleAt E.mem0 b1 x)
    (hy : TripleAt E.mem0 b2 y) : ltC.eval E = decide (¬LeP y x) := by
  show CmpOp.apply .ult .W64 (E.load 1 16 8) (E.load 2 16 8) = _
  rw [key h1 hx, key h2 hy, Coarsen.ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx.2.2.1, Nat.mod_eq_of_lt hy.2.2.1]
  exact decide_eq_decide.2 Nat.not_le.symm

theorem hpick [Kraken.Labels] (E : Env) (x y : Nat × Nat × Nat) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : E.regions[1]? = some (b1, n1)) (h2 : E.regions[2]? = some (b2, n2)) (hx : TripleAt E.mem0 b1 x)
    (hy : TripleAt E.mem0 b2 y) :
    pickS.eval E = E.vars 23 + BitVec.ofNat 64 (if LeP y x then 0 else 1) := by
  show BinOp.apply .add .W64 (E.vars 23) (if ltC.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hlt E x y h1 h2 hx hy, Coarsen.add64]
  by_cases h : LeP y x <;> simp [h]

/-- **The code**, by its walks. -/
def C : Code shape TripleAt LeP where
  code := code
  jt := jumpTable code
  l := heapsortLabel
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

/-- **`heapsort<(usize, Placement)>` meets its contract without a stop**, with 24 bytes of stack. -/
theorem heapsort_nostop [Host] {rt : Runtime} {S n1 k : Nat} (hp : Placed code k) (hS : 24 ≤ S) :
    UnstableS NoStop heapsortLabel rt S TripleAt 24 1 n1 LeP :=
  HeapK.heapsort_nostop C hp (hp.label (j := 0) rfl) hS tripleAt_local tripleAt_mapped tripleAt_moves
    (fun _ _ => Nat.le_total _ _) (fun h1 h2 => Nat.le_trans h1 h2)

/-- **`heapsort<(usize, Placement)>` meets its contract** from one element on, with 24 bytes of stack. -/
theorem heapsort_spec [Host] {rt : Runtime} {S n1 k : Nat} (hp : Placed code k) (hS : 24 ≤ S) :
    UnstableSpec heapsortLabel rt S TripleAt 24 1 n1 LeP :=
  HeapK.heapsort_spec C hp (hp.label (j := 0) rfl) hS tripleAt_local tripleAt_mapped tripleAt_moves (fun _ _ => Nat.le_total _ _) (fun h1 h2 => Nat.le_trans h1 h2)

end

#guard_axioms heapsort_spec

end ProverAsm.Bus.X64.Sort.HeapK.P
