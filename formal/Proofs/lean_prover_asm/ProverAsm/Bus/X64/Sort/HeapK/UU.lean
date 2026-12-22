module

public import ProverAsm.Bus.X64.Sort.HeapK.Spec
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Coarsen.Facts
public import ProverAsm.Contract.Sort.Unstable
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt5
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Sort.InsUU.Facts
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.HeapK.Code
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt5

/-!
# `heapsort<(usize, usize)>`

As the ingested code `ProverX64V3Clmul.Std.UsizeUsizeLt5.code`: 16-byte elements compared lexicographically; four
pushes (RBP, R15, R14, RBX), the node in RCX, the heap's length in RDX, the child picked in R9.
-/

namespace ProverAsm.Bus.X64.Sort.HeapK.UU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Sort
open ProverX64V3Clmul.Std.UsizeUsizeLt5

set_option Elab.async false

@[expose] public section

/-- The shape. -/
def shape : Shape where
  sz := 16
  F := 56
  pushW := [⟨0, 48, 8, .var 7⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 1⟩]
  saved := [(.r12, .var 12), (.r13, .var 13)]
  rN := .rcx
  rM := .rdx
  rP := .r9
  elemAt x := .bin .add .W64 (.var 5) (.bin .shl .W64 x (.lit 4))
  iTop := 13
  iSw := 18
  iSf := 36
  iSf2 := 40
  iC7 := 58

open ProverAsm.Model.Sort (LexLe lexLe_total lexLe_trans)

/-- `is_less(node, child)`, lexicographic, as the byte the code computes. -/
def lexU : Sym := InsUU.lessF (.load 1 0 8) (.load 1 8 8) (.load 2 0 8) (.load 2 8 8)

/-- The node's element below the child's: the byte is `1`. -/
def ltC : SBool := .cmp .eq .W8 lexU (.lit 1)

/-- The left child, or the right when the left is below the right. -/
def pickS : Sym := .bin .add .W64 (.var 23) (.un (.zext .W8) .W32 lexU)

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
theorem okF1 : edgeOk2 (σF2 shape) (sf shape) (sf2 shape) 1 wSf.S1 (frW shape) = true := by decide +kernel

theorem okG0 : edgeOk2 (σ7 shape pickS) (sf2 shape) (c7 shape) 1 wSf2.S0 (frW shape) = true := by decide +kernel

theorem okC0 : retOk shape (c7 shape) wC7.S0 (frW shape) = true := by decide +kernel
theorem okC1 : edgeOk2 [] (c7 shape) (top shape) 1 wC7.S1 (frW shape) = true := by decide +kernel
theorem okC2 : edgeOk2 σ7S (c7 shape) (sf shape) 1 wC7.S2 (swW shape) = true := by decide +kernel
theorem okC3 : retOk shape (c7 shape) wC7.S3 (swW shape) = true := by decide +kernel
theorem okC4 : edgeOk2 [] (c7 shape) (top shape) 1 wC7.S4 (swW shape) = true := by decide +kernel
theorem swC2 : swapOk shape.sz wC7.S2 = true := by decide +kernel
theorem swC3 : swapOk shape.sz wC7.S3 = true := by decide +kernel
theorem swC4 : swapOk shape.sz wC7.S4 = true := by decide +kernel

/-- Element `x`'s address, `v + (x << 4)`. -/
theorem helem [Kraken.Labels] (E : Env) (x : Sym) :
    (shape.elemAt x).eval E = E.vars 5 + BitVec.ofNat 64 (shape.sz * (x.eval E).toNat) := by
  show BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 4)) = _
  rw [Coarsen.add64, Coarsen.shl4]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, show shape.sz = 16 from rfl]
  congr 1
  omega

/-- The compare's byte: `0` when `y ≤ x`, else `1`. -/
theorem lex_eval [Kraken.Labels] (E : Env) (x y : Nat × Nat) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : E.regions[1]? = some (b1, n1)) (h2 : E.regions[2]? = some (b2, n2)) (hx : PairAt E.mem0 b1 x)
    (hy : PairAt E.mem0 b2 y) :
    lexU.eval E = if LexLe y x then BitVec.ofNat 64 0 else BitVec.ofNat 64 1 := by
  have k0 : ∀ {r b n} {z : Nat × Nat}, E.regions[r]? = some (b, n) → PairAt E.mem0 b z →
      E.load r 0 8 = BitVec.ofNat 64 z.1 := fun hb h =>
    Coarsen.load_usize hb (by rw [BitVec.add_zero]; exact h.1)
  have k8 : ∀ {r b n} {z : Nat × Nat}, E.regions[r]? = some (b, n) → PairAt E.mem0 b z →
      E.load r 8 8 = BitVec.ofNat 64 z.2 := fun hb h => Coarsen.load_usize hb h.2
  exact InsUU.lessF_eval ⟨hx.1.1, hx.2.1⟩ ⟨hy.1.1, hy.2.1⟩ (k0 h1 hx) (k8 h1 hx) (k0 h2 hy) (k8 h2 hy)

theorem hlt [Kraken.Labels] (E : Env) (x y : Nat × Nat) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : E.regions[1]? = some (b1, n1)) (h2 : E.regions[2]? = some (b2, n2)) (hx : PairAt E.mem0 b1 x)
    (hy : PairAt E.mem0 b2 y) : ltC.eval E = decide (¬LexLe y x) := by
  show CmpOp.apply .eq .W8 (lexU.eval E) (BitVec.ofNat 64 1) = _
  rw [lex_eval E x y h1 h2 hx hy]
  by_cases h : LexLe y x <;> simp only [h, ite_true, ite_false, decide_true, decide_false, not_true, not_false_eq_true] <;>
    decide

theorem hpick [Kraken.Labels] (E : Env) (x y : Nat × Nat) {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h1 : E.regions[1]? = some (b1, n1)) (h2 : E.regions[2]? = some (b2, n2)) (hx : PairAt E.mem0 b1 x)
    (hy : PairAt E.mem0 b2 y) :
    pickS.eval E = E.vars 23 + BitVec.ofNat 64 (if LexLe y x then 0 else 1) := by
  show BinOp.apply .add .W64 (E.vars 23) (UnOp.apply (.zext .W8) .W32 (lexU.eval E)) = _
  rw [lex_eval E x y h1 h2 hx hy, Coarsen.add64]
  by_cases h : LexLe y x <;> simp only [h, ite_true, ite_false] <;> rfl

/-- **The code**, by its walks. -/
def C : Code shape PairAt LexLe where
  code := code
  jt := jumpTable code
  l := heapsortUULabel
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

/-- **`heapsort<(usize, usize)>` meets its contract** from one element on, with 56 bytes of stack. -/
theorem heapsort_spec [Host] {rt : Runtime} {S n1 k : Nat} (hp : Placed code k) (hS : 56 ≤ S) :
    UnstableSpec heapsortUULabel rt S PairAt 16 1 n1 LexLe :=
  HeapK.heapsort_spec C hp (hp.label (j := 0) rfl) hS pairAt_local pairAt_mapped pairAt_moves lexLe_total lexLe_trans

end

#guard_axioms heapsort_spec

end ProverAsm.Bus.X64.Sort.HeapK.UU
