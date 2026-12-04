/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.Cuts

  **The cut predicates of `novel_eval`** (`novel_basis` inlined; the map `campaign/faithful/maps/novel_eval.md`,
  section 5), at the program counters where its parts (`Parts.lean`) meet: the entry N0 (label 0), a pass's head N1
  (91), the products' loop head N2 (176) and its straight-line middle N3 (253), the products done N4 (388), the basis
  done N5 (431), the sum's loop head N6 (444) and the sum done N7 (482). The executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads (the map's section 4 lists the liveness
  pass), the ghost allocator with the function's own blocks (the basis `bB`, a pass's products `bD`) and the top's bound
  `τ + δ`, and the Model's values so far: the basis after `k` passes (`basK`, `Model.novelBasisLoop`'s steps), its
  capacity (`capK`, `extend`'s `do_reserve_and_handle`), the products of pass `k`, the sum after `i` terms (`dotK`).
  `δ` is the partial sum of `novelP`'s terms (`spentP`): `vec![K(1)]`, then per pass the products' buffer and the
  reserve's new buffer; `novelP_split` and `novelP_done` relate it to `novelP`. N3 names every live word of the
  products' body as a term over the basis element `b` and the pass's value `v` in the vocabulary of `clmul_low` (`cls`,
  `tm`, `zp`, the same as `GluedEval/Cuts.lean`'s).

  `fuzz_nv.py` and `capture_nv.py` (`contracts/novel_eval_cuts.py`) check the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `basK`, `basW`, `dblW`, `bOf`, `vOf`, `Passed`, `Done`, `dotK`
  * `stepCap`, `capK`, `passP`, `growP`, `spentP`
  * `cls`, `tm`, `zp`
  * `Fr`, `Ar`, `Hp`, `Sl0`, `Mks`, `KBuf`, `BasAt`, `LF`, `PS`
  * `N0At`, `N1At`, `N2At`, `N3At`, `N4At`, `N5At`, `N6At`, `N7At`

  ## Main results

  * `novelP_split`, `novelP_done`: `δ` at a pass's head and at the basis done, against `novelP`
  * `pow_le_capK`: the basis' length within its capacity
  * `basK_length`, `loop_passed`, `loop_done`, `novelEvalRust_done`: `basK` and `dotK` against the Model at the basis
    done
-/

import Rv64mcFaithful.ProofF.Whir.Callees

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `novel_eval`**: the entry's registers and memory and the contract's ghosts (the coefficients,
`what`'s words, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  cs : List E
  what : List Word
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x1c0`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffe40#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- `novel_basis`'s `count`: the coefficients' length. -/
def count : Nat := X.cs.length

/-- `what` as the Model's `K`s. -/
def wk : List K := X.what.map BF64.ofBitVec

/-- What the call may write (`NovelEvalC`'s `HeapW`). -/
def Wr : Word → Prop := HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m

end Ctx

/-! ## The Model's values -/

/-- **The basis after `k` passes** from `[K(1)]`: each pass appends the basis times `what[j]` (the step of
`Model.novelBasisLoop`). -/
def basK (what : List K) : Nat → List K
  | 0 => [1]
  | k + 1 => basK what k ++ (basK what k).map (· * what.getD k 0)

/-- The basis after `k` passes, as words. -/
def basW (X : Ctx) (k : Nat) : List Word := (basK X.wk k).map BF64.toBitVec

/-- **Pass `k`'s products** `basis[t] * what[k]`, as words. -/
def dblW (X : Ctx) (k : Nat) : List Word := ((basK X.wk k).map (· * X.wk.getD k 0)).map BF64.toBitVec

/-- The basis element `t` of pass `k`. -/
def bOf (X : Ctx) (k t : Nat) : Word := (basW X k).getD t 0

/-- Pass `k`'s value `what[k]`. -/
def vOf (X : Ctx) (k : Nat) : Word := X.what.getD k 0

/-- **`k` passes done**: `k` values of `what` read, every pass begun with the basis below `count`. -/
def Passed (count : Nat) (what : List Word) (k : Nat) : Prop := k ≤ what.length ∧ ∀ j < k, 2 ^ j < count

/-- **The loop left after `k` passes**: `what` exhausted, or the basis at least `count` long. -/
def Done (count : Nat) (what : List Word) (k : Nat) : Prop :=
  Passed count what k ∧ (k = what.length ∨ count ≤ 2 ^ k)

/-- **The sum after `i` terms**: `E::sum` of `p * b` over the first `i` pairs of the coefficients and the basis after
`k` passes. -/
def dotK (X : Ctx) (k i : Nat) : E :=
  Model.sumRust (((X.cs.zip (basK X.wk k)).take i).map fun pb => Model.mulKE pb.1 pb.2)

/-! ## The budget -/

/-- **`extend`'s capacity** after a pass from `len` elements in `cap` (`novelGrowP`'s `cap'`). -/
def stepCap (len cap : Nat) : Nat := if cap < 2 * len then max (max (2 * cap) (2 * len)) 4 else cap

/-- **The basis' capacity after `k` passes**: `vec![K(1)]`'s `1`, then `stepCap` at `2^j` elements. -/
def capK : Nat → Nat
  | 0 => 1
  | k + 1 => stepCap (2 ^ k) (capK k)

/-- **The basis fits its capacity**: `2^k ≤ capK k` (so `KBuf`'s length condition holds at `BasAt`, and `capK k`
is never zero). -/
theorem pow_le_capK (k : Nat) : 2 ^ k ≤ capK k := by
  induction k with
  | zero => simp [capK]
  | succ k ih =>
    simp only [capK, stepCap, pow_succ]
    split <;> omega

/-- **One pass's charge** from `len` elements in `cap`: the products' buffer, the reserve's new buffer where it grows
(`novelGrowP`'s summand). -/
def passP (len cap : Nat) : Nat :=
  allocP (GenF.Layouts.K.byteSize * len) +
    (if cap < 2 * len then allocP (GenF.Layouts.K.byteSize * stepCap len cap) else 0)

/-- **The passes' charges** for the first `k` passes. -/
def growP : Nat → Nat
  | 0 => 0
  | k + 1 => growP k + passP (2 ^ k) (capK k)

/-- **The top's bound after `k` passes**: `vec![K(1)]`, then the passes' charges. -/
def spentP (k : Nat) : Nat := allocP GenF.Layouts.K.byteSize + growP k

/-- **`novelP` at a pass's head**: after `k` passes, the spent charges and `novelGrowP` from the basis of `2^k` in
`capK k`. -/
theorem novelP_split {count : Nat} {what : List Word} {k : Nat} (h : Passed count what k) :
    novelP count what = spentP k + novelGrowP count (what.drop k) (2 ^ k) (capK k) := by
  induction k with
  | zero => simp [novelP, spentP, growP, capK]
  | succ k ih =>
    have hk : k < what.length := by have := h.1; omega
    have hc : 2 ^ k < count := h.2 k (by omega)
    rw [ih ⟨by omega, fun j hj => h.2 j (by omega)⟩, List.drop_eq_getElem_cons hk]
    simp only [novelGrowP, show ¬ count ≤ 2 ^ k by omega, ↓reduceIte, spentP, growP, passP, capK, stepCap,
      pow_succ, mul_comm (2 ^ k) 2]
    omega

/-- **`novelP` at the basis done**: no charge is left. -/
theorem novelP_done {count : Nat} {what : List Word} {k : Nat} (h : Done count what k) :
    novelP count what = spentP k := by
  rw [novelP_split h.1]
  rcases h.2 with hk | hk
  · simp [hk, novelGrowP]
  · cases what.drop k with
    | nil => simp [novelGrowP]
    | cons _ _ => simp [novelGrowP, hk]

/-! ## The Model at the basis done -/

/-- The basis after `k` passes has `2^k` words. -/
theorem basK_length (w : List K) (k : Nat) : (basK w k).length = 2 ^ k := by
  induction k with
  | zero => simp [basK]
  | succ k ih => simp [basK, ih, pow_succ]; omega

/-- **`k` passes of `Model.novelBasisLoop`** from `[K(1)]` leave `basK` and `what`'s rest. -/
theorem loop_passed {count : Nat} {w : List K} {k : Nat} (hk : k ≤ w.length) (h : ∀ j < k, 2 ^ j < count) :
    Model.novelBasisLoop count w [1] = Model.novelBasisLoop count (w.drop k) (basK w k) := by
  induction k with
  | zero => simp [basK]
  | succ k ih =>
    rw [ih (by omega) fun j hj => h j (by omega), List.drop_eq_getElem_cons (by omega)]
    have hc : ¬ count ≤ 2 ^ k := by have := h k (by omega); omega
    simp only [Model.novelBasisLoop, basK_length, hc, ↓reduceIte, basK]
    rw [List.getD_eq_getElem _ _ (show k < w.length by omega)]

/-- **The loop left**: `Model.novelBasisLoop` from `[K(1)]` is `basK` at `Done`. -/
theorem loop_done {count : Nat} {what : List Word} {k : Nat} (h : Done count what k) :
    Model.novelBasisLoop count (what.map BF64.ofBitVec) [1] = basK (what.map BF64.ofBitVec) k := by
  rw [loop_passed (by simpa using h.1.1) h.1.2]
  rcases h.2 with hk | hk
  · rw [hk, show (what.map BF64.ofBitVec).drop what.length = [] by simp]; rfl
  · cases (what.map BF64.ofBitVec).drop k with
    | nil => simp [Model.novelBasisLoop]
    | cons _ _ => simp [Model.novelBasisLoop, basK_length, hk]

/-- **The Model's value at the basis done**: the sum of every term where the basis covers `count` (N7's `dotK`, the
return's value), `none` otherwise (the `assert!`'s stop). -/
theorem novelEvalRust_done {X : Ctx} {k : Nat} (h : Done X.count X.what k) :
    Model.novelEvalRust X.cs X.wk = if X.count ≤ 2 ^ k then some (dotK X k X.count) else none := by
  unfold Model.novelEvalRust Model.novelBasisRust
  simp only [show X.cs.length = X.count from rfl, Ctx.wk, loop_done h, basK_length]
  split
  · rename_i hc
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, dotK, Option.some.injEq]
    congr 2
    simp [Ctx.count, Ctx.wk, List.zip_eq_zipWith, List.take_zipWith]
  · rfl

/-! ## The products' vocabulary -/

/-- **`clmul_low`'s class `i`** of an operand. -/
def cls (a : Word) (i : Nat) : Word := a &&& Model.classMask i

/-- **Term `i` of `clmul_low`'s class-`k` sum**: `x_i * y_{(k - i) mod 4}`, the Rust's order. -/
def tm (a b : Word) (k i : Nat) : Word := cls a i * cls b ((k + 4 - i) % 4)

/-- **The first `q + 1` terms** of the class-`k` sum `z_k`. -/
def zp (a b : Word) (k : Nat) : Nat → Word
  | 0 => tm a b k 0
  | q + 1 => zp a b k q ^^^ tm a b k (q + 1)

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x1b8) = X.regs .x1 ∧ M.getMem (X.at_ 0x1b0) = X.regs .x8 ∧
    M.getMem (X.at_ 0x1a8) = X.regs .x9 ∧ M.getMem (X.at_ 0x1a0) = X.regs .x18 ∧
    M.getMem (X.at_ 0x198) = X.regs .x19 ∧ M.getMem (X.at_ 0x190) = X.regs .x20 ∧
    M.getMem (X.at_ 0x188) = X.regs .x21 ∧ M.getMem (X.at_ 0x180) = X.regs .x22 ∧
    M.getMem (X.at_ 0x178) = X.regs .x23 ∧ M.getMem (X.at_ 0x170) = X.regs .x24 ∧
    M.getMem (X.at_ 0x168) = X.regs .x25 ∧ M.getMem (X.at_ 0x160) = X.regs .x26 ∧
    M.getMem (X.at_ 0x158) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The arguments**, kept: the coefficients' limbs at `a0`, `what`'s words at `a2`. -/
def Ar (X : Ctx) (M : MachineState) : Prop :=
  EListAtH M (X.regs .x10) (X.cs.map Model.limbs) ∧ KListAtH M (X.regs .x12) X.what

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The slots from label 41**: `a0`, the allocator's hole list and static. -/
def Sl0 (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x8) = X.regs .x10 ∧ M.getMem (X.at_ 0x20) = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧
    M.getMem (X.at_ 0x28) = BitVec.ofNat 64 X.env.alloc.heap

/-- **The passes' slots** (labels 43 to 85, where `what` is not empty): `count`, `what`'s end, the masks. -/
def Mks (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x10) = 0x0000000055555555#64 ∧ M.getMem (X.at_ 0x18) = X.regs .x11 ∧
    M.getMem (X.at_ 0x30) = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * X.what.length) ∧
    M.getMem (X.at_ 0x90) = 0x000000000000ff00#64 ∧ M.getMem (X.at_ 0x98) = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0xa0) = 0x0f0f0f0f0f0f0f0f#64 ∧ M.getMem (X.at_ 0xa8) = 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xe8) = 0x4444444444444444#64 ∧ M.getMem (X.at_ 0xf0) = 0x00000000ff000000#64 ∧
    M.getMem (X.at_ 0x118) = 0x8888888888888888#64 ∧ M.getMem (X.at_ 0x120) = 0x2222222222222222#64

/-- **A buffer of `cap` words at `ptr`** owning `bs` (`BufH`), its first `t` words `ks`'s. -/
def KBuf (M : MachineState) (ptr : Word) (cap : Nat) (ks : List Word) (t : Nat) (bs : List Hole) : Prop :=
  BufH ptr (GenF.Layouts.K.byteSize * cap) bs ∧ ptr.toNat + GenF.Layouts.K.byteSize * cap < 2 ^ 64 ∧
    ks.length ≤ cap ∧
    ∀ j (h : j < ks.length), j < t → M.getMem (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j)) = ks[j]

/-- **The basis after `k` passes** in its header at `0x128` (capacity `capK k`, pointer, length `2^k`), owning
`bB`. -/
def BasAt (X : Ctx) (M : MachineState) (k : Nat) (bB : List Hole) : Prop :=
  M.getMem (X.at_ 0x128) = BitVec.ofNat 64 (capK k) ∧ M.getMem (X.at_ 0x138) = BitVec.ofNat 64 (2 ^ k) ∧
    KBuf M (M.getMem (X.at_ 0x130)) (capK k) (basW X k) (2 ^ k) bB

/-- **The passes' frame** (labels 86 to 430) at pass `k`: the frame, the arguments, the slots, `k` passes done and
a value left, the basis. -/
def LF (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Mks X M ∧ Passed X.count X.what k ∧ k < X.what.length ∧ BasAt X M k bB

/-- **Pass `k`'s slots** (labels 93 to 430) with `t` products stored: the basis below `count`, the products' buffer
at `0x38` of `2^k` words owning `bD`, its size, length and end, `what`'s cursor, the value's classes and its
reversal's. -/
def PS (X : Ctx) (k t : Nat) (bD : List Hole) (M : MachineState) : Prop :=
  2 ^ k < X.count ∧ KBuf M (M.getMem (X.at_ 0x38)) (2 ^ k) (dblW X k) t bD ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (GenF.Layouts.K.byteSize * 2 ^ k) ∧
    M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (2 ^ k) ∧
    M.getMem (X.at_ 0x50) = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) ∧
    M.getMem (X.at_ 0x58) = M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * 2 ^ k) ∧
    M.getMem (X.at_ 0x60) = cls (vOf X k).reverse 3 ∧ M.getMem (X.at_ 0x68) = cls (vOf X k).reverse 2 ∧
    M.getMem (X.at_ 0x70) = cls (vOf X k).reverse 1 ∧ M.getMem (X.at_ 0x78) = cls (vOf X k).reverse 0 ∧
    M.getMem (X.at_ 0x80) = cls (vOf X k) 3 ∧ M.getMem (X.at_ 0x88) = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x100) = cls (vOf X k) 2 ∧ M.getMem (X.at_ 0x108) = cls (vOf X k) 1 ∧
    M.getMem (X.at_ 0x110) = cls (vOf X k) 0

/-! ## The cuts -/

/-- **N0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory, the allocator. -/
def N0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ NovelEvalPre X.env X.cs X.what X.live X.τ X.regs X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **N1, pass `k`'s head** (label 91): the basis' length `2^k` in `x19`, `count` in `x20`, `what`'s cursor in `x21`,
the basis' pointer in `x26`, the allocator's static and hole list in `x9`, `x18`, the masks in `x8`, `x25`, `x27`. -/
def N1At (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧
    r .x8 = 0x0000000000ff0000#64 ∧ r .x9 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x18 = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧ r .x19 = BitVec.ofNat 64 (2 ^ k) ∧ r .x20 = X.regs .x11 ∧
    r .x21 = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) ∧ r .x25 = 0x000000000000ff00#64 ∧
    r .x26 = M.getMem (X.at_ 0x130) ∧ r .x27 = 0x4444444444444444#64 ∧
    Hp X M bB (spentP k)

/-- **N2, the products' loop head** (label 176) at product `t < 2^k`: the products' cursor in `x7`, the basis' in
`x26`, the masks in `x8`, `x9`, `x23`, `x27`, `x29`. -/
def N2At (X : Ctx) (k t : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧ PS X k t bD M ∧ t < 2 ^ k ∧
    r .x7 = M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    r .x26 = M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    r .x8 = 0x8888888888888888#64 ∧ r .x9 = 0x1111111111111111#64 ∧ r .x23 = 0x0f0f0f0f0f0f0f0f#64 ∧
    r .x27 = 0x4444444444444444#64 ∧ r .x29 = 0x2222222222222222#64 ∧
    Hp X M (bB ++ bD) (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k))

/-- **N3, the products' body** (label 253) at product `t < 2^k`, with `b = basis[t]`, `v = what[k]`: the cursors at
`0xd0`, `0xf8`, `b`'s classes spilled, `z_0`, `z_1` spilled, `z_2`'s four terms, `b` reversed, `v`'s class 3, the
masks; every live word a term of `b` and `v`. -/
def N3At (X : Ctx) (k t : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧ PS X k t bD M ∧ t < 2 ^ k ∧
    M.getMem (X.at_ 0xd0) = M.getMem (X.at_ 0x38) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    M.getMem (X.at_ 0xf8) = M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t) ∧
    Hp X M (bB ++ bD) (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k)) ∧
    let b := bOf X k t
    let v := vOf X k
    r .x1 = 0x000000000000ff00#64 ∧
    r .x6 = b.reverse ∧
    r .x9 = 0x1111111111111111#64 ∧
    r .x18 = tm b v 2 0 ∧
    r .x19 = tm b v 2 1 ∧
    r .x20 = cls v 3 ∧
    r .x21 = tm b v 2 2 ∧
    r .x22 = tm b v 2 3 ∧
    r .x30 = 0x3333333333333333#64 ∧
    r .x31 = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0xb0) = cls b 3 ∧
    M.getMem (X.at_ 0xb8) = cls b 2 ∧
    M.getMem (X.at_ 0xc0) = cls b 1 ∧
    M.getMem (X.at_ 0xc8) = cls b 0 ∧
    M.getMem (X.at_ 0xd8) = zp b v 0 3 ∧
    M.getMem (X.at_ 0xe0) = zp b v 1 3

/-- **N4, pass `k`'s products done** (label 388): every product stored, the mask in `x27`. -/
def N4At (X : Ctx) (k : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  LF X k bB r M ∧ PS X k (2 ^ k) bD M ∧ r .x27 = 0x4444444444444444#64 ∧
    Hp X M (bB ++ bD) (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k))

/-- **N5, the basis done** (label 431) after `k` passes: the frame, the loop left (`Done`), the basis' length in
`x19`, `count` in `x20`, its pointer in `x26`. -/
def N5At (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Done X.count X.what k ∧ BasAt X M k bB ∧
    r .x19 = BitVec.ofNat 64 (2 ^ k) ∧ r .x20 = X.regs .x11 ∧ r .x26 = M.getMem (X.at_ 0x130) ∧
    Hp X M bB (spentP k)

/-- **The sum's frame** (labels 434 to 494): the frame, the loop left with `count ≤ 2^k`, the basis at the pointer
in `0xf8`, its capacity in `0x120`. -/
def SF (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Done X.count X.what k ∧ X.count ≤ 2 ^ k ∧
    M.getMem (X.at_ 0x120) = BitVec.ofNat 64 (capK k) ∧
    KBuf M (M.getMem (X.at_ 0xf8)) (capK k) (basW X k) (2 ^ k) bB ∧
    Hp X M bB (spentP k)

/-- **N6, the sum's loop head** (label 444) at term `i < count`: the sum after `i` terms in `x21`, `x20`, the
coefficients' cursor (eight past the term's) in `x23`, the basis' cursor and end in `x25`, `x24`. -/
def N6At (X : Ctx) (k i : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  SF X k bB r M ∧ i < X.count ∧
    r .x21 = (Model.limbs (dotK X k i)).1 ∧ r .x20 = (Model.limbs (dotK X k i)).2 ∧
    r .x23 = X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i + 8) ∧
    r .x24 = M.getMem (X.at_ 0xf8) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * X.count) ∧
    r .x25 = M.getMem (X.at_ 0xf8) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i)

/-- **N7, the sum done** (label 482): every term's sum in `x21`, `x20`. -/
def N7At (X : Ctx) (k : Nat) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  SF X k bB r M ∧ r .x21 = (Model.limbs (dotK X k X.count)).1 ∧ r .x20 = (Model.limbs (dotK X k X.count)).2

end Rv64mc.ProofF.Whir.NovelEval
