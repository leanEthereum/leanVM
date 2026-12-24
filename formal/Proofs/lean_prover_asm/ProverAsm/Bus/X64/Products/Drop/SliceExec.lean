module

public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrLeavesLeaves
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrQuaternaryLayerStateQuaternaryLayerState
public import Bridge.ProverX64V3Clmul.Code.Std.ArrayGuard

/-!
# The drop of a slice of records of `Vec`s, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<[T]>` for a `T` whose fields that own heap blocks are `V` `Vec`s at `0`,
`24`, …, has one shape (`Sh`): `[Leaves]` (`Bus.GkrLeavesLeaves`, 96 bytes, four `Vec`s),
`[QuaternaryLayerState]` (`Bus.GkrQuaternaryLayerStateQuaternaryLayerState`, 104 bytes, four) and
`array::Guard<Vec<Range<usize>>>` (`Std.ArrayGuard`, 24 bytes, one). The slice is at RDI, its length
at RSI. The function:

- tests for an empty slice and returns (`test`, directives `0` to `2`, the return at `lRet`), but
  `[QuaternaryLayerState]`'s, whose callers never drop an empty one;
- from `pro` (11 directives) pushes R15, R14, R12, RBX and RAX (`tF`), keeps the slice in RBX, its
  byte count `stride · RSI` in R14 (`cnt`), the record's offset in R15 (`0`), `free` in R12, and
  jumps to the loop (`lLoop`);
- for record `i` (at RBX + R15), for each `Vec` `v` from `vb v` (its label, `cmpq $0, 24v(%rbx,%r15)`,
  `je`), calls `free` on its buffer (`vb v + 3`, `movq 24v+8(%rbx,%r15), %rdi`, `callq *%r12`) unless
  its capacity is zero; after the last, jumps (`vb V`) to the move on;
- moves on (`pro + 12`, `lNext`: `addq $stride, %r15`, `cmpq %r15, %r14`, `je`), to the end (`lEnd`,
  `vb V + 1`) after the last record, which pops and returns.

A record's blocks run in an environment whose region 1 is the record, the alias of RBX + R15 (`rS`).
`proChk`, `nextChk`, `vecChk`, `jmpChk` and `endChk` check what each block's run does, by the kernel.
-/

namespace ProverAsm.Bus.X64.Products.Drop.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz)

@[expose] public section

/-- The frame: five pushes (RAX at `8`, its slot never read, RBX at `16`, R12, R14, R15 above). -/
abbrev tF : Fr := ⟨40, 0, [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)]⟩

/-- **A slice's drop**: its code and entry, the record's size and its `Vec`s, whether it tests for an
empty slice, the prologue's byte count, and its labels. -/
structure Sh where
  code : List Directive
  entry : Label
  stride : Nat
  V : Nat
  test : Bool
  cnt : Sym
  lLoop : Label
  lNext : Label
  lEnd : Label
  lRet : Label
  lVec : Nat → Label

/-- The prologue's first directive: after the empty test, if any. -/
def Sh.pro (sh : Sh) : Nat := if sh.test then 3 else 0

/-- `Vec` `v`'s label: the loop's for the first. -/
def Sh.lab (sh : Sh) (v : Nat) : Label := if v = 0 then sh.lLoop else sh.lVec v

/-- Where `Vec` `v`'s test goes when its capacity is zero: the next `Vec`, or the move on. -/
def Sh.nxt (sh : Sh) (v : Nat) : Label := if v + 1 < sh.V then sh.lab (v + 1) else sh.lNext

/-- `Vec` `v`'s first directive (its label). -/
abbrev Sh.vb (sh : Sh) (v : Nat) : Nat := sh.pro + 16 + 5 * v

/-- The `n` directives of the code from `a`. -/
def Sh.sl (sh : Sh) (a n : Nat) : List Directive := (sh.code.drop a).take n

/-- The address of record `i`: RBX + R15. -/
def recX : Sym := .bin .add .W64 (.reg .rbx) (.reg .r15)

/-- The entry: region 0 the frame (RSP `48` into it), region 1 `free`'s GOT slot. -/
def eS : SState :=
  (init [56, 8] [(.rsp, .ptr 0 48)] [] [] [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8
    (.label "free")

/-- No region but the frame. -/
def nS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- A record of `stride` bytes: region 1, at RBX + R15; R12 `free`. -/
def rS (stride : Nat) : SState :=
  init [56, stride] [(.rsp, .ptr 0 8), (.r12, .label "free")] [] [] [(recX, 1, 0)]

/-- The registers the loop keeps. -/
abbrev lRegs : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The callee-saved registers the function does not push. -/
abbrev csRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The empty test: RSI zero. -/
abbrev tzRsi : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)

/-- **The prologue** from `S0`: the pushes, RBX the slice, R14 `cnt`, R15 `0`, R12 `free`. -/
abbrev Sh.ProBody (sh : Sh) (S0 : SState) : Prop :=
  Runs (sh.sl sh.pro 11) S0 fun S' x ↦ x = .jump sh.lLoop ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.reg .rdi) ∧ S'.reg .r14 = some sh.cnt ∧ S'.reg .r15 = some (.lit 0) ∧
    S'.reg .r12 = some (.label "free") ∧ S'.reg .rbp = some (.reg .rbp) ∧ S'.reg .r13 = some (.reg .r13)

/-- **The entry**: with the empty test, the test, then the prologue or the return. -/
abbrev Sh.ProChk (sh : Sh) : Prop :=
  sh.code[0]? = some (.label sh.entry) ∧ sh.code[sh.vb 0]? = some (.label sh.lLoop) ∧
  if sh.test then
    3 ≤ sh.code.length ∧ sh.code[sh.code.length - 2]? = some (.label sh.lRet) ∧
    Runs (sh.sl 0 3) eS fun S1 x ↦ x = .cond tzRsi sh.lRet ∧ S1.mem = [] ∧ sh.ProBody S1 ∧
      Runs (sh.sl (sh.code.length - 2) 2) S1 fun S2 y ↦ y = .ret (.load 0 48 8) ∧ S2.mem = [] ∧
        S2.reg .rsp = some (.ptr 0 56) ∧ ∀ r ∈ csRegs, S2.reg r = some (.reg r)
  else sh.ProBody eS

/-- **The move on** to the next record (`lNext`). -/
abbrev Sh.NextChk (sh : Sh) : Prop :=
  sh.code[sh.pro + 12]? = some (.label sh.lNext) ∧
  Runs (sh.sl (sh.pro + 12) 4) nS fun S' x ↦
    x = .cond (.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.lit sh.stride) (.reg .r15))) sh.lEnd ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r12, .r13, .r14] nS S' ∧
    S'.reg .r15 = some (.bin .add .W64 (.lit sh.stride) (.reg .r15))

/-- **`Vec` `v`'s blocks**: its test, and its buffer's call of `free`. -/
abbrev Sh.VecChk (sh : Sh) (v : Nat) : Prop :=
  sh.code[sh.vb v]? = some (.label (sh.lab v)) ∧
  Runs (sh.sl (sh.vb v) 3) (rS sh.stride) (fun S' x ↦ x = .cond (cz (24 * v)) (sh.nxt v) ∧
    S'.mem = [] ∧ Same lRegs (rS sh.stride) S') ∧
  Runs (sh.sl (sh.vb v + 3) 2) (rS sh.stride) fun S' x ↦ x = .call "free" ∧
    S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ keeps (rS sh.stride) S' = true ∧
    S'.reg .rdi = some (.load 1 (24 * v + 8) 8)

/-- **The jump on** after the last `Vec`'s call. -/
abbrev Sh.JmpChk (sh : Sh) : Prop :=
  Runs (sh.sl (sh.vb sh.V) 1) nS fun S' x ↦ x = .jump sh.lNext ∧ S'.mem = [] ∧ Same lRegs nS S'

/-- **The end**: the pops and the return. -/
abbrev Sh.EndChk (sh : Sh) : Prop :=
  sh.code[sh.vb sh.V + 1]? = some (.label sh.lEnd) ∧
  Runs (sh.sl (sh.vb sh.V + 1) (sh.code.length - (sh.vb sh.V + 1))) nS fun S' x ↦
    x = .ret (.load 0 (tF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp) ∧
    S'.reg .r13 = some (.reg .r13)

/-- **What the run needs of a slice's drop**: the `Vec`s inside a record, `cnt` the byte count, the
code's length, and the checks. -/
structure Sh.Ok (sh : Sh) : Prop where
  pos : 0 < sh.V
  fits : 24 * sh.V ≤ sh.stride
  cnt : ∀ [Kraken.Labels] (env : Env), sh.cnt.eval env = BitVec.ofNat 64 sh.stride * env.regs .rsi
  len : sh.vb sh.V + 2 ≤ sh.code.length
  pro : sh.ProChk
  next : sh.NextChk
  vecs : ∀ v < sh.V, sh.VecChk v
  jmp : sh.JmpChk
  ends : sh.EndChk

/-! ## The three drops -/

/-- `drop_glue::<[Leaves]>` (`.LBB380_2` to `_12`). -/
def leaves : Sh where
  code := ProverX64V3Clmul.Bus.GkrLeavesLeaves.code
  entry := ProverX64V3Clmul.Bus.GkrLeavesLeaves.entryLabel
  stride := 96
  V := 4
  test := true
  cnt := .bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.lit 5))
    (.bin .mul .W64 (.bin .shl .W64 (.reg .rsi) (.lit 5)) (.lit 2))
  lLoop := ".LGkrLeavesLeaves_2"
  lNext := ".LGkrLeavesLeaves_10"
  lEnd := ".LGkrLeavesLeaves_11"
  lRet := ".LGkrLeavesLeaves_12"
  lVec := fun | 1 => ".LGkrLeavesLeaves_4" | 2 => ".LGkrLeavesLeaves_6" | _ => ".LGkrLeavesLeaves_8"

/-- `drop_glue::<[QuaternaryLayerState]>` (`.LBB390_1` to `_10`). -/
def layers : Sh where
  code := ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateQuaternaryLayerState.code
  entry := ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateQuaternaryLayerState.entryLabel
  stride := 104
  V := 4
  test := false
  cnt := .bin .mul .W64 (.reg .rsi) (.lit 104)
  lLoop := ".LGkrQuaternaryLayerStateQuaternaryLayerState_1"
  lNext := ".LGkrQuaternaryLayerStateQuaternaryLayerState_9"
  lEnd := ".LGkrQuaternaryLayerStateQuaternaryLayerState_10"
  lRet := ".LGkrQuaternaryLayerStateQuaternaryLayerState_10"
  lVec := fun
    | 1 => ".LGkrQuaternaryLayerStateQuaternaryLayerState_3"
    | 2 => ".LGkrQuaternaryLayerStateQuaternaryLayerState_5"
    | _ => ".LGkrQuaternaryLayerStateQuaternaryLayerState_7"

/-- `drop_glue::<array::Guard<Vec<Range<usize>>>>` (`.LBB388_2` to `_6`). -/
def guard : Sh where
  code := ProverX64V3Clmul.Std.ArrayGuard.code
  entry := ProverX64V3Clmul.Std.ArrayGuard.entryLabel
  stride := 24
  V := 1
  test := true
  cnt := .bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.reg .rsi) (.lit 3)) (.lit 2))
  lLoop := ".LStdArrayGuard_2"
  lNext := ".LStdArrayGuard_4"
  lEnd := ".LStdArrayGuard_5"
  lRet := ".LStdArrayGuard_6"
  lVec := fun _ ↦ ".LStdArrayGuard_2"

end

public section

instance (sh : Sh) (S0 : SState) : Decidable (sh.ProBody S0) := by
  unfold Sh.ProBody; infer_instance

instance (sh : Sh) : Decidable sh.ProChk := by
  unfold Sh.ProChk; infer_instance

instance (sh : Sh) (v : Nat) : Decidable (sh.VecChk v) := by
  unfold Sh.VecChk; infer_instance

/-- `x · c + x · c · 2` is `3c · x`. -/
theorem mul_triple (x c : BitVec 64) : x * c + x * c * 2#64 = c * 3#64 * x := by
  calc x * c + x * c * 2#64 = x * c * 1#64 + x * c * 2#64 := by rw [BitVec.mul_one]
    _ = x * c * (1#64 + 2#64) := BitVec.mul_add.symm
    _ = c * 3#64 * x := by
      rw [show (1#64 + 2#64 : BitVec 64) = 3#64 from rfl, BitVec.mul_assoc, BitVec.mul_comm x]

/-- The prologue's `shl $k, %rsi; lea (%rsi,%rsi,2)`: `3 · 2^k` times RSI. -/
theorem shl_triple (x : BitVec 64) (k : Nat) (hk : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    x <<< shiftCount .W64 (BitVec.ofNat 64 k) + x <<< shiftCount .W64 (BitVec.ofNat 64 k) * 2#64 =
      BitVec.twoPow 64 k * 3#64 * x := by
  rw [hk, BitVec.shiftLeft_eq_mul_twoPow, mul_triple]

theorem leaves_ok : leaves.Ok where
  pos := by decide
  fits := by decide
  cnt env := by
    show Sym.eval env leaves.cnt = _
    simp only [leaves, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [shl_triple _ 5 (by decide)]
    rfl
  len := by decide +kernel
  pro := by decide +kernel
  next := by decide +kernel
  vecs := by decide +kernel
  jmp := by decide +kernel
  ends := by decide +kernel

theorem layers_ok : layers.Ok where
  pos := by decide
  fits := by decide
  cnt env := by
    show Sym.eval env layers.cnt = _
    simp only [layers, Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact BitVec.mul_comm _ _
  len := by decide +kernel
  pro := by decide +kernel
  next := by decide +kernel
  vecs := by decide +kernel
  jmp := by decide +kernel
  ends := by decide +kernel

theorem guard_ok : guard.Ok where
  pos := by decide
  fits := by decide
  cnt env := by
    show Sym.eval env guard.cnt = _
    simp only [guard, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [shl_triple _ 3 (by decide)]
    rfl
  len := by decide +kernel
  pro := by decide +kernel
  next := by decide +kernel
  vecs := by decide +kernel
  jmp := by decide +kernel
  ends := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Drop.Slice
