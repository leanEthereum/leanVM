module

public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64Vec
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64Vec2
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec3

/-!
# The drops of `K` `Vec<Vec<T>>`s, run by the symbolic executor (x86-64)

`core::ptr::drop_glue` of `Vec<Vec<MaybeUninit<F64>>>` (`Field.Gf264F64Vec`, `K = 1`), of
`(Vec<Vec<F64>>, Vec<Vec<F64>>)` (`Field.Gf264F64Vec2`, `K = 2`) and of `[Vec<Vec<F192>>; 3]`
(`Field.Gf264x3F192Vec3`, `K = 3`): `K` `Vec<Vec<T>>`s (`(cap, ptr, len)`), 24 bytes apart. Each
function is `drop_glue::<RowSet>`'s code (`RowSet.Exec`) for `K` rows `24` bytes apart: it pushes RBX
and R12 to R15, keeps the value in `rT` and a row's chunks' buffer in `rB`, and drops row `j` (the
`Vec<Vec<T>>` at byte `24 j`) by the same 24 directives from `rs j`:

- the head (`rs j` to `+5`, `0 < j`): `rB` the chunks' buffer, R15 their count, the end if none (for
  row `0`, the prologue's tail, directives `0` to `11`, which reads them through RDI);
- the setup (`+5`): R12 eight bytes into the first chunk, R13 `free`;
- per chunk, the test of its capacity (`+13`), the call of `free` on its buffer (`+16`) and the
  jump on (`+18`); the move to the next (`+9`), the end after the last;
- the end (`+19`): the test of the chunks' `Vec`'s capacity, then (rows `0` to `K - 2`) the call of
  `free` on its buffer (`+22`), on to the next row at `nx j`.

The last row's end tail-calls `free` on its buffer (`rs (K - 1) + 22`) or returns (`rs (K - 1) +
29`, at `nx (K - 1)`). In the `K = 2` and `K = 3` drops `rT` is RBX and `rB` R14, as in `RowSet`'s; in
the `K = 1` drop they are swapped (`movq %rdi, %r14`, `movq 8(%rdi), %rbx`, `movq %rbx, %rdi`).

The layout, from the assembly of `.Lfunc_begin330`, `340` and `389`: row `j`'s `(cap, ptr, len)` at
`24 j` (`movq 8(%rdi)`, `movq 16(%rdi)`, `cmpq $0, (%r14)`; row `1`'s `32(%rbx)`, `40(%rbx)`,
`24(%rbx)`; row `2`'s `56`, `64`, `48`); each chunk a `Vec` of 24 bytes (`addq $24, %r12`), its
capacity at `0` and buffer at `8` (`leaq 8(%rbx), %r12`, `cmpq $0, -8(%r12)`, `movq (%r12), %rdi`).

`rows`, `outers` and `ends` check what each block's run does, by the kernel, for each of `vv1`,
`vv2` and `vv3`.
-/

namespace ProverX64V3Clmul.DropGlue.VecVec

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.DropGlue.RowSet (tF lS nS Runs Same tz cz lRegs)

@[expose] public section

/-- **A drop of `K` `Vec<Vec<T>>`s**, `24` bytes apart in a value of `size` bytes: its code, entry,
each row's labels (its chunks' test, the move to the next chunk, its end, where its end goes on),
and whether the value and the chunks' buffer are in R14 and RBX (`swap`) rather than RBX and R14. -/
structure Sh where
  K : Nat
  size : Nat
  code : List Directive
  entry : Label
  labs : Nat → Label × Label × Label × Label
  swap : Bool

/-- The register that keeps the value. -/
def Sh.rT (sh : Sh) : Reg64 := if sh.swap then .r14 else .rbx

/-- The register that keeps a row's chunks' buffer. -/
def Sh.rB (sh : Sh) : Reg64 := if sh.swap then .rbx else .r14

/-- Row `j`'s chunks' test. -/
abbrev Sh.lTest (sh : Sh) (j : Nat) : Label := (sh.labs j).1

/-- Row `j`'s move to the next chunk. -/
abbrev Sh.lMove (sh : Sh) (j : Nat) : Label := (sh.labs j).2.1

/-- Row `j`'s end. -/
abbrev Sh.lEnd (sh : Sh) (j : Nat) : Label := (sh.labs j).2.2.1

/-- Where row `j`'s end goes on to. -/
abbrev Sh.nx (sh : Sh) (j : Nat) : Label := (sh.labs j).2.2.2

/-- The `n` directives of the code from `a`. -/
def Sh.sl (sh : Sh) (a n : Nat) : List Directive := (sh.code.drop a).take n

/-- The first directive of row `j`'s 24. -/
abbrev rs (j : Nat) : Nat := 6 + 24 * j

/-- Row `j`'s offset in the value. -/
abbrev ro (j : Nat) : Nat := 24 * j

/-- The first directive of the last row's tail call. -/
abbrev Sh.tc (sh : Sh) : Nat := rs (sh.K - 1) + 22

/-- The first directive of the return. -/
abbrev Sh.rt (sh : Sh) : Nat := rs (sh.K - 1) + 29

/-- The entry: region 0 the frame, region 1 the value, at RDI. -/
def Sh.eS (sh : Sh) : SState :=
  init [56, sh.size] [(.rsp, .ptr 0 ((tF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- The value's blocks: region 1 the value, at `rT`, region 2 `free`'s GOT slot. -/
def Sh.tS (sh : Sh) : SState :=
  (init [56, sh.size, 8] [(.rsp, .ptr 0 8), (sh.rT, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- **Row `j`'s blocks** (`0 < j` for the head) to its end's test. -/
abbrev Sh.RowChk (sh : Sh) (j : Nat) : Prop :=
  rs j + 24 ≤ sh.code.length ∧
  sh.code[rs j + 9]? = some (.label (sh.lMove j)) ∧
  sh.code[rs j + 13]? = some (.label (sh.lTest j)) ∧
  sh.code[rs j + 19]? = some (.label (sh.lEnd j)) ∧
  (0 < j → Runs (sh.sl (rs j) 5) sh.tS fun S' x ↦ x = .cond (tz (ro j + 16)) (sh.lEnd j) ∧
    S'.mem = [] ∧ Same [.rsp, sh.rT, .rbp] sh.tS S' ∧ S'.reg sh.rB = some (.load 1 (ro j + 8) 8) ∧
    S'.reg .r15 = some (.load 1 (ro j + 16) 8)) ∧
  Runs (sh.sl (rs j + 5) 3) sh.tS (fun S' x ↦ x = .jump (sh.lTest j) ∧ S'.mem = [] ∧
    Same [.rsp, sh.rT, .rbp, sh.rB, .r15] sh.tS S' ∧
    S'.reg .r12 = some (.bin .add .W64 (.reg sh.rB) (.lit 8)) ∧ S'.reg .r13 = some (.label "free")) ∧
  Runs (sh.sl (rs j + 13) 3) lS (fun S' x ↦ x = .cond (cz 0) (sh.lMove j) ∧ S'.mem = [] ∧
    Same lRegs lS S') ∧
  Runs (sh.sl (rs j + 16) 2) lS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps lS S' = true ∧ S'.reg .rdi = some (.load 1 8 8)) ∧
  Runs (sh.sl (rs j + 18) 1) nS (fun S' x ↦ x = .jump (sh.lMove j) ∧ S'.mem = [] ∧
    Same lRegs nS S') ∧
  Runs (sh.sl (rs j + 9) 4) nS (fun S' x ↦
    x = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)) (sh.lEnd j) ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r13, .r14] nS S' ∧
    S'.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    S'.reg .r12 = some (.bin .add .W64 (.lit 24) (.reg .r12))) ∧
  Runs (sh.sl (rs j + 19) 3) sh.tS (fun S' x ↦ x = .cond (cz (ro j)) (sh.nx j) ∧ S'.mem = [] ∧
    Same [.rsp, sh.rT, .rbp, sh.rB] sh.tS S')

/-- **Row `j`'s end's call** (`j + 1 < K`), on to the next row's head. -/
abbrev Sh.OuterChk (sh : Sh) (j : Nat) : Prop :=
  sh.code[rs j + 24]? = some (.label (sh.nx j)) ∧
  Runs (sh.sl (rs j + 22) 2) sh.tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps sh.tS S' = true ∧ S'.reg .rdi = some (.reg sh.rB))

/-- **The prologue and the end.** -/
abbrev Sh.EndChk (sh : Sh) : Prop :=
  sh.code.length = rs (sh.K - 1) + 36 ∧ sh.code[0]? = some (.label sh.entry) ∧
  sh.code[sh.rt]? = some (.label (sh.nx (sh.K - 1))) ∧
  Runs (sh.sl 0 11) sh.eS (fun S' x ↦ x = .cond (tz 16) (sh.lEnd 0) ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg sh.rT = some (.ptr 1 0) ∧ S'.reg .rbp = some (.reg .rbp) ∧ S'.reg sh.rB = some (.load 1 8 8) ∧
    S'.reg .r15 = some (.load 1 16 8)) ∧
  Runs (sh.sl sh.tc 7) sh.tS (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp) ∧
    S'.reg .rdi = some (.reg sh.rB)) ∧
  Runs (sh.sl sh.rt 7) sh.tS (fun S' x ↦ x = .ret (.load 0 (tF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp))

/-- **What the run needs of a drop's code**: at least one row, the rows inside the value, and the
checks. -/
structure Sh.Ok (sh : Sh) : Prop where
  pos : 0 < sh.K
  fits : 24 * sh.K ≤ sh.size
  rows : ∀ j < sh.K, sh.RowChk j
  outers : ∀ j, j + 1 < sh.K → sh.OuterChk j
  ends : sh.EndChk

/-! ## The three drops -/

/-- `drop_glue::<Vec<Vec<MaybeUninit<F64>>>>` (`.LBB330_2`, `_4`, `_5`, `_6`). -/
def vv1 : Sh where
  K := 1
  size := 24
  code := ProverX64V3Clmul.Field.Gf264F64Vec.code
  entry := ProverX64V3Clmul.Field.Gf264F64Vec.entryLabel
  labs _ := open ProverX64V3Clmul.Field.Gf264F64Vec in (label_2, label_4, label_5, label_6)
  swap := true

/-- `drop_glue::<(Vec<Vec<F64>>, Vec<Vec<F64>>)>` (`.LBB340_2` to `_13`). -/
def vv2 : Sh where
  K := 2
  size := 48
  code := ProverX64V3Clmul.Field.Gf264F64Vec2.code
  entry := ProverX64V3Clmul.Field.Gf264F64Vec2.entryLabel
  labs := open ProverX64V3Clmul.Field.Gf264F64Vec2 in fun
    | 0 => (label_2, label_4, label_5, label_7)
    | _ => (label_9, label_11, label_12, label_13)
  swap := false

/-- `drop_glue::<[Vec<Vec<F192>>; 3]>` (`.LBB389_2` to `_20`). -/
def vv3 : Sh where
  K := 3
  size := 72
  code := ProverX64V3Clmul.Field.Gf264x3F192Vec3.code
  entry := ProverX64V3Clmul.Field.Gf264x3F192Vec3.entryLabel
  labs := open ProverX64V3Clmul.Field.Gf264x3F192Vec3 in fun
    | 0 => (label_2, label_4, label_5, label_7)
    | 1 => (label_9, label_11, label_12, label_14)
    | _ => (label_16, label_18, label_19, label_20)
  swap := false

end

public section

theorem vv1_row0 : vv1.RowChk 0 := by and_intros <;> decide +kernel
theorem vv1_ends : vv1.EndChk := by and_intros <;> decide +kernel

theorem vv1_ok : vv1.Ok where
  pos := by decide
  fits := by decide
  rows | 0, _ => vv1_row0 | _ + 1, h => by change _ < 1 at h; omega
  outers _ h := by change _ < 1 at h; omega
  ends := vv1_ends

theorem vv2_row0 : vv2.RowChk 0 := by and_intros <;> decide +kernel
theorem vv2_row1 : vv2.RowChk 1 := by and_intros <;> decide +kernel
theorem vv2_outer0 : vv2.OuterChk 0 := by decide +kernel
theorem vv2_ends : vv2.EndChk := by and_intros <;> decide +kernel

theorem vv2_ok : vv2.Ok where
  pos := by decide
  fits := by decide
  rows | 0, _ => vv2_row0 | 1, _ => vv2_row1 | _ + 2, h => by change _ < 2 at h; omega
  outers | 0, _ => vv2_outer0 | _ + 1, h => by change _ < 2 at h; omega
  ends := vv2_ends

theorem vv3_row0 : vv3.RowChk 0 := by and_intros <;> decide +kernel
theorem vv3_row1 : vv3.RowChk 1 := by and_intros <;> decide +kernel
theorem vv3_row2 : vv3.RowChk 2 := by and_intros <;> decide +kernel
theorem vv3_outer0 : vv3.OuterChk 0 := by decide +kernel
theorem vv3_outer1 : vv3.OuterChk 1 := by decide +kernel
theorem vv3_ends : vv3.EndChk := by and_intros <;> decide +kernel

theorem vv3_ok : vv3.Ok where
  pos := by decide
  fits := by decide
  rows | 0, _ => vv3_row0 | 1, _ => vv3_row1 | 2, _ => vv3_row2 | _ + 3, h => by change _ < 3 at h; omega
  outers | 0, _ => vv3_outer0 | 1, _ => vv3_outer1 | _ + 2, h => by change _ < 3 at h; omega
  ends := vv3_ends

end

end ProverX64V3Clmul.DropGlue.VecVec
