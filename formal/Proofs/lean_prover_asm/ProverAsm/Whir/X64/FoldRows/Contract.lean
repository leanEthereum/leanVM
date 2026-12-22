module

public import Bridge.ProverAsm.Statement.Whir.Layout
public import Bridge.ProverAsm.Statement.Tables
public import ProverAsm.Model.Whir.Induce.Lanes

/-!
# `fold_rows`' contract, a local copy

`ProverAsm.Contract.Whir.FoldRowsPre`, `FoldRowsPost` and `FoldRowsSpec` (`Contract/Whir/X64.lean`) as
this branch states them, with the clauses this proof adds (`FoldRowsTable`, `FoldRowsGot`), until
the opening's statement (`Bridge/ProverAsm/Statement/Whir/X64.lean`) builds on the current runtime
and `Contract/Whir/X64.lean` with it. The definitions are the same text; on that merge this file
goes and the proof opens `ProverAsm.Contract.Whir`.
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir

@[expose] public section

/-- `whir_lanes::fold_rows`. -/
def foldRowsLabel : Label := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10whir_lanes9fold_rows"

/-- An `F192` at `a`. -/
def EAt (d : DataMem) (a : BitVec 64) (x : E) : Prop := BytesAt d a x.toBytes

/-- `.LCPI693_0`'s 16 bytes: `spill` of each nibble (`ProverAsm.Field.Lanes.spill`). -/
def shuffleA : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- The C function `fold_rows` calls through its GOT slot: `malloc` (`free` only on the unwinding
path, which no entry state reaches). -/
def foldRowsGot : List Label := ["malloc"]

/-- The loader's GOT slot of `malloc` holds its address, apart from the stack, the result, the rows
and the challenge, none of it the runtime's. (To go once the runtime's contracts state the
slots.) -/
def FoldRowsGot [Kraken.Labels] (σ : RtState) (S : Nat) (rows : List E) (m : MachineData) : Prop :=
  GotAt m S [(reg m .rdi, 24), (reg m .rsi, 24 * rows.length), (reg m .r8, 24)] foldRowsGot ∧
    ∀ l ∈ foldRowsGot, ∀ i < 8, ¬ σ.own (off (gotAddr l) i)

/-- `fold_rows`' read-only data, the byte shuffle `.LCPI693_0` (`.rodata.cst16`, `.p2align 4`): at its
label, apart from the stack and from the result it writes, `16`-aligned (its aligned load, `vmovdqa`),
none of the runtime's, which its allocation may write. (`Statement.tableAlign` does not list the label
yet.) -/
def FoldRowsTable [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) : Prop :=
  Statement.TableAt m S (".LCPI693_0", shuffleA) ∧
    (Kraken.label! ".LCPI693_0").toBitVec.toNat % 16 = 0 ∧
    Statement.ApartTables (reg m .rdi) 24 [(".LCPI693_0", shuffleA)] ∧
    ∀ i < 16, ¬ σ.own ((Kraken.label! ".LCPI693_0").toBitVec + BitVec.ofNat 64 i)

/-- The width's double fits in a `usize`: the code computes `2 * width` (`rows.chunks(2 * width)`) in 64
bits, and a wrapped double would chunk the rows otherwise than the model. (The opening calls `fold_rows`
with the terms' count, far below.) -/
def FoldRowsWidth (width : Nat) : Prop := 2 * width < 2 ^ 64

/-- `fold_rows`'s entry state, with `S` bytes of stack: the runtime at `σ`, RSP `8` mod `16` (the
call's alignment), the direction flag clear; its read-only data (`FoldRowsTable`); the result's 24
bytes at RDI; the rows at RSI, RDX; `width > 0` in RCX, its double in 64 bits (`FoldRowsWidth`); the
challenge at R8. The regions are apart, off the stack, none of the runtime's; the loader's GOT slot of
`malloc` (`FoldRowsGot`). -/
def FoldRowsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (rows : List E) (width : Nat)
    (r : E) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ FoldRowsTable σ S m ∧
    Mapped m.dmem (reg m .rdi) 24 ∧
    EsAt m.dmem (reg m .rsi) rows ∧ (reg m .rdx).toNat = rows.length ∧ (reg m .rcx).toNat = width ∧
    0 < width ∧ FoldRowsWidth width ∧ EAt m.dmem (reg m .r8) r ∧
    Regions σ m S [(reg m .rdi, 24), (reg m .rsi, 24 * rows.length), (reg m .r8, 24)] ∧
    FoldRowsGot σ S rows m

/-- `fold_rows`'s return: at the result a `Vec<F192>` in a fresh heap block holding the model's
`foldRows`; memory changes only in the result, the runtime's memory and the stack. -/
def FoldRowsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (rows : List E) (width : Nat) (r : E)
    (m m' : MachineData) : Prop :=
  ∃ σ' ptr cap, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ KeepsLive σ σ' ∧ m'.df = false ∧
    VecEAt m'.dmem (reg m .rdi) ptr (ProverAsm.Model.Whir.Induce.foldRows rows.toArray width r).toList ∧
    UsizeAt m'.dmem (reg m .rdi) cap ∧ (0 < cap → Fresh S σ σ' m m' ptr (24 * cap))

/-- **`fold_rows`'s contract.** -/
def FoldRowsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ rows width r, SpecOrStop (Kraken.label! foldRowsLabel) (FoldRowsPre rt S σ rows width r)
    (FoldRowsPost rt S σ rows width r)

end

end ProverAsm.Whir.X64.FoldRows
