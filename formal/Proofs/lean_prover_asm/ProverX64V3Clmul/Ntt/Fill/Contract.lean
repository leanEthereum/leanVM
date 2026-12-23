module

public import NativeRustcX64.KeccakF.Bytes
public import Bridge.ProverX64V3Clmul.Code.Ntt.StageFill

/-!
# `Stage::fill`'s contract on x86-64

`Stage::fill(&self, stage, t0, octet)` (`crates/prover/pcs/src/ntt/stage.rs`) on the pinned `x86v3clmul`
tier (AVX2: `fill_stage_tiles` and its `fill_tile`s inlined, each tile four 4 × 4 transposes), ingested as
`ProverX64V3Clmul.Ntt.StageFill.code`. rustc passes `&self` in RDI, the slice `stage` as RSI (address)
and RDX (length in words), `t0` in RCX, `octet` in R8. `Stage` is 48 bytes at RDI (`StageAt`): the message's
address and length in words (`lanes.words`), `lanes.n_lanes`, `log_step`, `msg_rows`, `row_words`.

With `rows = stage.len() / 64`, the code transposes one octet of lanes of 8 residues from `t0`: word
`64 i + 8 s + k` of `stage` becomes lane `8 octet + k` of message row `t0 + s + i · 2^log_step`, which is
word `(row_words - 1 - lane) · msg_rows + row` of the message, or zero while the lane is padding
(`lane < row_words - n_lanes`): `fillWord`. It calls nothing but its assertions' panics.

The precondition states the function's assertions (`FillArgs`), as its caller (`GatheredPass::run`) has
them, so the panics are not reached and the contract is a `Spec`. They are caller obligations: the proof of
`transform` (through `GatheredPass::run`) shows each from its own state, never as a hypothesis of
`TransformPre`. With `rows = len / 64`:

- `len = 64 · rows`: the stage is whole rows of 64 words;
- `8 · octet + 8 ≤ row_words`: the octet's lanes are within a row;
- `n_lanes ≤ row_words`: the data lanes are within a row;
- `log_step < 64`: the shift by it is exact;
- `0 < rows → t0 + (rows - 1) · 2^log_step + 8 ≤ msg_rows`: the residues' rows are within a lane block;
- `n_lanes · msg_rows ≤ msg.len()`: the lane blocks are within the message;
- `8 · len < 2^63`: the stage is below `2^63` bytes (a slice's bound, `isize::MAX`, which the code's
  check of `len = 64 · rows` assumes: it masks the length's top four bits too). Not one of `FillArgs`:
  `transform` shows it from the stage's live block (`LiveMapped`).

It uses `fillStack` bytes of stack
(six pushes and 136 bytes of locals), reads the 48 bytes of `Stage` and the message's words, and writes
only `stage`'s `8 · len` bytes and its stack.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64

@[expose] public section

/-- `Stage::fill`'s label in the pinned prover. -/
def fillLabel : Label := "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt5stageNtB2_5Stage4fill"

/-- The stack `Stage::fill` uses: six pushes and 136 bytes of locals. -/
def fillStack : Nat := 184

/-- A `Stage`'s fields, as `Stage::fill` reads them. -/
structure Stage where
  /-- The message's address (`lanes.words`' pointer). -/
  msg : BitVec 64
  /-- The message's length in words. -/
  len : Nat
  /-- `lanes.n_lanes`: the lane blocks that carry data. -/
  nLanes : Nat
  /-- `log_step`: residues' rows `2^log_step` apart. -/
  logStep : Nat
  /-- `msg_rows`: words per lane block. -/
  msgRows : Nat
  /-- `row_words`: words per codeword row, the padding lanes first. -/
  rowWords : Nat

/-- The 48 bytes of `Stage` at `a`: the message's address and length, `n_lanes`, `log_step`, `msg_rows`,
`row_words`, a word each. -/
def StageAt (d : DataMem) (a : BitVec 64) (st : Stage) : Prop :=
  KeccakF.WordAt d a st.msg ∧ KeccakF.WordAt d (a + 8#64) (BitVec.ofNat 64 st.len) ∧
    KeccakF.WordAt d (a + 16#64) (BitVec.ofNat 64 st.nLanes) ∧
    KeccakF.WordAt d (a + 24#64) (BitVec.ofNat 64 st.logStep) ∧
    KeccakF.WordAt d (a + 32#64) (BitVec.ofNat 64 st.msgRows) ∧
    KeccakF.WordAt d (a + 40#64) (BitVec.ofNat 64 st.rowWords) ∧
    st.len < 2 ^ 64 ∧ st.nLanes < 2 ^ 64 ∧ st.logStep < 2 ^ 64 ∧ st.msgRows < 2 ^ 64 ∧ st.rowWords < 2 ^ 64

/-- **The word `Stage::fill` writes at `64 i + j`** of `stage`: lane `lane = 8 octet + j % 8` of message row
`t0 + j / 8 + i · 2^log_step`, zero while the lane is padding. -/
def fillWord (st : Stage) (msg : Nat → BitVec 64) (t0 octet i j : Nat) : BitVec 64 :=
  let lane := 8 * octet + j % 8
  if lane < st.rowWords - st.nLanes then 0
  else msg ((st.rowWords - 1 - lane) * st.msgRows + (t0 + j / 8 + i * 2 ^ st.logStep))

/-- `Stage::fill`'s assertions on its arguments, `rows = len / 64` rows of the stage: the stage whole rows,
the octet's lanes within a row and the data lanes too, the residues' rows within a lane block and the lane
blocks within the message. `log_step < 64`: the code shifts by it. -/
def FillArgs (st : Stage) (len t0 octet : Nat) : Prop :=
  let rows := len / 64
  len = 64 * rows ∧ 8 * octet + 8 ≤ st.rowWords ∧ st.nLanes ≤ st.rowWords ∧ st.logStep < 64 ∧
    (0 < rows → t0 + (rows - 1) * 2 ^ st.logStep + 8 ≤ st.msgRows) ∧ st.nLanes * st.msgRows ≤ st.len

/-- **`Stage::fill`'s entry**: its stack (any alignment: it makes no aligned access); `Stage` at RDI;
its message's first `n_lanes · msg_rows` words `msg`; the stage of RDX words at RSI; `t0` in RCX, `octet`
in R8, as `FillArgs`; the stage below `2^63` bytes (a slice's bound, `isize::MAX`, which the code's
check of the lengths assumes); the stack, `Stage`, the message and the stage not wrapping around and pairwise apart. -/
def FillPre (st : Stage) (msg : Nat → BitVec 64) (m : MachineData) : Prop :=
  let len := (reg m .rdx).toNat; let n := 8 * (st.nLanes * st.msgRows)
  StackOk m fillStack ∧ StageAt m.dmem (reg m .rdi) st ∧
    (∀ w < st.nLanes * st.msgRows, KeccakF.WordAt m.dmem (st.msg + BitVec.ofNat 64 (8 * w)) (msg w)) ∧
    FillArgs st len (reg m .rcx).toNat (reg m .r8).toNat ∧
    Mapped m.dmem (reg m .rsi) (8 * len) ∧ 8 * len < 2 ^ 63 ∧
    NoWrap (reg m .rdi) 48 ∧ NoWrap st.msg n ∧ NoWrap (reg m .rsi) (8 * len) ∧
    List.Pairwise (fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2)
      [(stackBelow m fillStack, fillStack + 8), (reg m .rdi, 48), (st.msg, n), (reg m .rsi, 8 * len)]

/-- **`Stage::fill`'s return**: word `64 i + j` of the stage, `i < rows`, `j < 64`, is `fillWord`; memory the
same outside the stage and the stack below RSP; the callee-saved registers kept, the direction flag kept. -/
def FillPost (st : Stage) (msg : Nat → BitVec 64) (m m' : MachineData) : Prop :=
  let len := (reg m .rdx).toNat; let s := reg m .rsi
  (∀ i < len / 64, ∀ j < 64, KeccakF.WordAt m'.dmem (s + BitVec.ofNat 64 (8 * (64 * i + j)))
      (fillWord st msg (reg m .rcx).toNat (reg m .r8).toNat i j)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange s (8 * len) p ∨ InRange (stackBelow m fillStack) fillStack p) ∧
    Saved m m' ∧ m'.df = m.df

/-- **`Stage::fill`'s contract.** -/
def FillSpec [Host] : Prop :=
  ∀ st msg, Spec (Kraken.label! fillLabel) (FillPre st msg) (FillPost st msg)

end

end ProverX64V3Clmul.Ntt.Fill
