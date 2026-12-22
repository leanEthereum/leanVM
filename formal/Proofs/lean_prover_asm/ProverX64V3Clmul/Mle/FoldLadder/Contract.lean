module

public import ProverX64V3Clmul.Mle.FoldLadder.Exec
public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverAsm.Mle.Eval
public import Bridge.ProverAsm.Statement.Runtime
public import NativeRustcX64.KeccakF.Bytes

/-!
# `fold_ladder`'s contract (x86-64)

`fold_ladder(cur, point) -> F192` (`crates/prover/primitives/src/multilinear.rs`) on the pinned
`x86v3clmul` tier, ingested as `ProverX64V3Clmul.Field.MultilinearFoldLadder`. rustc returns the
`F192` through RDI, passes the vector `cur: Vec<F192>`, which the function owns, by its address in
RSI (its capacity, buffer and length), and the slice `point` as RDX (address) and RCX (length).
Each `F192` is three little-endian words (`EqEval.EAt`). It reads `G_SPILL_256`'s first 16 bytes
(`.LCPI761_0`, 16-aligned, read by `vmovdqa`).

The function folds `cur` in place, one coordinate at a time (`ProverAsm.Mle.foldLadder`), stores
`cur[0]` to the result, and frees the buffer. It panics (`panic_bounds_check`, a stop entry) when
`cur` is empty. This is a package contract (untrusted): the proof is
`ProverX64V3Clmul.Mle.FoldLadder.fold_ladder_spec`.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)

@[expose] public section

/-- The table `cur` as the model reads it. -/
def curBuf (cs : List E) : ProverAsm.Mle.Buf E := fun j ↦ cs.getD j 0

/-- **`fold_ladder`'s precondition**, with `S` bytes of stack for `free`: the runtime's precondition
with `80` more bytes of stack (six pushes, 24 bytes of locals, a callee's return address), the
direction flag clear; the vector's 24 bytes at RSI (capacity `cap`, buffer `buf`, length `lenBV`, the
length of `cs`), apart from the stack; the buffer, when the vector is not empty, a live block of
`n ≥ 24 |cs|` bytes holding `cs`, apart from the stack and the vector; `point` at RDX, its length in
RCX, apart from the stack and the buffer; the result's 24 bytes at RDI, none of the runtime's or
of its GOT slots, apart from the stack, the buffer and the vector; `free`'s GOT slot; the constant. -/
structure FoldPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap buf lenBV : BitVec 64)
    (n : Nat) (cs ps : List E) (m : MachineData) : Prop where
  pre : RtPre rt (S + 80) σ m
  df : m.df = false
  hdr : Mapped m.dmem (reg m .rsi) 24
  hdrNW : NoWrap (reg m .rsi) 24
  hdrStack : Apart (reg m .rsi) 24 (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 88)
  wcap : KeccakF.WordAt m.dmem (reg m .rsi + BitVec.ofNat 64 0) cap
  wbuf : KeccakF.WordAt m.dmem (reg m .rsi + BitVec.ofNat 64 8) buf
  wlen : KeccakF.WordAt m.dmem (reg m .rsi + BitVec.ofNat 64 16) lenBV
  len : lenBV.toNat = cs.length
  live : 0 < cs.length → cap ≠ 0 ∧ (buf, n) ∈ σ.live ∧ 24 * cs.length ≤ n
  cur : EsAt m.dmem buf cs
  bufStack : Apart buf n (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 88)
  bufHdr : Apart buf n (reg m .rsi) 24
  pts : EsAt m.dmem (reg m .rdx) ps
  plen : reg m .rcx = BitVec.ofNat 64 ps.length
  ptsNW : (reg m .rdx).toNat + 24 * ps.length < 2 ^ 64
  ptsStack : Apart (reg m .rdx) (24 * ps.length) (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 88)
  ptsBuf : Apart (reg m .rdx) (24 * ps.length) buf n
  out : Mapped m.dmem (reg m .rdi) 24
  outNW : NoWrap (reg m .rdi) 24
  outStack : Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 88)
  outOwn : ∀ i < 24, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i)
  outBuf : Apart (reg m .rdi) 24 buf n
  outHdr : Apart (reg m .rdi) 24 (reg m .rsi) 24
  outGot : GotApart (reg m .rdi) 24
  got : GotAt m (S + 80) [(reg m .rsi, 24), (reg m .rdi, 24), (buf, n)] ["free"]
  spill : WordAt m.dmem (addrOf spillConst) 16 spillWord
  spillA : (addrOf spillConst).toNat % 16 = 0
  spillNW : (addrOf spillConst).toNat + 16 ≤ 2 ^ 64
  spillStack : Apart (addrOf spillConst) 16 (rspOf m - BitVec.ofNat 64 (S + 80)) (S + 88)

/-- **`fold_ladder`'s postcondition**: the result `foldLadder cur |cur| point` at RDI; memory as the
runtime's `RtPost` allows, the result's bytes and the buffer given, the buffer freed. -/
def FoldPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (buf : BitVec 64) (n : Nat)
    (cs ps : List E) (m m' : MachineData) : Prop :=
  EAt m'.dmem (reg m .rdi) (ProverAsm.Mle.foldLadder (curBuf cs) cs.length ps) ∧
    ∃ σ', RtPost rt (S + 80) σ σ' (fun a ↦ InRange (reg m .rdi) 24 a ∨ InRange buf n a) m m' ∧
      σ'.live = σ.live.erase (buf, n) ∧ m'.df = false

/-- **`fold_ladder`'s contract**: it returns as `FoldPost`, or stops (`cur` is empty). -/
def FoldSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cap buf lenBV n cs ps, SpecOrStop (Kraken.label! ProverX64V3Clmul.Field.MultilinearFoldLadder.entryLabel)
    (FoldPre rt S σ cap buf lenBV n cs ps) (FoldPost rt S σ buf n cs ps)

end

end ProverX64V3Clmul.Mle.FoldLadder
