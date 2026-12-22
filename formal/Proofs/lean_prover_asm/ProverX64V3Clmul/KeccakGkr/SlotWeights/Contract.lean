module

public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Model.KeccakGkr.Open.Model
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenSlotWeights

/-!
# `slot_weights`' contract on x86-64

`slot_weights(shape, claim, first, count) -> Vec<F192>` (`crates/prover/keccak_gkr/src/open.rs`)
on the pinned tier: the `Vec`'s 24 bytes `out` at RDI, the `Shape` in RSI, RDX (`n_log`, `depth`),
`&Claim` at RCX (its point's `Vec` at `0`, its weights' at `24`), `first` in R8, `count` in R9. It
calls `eq_table` on the point past `pack_vars` (the parallel table, which dispatches on the pool),
allocates the `64 << slot_log` entries by `malloc`, writes them, stores the `Vec` at `out` and
frees `eq`'s buffer by a tail jump to `free`. Its panics (`slice_index_fail`,
`panic_bounds_check`, `handle_error`) are stop entries (`SpecOrStop`).

`eq_table`'s contract is a hypothesis at the call (`EqCall`), stated in the runtime's terms here:
the table's values (`ProverAsm.Mle.eqWeight`), its block live and handed out, and its effect a
`Frame` that may write, beyond its stack and its `Vec`, the bytes `D` (the pool's memory: the
dispatch's footprint), and give them to the runtime.

`SwPre rt S σ D sh c pp wp first count`: the runtime's precondition with `S` bytes for the callees below
the function's `128` (`RtPre rt (S + 128) σ`), the direction flag clear, RSP `8` modulo `16`, the
shape (`depth > 0`, which `divb` divides by), the claim `c` at RCX, its point and weights at the
buffers its `Vec`s hold, `out`, the claim and the buffers apart from the stack, from the runtime's
memory, from the GOT and from `D`; the reduction table at `.LCPI223_0`, 16-aligned; `first + count`
below `2^40` (the indices' products do not wrap).

`SwPost`: the callee-saved registers and mapped memory kept, the direction flag clear; `out` holds
`(64·2^slot_log, buf, 64·2^slot_log)`, entry `i` at `buf + 24 i` the model's `slotWeights`; the
run's effect a `Frame` from the entry that writes the stack, `out` and `D`; `buf`'s block live.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr
open LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverAsm.Model.KeccakGkr (Shape slotWeights)

@[expose] public section

/-- `eq_table`'s symbol. -/
def eqTableLabel : Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear8eq_table"

/-- The function's frame: six pushes, `72` bytes of locals, the callees' return slot. -/
abbrev frameBytes : Nat := 128

/-- The reduction table's label. -/
def tableLabel : Label := ".LCPI223_0"

/-- `n` bytes at `a` the function reads or writes: data memory, not wrapping, apart from the stack
the call gives (`S + 128` bytes and the return address), the runtime's memory, its GOT and `D`. -/
def Area [Kraken.Labels] (S : Nat) (σ : RtState) (D : BitVec 64 → Prop) (m : MachineData)
    (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    Apart (rspOf m - BitVec.ofNat 64 (S + frameBytes)) (S + frameBytes + 8) a n ∧
    GotApart a n ∧ ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ D (a + BitVec.ofNat 64 i)

/-- A claim at `a`: its point in the buffer `pp`, its weights in `wp`. -/
structure ClaimAt (d : DataMem) (a pp wp : BitVec 64) (c : KeccakClaim) : Prop where
  pPtr : WordAt d (a + 8#64) 8 pp.toNat
  pLen : WordAt d (a + 16#64) 8 c.point.length
  wPtr : WordAt d (a + 32#64) 8 wp.toNat
  wLen : WordAt d (a + 40#64) 8 c.weights.length
  point : EsAt d pp c.point
  weights : EsAt d wp c.weights

/-! ## `eq_table` at the call -/

/-- **`eq_table`'s call** from `slot_weights` entered at `m0`: RDI the `Vec`'s 24 bytes in the frame
(`40` above the callee's RSP), RSI and RDX the point `r`, the runtime's precondition with `S`
bytes, the direction flag clear, RSP `8` modulo `16` (System V, at the callee's entry), memory as
at the entry outside the frame. -/
structure EqCallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (m0 : MachineData) (r : List E) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  rdi : reg m .rdi = rspOf m + 40#64
  rdx : reg m .rdx = BitVec.ofNat 64 r.length
  len : r.length < 59
  rAt : EsAt m.dmem (reg m .rsi) r
  same : SameOutside m0.dmem m.dmem
    (InRange (rspOf m0 - BitVec.ofNat 64 frameBytes) frameBytes)
  rsp : rspOf m = rspOf m0 - BitVec.ofNat 64 frameBytes

/-- **`eq_table`'s return**: the callee-saved registers kept, the direction flag clear; the `Vec`
`(2^n, buf, 2^n)` at RDI, `buf[x] = eq(r, x)`; the effect a `Frame` that writes the stack, the `Vec`
and `D`, gives the runtime `D`; `buf`'s block live, its bytes the runtime's, unmapped or `D`'s
before the call. -/
def EqCallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (r : List E) (m m' : MachineData) : Prop :=
  let N := 2 ^ r.length; let out := reg m .rdi
  Saved m m' ∧ m'.df = false ∧ ∃ (σ' : RtState) (buf : BitVec 64),
    Frame rt σ σ' (fun p ↦ scratch m S p ∨ InRange out 24 p ∨ D p) D m m' ∧
    WordAt m'.dmem out 8 N ∧ WordAt m'.dmem (out + 8#64) 8 buf.toNat ∧
    WordAt m'.dmem (out + 16#64) 8 N ∧
    (∀ x < N, EAt m'.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) ∧
    buf ≠ 0 ∧ (buf, 24 * N) ∈ σ'.live ∧
    ∀ i < 24 * N, σ.own (buf + BitVec.ofNat 64 i) ∨ (m.dmem.get? (buf + BitVec.ofNat 64 i)).isNone ∨
      D (buf + BitVec.ofNat 64 i)

/-- **`eq_table`'s contract at the call** from `slot_weights` entered at `m0`. -/
def EqCall [Host] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop) (m0 : MachineData) :
    Prop :=
  ∀ r, SpecOrStop (Kraken.label! eqTableLabel) (EqCallPre rt S σ D m0 r) (EqCallPost rt S σ D r)

/-! ## The contract -/

/-- **`slot_weights`' precondition.** -/
structure SwPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (sh : Shape) (c : KeccakClaim) (pp wp : BitVec 64) (first count : Nat) (m : MachineData) :
    Prop where
  rt : RtPre rt (S + frameBytes) σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  nLog : reg m .rsi = BitVec.ofNat 64 sh.nLog
  depth : reg m .rdx = BitVec.ofNat 64 sh.depth
  depth0 : 0 < sh.depth
  depthLt : sh.depth < 2 ^ 64
  nLogLt : sh.nLog < 2 ^ 64
  eqLen : c.point.length - sh.packVars < 59
  firstR : reg m .r8 = BitVec.ofNat 64 first
  countR : reg m .r9 = BitVec.ofNat 64 count
  small : first + count < 2 ^ 40
  claim : ClaimAt m.dmem (reg m .rcx) pp wp c
  claimA : Area S σ D m (reg m .rcx) 48
  pointA : Area S σ D m pp (24 * c.point.length)
  weightsA : Area S σ D m wp (24 * c.weights.length)
  out : Area S σ D m (reg m .rdi) 24
  table : WordAt m.dmem (addrOf tableLabel) 16 spillWord
  table16 : (addrOf tableLabel).toNat % 16 = 0
  tableA : Area S σ D m (addrOf tableLabel) 16
  apart : [(reg m .rdi, 24), (reg m .rcx, 48), (pp, 24 * c.point.length),
    (wp, 24 * c.weights.length), (addrOf tableLabel, 16)].Pairwise
      fun a b ↦ Apart a.1 a.2 b.1 b.2 ∨ a.2 = 0 ∨ b.2 = 0
  dNotStack : ∀ p, D p → ¬ scratchRet m (S + frameBytes) p
  dNotGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ D (gotAddr l + BitVec.ofNat 64 i)

/-- **`slot_weights`' postcondition.** -/
def SwPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (sh : Shape) (c : KeccakClaim) (first count : Nat) (m m' : MachineData) : Prop :=
  let len := 64 * 2 ^ sh.slotLog; let out := reg m .rdi
  Saved m m' ∧ m'.df = false ∧ ∃ (σ' : RtState) (buf : BitVec 64),
    Frame rt σ σ' (fun p ↦ scratch m (S + frameBytes) p ∨ InRange out 24 p ∨ D p) D m m' ∧
    WordAt m'.dmem out 8 len ∧ WordAt m'.dmem (out + 8#64) 8 buf.toNat ∧
    WordAt m'.dmem (out + 16#64) 8 len ∧
    (∀ i < len, EAt m'.dmem (buf + BitVec.ofNat 64 (24 * i))
      ((slotWeights sh c first count).getD i 0)) ∧
    (buf, 24 * len) ∈ σ'.live

/-- **`slot_weights`' contract**, given `eq_table`'s at its call, `malloc`'s and `free`'s. -/
def SwSpec [Host] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop) (sh : Shape)
    (c : KeccakClaim) (pp wp : BitVec 64) (first count : Nat) : Prop :=
  SpecOrStop (Kraken.label! OpenSlotWeights.entryLabel) (SwPre rt S σ D sh c pp wp first count)
    (SwPost rt S σ D sh c first count)

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
