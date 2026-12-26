module

public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverX64V3Clmul.Mle.EqTab.Contract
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

`eq_table`'s contract is a hypothesis at the call (`EqCall`): `EqTab.EqTabPost` from the call's
facts (`EqCallPre`). `EqTab.EqTableSpec` gives it (`EqTab.lean`, `eqCall_of_spec`).

`SwPre rt S Sc σ X lines D sh c pp wp first count`: the runtime's precondition with `S` bytes for
the callees below the function's `128` (`RtPre rt (S + 128) σ`), the direction flag clear, RSP `8`
modulo `16`, the shape (`depth > 0`, which `divb` divides by), the claim `c` at RCX, its point and
weights at the buffers its `Vec`s hold, `out`, the claim and the buffers apart from the stack, from
the runtime's memory, from the GOT and from `D`; the reduction table at `.LCPI223_0`, 16-aligned;
`first + count` below `2^40` (the indices' products do not wrap). For `eq_table` (`EqTabPre`): its
stack within `S` (`Sc` for the dispatch's callees), the dispatch's shared memory (`FillTab.DispAt`
with the workers' scratches `lines`), the point, `out`, `fill_eq_doubling`'s constants and the
stack none of the dispatch's shared bytes, and `D` every byte the dispatch may write (`Disp.W`).

`SwPost rt S σ X lines D sh c first count`: the callee-saved registers and mapped memory kept, the
direction flag clear; `out` holds `(64·2^slot_log, buf, 64·2^slot_log)`, entry `i` at `buf + 24 i`
the model's `slotWeights`; the run's effect a `Frame` from the entry that writes the stack, `out`
and `D`, and hands the runtime only the workers' scratches' lines; `buf` nonzero and `8`-aligned,
its block live, its bytes the
runtime's, unmapped or the old lines' at the entry; the live blocks of positive size kept but the
old lines; the dispatch's shared memory again, its new lines from the runtime's memory, unmapped
memory or `D` and none of `buf`, the workers' array unchanged.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.KeccakGkr
open ProverAsm.Runtime hiding Disp
open LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverAsm.Model.KeccakGkr (Shape slotWeights)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)

@[expose] public section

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

/-- An `Area` that is none of the dispatch's shared bytes either. -/
def AreaX [Kraken.Labels] (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (D : BitVec 64 → Prop) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Area S σ D m a n ∧ ∀ i < n, ¬ X.Shared lines m.dmem (a + BitVec.ofNat 64 i)

/-- A claim at `a`: its point in the buffer `pp`, its weights in `wp`. -/
structure ClaimAt (d : DataMem) (a pp wp : BitVec 64) (c : KeccakClaim) : Prop where
  pPtr : WordAt d (a + 8#64) 8 pp.toNat
  pLen : WordAt d (a + 16#64) 8 c.point.length
  wPtr : WordAt d (a + 32#64) 8 wp.toNat
  wLen : WordAt d (a + 40#64) 8 c.weights.length
  point : EsAt d pp c.point
  weights : EsAt d wp c.weights

/-! ## `eq_table` at the call -/

/-- `eq_table`'s point: the claim's past `pack_vars`. -/
abbrev rOf (sh : Shape) (c : KeccakClaim) : List E := c.point.drop sh.packVars

/-- `eq`'s length. -/
abbrev nOf (sh : Shape) (c : KeccakClaim) : Nat := 2 ^ (rOf sh c).length

/-- **`eq_table`'s call** from `slot_weights` entered at `m0`: RDI the `Vec`'s 24 bytes in the frame
(`40` above the callee's RSP), RSI the point `rOf sh c` in the claim's point buffer `pp` past
`pack_vars`, RDX its length, the runtime's precondition with `S` bytes, the direction flag clear,
RSP `8` modulo `16` (System V, at the callee's entry), memory as at the entry outside the frame,
mapped memory kept. -/
structure EqCallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (pp : BitVec 64) (m : MachineData) :
    Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  rdi : reg m .rdi = rspOf m + 40#64
  rdx : reg m .rdx = BitVec.ofNat 64 (rOf sh c).length
  len : (rOf sh c).length < 59
  pv : sh.packVars ≤ c.point.length
  rsi : reg m .rsi = pp + BitVec.ofNat 64 (24 * sh.packVars)
  rAt : EsAt m.dmem (reg m .rsi) (rOf sh c)
  same : SameOutside m0.dmem m.dmem
    (InRange (rspOf m0 - BitVec.ofNat 64 frameBytes) frameBytes)
  kept : Kept m0.dmem m.dmem
  rsp : rspOf m = rspOf m0 - BitVec.ofNat 64 frameBytes

/-- **`eq_table`'s contract at the call** from `slot_weights` entered at `m0`. -/
def EqCall [Host] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (m0 : MachineData) (sh : Shape)
    (c : KeccakClaim) (pp : BitVec 64) : Prop :=
  SpecOrStop (Kraken.label! Field.MultilinearEqTable.entryLabel) (EqCallPre rt S σ D m0 sh c pp)
    (Mle.EqTab.EqTabPost rt S σ X lines D (rOf sh c))

/-! ## The contract -/

/-- **`slot_weights`' precondition.** -/
structure SwPre [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (sh : Shape) (c : KeccakClaim)
    (pp wp : BitVec 64) (first count : Nat) (m : MachineData) : Prop where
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
  outS : ∀ i < 24, ¬ X.Shared lines m.dmem (reg m .rdi + BitVec.ofNat 64 i)
  table : WordAt m.dmem (addrOf tableLabel) 16 spillWord
  table16 : (addrOf tableLabel).toNat % 16 = 0
  tableA : Area S σ D m (addrOf tableLabel) 16
  apart : [(reg m .rdi, 24), (reg m .rcx, 48), (pp, 24 * c.point.length),
    (wp, 24 * c.weights.length), (addrOf tableLabel, 16)].Pairwise
      fun a b ↦ Apart a.1 a.2 b.1 b.2 ∨ a.2 = 0 ∨ b.2 = 0
  dNotStack : ∀ p, D p → ¬ scratchRet m (S + frameBytes) p
  dNotGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ D (gotAddr l + BitVec.ofNat 64 i)
  /-- `eq_table`'s stack, its callees' `Sc`, within the callees' `S`. -/
  eqStack : Mle.EqTab.frameSize + Mle.FillTab.stackFor (c.point.length - sh.packVars) Sc ≤ S
  hSc : 160 ≤ Sc
  pointS : ∀ i < 24 * c.point.length, ¬ X.Shared lines m.dmem (pp + BitVec.ofNat 64 i)
  one : WordAt m.dmem (addrOf oneConst) 16 1
  oneA : AreaX S σ X lines D m (addrOf oneConst) 16
  s32 : WordAt m.dmem (addrOf spill32) 32 spill32Word
  s32Al : (addrOf spill32).toNat % 32 = 0
  s32A : AreaX S σ X lines D m (addrOf spill32) 32
  s16 : WordAt m.dmem (addrOf spill16) 16 spillWord
  s16Al : (addrOf spill16).toNat % 16 = 0
  s16A : AreaX S σ X lines D m (addrOf spill16) 16
  disp : DispAt X σ lines m.dmem
  /-- The stack is none of the dispatch's shared bytes. -/
  stackX : ∀ q, scratchRet m (S + frameBytes) q → ¬ X.Shared lines m.dmem q
  /-- With two threads, the pool ready for the dispatch. -/
  there : 2 ≤ X.T → X.There σ lines m.dmem
  /-- `D` holds every byte the dispatch may write. -/
  dW : ∀ q, X.W lines m.dmem q → D q

/-- **`slot_weights`' postcondition.** -/
def SwPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (sh : Shape) (c : KeccakClaim)
    (first count : Nat) (m m' : MachineData) : Prop :=
  let len := 64 * 2 ^ sh.slotLog; let out := reg m .rdi
  let oldLine : BitVec 64 → Prop := fun p ↦
    ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p
  SavedOff (fun p ↦ σ.own p ∨ oldLine p) m m' ∧ m'.df = false ∧ ∃ (σ' : RtState) (buf : BitVec 64),
    Frame rt σ σ' (fun p ↦ scratch m (S + frameBytes) p ∨ InRange out 24 p ∨ D p) oldLine m m' ∧
    WordAt m'.dmem out 8 len ∧ WordAt m'.dmem (out + 8#64) 8 buf.toNat ∧
    WordAt m'.dmem (out + 16#64) 8 len ∧
    (∀ i < len, EAt m'.dmem (buf + BitVec.ofNat 64 (24 * i))
      ((slotWeights sh c first count).getD i 0)) ∧
    buf ≠ 0 ∧ buf.toNat % 8 = 0 ∧ (buf, 24 * len) ∈ σ'.live ∧
    (∀ i < 24 * len, σ.own (buf + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (buf + BitVec.ofNat 64 i)).isNone ∨ oldLine (buf + BitVec.ofNat 64 i)) ∧
    (∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live) ∧
    ∃ lines', DispAt X σ' lines' m'.dmem ∧
      (∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
        σ.own p ∨ (m.dmem.get? p).isNone ∨ D p) ∧
      (∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
        ¬ InRange buf (24 * len) p) ∧
      (2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m.dmem σ' lines' m'.dmem)

/-- **`slot_weights`' contract**, given `eq_table`'s at its call, `malloc`'s and `free`'s. -/
def SwSpec [Host] (rt : Runtime) (S Sc : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (sh : Shape) (c : KeccakClaim)
    (pp wp : BitVec 64) (first count : Nat) : Prop :=
  SpecOrStop (Kraken.label! OpenSlotWeights.entryLabel)
    (SwPre rt S Sc σ X lines D sh c pp wp first count) (SwPost rt S σ X lines D sh c first count)

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
