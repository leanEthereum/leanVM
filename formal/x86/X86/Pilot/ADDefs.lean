module

public import X86.Pilot.ADCallees
public import X86.Pilot.GPow
public import X86.Pilot.HashFromState
public import X86.Pilot.PermuteAvx2
public import X86.Code.F.New_call_20

/-!
# `aggregate_deferred_claims`: the contract

`aggregate_deferred_claims::<StableProver>(table, public_inputs, claims, sums)` (`crates/aggregation/src/deferred.rs`,
`Deferred_aggregate_deferred_claims`). Arguments: RDI the result's slot (64 bytes), RSI and RDX the table (`u64`
words), RCX and R8 the public inputs (`[[F128; 2]]`, 32 bytes each), R9 the claims, the claims' count at `RSP + 8`, a
pointer to `sums`' header (`Vec<F128>`, moved in) at `RSP + 16`. A claim (`DeferredBytecodeClaim`, 40 bytes): its
point's header (capacity 0, pointer 8, length 16), its value at 24. The result: the hints (`Vec<(String,
Vec<Vec<E>>)>`) at 0, the reduced claim's point at 24, its value at 48.

`inOf m` reads the model's input (`ADModel.In`) from the entry; `Post` states the result as `ADModel.run` at the least
passing batching nonce: `hints` are the two pushes (`bc_sumcheck_msgs` with the messages, `bc_star_hint` with the
value), the point the challenges. `sums`' block is the function's: it is freed (`SavedOut`).

The loaded image is in the precondition (`ImageLoaded`, apart from every byte the function writes), so the products
are by `G_SPILL` (`gS`) and the transcript is the model's Keccak. The precondition fixes the shapes the caller
(`Node::aggregate_with`) passes and excludes every `ud2`: two claims per public input, `1024` sums per claim, a table
of `2^vars` words with `17 ≤ vars ≤ 40`, every point of `vars` coordinates, and a passing batching nonce below
`u64::MAX`. `K` is the stack below the return address, `Kc` the unproved callees'.
-/

namespace X86.Pilot.ADDefs

open X86 X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHost]

/-! ## The entry's values -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def tbP (m : MachineData) : BitVec 64 := reg m .rsi
def nW (m : MachineData) : Nat := (reg m .rdx).toNat
def piP (m : MachineData) : BitVec 64 := reg m .rcx
def npi (m : MachineData) : Nat := (reg m .r8).toNat
def clP (m : MachineData) : BitVec 64 := reg m .r9
def nc (m : MachineData) : Nat := (word m.dmem (rspOf m + 8#64)).toNat
/-- `sums`' header. -/
def sv (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + 16#64)

/-- Claim `i`. -/
def cla (m : MachineData) (i : Nat) : BitVec 64 := clP m + BitVec.ofNat 64 (40 * i)
def ptP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (cla m i + 8#64)
def ptN (m : MachineData) (i : Nat) : Nat := (word m.dmem (cla m i + 16#64)).toNat

/-- `sums`' block. -/
def sBlk (m : MachineData) : BitVec 64 × Nat := blkR m.dmem (sv m) 16

/-- The label's bytes, `RECURSION_AGG_LABEL`, and the hasher's initial state. -/
def labA : BitVec 64 := (Labels.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.26").toBitVec
def ivA : BitVec 64 := (Labels.label ".Lanon.d12256a0162cfca439d7922472b72cd2.1").toBitVec
/-- The streams' names, `bc_sumcheck_msgs` (16 bytes) and `bc_star_hint` (12). -/
def nmA : BitVec 64 := (Labels.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.27").toBitVec
def nsA : BitVec 64 := (Labels.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.28").toBitVec

/-- `hash_from_state(label, iv)`'s lanes, as its contract states them on the entry's memory. -/
def labH (m : MachineData) (j : Nat) : BitVec 64 :=
  (lane (HashFromState.final { m with regs := ((m.regs.set64 .rsi labA).set64 .rdx 31#64).set64 .rcx ivA }) j).toBitVec

/-- `g_pow(n)`, as its contract states it on the entry's memory. -/
def gpowAt (m : MachineData) (n : Nat) : BitVec 64 :=
  GPow.gpowM { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) }

/-- **The model's input** at the entry. -/
def inOf (m : MachineData) : In where
  nW := nW m
  tw j := word m.dmem (tbP m + BitVec.ofNat 64 (8 * j))
  npi := npi m
  pi i h := word128 m.dmem (piP m + BitVec.ofNat 64 (32 * i + 16 * h))
  nc := nc m
  pt i := elV m.dmem (ptP m i) (ptN m i)
  val i := word128 m.dmem (cla m i + 24#64)
  sums := vecV m.dmem (sv m)
  cnt := ofW (gpowAt m (npi m))
  h := labH m

/-- The streams' names. -/
def nmB (m : MachineData) : List UInt8 := bytesAt m.dmem nmA 16
def nsB (m : MachineData) : List UInt8 := bytesAt m.dmem nsA 12

/-- The log of the table's size. -/
def vars (m : MachineData) : Nat := Nat.log2 (nW m)

end

/-! ## The contract -/

section
variable [XHost] [AllocModel]

/-- The read-only ranges with literal sizes: the table, the public inputs, the claims, the label, the hasher's state,
the names, the round constants, `G_SPILL`, `g_pow`'s tables. -/
def roL (m : MachineData) : List (BitVec 64 × Nat) :=
  [(tbP m, 8 * nW m), (piP m, 32 * npi m), (clP m, 40 * nc m), (labA, 31), (ivA, 200), (nmA, 16), (nsA, 12),
    (KeccakF.tbl KeccakF.rcL, 192), (FieldMul.tableAddr, 16), (GPow.loT, 524288), (GPow.hiT, 524288), (GPow.mT, 8)]

/-- The ranges the function may write: the result's slot, the stack below the return address, the stack arguments,
`sums`' header and block, the registry. -/
def wrL (K : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), sBlk m, (base, size)]

/-- **The precondition.** -/
structure Pre (K Kc : Nat) (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  kLo : 1000 + Kc + 4096 ≤ K
  aMap : Mapped m.dmem (rspOf m + 8#64) 16
  aNw : NoWrap (rspOf m + 8#64) 16
  /-- The stack arguments' end is an address. -/
  aLt : (rspOf m).toNat + 24 ≤ 2 ^ 64
  /-- The labels the code loads by `movl` lie below `2^32`. -/
  lab32 : ∀ a ∈ [labA, ivA, nmA, nsA, (Labels.label X86.Code.F.New_call_20.sym).toBitVec], a.toNat < 2 ^ 32
  oMap : Mapped m.dmem (outOf m) 64
  oNw : NoWrap (outOf m) 64
  sMap : Mapped m.dmem (sv m) 24
  sNw : NoWrap (sv m) 24
  sVec : VecAt m.dmem (sv m) 16
  wSep : Sep (wrL K m)
  roMap : ∀ r ∈ roL m, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  roSep : ∀ r ∈ roL m, ∀ w ∈ wrL K m, r.2 ≠ 0 → w.2 ≠ 0 → Apart r.1 r.2 w.1 w.2
  ptMap : ∀ i < nc m, Mapped m.dmem (ptP m i) (16 * ptN m i) ∧ NoWrap (ptP m i) (16 * ptN m i)
  ptSep : ∀ i < nc m, ∀ w ∈ wrL K m, w.2 ≠ 0 → Apart (ptP m i) (16 * ptN m i) w.1 w.2
  rcAt : BytesAt m.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  glh : Apart GPow.loT 524288 GPow.hiT 524288
  /-- The loaded image (Keccak's tables, `G_SPILL`'s copies, `g_pow`'s tables), apart from what the function writes. -/
  img : X86.Code.ImageLoaded m
  imgSep : ImgApart (wrL K m)
  /-- The reduction tables of `eq_table_serial`, `round` and `fold`: aligned, not wrapping, apart from the registry. -/
  tbls : ∀ l ∈ [".LCPI289_0", ".LCPI26_0", ".LCPI298_0"], NoWrap (Labels.label l).toBitVec 16 ∧
    (Labels.label l).toBitVec.toNat % 16 = 0 ∧ Apart (Labels.label l).toBitVec 16 base size
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  /-- The registry is nonempty (`Hints::push` and `powers`' table apartness ask it). -/
  szPos : 0 < AllocModel.size
  df : m.df = false
  /-- Two claims per public input, `1024` sums per claim. -/
  c2 : nc m = 2 * npi m
  s1024 : lenAt m.dmem (sv m) = 1024 * nc m
  /-- At least one claim (the last low rounds fold `sums` of `1024 nc` elements). -/
  ncPos : 0 < nc m
  n32 : npi m < 2 ^ 32
  /-- The table: `2^vars` words, `17 ≤ vars ≤ 40`; every point of `vars` coordinates. -/
  pow2 : nW m = 2 ^ vars m
  v17 : 17 ≤ vars m
  v40 : vars m ≤ 40
  ptLen : ∀ i < nc m, ptN m i = vars m
  /-- `first_nonce`'s masks: not wrapping, 32-byte aligned, apart from each other and the round constants. -/
  msk : NoWrap (KeccakF.tbl PermuteAvx2.m0L) 32 ∧ NoWrap (KeccakF.tbl PermuteAvx2.m1L) 32 ∧
    (KeccakF.tbl PermuteAvx2.m0L).toNat % 2 ^ 5 = 0 ∧ (KeccakF.tbl PermuteAvx2.m1L).toNat % 2 ^ 5 = 0 ∧
    Apart (KeccakF.tbl KeccakF.rcL) 192 (KeccakF.tbl PermuteAvx2.m0L) 32 ∧
    Apart (KeccakF.tbl KeccakF.rcL) 192 (KeccakF.tbl PermuteAvx2.m1L) 32 ∧
    Apart (KeccakF.tbl PermuteAvx2.m0L) 32 (KeccakF.tbl PermuteAvx2.m1L) 32
  /-- A passing batching nonce exists (the Rust's `expect`), below `u64::MAX`: the search's last batch ends at
  `u64::MAX` (`saturating_add`) and the binary's loop then starts over. -/
  nonce : ∃ n, IsNonce (f1 (inOf m)) lamBits n ∧ n + 1 < 2 ^ 64

/-- **The result at `o`**: the hints after the two pushes, the challenges' vector, the value. -/
def OutAt (d : DataMem) (o : BitVec 64) (nm ns : List UInt8) (r : Out) : Prop :=
  HintsAt d o (hPush (hPush [] nm r.msgs) ns [r.value]) ∧ VecAt d (o + 24#64) 16 ∧ vecV d (o + 24#64) = r.chs ∧
    word128 d (o + 48#64) = r.value

/-- **The postcondition**: at the least passing nonce, the result is `ADModel.run`; every byte outside the slot, the
stack, the stack arguments, `sums`' header and block, the registry and bytes not data memory as it was; the return
address kept; the registry's entries at data bytes outside `sums`' block kept; data memory outside `sums`' block kept,
the callee-saved registers kept. -/
def Post (K : Nat) (m m' : MachineData) : Prop :=
  (∃ n, IsNonce (f1 (inOf m)) lamBits n ∧ OutAt m'.dmem (outOf m) (nmB m) (nsB m) (run gS (inOf m) n)) ∧
    SameOutside m.dmem m'.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧
    word m'.dmem (rspOf m) = word m.dmem (rspOf m) ∧
    (∀ q, (m.dmem.get? q).isSome → ¬InRange (sBlk m).1 (sBlk m).2 q → live m'.dmem q = live m.dmem q) ∧
    SavedOut m m' (InRange (sBlk m).1 (sBlk m).2)

end

end

end X86.Pilot.ADDefs
