module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Spec.Alloc

/-!
# `__aggregate_with`'s witness task (`New_call`): the model, the outer invariants, the turn's interface

`New_call` is `Task::new::call` for `for_each(map_collect(.., closure#10))` in `aggregation::node::__aggregate_with`
(`crates/aggregation/src/node.rs`, `crates/stable_prover/parallel/src/lib.rs`): over `s..e` (RSI, RDX), for each
index `i`, `out[i] = f(i)`, a `Result<(Vec<F128>, Hints), AggregateError>` (48 bytes), where `f(i)` is

- for `i < n_children`: child `i`'s replay (`verifier::replay_unchecked` over the guest's bytecode length and
  Fiat-Shamir IV, `public_input_bytes(&public_inputs[i])`, the child's proof), its fresh bytecode point and
  `gen_verify(kbc, proof, &summary)`, or `Err(InvalidChild)`;
- for `n_children <= i < n_children + n_lean_xmss`: `(Vec::new(), lean_xmss_hints(pk, sig, message))` of
  `raw_lean_xmss[raw_order[0][i - n_children]]`, or `Err(InvalidSignature)`;
- else `(Vec::new(), lean_sphincs_hints(..))` of `raw_lean_sphincs[raw_order[1][i - n_children - n_lean_xmss]]`.

The closure (88 bytes, RDI): 0 `&n_children`, 8 `&public_inputs` (`Vec<[F128; 2]>`), 16 and 24 `children` (pointer,
length; 160 bytes each), 32 `&guest` (`Program`; its Fiat-Shamir IV at 128), 40 `&kbc`, 48 `&n_lean_xmss`, 56
`&raw_lean_xmss` (2468 bytes each), 64 `&raw_order`, 72 `&raw_lean_sphincs`, 80 the output's base.

The slot's words (`slotWs`): `Ok((v, h))` is `v`'s capacity, pointer, length, then `h`'s; `Err(e)` is `2^64 - 1`,
then `e`'s tag (1 `InvalidSignature`, 2 `InvalidChild`).

The turn (directive 42, `.LNew_call_8b9d0ddb_2`, to 1628, `.LNew_call_8b9d0ddb_177`, the store) is the hypothesis `TurnOk`, for an
extra precondition `P`, the meaning of a slot `RV` (`RV m i d ws`: words `ws` over the memory `d` at the store are
`f(i)`) and the blocks the slot owns (`BL m i d ws`). The three branches are `ChildOk`, `XmssOk`, `SphOk`.

Frame offsets are from `R m`, 3384 below the entry's RSP (the walks' region 0, 16 below RSP inside the body).
-/

namespace X86.Pilot.NewCall0Model

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The arguments -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def outP (m : MachineData) : BitVec 64 := cw m 80
/-- Output slot `b`. -/
def outE (m : MachineData) (b : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (48 * b)
/-- `n_children`, `n_lean_xmss`. -/
def nC (m : MachineData) : Nat := (word m.dmem (cw m 0)).toNat
def nX (m : MachineData) : Nat := (word m.dmem (cw m 48)).toNat
/-- Slot `b`'s six words in `d`. -/
def slotWs (m : MachineData) (d : DataMem) (b : Nat) : List (BitVec 64) :=
  (List.range 6).map fun j => word d (outE m b + BitVec.ofNat 64 (8 * j))

/-! ## The frame -/

/-- The walks' region 0: 3384 below the entry's RSP, 3392 bytes up to the return address's end. -/
def R (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 3384
/-- The saves' base: RSP after the six pushes. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- Frame word at offset `o`. -/
def fwd (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (R m + BitVec.ofNat 64 o)
/-- The words `CallFrame` keeps at `SA`: the saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

/-- The result's words at the store (directive 1628). -/
def resWs (d : MachineData) : List (BitVec 64) :=
  [d.regs.get64 .r15, d.regs.get64 .r8, d.regs.get64 .r9, d.regs.get64 .r14, d.regs.get64 .rax, d.regs.get64 .rcx]

/-- The stack the task and its callees may use below the return address. -/
def KS : Nat := 65536

variable [AllocModel]

/-- The stack window: `stack + KS + 8` bytes up to the return address's end. -/
def Z (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + KS)

/-- **The precondition**: the stack window, the outputs and the closure mapped, not wrapping, apart from each other
and the registry; RSP ABI-aligned, DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + KS ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (Z m) (stack + KS + 8)
  kNw : NoWrap (Z m) (stack + KS + 8)
  kG : Apart (Z m) (stack + KS + 8) base size
  df : m.df = false
  oMap : Mapped m.dmem (outE m (sOf m)) (48 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (48 * (eOf m - sOf m))
  oK : Apart (outE m (sOf m)) (48 * (eOf m - sOf m)) (Z m) (stack + KS + 8)
  oG : Apart (outE m (sOf m)) (48 * (eOf m - sOf m)) base size
  cMap : Mapped m.dmem (clOf m) 88
  cNw : NoWrap (clOf m) 88
  cK : Apart (clOf m) 88 (Z m) (stack + KS + 8)

/-! ## The outputs -/

/-- A block allocated since `d0`, live in `d`: nonempty, data memory, apart from the registry. -/
structure FB (d0 d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  pos : 0 < n
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none
  lv : live d p = some n

/-- A slot's meaning: memory `d` at its store and its words. -/
abbrev SlotV := MachineData → Nat → DataMem → List (BitVec 64) → Prop
/-- The blocks a slot owns. -/
abbrev SlotB := MachineData → Nat → DataMem → List (BitVec 64) → List (BitVec 64 × Nat)

/-- **Slot `b` done** in `d`, stored from the memory `D b`: its words mean `RV` over `D b`, its blocks' bytes as in
`D b`, allocated since the entry and live. -/
structure SlotAt (m : MachineData) (RV : SlotV) (BL : SlotB) (D : Nat → DataMem) (d : DataMem) (b : Nat) : Prop where
  val : RV m b (D b) (slotWs m d b)
  blk : ∀ x ∈ BL m b (D b) (slotWs m d b), FB m.dmem d x.1 x.2
  same : ∀ x ∈ BL m b (D b) (slotWs m d b), ∀ j < x.2,
    d.get? (x.1 + BitVec.ofNat 64 j) = (D b).get? (x.1 + BitVec.ofNat 64 j)

/-- **Slots `s..b` done**, their blocks pairwise apart. -/
def Done (m : MachineData) (RV : SlotV) (BL : SlotB) (d : DataMem) (b : Nat) : Prop :=
  ∃ D : Nat → DataMem, (∀ b', sOf m ≤ b' → b' < b → SlotAt m RV BL D d b') ∧
    ∀ b1 b2, sOf m ≤ b1 → b1 < b2 → b2 < b → ∀ x1 ∈ BL m b1 (D b1) (slotWs m d b1),
      ∀ x2 ∈ BL m b2 (D b2) (slotWs m d b2), Apart x1.1 x1.2 x2.1 x2.2

/-- What the task may change by task `b`: the outputs before it, the registry, the stack, bytes that were not data
memory at the entry. -/
def XT (m : MachineData) (b : Nat) (q : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (48 * (b - sOf m)) q ∨ InRange base size q ∨ InRange (Z m) (stack + KS + 8) q ∨
    m.dmem.get? q = none

/-- The postcondition: every slot of the range done; every byte outside `XT` as it was; the registry's entries at
the entry's data bytes kept (`DispatchAlloc.RegKept`); `Saved`. -/
def Post (RV : SlotV) (BL : SlotB) (m m' : MachineData) : Prop :=
  Done m RV BL m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧
    (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧ Saved m m'

def Ret [XHostV] (RV : SlotV) (BL : SlotB) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post RV BL m st.data

/-! ## The cuts -/

/-- The frame's constants, the prologue's copies of the closure's words. -/
structure Cst (m : MachineData) (d : DataMem) : Prop where
  c832 : fwd m d 832 = cw m 64
  c1072 : fwd m d 1072 = BitVec.ofNat 64 576460752303423487
  c1080 : fwd m d 1080 = cw m 40
  c1088 : fwd m d 1088 = cw m 56
  c1096 : fwd m d 1096 = cw m 72
  c1104 : fwd m d 1104 = cw m 32 + BitVec.ofNat 64 128
  c1112 : fwd m d 1112 = cw m 32
  c1120 : fwd m d 1120 = cw m 16
  c1128 : fwd m d 1128 = cw m 24
  c1136 : fwd m d 1136 = cw m 48
  c1144 : fwd m d 1144 = cw m 8
  c1152 : fwd m d 1152 = cw m 80
  c1160 : fwd m d 1160 = cw m 0
  c1168 : fwd m d 1168 = m.regs.get64 .rdx

variable [XHostV]

/-- **The turn's head** (42) at index `i`: RSI `i`, inside the range; R12, R13, R15 frame pointers, RBP 1, RSP the
frame's base, the caller's frame words (`CallFrame`), the frame's constants; every byte outside `XT` as at the entry.
What the turn may assume. -/
structure AtH (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  lo : sOf m ≤ i
  hi : i < eOf m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 592
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  rsp : rspOf st.data = R m + BitVec.ofNat 64 16
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m i)

/-- **The store** (1628) of index `i`: the result's words in registers (`resWs`) meaning `RV` over the memory, its
blocks allocated since the head's memory `d0`; R12, R13, RBP, RSP, the caller's frame words, the constants, `i` at
frame 1176; relative to `d0`: only the stack, the registry and bytes fresh at the head written, `d0`'s data memory and
live blocks kept. What the turn guarantees. -/
structure AtJ (k : Nat) (m : MachineData) (RV : SlotV) (BL : SlotB) (i : Nat) (d0 : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 1628)
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  rsp : rspOf st.data = R m + BitVec.ofNat 64 16
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  c1176 : fwd m st.data.dmem 1176 = BitVec.ofNat 64 i
  fr : SameOutside d0 st.data.dmem
    (fun q => InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  val : RV m i st.data.dmem (resWs st.data)
  blk : ∀ x ∈ BL m i st.data.dmem (resWs st.data), FB d0 st.data.dmem x.1 x.2

/-- **The turn**, the hypothesis the spec takes: from a head to its store, for indices with `C m i`. -/
def TurnOn (k : Nat) (P : MachineData → Prop) (RV : SlotV) (BL : SlotB) (C : MachineData → Nat → Prop) : Prop :=
  ∀ m, Pre m → P m → ∀ i st, C m i → AtH k m i st → Eventually (stepX) (AtJ k m RV BL i st.data.dmem) st

/-- Every turn. -/
def TurnOk (k : Nat) (P : MachineData → Prop) (RV : SlotV) (BL : SlotB) : Prop :=
  TurnOn k P RV BL fun _ _ => True

/-- **A child's turn**: its replay and `gen_verify`. -/
def ChildOk (k : Nat) (P : MachineData → Prop) (RV : SlotV) (BL : SlotB) : Prop :=
  TurnOn k P RV BL fun m i => i < nC m

/-- **A leanXMSS signature's turn**: `lean_xmss_hints`. -/
def XmssOk (k : Nat) (P : MachineData → Prop) (RV : SlotV) (BL : SlotB) : Prop :=
  TurnOn k P RV BL fun m i => nC m ≤ i ∧ i < nC m + nX m

/-- **A leanSPHINCS signature's turn**: `lean_sphincs_hints`. -/
def SphOk (k : Nat) (P : MachineData → Prop) (RV : SlotV) (BL : SlotB) : Prop :=
  TurnOn k P RV BL fun m i => nC m + nX m ≤ i

/-- The three branches give every turn. -/
theorem turnOk_of {k : Nat} {P : MachineData → Prop} {RV : SlotV} {BL : SlotB} (hc : ChildOk k P RV BL)
    (hx : XmssOk k P RV BL) (hs : SphOk k P RV BL) : TurnOk k P RV BL := fun m hpre hP i st _ hH => by
  rcases Nat.lt_or_ge i (nC m) with h | h
  · exact hc m hpre hP i st h hH
  · rcases Nat.lt_or_ge i (nC m + nX m) with h' | h'
    · exact hx m hpre hP i st ⟨h, h'⟩ hH
    · exact hs m hpre hP i st h' hH

/-- The loop's invariant at the head: `AtH`, the slots before done, the registry's entries at the entry's data bytes
kept. -/
structure At42 (k : Nat) (m : MachineData) (RV : SlotV) (BL : SlotB) (i : Nat) (st : MachineState) : Prop where
  h : AtH k m i st
  done : Done m RV BL st.data.dmem i
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

end

end X86.Pilot.NewCall0Model
