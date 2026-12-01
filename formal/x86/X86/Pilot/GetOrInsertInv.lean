module

public import X86.Pilot.GetOrInsertDefs

/-!
# `cpu::hints::WordMap::get_or_insert`'s invariants

`ZH`: the zeroing loop's head (directive 42), slot `i` of the new block `Q`. `RC`: the rehash loop's state (its head 65,
or 93 after the last slot), `i` old slots put back. `AtFin`: at the final `slot` call, the table `Q` the model's
`tbl1`, the old block freed or kept as `Blk` says.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- What the rehash writes: the new block, the registry, the stack below the return address. -/
def FZ (m : MachineData) (Q : BitVec 64) (q : BitVec 64) : Prop :=
  InRange Q (24 * szOf m) q ∨ InRange base size q ∨ InRange (WR 160 m) (stack + 192) q

/-- A byte outside the old table at the frame or the header. -/
theorem notP {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (h : ((WR 160 m).toNat ≤ q.toNat ∧ q.toNat < (WR 160 m).toNat + (stack + 200)) ∨
      ((selfOf m).toNat ≤ q.toNat ∧ q.toNat < (selfOf m).toNat + 32)) : ¬InRange (ptrW m) (24 * nOf m) q := by
  intro hq
  by_cases hn : nOf m = 0
  · rw [hn] at hq; unfold InRange at hq; omega
  have T := hpre.tbl hn
  have tw := T.tW
  have th := T.th
  have tnw := T.nw
  unfold Apart at tw th
  unfold NoWrap at tnw
  rw [inRange_iff tnw] at hq
  omega

/-- The same and the header. -/
def FR (m : MachineData) (Q : BitVec 64) (q : BitVec 64) : Prop := InRange (selfOf m) 32 q ∨ FZ m Q q

variable [XHostV]

/-- **The zeroing loop's head**, slot `i` of the new block `Q`. -/
structure ZH (k : Nat) (m : MachineData) (Q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  gr : grOf m
  lt : i < szOf m
  rax : reg st.data .rax = Q + BitVec.ofNat 64 (24 * i)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (szOf m - i)
  rbx : reg st.data .rbx = valOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (szOf m)
  r13 : reg st.data .r13 = nW m
  r14 : reg st.data .r14 = selfOf m
  r15 : reg st.data .r15 = lenW m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  cf : CallFrame m (G m) (ws m) st.data
  w20 : wordN st.data.dmem (G m + BitVec.ofNat 64 20) 4 = valOf m
  w32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = lenW m
  w48 : word st.data.dmem (G m + BitVec.ofNat 64 48) = keyOf m
  w72 : word st.data.dmem (G m + BitVec.ofNat 64 72) = BitVec.ofNat 64 (szOf m)
  w80 : word st.data.dmem (G m + BitVec.ofNat 64 80) = Q
  p0 : Q ≠ 0
  fresh : Fresh m.dmem st.data.dmem Q (24 * szOf m)
  adds : Adds m.dmem st.data.dmem Q (24 * szOf m)
  done : ∀ j < i, tagAt st.data.dmem Q j = 0
  frame : SameOutside m.dmem st.data.dmem (FZ m Q)

/-- **The rehash's state**, `i` old slots put back in the new block `Q`. -/
structure RC (m : MachineData) (Q : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  gr : grOf m
  le : i ≤ nOf m
  r14 : reg d .r14 = BitVec.ofNat 64 (24 * i)
  rcx : reg d .rcx = BitVec.ofNat 64 (24 * nOf m)
  rdi : reg d .rdi = ptrW m
  rsi : reg d .rsi = Q
  rbx : reg d .rbx = BitVec.ofNat 64 (szOf m)
  rsp : rspOf d = G m + BitVec.ofNat 64 16
  cf : CallFrame m (G m) (ws m) d
  w20 : wordN d.dmem (G m + BitVec.ofNat 64 20) 4 = valOf m
  w24 : word d.dmem (G m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (szOf m)
  w32 : word d.dmem (G m + BitVec.ofNat 64 32) = lenW m
  w40 : word d.dmem (G m + BitVec.ofNat 64 40) = selfOf m
  w48 : word d.dmem (G m + BitVec.ofNat 64 48) = keyOf m
  w56 : word d.dmem (G m + BitVec.ofNat 64 56) = capW m
  w64 : word d.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (24 * nOf m)
  h0 : word d.dmem (selfOf m) = BitVec.ofNat 64 (szOf m)
  h8 : word d.dmem (selfOf m + BitVec.ofNat 64 8) = Q
  h16 : word d.dmem (selfOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (szOf m)
  h24 : word d.dmem (selfOf m + BitVec.ofNat 64 24) = lenW m
  p0 : Q ≠ 0
  fresh : Fresh m.dmem d.dmem Q (24 * szOf m)
  adds : Adds m.dmem d.dmem Q (24 * szOf m)
  tags : TagsOk d.dmem Q (szOf m)
  tbl : ∀ j < szOf m, view d.dmem Q j = rehashT (tOf m) (szOf m) i j
  frame : SameOutside m.dmem d.dmem (FR m Q)

/-- **At the final `slot` call**: the table `Q` of `nnOf m` slots the model's `tbl1`; the header written; the old
block as `Blk` says. -/
structure AtFin (m : MachineData) (Q : BitVec 64) (d : MachineData) : Prop where
  rdi : reg d .rdi = Q
  rsi : reg d .rsi = BitVec.ofNat 64 (nnOf m)
  rdx : reg d .rdx = keyOf m
  rbp : reg d .rbp = keyOf m
  r12 : reg d .r12 = Q
  r13 : reg d .r13 = BitVec.ofNat 64 (nnOf m)
  rbx : reg d .rbx = valOf m
  r14 : reg d .r14 = selfOf m
  r15 : reg d .r15 = lenW m
  rsp : rspOf d = G m + BitVec.ofNat 64 8
  words : WordsAt d.dmem (G m) (ws m)
  df : d.df = m.df
  kept : ∀ q, ¬InRange (ptrW m) (24 * nOf m) q → (m.dmem.get? q).isSome → (d.dmem.get? q).isSome
  h0 : word d.dmem (selfOf m) = BitVec.ofNat 64 (nnOf m)
  h8 : word d.dmem (selfOf m + BitVec.ofNat 64 8) = Q
  h16 : word d.dmem (selfOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nnOf m)
  h24 : word d.dmem (selfOf m + BitVec.ofNat 64 24) = lenW m
  tags : TagsOk d.dmem Q (nnOf m)
  tbl : ∀ j < nnOf m, view d.dmem Q j = tbl1 (tOf m) (nOf m) (lenOf m) j
  map : Mapped d.dmem Q (24 * nnOf m)
  nw : NoWrap Q (24 * nnOf m)
  qW : Apart Q (24 * nnOf m) (WR 160 m) (stack + 200)
  qh : Apart Q (24 * nnOf m) (selfOf m) 32
  qG : Apart Q (24 * nnOf m) base size
  blk : Blk m d.dmem Q
  frame : SameOutside m.dmem d.dmem (Wr m Q)

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Pilot.GetOrInsert
