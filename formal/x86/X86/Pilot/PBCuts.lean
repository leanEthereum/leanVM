module

public import X86.Pilot.PBEntryStep

/-!
# `coverage::Region::plan`: the cuts

The function runs through these points (directive numbers of `X86.Code.F.Plan_44ada0a6`, walks of `PBWalks`); offsets are from
the frame's base `B m` (RSP `B + 16` in the body):

- `A19` (`PBEntry`): back from `sorted_firsts(raw)`, `raw_order` at 240.
- `A37`: back from `__rust_alloc(64 n0, 1)` for `all`, `n0 = raw_order.len() ≠ 0`; `n0 = 0` goes to `A67`.
- `H51 i`: the copy loop's head, `i` raw claims copied into `all` (its header at 112, 120).
- `A67`: `all` holds the raw claims in `raw_order`'s order, header at 112, 120, length in R15.
- `H84 j`: the extend loop's head, `j` children appended (`all`'s header at 64, 72, 80).
- `A117 j`: back from `grow_amortized` for child `j`; `A102 j`: back from `memcpy` of child `j`'s claims.
- `A130`: back from `vec![usize::MAX; n]` (`slots`, at 208), `n = all.len()`.
- `A140`: back from `sorted_firsts(all)` (`firsts`, at 40).
- `H152 t`: the first slot loop's head, `t` indices of `firsts` done (`signers` at 88).
- `A170 t`: back from `grow_one` on `signers` at turn `t`.
- `A184`: the first loop done; `A189`: `firsts` freed.
- `H204 i`: the duplicate loop's head, `i` slots done (`dups` at 40); `A219 i`: back from `grow_one` on `dups`.
- `A233`: both loops done, to the stores into `out`, `free(all)` and the return.

Every cut keeps `Core`: the frame (`CallFrame`), `out`'s spill, `Mem`, `raw_order`. A vector of claims the function
builds is `Buf` (header words apart: a block of `c` claims not data memory at the entry, its first `len` claims `cs`).
The steps between cuts are `Steps`' fields; `spec_of_steps` composes them into the contract.
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg
open X86.Code.F.Plan_44ada0a6

@[expose] public section

/-! ## The model at the entry -/

/-- `raw_order`. -/
def F0 (m : MachineData) : List Nat := firsts (rawL m)
/-- The raw claims in `raw_order`'s order. -/
def pre0 (m : MachineData) : List (List UInt8) := (F0 m).map (cl (rawL m))
/-- `all` after `j` children. -/
def allJ (m : MachineData) (j : Nat) : List (List UInt8) := pre0 m ++ ((chL m).take j).flatten
/-- `all`. -/
def allM (m : MachineData) : List (List UInt8) := allOf (rawL m) (chL m)
/-- `sorted_firsts(all)`. -/
def FA (m : MachineData) : List Nat := firsts (allM m)
/-- The slots after `t` turns of the first loop. -/
def sl1 (m : MachineData) (t : Nat) : List Nat := slotsF (FA m) (List.replicate (allM m).length umax) t
/-- The slots and duplicates after `i` turns of the second loop. -/
def dl (m : MachineData) (i : Nat) : List Nat × List Nat := dupsL (FA m).length (slots1 (allM m)) i

section
variable [AllocModel]

/-- A buffer of `c` claims at `p` (header elsewhere), its block not data memory at the entry, its first `len` claims
`cs`. -/
structure Buf (m d : MachineData) (p : BitVec 64) (c len : Nat) (cs : List (List UInt8)) : Prop where
  le : len ≤ c
  cap : c * 64 < 2 ^ 63
  own : c ≠ 0 → p ≠ 0 ∧ live d.dmem p = some (c * 64) ∧ Mapped d.dmem p (c * 64) ∧ NoWrap p (c * 64) ∧
    Apart p (c * 64) base size
  born : ∀ i < c * 64, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  cl : claims d.dmem p len = cs

/-- A vector of claims at `v` the function builds and returns. -/
def CVec (m d : MachineData) (v : BitVec 64) (cs : List (List UInt8)) : Prop :=
  VecOf m d v 64 ∧ claims d.dmem (ptrAt d.dmem v) (lenAt d.dmem v) = cs

/-- A vector of words at `v` the function holds. -/
def WVec (m d : MachineData) (v : BitVec 64) (ws : List Nat) : Prop :=
  VecOf m d v 8 ∧ words d.dmem (ptrAt d.dmem v) (lenAt d.dmem v) = ws

/-- The frame's word at `o`. -/
def fw (d : MachineData) (m : MachineData) (o : Nat) : BitVec 64 := word d.dmem (B m + BitVec.ofNat 64 o)

variable [XHostV]

/-- **What every cut keeps.** -/
structure Core (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  out : fw st.data m 232 = outOf m
  mem : Mem m st.data
  ro : WVec m st.data (B m + BitVec.ofNat 64 240) (F0 m)

/-- **Back from `__rust_alloc` for `all`.** -/
structure A37 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  core : Core k m 37 st
  chp : fw st.data m 24 = chP m
  rbx : reg st.data .rbx = ptrAt st.data.dmem (B m + BitVec.ofNat 64 240)
  rbp : reg st.data .rbp = rawP m
  r12 : reg st.data .r12 = reg m .rsi
  r13 : reg st.data .r13 = reg m .rcx
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = BitVec.ofNat 64 (F0 m).length
  n0 : (F0 m).length ≠ 0
  buf : Buf m st.data (reg st.data .rax) (F0 m).length 0 []
  ap : capAt st.data.dmem (B m + BitVec.ofNat 64 240) ≠ 0 → Apart (reg st.data .rax) ((F0 m).length * 64)
    (ptrAt st.data.dmem (B m + BitVec.ofNat 64 240)) (capAt st.data.dmem (B m + BitVec.ofNat 64 240) * 8)

/-- **The copy loop's head**: `i` raw claims copied. -/
structure H51 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  core : Core k m 51 st
  chp : fw st.data m 24 = chP m
  lt : i < (F0 m).length
  rbx : reg st.data .rbx = ptrAt st.data.dmem (B m + BitVec.ofNat 64 240)
  rbp : reg st.data .rbp = rawP m
  r12 : reg st.data .r12 = reg m .rsi
  r13 : reg st.data .r13 = reg m .rcx
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = BitVec.ofNat 64 (F0 m).length
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  rax : reg st.data .rax = fw st.data m 120 + BitVec.ofNat 64 (64 * i)
  cap : fw st.data m 112 = BitVec.ofNat 64 (F0 m).length
  buf : Buf m st.data (fw st.data m 120) (F0 m).length i ((pre0 m).take i)
  ap : capAt st.data.dmem (B m + BitVec.ofNat 64 240) ≠ 0 → Apart (fw st.data m 120) ((F0 m).length * 64)
    (ptrAt st.data.dmem (B m + BitVec.ofNat 64 240)) (capAt st.data.dmem (B m + BitVec.ofNat 64 240) * 8)

/-- **`all` holds the raw claims**, its length in R15. -/
structure A67 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  core : Core k m 67 st
  chp : fw st.data m 24 = chP m
  r12 : reg st.data .r12 = reg m .rsi
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = BitVec.ofNat 64 (F0 m).length
  cap : fw st.data m 112 = BitVec.ofNat 64 (F0 m).length
  buf : Buf m st.data (fw st.data m 120) (F0 m).length (F0 m).length (pre0 m)

/-- The extend loop's registers and `all`'s header: `j` children appended, `L` claims. -/
structure ExtRegs (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  lt : j < nC m
  cnt : fw st.data m 32 = BitVec.ofNat 64 (48 * nC m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (48 * j)
  r13 : reg st.data .r13 = chP m + BitVec.ofNat 64 (24 * scOf m + 16)
  len : fw st.data m 80 = BitVec.ofNat 64 (allJ m j).length

/-- **The extend loop's head**: `j` children appended. -/
structure H84 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  core : Core k m 84 st
  ext : ExtRegs m j st
  rbp : reg st.data .rbp = fw st.data m 64
  r14 : reg st.data .r14 = BitVec.ofNat 64 (allJ m j).length
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allJ m j).length (allJ m j)

/-- **Back from `grow_amortized`** for child `j`: room for its claims. -/
structure A117 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  core : Core k m 117 st
  ext : ExtRegs m j st
  rax : reg st.data .rax = BitVec.allOnes 64
  r12 : reg st.data .r12 = chPtr m j
  r15 : reg st.data .r15 = BitVec.ofNat 64 (chLen m j)
  room : (allJ m j).length + chLen m j ≤ (fw st.data m 64).toNat
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allJ m j).length (allJ m j)

/-- **Back from `memcpy`** of child `j`'s claims (`R14` the length before them, `R15` their count). -/
structure A102 (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  core : Core k m 102 st
  ext : ExtRegs m j st
  rbp : reg st.data .rbp = fw st.data m 64
  r14 : reg st.data .r14 = BitVec.ofNat 64 (allJ m j).length
  r15 : reg st.data .r15 = BitVec.ofNat 64 (chLen m j)
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allJ m (j + 1)).length (allJ m (j + 1))

/-- **Back from `vec![usize::MAX; n]`**: `slots` at 208, `all` at 64. -/
structure A130 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  core : Core k m 130 st
  r14 : reg st.data .r14 = BitVec.ofNat 64 (allM m).length
  len : fw st.data m 80 = BitVec.ofNat 64 (allM m).length
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allM m).length (allM m)
  slots : WVec m st.data (B m + BitVec.ofNat 64 208) (List.replicate (allM m).length umax)

/-- **Back from `sorted_firsts(all)`**: `firsts` at 40, `signers` empty at 88. -/
structure A140 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  core : Core k m 140 st
  r14 : reg st.data .r14 = BitVec.ofNat 64 (allM m).length
  r15 : reg st.data .r15 = fw st.data m 72
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allM m).length (allM m)
  slots : WVec m st.data (B m + BitVec.ofNat 64 208) (List.replicate (allM m).length umax)
  firsts : WVec m st.data (B m + BitVec.ofNat 64 40) (FA m)
  sig : fw st.data m 88 = 0 ∧ fw st.data m 96 = 1 ∧ fw st.data m 104 = 0

/-- The first slot loop's state after `t` turns. -/
structure Loop1 (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  r14 : reg st.data .r14 = BitVec.ofNat 64 (allM m).length
  r15 : reg st.data .r15 = fw st.data m 72
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allM m).length (allM m)
  slots : WVec m st.data (B m + BitVec.ofNat 64 208) (sl1 m t)
  firsts : WVec m st.data (B m + BitVec.ofNat 64 40) (FA m)
  sig : CVec m st.data (B m + BitVec.ofNat 64 88) (((FA m).take t).map (cl (allM m)))

/-- **The first slot loop's head.** -/
structure H152 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  core : Core k m 152 st
  lt : t < (FA m).length
  loop : Loop1 m t st
  rdi : reg st.data .rdi = ptrAt st.data.dmem (B m + BitVec.ofNat 64 40)
  rdx : reg st.data .rdx = ptrAt st.data.dmem (B m + BitVec.ofNat 64 208)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (allM m).length
  r13 : reg st.data .r13 = BitVec.ofNat 64 (64 * t)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * ((FA m).length - t))
  rax : reg st.data .rax = ptrAt st.data.dmem (B m + BitVec.ofNat 64 88)
  sv : fw st.data m 32 = ptrAt st.data.dmem (B m + BitVec.ofNat 64 40) ∧ fw st.data m 24 = fw st.data m 72

/-- **Back from `grow_one` on `signers`** at turn `t`: the claim to push in the frame at 112. -/
structure A170 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  core : Core k m 170 st
  lt : t < (FA m).length
  loop : Loop1 m t st
  room : t < capAt st.data.dmem (B m + BitVec.ofNat 64 88)
  claim : bytesOf st.data.dmem (B m + BitVec.ofNat 64 112) 64 = cl (allM m) ((FA m).getD t 0)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (64 * t)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * ((FA m).length - t))
  sv : fw st.data m 32 = ptrAt st.data.dmem (B m + BitVec.ofNat 64 40) ∧ fw st.data m 24 = fw st.data m 72

/-- **The first loop done** (`firsts` still to free). -/
structure A184 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  core : Core k m 184 st
  loop : Loop1 m (FA m).length st
  rdi : reg st.data .rdi = ptrAt st.data.dmem (B m + BitVec.ofNat 64 40)

/-- **`firsts` freed.** -/
structure A189 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  core : Core k m 189 st
  r14 : reg st.data .r14 = BitVec.ofNat 64 (allM m).length
  r15 : reg st.data .r15 = fw st.data m 72
  rbp : reg st.data .rbp = BitVec.ofNat 64 (FA m).length
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allM m).length (allM m)
  slots : WVec m st.data (B m + BitVec.ofNat 64 208) (slots1 (allM m))
  sig : CVec m st.data (B m + BitVec.ofNat 64 88) ((FA m).map (cl (allM m)))

/-- The duplicate loop's state after `i` turns. -/
structure Loop2 (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  r15 : reg st.data .r15 = fw st.data m 72
  rbp : reg st.data .rbp = BitVec.ofNat 64 (FA m).length
  r13 : reg st.data .r13 = BitVec.ofNat 64 (dl m i).2.length
  buf : Buf m st.data (fw st.data m 72) (fw st.data m 64).toNat (allM m).length (allM m)
  slots : WVec m st.data (B m + BitVec.ofNat 64 208) (dl m i).1
  sig : CVec m st.data (B m + BitVec.ofNat 64 88) ((FA m).map (cl (allM m)))
  dups : CVec m st.data (B m + BitVec.ofNat 64 40) ((dl m i).2.map (cl (allM m)))

/-- **The duplicate loop's head.** -/
structure H204 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  core : Core k m 204 st
  lt : i < (allM m).length
  loop : Loop2 m i st
  rbx : reg st.data .rbx = ptrAt st.data.dmem (B m + BitVec.ofNat 64 208)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * i)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (8 * (allM m).length)
  rax : reg st.data .rax = ptrAt st.data.dmem (B m + BitVec.ofNat 64 40)

/-- **Back from `grow_one` on `dups`** at turn `i`: the claim to push in the frame at 112. -/
structure A219 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  core : Core k m 219 st
  lt : i < (allM m).length
  loop : Loop2 m i st
  slot : (dl m i).1.getD i 0 = umax
  room : (dl m i).2.length < capAt st.data.dmem (B m + BitVec.ofNat 64 40)
  claim : bytesOf st.data.dmem (B m + BitVec.ofNat 64 112) 64 = cl (allM m) i
  rbx : reg st.data .rbx = ptrAt st.data.dmem (B m + BitVec.ofNat 64 208)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * i)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (8 * (allM m).length)

/-- **Both loops done.** -/
structure A233 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  core : Core k m 233 st
  loop : Loop2 m (allM m).length st

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Pilot.PB
