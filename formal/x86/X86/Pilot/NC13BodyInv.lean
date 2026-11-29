module

public import X86.Pilot.NC13Task

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the task body's cuts

One task (`TaskOk`) runs its three trees (head 109, `wT t`), each tree's groups (head 133, end 164), a group's fold
turns (195, back from `mul_unreduced` at 217 and from `Acc8::reduce` at 220, back from `SplitEq::lanes` at 246 and
from `add_message` at 250) or its two half groups (262, back from `known` at 270, from `lanes` at 286 and from
`add_message` at 291), and the reduction into the messages (300). Each cut is a structure; each step between cuts a
proposition (`S58` .. `S300`); `taskOk_of` joins them.

Every cut holds `TC t J`: the frame's constants, the task, the chunks' slices, the messages of the trees before `t`
summed in, and the groups of the trees before `t`, of tree `t` before group `J`, and the groups the task leaves as
they were (no padding, no `r`) as the Rust leaves them.
-/

namespace X86.Pilot.NC13BodyInv

open X86.Sym X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Task
open X86.Pilot.GkrMsgModel (A8 V8 addA add8 mul8 mulU8 message accOff)

@[expose] public section

/-! ## The model's partial values -/

/-- Tree `t`'s `acc[c]` after the groups before `J`. -/
def accTo (m : MachineData) (t task J c : Nat) : A8 :=
  (List.range J).foldl (fun a j => addA a (grpAcc m t task j c)) zA

theorem accTo_zero (m : MachineData) (t task c : Nat) : accTo m t task 0 c = zA := rfl

theorem accTo_succ (m : MachineData) (t task J c : Nat) :
    accTo m t task (J + 1) c = addA (accTo m t task J c) (grpAcc m t task J c) := by
  unfold accTo
  rw [List.range_succ, List.foldl_append]
  rfl

theorem accTo_nGr (m : MachineData) (t task c : Nat) : accTo m t task (nGr m t task) c = treeAcc m t task c := rfl

/-- The half group `h` of the `None` arm: index `2 k + h`. -/
def kH (m : MachineData) (task j h : Nat) : BitVec 64 := if h = 0 then gK m task j * 2 else gK m task j * 2 + 1

/-- A half group's terms (`grpAcc`'s `half`). -/
def halfA (m : MachineData) (t : Nat) (k : BitVec 64) (c : Nat) : A8 :=
  if GkrKnown.known m.dmem (onesP m t) (onesN m t) (k <<< 4) 16 then zA
  else message (eqL m k) (fun j' e h => at8 m (rowsP m t + (k <<< 10)) (16 * (8 * e + j') + 8 * h)) c

/-- The `None` arm's `acc[c]` after the half groups before `i`. -/
def accH (m : MachineData) (t task j i c : Nat) : A8 :=
  (List.range i).foldl (fun a h => addA a (halfA m t (kH m task j h) c)) (accTo m t task j c)

/-- Tree `t`'s messages slot pointer (frame 176): word 1 of its first message. -/
def slot (m : MachineData) (t : Nat) : BitVec 64 := G m + BitVec.ofNat 64 (520 + 64 * t)

/-- `acc` at frame offset 1312: coefficient `c`, element `e`, coefficient `c'`, half `q`. -/
def AccIs (m : MachineData) (d : DataMem) (a : Nat → A8) : Prop :=
  ∀ c < 4, ∀ e < 8, ∀ c' < 2, ∀ q < 2, fwd m d (1312 + (256 * c + accOff e c' q)) = a c e c' q

/-- Group `j'` of tree `t'` comes before position `(t, J)`. -/
def Before (t J t' j' : Nat) : Prop := t' < t ∨ (t' = t ∧ j' < J)

/-- The fold turn's lower values' copy in the frame: elements 0, 1 at 352, 2, 3 at 320, 4, 5 at 288, 6, 7 at 256. -/
def loc (e : Nat) : Nat := if e < 2 then 352 + 16 * e else if e < 4 then 288 + 16 * e else if e < 6 then 224 + 16 * e
  else 160 + 16 * e

/-! ## What every cut of task `task` holds -/

/-- Task `task` of block `b` at tree `t`, before group `J`. -/
structure TC (m : MachineData) (b task t J : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 32
  rbp : d.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) d
  cst : Cst m d.dmem
  c2 : Cst2 m b d.dmem
  lo : bLo m b ≤ task
  hi : task < bHi m b
  ge : sOf m ≤ b
  lt : b < eOf m
  w48 : fwd m d.dmem 48 = BitVec.ofNat 64 task
  w160 : fwd m d.dmem 160 = BitVec.ofNat 64 (task + 1)
  sl : ∀ t' < 3, fwd m d.dmem (744 + 16 * t') = chP m t' task ∧ fwd m d.dmem (752 + 16 * t') = chN m t' task
  msg : ∀ t' < 3, ∀ c < 4, ∀ w < 2, fwd m d.dmem (512 + 64 * t' + 16 * c + 8 * w) =
    msgTo m b (if t' < t then task + 1 else task) t' c w
  frame : SameOutside m.dmem d.dmem (FrT m b (task + 1))
  prog : Prog m d.dmem b
  old : ∀ task' t' j', task' < task → Grp m b task' t' j' → ∀ q < 128,
    word d.dmem (grA m t' task' j' + BitVec.ofNat 64 (8 * q)) = grpW m t' task' j' q
  cur : ∀ t' j', Grp m b task t' j' → (Before t J t' j' ∨ (pad m t' task j' = false ∧ rSome m = false)) →
    ∀ q < 128, word d.dmem (grA m t' task j' + BitVec.ofNat 64 (8 * q)) = grpW m t' task j' q

/-- Tree `t`'s frame words inside its group loop, group `j` in range. -/
structure GW (m : MachineData) (task t j : Nat) (d : DataMem) : Prop where
  t3 : t < 3
  jlt : j < nGr m t task
  w64 : fwd m d 64 = BitVec.ofNat 64 t
  w72 : fwd m d 72 = grA m t task (nGr m t task)
  w88 : fwd m d 88 = treesP m + BitVec.ofNat 64 (48 * t)
  w176 : fwd m d 176 = slot m t

/-- What the callees need besides `PreX`: `eq`'s 56 bytes data memory, apart from the high value `SplitEq::lanes`
reads; an empty `ones` off the stack (`known`'s range apart from its return address). -/
structure EqPre (m : MachineData) : Prop where
  eMap : eqS m ≠ 0 → Mapped m.dmem (eqS m) 56
  eNw : eqS m ≠ 0 → NoWrap (eqS m) 56
  hS : eqS m ≠ 0 → ∀ b task t j, Grp m b task t j → ∀ k ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1],
    eqBlk m k < (eqW m 40).toNat → Apart (eqW m 32 + BitVec.ofNat 64 (16 * eqBlk m k)) 16 (eqS m) 56
  oZ : ∀ t < 3, onesN m t = 0 → Apart (onesP m t) 0 (Z m) 8200

section
variable [Host]

/-! ## The cuts -/

/-- The tree head (109). -/
structure At109 (k : Nat) (m : MachineData) (b task t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 109)
  tc : TC m b task t 0 st.data
  t3 : t < 3
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 t
  r15 : st.data.regs.get64 .r15 = slot m t

/-- The reduction into the messages (300): every group of tree `t` done, `acc` the tree's. -/
structure At300 (k : Nat) (m : MachineData) (b task t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 300)
  tc : TC m b task t (nGr m t task) st.data
  t3 : t < 3
  w64 : fwd m st.data.dmem 64 = BitVec.ofNat 64 t
  w176 : fwd m st.data.dmem 176 = slot m t
  acc : AccIs m st.data.dmem (accTo m t task (nGr m t task))

/-- The group head (133). -/
structure At133 (k : Nat) (m : MachineData) (b task t j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 133)
  tc : TC m b task t j st.data
  gw : GW m task t j st.data.dmem
  acc : AccIs m st.data.dmem (accTo m t task j)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 j
  r13 : st.data.regs.get64 .r13 = treesP m + BitVec.ofNat 64 (48 * t)
  r15 : st.data.regs.get64 .r15 = grA m t task j

/-- The group's end (164): group `j` done. -/
structure At164 (k : Nat) (m : MachineData) (b task t j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 164)
  tc : TC m b task t (j + 1) st.data
  gw : GW m task t j st.data.dmem
  acc : AccIs m st.data.dmem (accTo m t task (j + 1))
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 j
  r13 : st.data.regs.get64 .r13 = treesP m + BitVec.ofNat 64 (48 * t)
  r15 : st.data.regs.get64 .r15 = grA m t task j

/-- What the cuts inside group `j` share: `j` at 40, `k` at 80, the group's frame words, `acc` before the group. -/
structure GI (m : MachineData) (b task t j : Nat) (d : MachineData) : Prop where
  tc : TC m b task t j d
  gw : GW m task t j d.dmem
  w40 : fwd m d.dmem 40 = BitVec.ofNat 64 j
  w80 : fwd m d.dmem 80 = gK m task j

/-- Back from `known` (153): AL whether the group's rows are in `ones`; not past the rows. -/
structure At153 (k : Nat) (m : MachineData) (b task t j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 153)
  gi : GI m b task t j st.data
  acc : AccIs m st.data.dmem (accTo m t task j)
  np1 : ¬ rowsN m t ≤ span m * gK m task j * 4
  al : low .W8 (st.data.regs.get64 .rax) =
    if GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) then 1 else 0
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  r12 : st.data.regs.get64 .r12 = rowsN m t - span m * gK m task j * 4
  r13 : st.data.regs.get64 .r13 = treesP m + BitVec.ofNat 64 (48 * t)
  r14 : st.data.regs.get64 .r14 = span m * gK m task j
  r15 : st.data.regs.get64 .r15 = grA m t task j

/-- What the fold turns share: `r`, `eq` at 56, `r`'s splat at 928, the registers. -/
structure FI (m : MachineData) (b task t j : Nat) (d : MachineData) : Prop where
  gi : GI m b task t j d
  acc : AccIs m d.dmem (accTo m t task j)
  np : pad m t task j = false
  rs : rSome m = true
  w56 : fwd m d.dmem 56 = eqS m
  splat : ∀ e < 8, ∀ h < 2, fwd m d.dmem (928 + 16 * e + 8 * h) = rV m e h
  rbx : d.regs.get64 .rbx = G m + BitVec.ofNat 64 800
  r13 : d.regs.get64 .r13 = G m + BitVec.ofNat 64 1056
  r14 : d.regs.get64 .r14 = rowsP m t + ((span m * gK m task j) <<< 6) + BitVec.ofNat 64 224
  r15 : d.regs.get64 .r15 = grA m t task j

/-- Fold turn `i` (195): the values of the turns before written. -/
structure At195 (k : Nat) (m : MachineData) (b task t j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 195)
  fi : FI m b task t j st.data
  i8 : i < 8
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * i)
  out : ∀ q < 16 * i, word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q

/-- Back from `mul_unreduced` (217): the lower values' copy, `r (lo + hi)` unreduced at 1056. -/
structure At217 (k : Nat) (m : MachineData) (b task t j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 217)
  fi : FI m b task t j st.data
  i8 : i < 8
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * i)
  out : ∀ q < 16 * i, word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q
  lo : ∀ e < 8, ∀ h < 2, fwd m st.data.dmem (loc e + 8 * h) = loV m t task j i e h
  mu : ∀ e < 8, ∀ c < 2, ∀ q < 2, fwd m st.data.dmem (1056 + accOff e c q) =
    mulU8 (rV m) (add8 (loV m t task j i) (hiV m t task j i)) e c q

/-- Back from `Acc8::reduce` (220): `r (lo + hi)` at 800. -/
structure At220 (k : Nat) (m : MachineData) (b task t j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 220)
  fi : FI m b task t j st.data
  i8 : i < 8
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * i)
  out : ∀ q < 16 * i, word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q
  lo : ∀ e < 8, ∀ h < 2, fwd m st.data.dmem (loc e + 8 * h) = loV m t task j i e h
  red : ∀ e < 8, ∀ c < 2, fwd m st.data.dmem (800 + 16 * e + 8 * c) =
    mul8 (rV m) (add8 (loV m t task j i) (hiV m t task j i)) e c

/-- Back from `SplitEq::lanes` (246): the group folded, `eq.lanes(k)` at 1056. -/
structure At246 (k : Nat) (m : MachineData) (b task t j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 246)
  gi : GI m b task t j st.data
  acc : AccIs m st.data.dmem (accTo m t task j)
  np : pad m t task j = false
  rs : rSome m = true
  eq : eqS m ≠ 0
  out : ∀ q < 128, word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q
  lanes : ∀ e < 8, ∀ c < 2, fwd m st.data.dmem (1056 + 16 * e + 8 * c) = eqL m (gK m task j) e c
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  r13 : st.data.regs.get64 .r13 = treesP m + BitVec.ofNat 64 (48 * t)
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1056
  r15 : st.data.regs.get64 .r15 = grA m t task j

/-- Back from `add_message` (250): group `j` done. -/
structure At250 (k : Nat) (m : MachineData) (b task t j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 250)
  tc : TC m b task t (j + 1) st.data
  gw : GW m task t j st.data.dmem
  w40 : fwd m st.data.dmem 40 = BitVec.ofNat 64 j
  acc : AccIs m st.data.dmem (accTo m t task (j + 1))
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  r13 : st.data.regs.get64 .r13 = treesP m + BitVec.ofNat 64 (48 * t)
  r15 : st.data.regs.get64 .r15 = grA m t task j

/-- What the `None` arm's cuts share: `eq` at 56, the half groups' indices at 400 and 408. -/
structure NI (m : MachineData) (b task t j : Nat) (d : MachineData) : Prop where
  gi : GI m b task t j d
  np : pad m t task j = false
  rs : rSome m = false
  eq : eqS m ≠ 0
  w56 : fwd m d.dmem 56 = eqS m
  w400 : fwd m d.dmem 400 = kH m task j 0
  w408 : fwd m d.dmem 408 = kH m task j 1
  r13 : d.regs.get64 .r13 = treesP m + BitVec.ofNat 64 (48 * t)
  r15 : d.regs.get64 .r15 = grA m t task j

/-- Half group `i` (262). -/
structure At262 (k : Nat) (m : MachineData) (b task t j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 262)
  ni : NI m b task t j st.data
  i2 : i < 2
  acc : AccIs m st.data.dmem (accH m t task j i)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i

/-- Back from `known` (270): AL whether half group `i`'s rows are in `ones`. -/
structure At270 (k : Nat) (m : MachineData) (b task t j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 270)
  ni : NI m b task t j st.data
  i2 : i < 2
  acc : AccIs m st.data.dmem (accH m t task j i)
  al : low .W8 (st.data.regs.get64 .rax) =
    if GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 then 1 else 0
  rbx : st.data.regs.get64 .rbx = kH m task j i
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i

/-- Back from `SplitEq::lanes` (286): `eq.lanes(2 k + i)` at 1056, the half group's rows in R14. -/
structure At286 (k : Nat) (m : MachineData) (b task t j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 286)
  gi : GI m b task t j st.data
  np : pad m t task j = false
  rs : rSome m = false
  eq : eqS m ≠ 0
  w56 : fwd m st.data.dmem 56 = eqS m
  w400 : fwd m st.data.dmem 400 = kH m task j 0
  w408 : fwd m st.data.dmem 408 = kH m task j 1
  i2 : i < 2
  acc : AccIs m st.data.dmem (accH m t task j i)
  nk : GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 = false
  lanes : ∀ e < 8, ∀ c < 2, fwd m st.data.dmem (1056 + 16 * e + 8 * c) = eqL m (kH m task j i) e c
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 1056
  r14 : st.data.regs.get64 .r14 = rowsP m t + (kH m task j i <<< 10)
  r15 : st.data.regs.get64 .r15 = grA m t task j

/-- Back from `add_message` (291): half group `i`'s terms in `acc`. -/
structure At291 (k : Nat) (m : MachineData) (b task t j i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 291)
  ni : NI m b task t j st.data
  i2 : i < 2
  acc : AccIs m st.data.dmem (accH m t task j (i + 1))
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i

/-! ## The steps -/

/-- The task head to tree 0's head (`wK`). -/
def S58 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task st, At58 k m b task st →
  Eventually (step1 Host.exe) (At109 k m b task 0) st

/-- A tree's head through `memset` to its first group's head, or to the reduction without groups (`wT t`, `wM`). -/
def S109 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t st, At109 k m b task t st →
  Eventually (step1 Host.exe) (fun st' => At133 k m b task t 0 st' ∨ At300 k m b task t st') st

/-- A group's head: padded past the rows, or through `known` (`wG`). -/
def S133 (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j st, At133 k m b task t j st →
  Eventually (step1 Host.exe) (fun st' => At164 k m b task t j st' ∨ At153 k m b task t j st') st

/-- Back from `known`: padded, the fold, or the half groups (`wQ`). -/
def S153 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At153 k m b task t j st →
  Eventually (step1 Host.exe) (fun st' => At164 k m b task t j st' ∨ At195 k m b task t j 0 st' ∨
    At262 k m b task t j 0 st') st

/-- A fold turn through `mul_unreduced` (`wR`). -/
def S195 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At195 k m b task t j i st →
  Eventually (step1 Host.exe) (At217 k m b task t j i) st

/-- Through `Acc8::reduce` (`wU`). -/
def S217 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At217 k m b task t j i st →
  Eventually (step1 Host.exe) (At220 k m b task t j i) st

/-- The turn's values stored: the next turn, or after the last the group's end or `lanes` (`wO`). -/
def S220 (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j i st, At220 k m b task t j i st →
  Eventually (step1 Host.exe) (fun st' => At195 k m b task t j (i + 1) st' ∨ At164 k m b task t j st' ∨
    At246 k m b task t j st') st

/-- Through `add_message` (`wL`). -/
def S246 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At246 k m b task t j st →
  Eventually (step1 Host.exe) (At250 k m b task t j) st

/-- To the group's end (`wA`). -/
def S250 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At250 k m b task t j st →
  Eventually (step1 Host.exe) (At164 k m b task t j) st

/-- A half group through `known` (`wH i`). -/
def S262 (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j i st, At262 k m b task t j i st →
  Eventually (step1 Host.exe) (At270 k m b task t j i) st

/-- Known: the next half group or the group's end; else through `lanes` (`wC i`). -/
def S270 (k : Nat) : Prop := ∀ m, PreX m → EqPre m → ∀ b task t j i st, At270 k m b task t j i st →
  Eventually (step1 Host.exe) (fun st' => (i = 0 ∧ At262 k m b task t j 1 st') ∨ (i = 1 ∧ At164 k m b task t j st') ∨
    At286 k m b task t j i st') st

/-- Through `add_message` (`wD`). -/
def S286 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At286 k m b task t j i st →
  Eventually (step1 Host.exe) (At291 k m b task t j i) st

/-- The next half group or the group's end (`wJ i`). -/
def S291 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j i st, At291 k m b task t j i st →
  Eventually (step1 Host.exe) (fun st' => (i = 0 ∧ At262 k m b task t j 1 st') ∨ (i = 1 ∧ At164 k m b task t j st'))
    st

/-- The next group's head or the reduction (`wN`). -/
def S164 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t j st, At164 k m b task t j st →
  Eventually (step1 Host.exe) (fun st' => At133 k m b task t (j + 1) st' ∨ At300 k m b task t st') st

/-- The tree's sums into its messages: the next tree, the next task, or the block's tail (`wZ t`). -/
def S300 (k : Nat) : Prop := ∀ m, PreX m → ∀ b task t st, At300 k m b task t st →
  Eventually (step1 Host.exe) (fun st' => (t + 1 < 3 ∧ At109 k m b task (t + 1) st') ∨
    (t = 2 ∧ (At58 k m b (task + 1) st' ∨ AtT k m b st'))) st

/-- All the steps. -/
structure Steps (k : Nat) : Prop where
  s58 : S58 k
  s109 : S109 k
  s133 : S133 k
  s153 : S153 k
  s195 : S195 k
  s217 : S217 k
  s220 : S220 k
  s246 : S246 k
  s250 : S250 k
  s262 : S262 k
  s270 : S270 k
  s286 : S286 k
  s291 : S291 k
  s164 : S164 k
  s300 : S300 k

/-! ## Joining the steps -/

/-- **One turn of the task loop** under `EqPre` too. -/
def TaskOkY (k : Nat) : Prop :=
  ∀ m, PreX m → EqPre m → ∀ b task st, At58 k m b task st →
    Eventually (step1 Host.exe) (fun st' => At58 k m b (task + 1) st' ∨ AtT k m b st') st

variable {k : Nat} (hs : Steps k) {m : MachineData} (hpre : PreX m) (heq : EqPre m)
include hs hpre heq

/-- The fold's turns, from turn `i` to the group's end or `lanes`' return. -/
theorem fold {b task t j : Nat} : ∀ {i : Nat} {st : MachineState}, At195 k m b task t j i st →
    Eventually (step1 Host.exe) (fun st' => At164 k m b task t j st' ∨ At246 k m b task t j st') st := by
  intro i st h
  exact Sym.loop (Q := fun st' => At164 k m b task t j st' ∨ At246 k m b task t j st')
    (fun n st => ∃ i, At195 k m b task t j i st ∧ n = 8 - i)
    (fun _ st ⟨i, h, hn⟩ =>
      Eventually.bind (hs.s195 m hpre b task t j i st h) fun st1 h1 =>
        Eventually.bind (hs.s217 m hpre b task t j i st1 h1) fun st2 h2 =>
          Eventually.mono (hs.s220 m hpre heq b task t j i st2 h2) fun st3 h3 => by
            rcases h3 with h3 | h3 | h3
            · exact .inr ⟨8 - (i + 1), by have := h3.i8; omega, i + 1, h3, rfl⟩
            · exact .inl (.inl h3)
            · exact .inl (.inr h3))
    ⟨i, h, rfl⟩

/-- The half groups, from half `i` to the group's end. -/
theorem halves {b task t j : Nat} : ∀ {i : Nat} {st : MachineState}, At262 k m b task t j i st →
    Eventually (step1 Host.exe) (At164 k m b task t j) st := by
  intro i st h
  have nx : ∀ i st', (i = 0 ∧ At262 k m b task t j 1 st') ∨ (i = 1 ∧ At164 k m b task t j st') →
      At164 k m b task t j st' ∨ ∃ n' < 2 - i, ∃ i', At262 k m b task t j i' st' ∧ n' = 2 - i' := fun i st' h' => by
    rcases h' with ⟨rfl, h'⟩ | ⟨-, h'⟩
    · exact .inr ⟨1, by decide, 1, h', rfl⟩
    · exact .inl h'
  exact Sym.loop (Q := At164 k m b task t j) (fun n st => ∃ i, At262 k m b task t j i st ∧ n = 2 - i)
    (fun _ st ⟨i, h, hn⟩ => by
      subst hn
      refine Eventually.bind (hs.s262 m hpre heq b task t j i st h) fun st1 h1 =>
        Eventually.bind (hs.s270 m hpre heq b task t j i st1 h1) fun st2 h2 => ?_
      rcases h2 with h2 | h2 | h2
      · exact .done _ (nx i st2 (.inl h2))
      · exact .done _ (nx i st2 (.inr h2))
      · exact Eventually.bind (hs.s286 m hpre b task t j i st2 h2) fun st3 h3 =>
          Eventually.mono (hs.s291 m hpre b task t j i st3 h3) fun st4 h4 => nx i st4 h4)
    ⟨i, h, rfl⟩

/-- A group, from its head to its end. -/
theorem group {b task t j : Nat} (st : MachineState) (h : At133 k m b task t j st) :
    Eventually (step1 Host.exe) (At164 k m b task t j) st := by
  refine Eventually.bind (hs.s133 m hpre heq b task t j st h) fun st1 h1 => ?_
  rcases h1 with h1 | h1
  · exact .done _ h1
  refine Eventually.bind (hs.s153 m hpre b task t j st1 h1) fun st2 h2 => ?_
  rcases h2 with h2 | h2 | h2
  · exact .done _ h2
  · refine Eventually.bind (fold hs hpre heq h2) fun st3 h3 => ?_
    rcases h3 with h3 | h3
    · exact .done _ h3
    · exact Eventually.bind (hs.s246 m hpre b task t j st3 h3) fun st4 h4 => hs.s250 m hpre b task t j st4 h4
  · exact halves hs hpre heq h2

/-- A tree's groups, from group `j`'s head to the reduction. -/
theorem groups {b task t : Nat} : ∀ {j : Nat} {st : MachineState}, At133 k m b task t j st →
    Eventually (step1 Host.exe) (At300 k m b task t) st := by
  intro j st h
  exact Sym.loop (Q := At300 k m b task t) (fun n st => ∃ j, At133 k m b task t j st ∧ n = nGr m t task - j)
    (fun _ st ⟨j, h, hn⟩ => Eventually.bind (group hs hpre heq st h) fun st1 h1 =>
      Eventually.mono (hs.s164 m hpre b task t j st1 h1) fun st2 h2 => h2.elim
        (fun h2 => .inr ⟨nGr m t task - (j + 1), by have := h.gw.jlt; omega, j + 1, h2, rfl⟩) .inl)
    ⟨j, h, rfl⟩

/-- The trees, from tree `t`'s head to the next task's head or the block's tail. -/
theorem trees {b task : Nat} : ∀ {t : Nat} {st : MachineState}, At109 k m b task t st →
    Eventually (step1 Host.exe) (fun st' => At58 k m b (task + 1) st' ∨ AtT k m b st') st := by
  intro t st h
  exact Sym.loop (Q := fun st' => At58 k m b (task + 1) st' ∨ AtT k m b st')
    (fun n st => ∃ t, At109 k m b task t st ∧ n = 3 - t)
    (fun _ st ⟨t, h, hn⟩ => by
      refine Eventually.bind (hs.s109 m hpre b task t st h) fun _ h1 => ?_
      refine Eventually.bind (h1.elim (fun h1 => groups hs hpre heq h1) fun h1 => .done _ h1) fun st2 h2 => ?_
      refine Eventually.mono (hs.s300 m hpre b task t st2 h2) fun st3 h3 => ?_
      rcases h3 with ⟨h3, h3'⟩ | ⟨-, h3⟩
      · exact .inr ⟨3 - (t + 1), by have := h.t3; omega, t + 1, h3', rfl⟩
      · exact .inl h3)
    ⟨t, h, rfl⟩

omit hpre heq in
/-- **One turn of the task loop**, from the steps. -/
theorem taskOkY_of : TaskOkY k := fun m hpre heq b task st h =>
  Eventually.bind (hs.s58 m hpre b task st h) fun _ h1 => trees hs hpre heq h1

end

end

end X86.Pilot.NC13BodyInv
