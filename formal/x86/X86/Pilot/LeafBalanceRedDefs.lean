module

public import X86.Pilot.LeafBalanceAfter1096

/-!
# `prove_balance`: the partials' reduce (1096 to 1146), its cuts

After the pass's `dispatch`: the accumulator (frame 160, 192 bytes) zeroed, then per block of `fold_reduce` the
accumulator and the block's partial copied to 672 and 864, XORed, copied back (`.L135`); the partials freed; the
accumulator copied to 1216 (the messages, tree `t`'s coefficient `c` at `1216 + 64 t + 16 c`). `parW`: the partials'
words XORed. `PassVals`: the pass's values (the bridge from the tasks' results to `passAll`). Cuts: `LB` (the loop's
head, relative to `Q1096`'s state), `M1140` (the partials freed), `A1146` (the messages at 1216).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

/-- Word `o` of the first `n` partials (192 bytes each, from `p`) XORed. -/
def parW (d : DataMem) (p : BitVec 64) (n o : Nat) : BitVec 64 :=
  (List.range n).foldl (fun x b => x ^^^ word d (p + BitVec.ofNat 64 (192 * b + o))) 0

/-- The partials' blocks: none without a task. -/
def nbOf (L : LSt) : Nat := if mxN L = 0 then 0 else blkN L

/-- Tree `t`'s message coefficient `c` in round `j`'s pass. -/
def msgOf (L : LSt) (r : Option V) (point : List V) (j t c : Nat) : V :=
  (((passAll L r (eqOf point j)).2).getD t []).getD c 0

section
variable [XHost] [AllocModel]

/-- What the reduce writes in the frame and the stack: the accumulator, the copies, the messages, below the frame. -/
def XR (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (fa m 160) 192 q ∨ InRange (fa m 672) 384 q ∨ InRange (fa m 1216) 192 q ∨ BW K m q

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **The reduce loop's head** (1108) at block `b`, relative to `Q1096`'s state `sq`: R12 the partial, RBX past the
last, R15/R14/R13 the copies' and the accumulator's frame addresses; the accumulator the first `b` partials XORed; only
`XR` written since `sq`. -/
structure LB (m : MachineData) (sq : MachineState) (p : BitVec 64) (nb b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1108)
  lt : b < nb
  rsp : rspOf st.data = B m
  r13 : reg st.data .r13 = fa m 864
  r14 : reg st.data .r14 = fa m 160
  r15 : reg st.data .r15 = fa m 672
  r12 : reg st.data .r12 = p + BitVec.ofNat 64 (192 * b)
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (192 * nb)
  rbp : reg st.data .rbp = reg sq.data .rbp
  acc : ∀ i < 24, word st.data.dmem (fa m (160 + 8 * i)) = parW sq.data.dmem p b (8 * i)
  fr : SameOutside sq.data.dmem st.data.dmem (XR K m)
  kept : Kept sq.data.dmem st.data.dmem
  df : st.data.df = sq.data.df

/-- **What the reduce's cuts share** (RSP at the frame's base): `RN`, the setup's words, `r`'s tag, `eq`, the spare
buffers (with `r`, the folded rows), the blocks (with `Z`, the partials' while they live). -/
structure Sh (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (Z : List (BitVec 64 × Nat)) (st : MachineState) :
    Prop where
  rsp : rspOf st.data = B m
  rn : RN C I K m al be point ls lam j r L chi st
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j)
  tag : st.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0)
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t < 3, VecAt st.data.dmem (fa m (544 + 24 * t)) 16 ∧ lenAt st.data.dmem (fa m (544 + 24 * t)) = spLen L t
  fold : ∀ x, r = some x → ∀ t < 3, vecE st.data.dmem (fa m (544 + 24 * t)) =
    ((passAll L r (eqOf point j)).1.rows.getD t [])
  own : Own K m st.data.dmem (rcBlks st.data.dmem m ++
    (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z))

/-- **The partials freed** (1140): `Sh`, the accumulator the messages, R14 its address. -/
structure M1140 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1140)
  r14 : reg st.data .r14 = fa m 160
  sh : Sh C I K m al be point ls lam j r L chi [] st
  acc : ∀ t < 3, ∀ c < 4, eAt st.data.dmem (fa m (160 + 64 * t)) c = msgOf L r point j t c

/-- **The messages copied** (1146): `Sh`, the messages at 1216. -/
structure A1146 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1146)
  sh : Sh C I K m al be point ls lam j r L chi [] st
  msg : ∀ t < 3, ∀ c < 4, eAt st.data.dmem (fa m (1216 + 64 * t)) c = msgOf L r point j t c

variable (Kc Kg D : Nat)

/-- **The pass's values** at `Q1096`: the partials' words XORed are the messages; with `r`, the spare buffers hold
the folded rows. -/
def PassVals : Prop := ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st0 d1 st,
  Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st →
  (∀ t < 3, ∀ c < 4, pair (parW st.data.dmem p (nbOf L) (64 * t + 16 * c + 8))
    (parW st.data.dmem p (nbOf L) (64 * t + 16 * c)) = msgOf L r point j t c) ∧
  (∀ x, r = some x → ∀ t < 3, vecE st.data.dmem (fa m (544 + 24 * t)) =
    ((passAll L r (eqOf point j)).1.rows.getD t []))

/-- **The rest of a round past the messages' copy** (1146 on). -/
def R1146 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi st,
  A1146 C I k K m al be point ls lam j r L chi st →
  Eventually stepX (RoundEnd C I k K m al be point ls lam j chi) st

end

end

end X86.Pilot.LeafBalanceRound
