module

public import X86.Pilot.LeafBalancePassPre1
public import X86.Pilot.LeafBalanceRootPushKit
public import X86.Pilot.LeafBalanceLayerPs
public import X86.Pilot.LeafBalanceRedKeep

/-!
# `prove_balance`: back from the pass's `dispatch` (1096)

`dispatch` wrote its outputs (the spare buffers' groups and the partials, owned blocks) and its window, the call its
return address (both in the stack below the frame): `X1096`. So the round's state `RN`, `Body` and the blocks are
kept, every byte off `X1096` too (`after1096`: `P1096` to `Q1096`). `R1096` from the rest past this cut (`r1096`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model (Grp grA outB blkMsg grpW)
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Code.F.Leaf_prove_balance_bdf7219a (code)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- What the call and `dispatch` may change: the stack below the frame, the spare buffers and the partials. -/
def X1096 (K : Nat) (m : MachineData) (d : DataMem) (L : LSt) (p q : BitVec 64) : Prop :=
  (InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat) ∨
    ∃ x, (x ∈ spBlks d m ∨ x ∈ parB L p) ∧ InRange x.1 x.2 q

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **Back from the pass's `dispatch`**, the round's state kept. -/
structure Q1096 (D : Nat) (m : MachineData) (al : List V) (be : V) (point : List V)
    (ls : List (List (List V × Ones))) (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (p : BitVec 64)
    (st0 : MachineState) (d1 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1096)
  rsp : rspOf st.data = B m
  src : P1095 C I k K m al be point ls lam j r L chi p st0
  cl : Call1095 m st0.data d1
  post : DispatchKit.Post D famP d1 st.data
  rn : RN C I K m al be point ls lam j r L chi st
  regs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st.data q = reg st0.data q
  fr : SameOutside st0.data.dmem st.data.dmem (X1096 K m st0.data.dmem L p)
  kept : Kept st0.data.dmem st.data.dmem
  own : Own K m st.data.dmem (rcBlks st0.data.dmem m ++
    (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p))
  df : st.data.df = m.df
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j)
  tag : st.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0)
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t < 3, VecAt st.data.dmem (fa m (544 + 24 * t)) 16 ∧ lenAt st.data.dmem (fa m (544 + 24 * t)) = spLen L t
  blk : rcBlks st.data.dmem m = rcBlks st0.data.dmem m ∧ spBlks st.data.dmem m = spBlks st0.data.dmem m ∧
    eqBlks st.data.dmem m (eqOf point j) = eqBlks st0.data.dmem m (eqOf point j)
  lv : ∀ q, live st.data.dmem q = live st0.data.dmem q

variable (Kc Kg D : Nat)

variable {C I k K Kc Kg D} {m : MachineData} {al : List V} {be : V} {point : List V}
  {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {p : BitVec 64}
  {st0 : MachineState} {d1 : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
