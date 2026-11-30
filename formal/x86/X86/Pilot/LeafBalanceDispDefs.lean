module

public import X86.Pilot.LeafBalancePass979S

/-!
# `prove_balance`: the pass's `dispatch` (1095), its family and the cut after it

`Layer::pass` dispatches `New_call_13` (`NC13Model`) over the blocks. `dv d`: the task as `dispatch`'s entry `d`
describes it (R`DI` the closure, the blocks `0..n`). `famP`: inputs the closures' and environments' objects, the rows,
`ones`, the reduction table and `eq`'s (`roP`); range `s..e`'s outputs its partials and its tasks' groups (`outP`); its
result the blocks' messages and the groups' values (`NC13Model.Post`'s first clauses). `P1096`: back from `dispatch`,
the entry `P1095` and the call's state `d1` kept with `dispatch`'s `Post`. `R1095` from the dispatch (`D1095`) and the
rest (`R1096`): `r1095`. `PassTasks`: the tasks' contracts at the call, which `D1095` takes.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.NC13Model (env0 rowsP rowsN onesP onesN eqS eqW outB Grp grA blkMsg grpW sOf eOf)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

/-- **The task as `dispatch`'s entry describes it**: R`DI` the closure, R`SI` 0, R`DX` the blocks. -/
def dv (d : MachineData) : MachineData :=
  let n := BitVec.ofNat 64 (DispatchKit.nOf d)
  { d with regs := ((d.regs.set64 .rdi (DispatchKit.dataOf d)).set64 .rsi 0#64).set64 .rdx n }

section
variable [XHost]

/-- The tasks' inputs. -/
def roP (d : MachineData) (q : BitVec 64) : Prop :=
  (∃ x ∈ env0 (dv d), InRange x.1 x.2 q) ∨
    (∃ t < 3, InRange (rowsP (dv d) t) (16 * (rowsN (dv d) t).toNat) q ∨
      InRange (onesP (dv d) t) (16 * onesN (dv d) t) q) ∨
    InRange AccReduce.T 16 q ∨
    (eqS (dv d) ≠ 0 ∧ (InRange (eqS (dv d)) 56 q ∨ InRange (eqW (dv d) 8) (16 * (eqW (dv d) 16).toNat) q ∨
      InRange (eqW (dv d) 32) (16 * (eqW (dv d) 40).toNat) q))

/-- Range `s..e`'s outputs: its partials, its tasks' groups. -/
def outP (d : MachineData) (s e : Nat) (q : BitVec 64) : Prop :=
  InRange (outB (dv d) + BitVec.ofNat 64 (192 * s)) (192 * (e - s)) q ∨
    ∃ b task t j, s ≤ b ∧ b < e ∧ Grp (dv d) b task t j ∧ InRange (grA (dv d) t task j) 1024 q

/-- **The pass's task family.** -/
def famP : DispatchKit.Family where
  S := 8192
  ro := roP
  out := outP
  post := fun _ _ _ m1 m1' =>
    (∀ b, sOf m1 ≤ b → b < eOf m1 → ∀ t < 3, ∀ c < 4, ∀ w < 2,
      word m1'.dmem (outB m1 + BitVec.ofNat 64 (192 * b + 64 * t + 16 * c + 8 * w)) = blkMsg m1 b t c w) ∧
    (∀ b task t j, Grp m1 b task t j → ∀ q < 128,
      word m1'.dmem (grA m1 t task j + BitVec.ofNat 64 (8 * q)) = grpW m1 t task j q)

end

/-- The call's state `d1` from the cut's `d0`: the return address pushed below the frame, nothing else changed. -/
structure Call1095 (m : MachineData) (d0 d1 : MachineData) : Prop where
  rsp : rspOf d1 = B m - 8#64
  regs : ∀ r ∈ [Reg64.rbx, .rbp, .rdi, .rsi, .rdx, .r12, .r13, .r14, .r15], reg d1 r = reg d0 r
  fr : SameOutside d0.dmem d1.dmem (InRange (B m - 8#64) 8)
  kept : Kept d0.dmem d1.dmem
  df : d1.df = d0.df

section
variable [XHost] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **Back from the pass's `dispatch`** (1096): the cut at the call (`P1095`, at `st0`), the call's state `d1`,
`dispatch`'s `Post`. -/
structure P1096 (D : Nat) (m : MachineData) (al : List V) (be : V) (point : List V)
    (ls : List (List (List V × Ones))) (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (p : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1096)
  rsp : rspOf st.data = B m
  call : ∃ (st0 : MachineState) (d1 : MachineData), P1095 C I k K m al be point ls lam j r L chi p st0 ∧
    Call1095 m st0.data d1 ∧ DispatchKit.Post D famP d1 st.data

variable (Kc Kg D : Nat)

/-- **The pass's `dispatch`** (1095 to 1096). -/
def D1095 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st,
  P1095 C I k K m al be point ls lam j r L chi p st →
  Eventually stepX (P1096 C I k K D m al be point ls lam j r L chi p) st

/-- **The rest of a round after the pass's `dispatch`** (1096 to 872, 779 or 1441). -/
def R1096 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st,
  P1096 C I k K D m al be point ls lam j r L chi p st →
  Eventually stepX (RoundEnd C I k K m al be point ls lam j chi) st

/-- **The tasks' contracts at the call** (`New_call_13` over every range). -/
def PassTasks : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st0 d1,
  P1095 C I k K m al be point ls lam j r L chi p st0 → Call1095 m st0.data d1 → DispatchKit.Tasks famP d1

theorem r1095 (h1 : D1095 C I k K Kc Kg D) (h2 : R1096 C I k K Kc Kg D) : R1095 C I k K Kc Kg D :=
  fun hp hc m hpre al be point ls lam j r L chi p _ h =>
    (h1 hp hc m hpre al be point ls lam j r L chi p _ h).bind fun st1 h' =>
      h2 hp hc m hpre al be point ls lam j r L chi p st1 h'

end

end

end X86.Pilot.LeafBalanceRound
