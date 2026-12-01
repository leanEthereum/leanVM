module

public import X86.Pilot.LeafBalancePass979P

/-!
# `prove_balance`: the setup's kit and its cut after `__rust_alloc`

A frame word at a walk's end (`wordE`), a frame pointer's value (`ptrE`), the `dispatch` label (`callOf13`), frame
ranges through writes to frame words, the stack below the frame, the registry and fresh bytes (`swAg`); the cut back
from `__rust_alloc` with the partials `p` (`A1071`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem wordE [Labels] {m : MachineData} {E : Env} {S : SState} {d : MachineData} (hwf : E.WF) (hm : Match E S d)
    (hrg : S.regions = [2400]) (hr0 : E.regions[0]? = some (b0 m, 2400)) {o : Nat} (h2 : o + 40 ≤ 2400) :
    word d.dmem (fa m o) = (loadSym S.mem 0 (o + 32) 8).eval E := by
  have e := b0_off m (Nat.le_add_left 32 o)
  rw [Nat.add_sub_cancel] at e
  rw [← e]
  exact hm.word hwf (r := 0) (sz := 2400) (by rw [hrg]; rfl) hr0 (by omega)

theorem ptrE [Labels] {m : MachineData} {E : Env} (hr0 : E.regions[0]? = some (b0 m, 2400)) (o : Nat) :
    (Sym.ptr 0 ((o + 32 : Nat) : Int)).eval E = fa m o := by
  have e := b0_off m (Nat.le_add_left 32 o)
  rw [Nat.add_sub_cancel] at e
  rw [eval_ptr hr0 (o + 32), e]

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

variable (C I k K)

/-- **Back from `__rust_alloc`** (1071) with the partials `p`: `RC`, what `P979` gave, the walks' words, `p` owned,
R12 the blocks, R`BX` the partials' bytes, R15 the tasks. -/
structure A1071 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1071)
  rc : RC C I K m al be point ls lam j r L chi st
  src : SrcF m point j r L st
  ws : WordsAt st.data.dmem (B m) (wkWs m L ++ viewWs st.data.dmem m L)
  own : Own K m st.data.dmem (rcBlks st.data.dmem m ++
    (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ parB L p))
  rax : reg st.data .rax = p
  r12 : reg st.data .r12 = BitVec.ofNat 64 (blkN L)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (192 * blkN L)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mxN L)
  r14 : reg st.data .r14 = fa m 160
  r13 : reg st.data .r13 = fa m 864
  mx : mxN L ≠ 0
  pG : p ≠ 0 ∧ Apart p (192 * blkN L) base size

end

end

end X86.Pilot.LeafBalanceRound
