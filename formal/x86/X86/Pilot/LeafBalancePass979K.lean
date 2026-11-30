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
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- `dispatch`'s task label, loaded by `movl`. -/
theorem callOf13 (hpre : Pre C I K m) {E : Env} {S : SState} {d : MachineData} (hm : Match E S d)
    (hs : S.reg .rsi = some (.un .trunc .W32 (.label X86.Code.F.New_call_13.sym))) :
    DispatchKit.callOf d = Labels.label X86.Code.F.New_call_13.sym := by
  unfold DispatchKit.callOf
  rw [show reg d .rsi = _ from reg_of hm hs]
  have hz := hpre.lab32 X86.Code.F.New_call_13.sym
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_13.sym)).eval E =
      (Labels.label X86.Code.F.New_call_13.sym).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_13.sym).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  rw [e]
  rfl

/-- A frame range a step's frame writes miss agrees through `SW`'s writes. -/
theorem swAg (hK : 32 ≤ K) (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {d d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (SW K m lim st.data.dmem)) {o n : Nat} (ho : o + n ≤ 2368)
    (hav : (lim.all fun p => decide (p.2.2 ≤ o + 32) || decide (o + n + 32 ≤ p.2.1)) = true) :
    Ag d d' (fa m o) n := fun q hq => by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have hS : InRange (Stack K m).1 (Stack K m).2 q := by
    rw [inF_iff hpre (by omega)] at hq
    rw [inStack_iff hpre, g4, g5]
    omega
  refine hf q fun hx => ?_
  rcases hx with ⟨w, hw, a1, a2⟩ | hx | hx | hx
  · have l := List.all_eq_true.mp hav w hw
    simp only [Bool.or_eq_true, decide_eq_true_eq] at l
    rw [inF_iff hpre (by omega)] at hq
    omega
  · rw [inF_iff hpre (by omega)] at hq
    have := hx.2
    omega
  · exact LeafBalanceStepKit.stack_notBase hpre hS hx
  · have := stack_mapped hpre hbd _ hS
    rw [LeafBalanceFree.at_off, hx] at this
    exact absurd this (by decide)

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
