module

public import X86.Pilot.LeafBalanceFree
public import X86.Std.Win

/-!
# Std demo: `prove_balance`'s `free` through `StackRange.freePre`

`LeafBalanceFree.freePre`'s statement, proved from the library: the function's stack (`Stack K m`) is the stack
range, the call's placement two inequalities.
-/

namespace X86.Pilot.LeafBalanceFree

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer

@[expose] public section

variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- `freePre` again, by `StackRange.freePre`. -/
theorem freePre_std (hpre : Pre C I K m) (hK : 32 ≤ K) {st : MachineState} (hbd : Body K m st)
    {rs : List (BitVec 64 × Nat)} (hown : Own K m st.data.dmem rs) {p : BitVec 64} {n : Nat} (hr : (p, n) ∈ rs)
    (hn : n ≠ 0) (hB : Apart p n base size) {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true)
    {d1 : MachineData} (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim)) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = p) (hdf : d1.df = st.data.df) :
    FreePre d1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hl1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fwF_stack hpre hK hlim hx) (inRange_add base_nw hi)
  obtain ⟨o1, o2, o3⟩ := hown.live _ hr hn
  have hS := Own.apart hown hr hn (b := Stack K m) (by simp) (by simp only [Stack]; omega)
  have hs : RustStd.StackRange st.data.dmem (Stack K m).1 (Stack K m).2 :=
    ⟨stack_mapped hpre hbd, (LeafBalanceStepKit.stack_ok hpre).1, (LeafBalanceStepKit.stack_ok hpre).2⟩
  exact (hs.of_kept hk1).freePre ⟨by rw [hs1, g4]; omega, by rw [hs1, g4, g5]; omega⟩
    (hdf.trans (hbd.df.trans hpre.stk.df)) hdi (by rw [hl1]; exact o1) (o2.of_kept hk1) o3 hB hS

end

end X86.Pilot.LeafBalanceFree
