module

public import X86.Pilot.NC37FKit
public import X86.Std.Win

/-!
# Std demo: `induce_basis`' query-block `free` through `StackRange.freePre`

`NC37Model.preFree`'s statement, proved from the library: the frame (`MallocKit.Stk`) is the stack range, the call's
placement two inequalities.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

variable [XHostV] [AllocModel]

/-- `preFree` again, by `StackRange.freePre`. -/
theorem preFree_std {m d : MachineData} (hpre : Pre m) (hkm : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hdf : d.df = false) {q : BitVec 64} {n : Nat} (hb : Blk m d.dmem q n)
    (hn : 0 < n) (hdi : reg d .rdi = q) : Alloc.FreePre d := by
  obtain ⟨g0, g1, -, -⟩ := geo hpre
  have e8 := b8 hpre
  have hw := blk_win hpre hb hn
  unfold Apart at hw
  rw [show Wn m = W 664 m from rfl] at g1 hw
  exact ((RustStd.StackRange.of_stk hpre.stk).of_kept hkm).freePre
    ⟨by rw [hsp, e8, g1]; omega, by rw [hsp, e8, g1]; omega⟩ hdf hdi hb.lv hb.map hb.nw hb.rg (by unfold Apart; omega)

end

end X86.Pilot.NC37Model
