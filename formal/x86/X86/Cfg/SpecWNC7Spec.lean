module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Spec`

`spec_of` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Spec

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps22
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`New_call_7`'s contract**, its rounds' bodies assumed. -/
theorem spec_ofW {k : Nat} (hp : Placed code k)
    (hca : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win (MallocKit.NonNull CallocPost))
    (hfr : SpecWX Alloc.Reg (Labels.label "free") FreePre Alloc.OldWin FreePost)
    (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre Transpose64.Wt Transpose64.Post) (hR : ∀ m, PreA m
        → RoundOkW k m) :
    SpecWX Alloc.Reg (Host.addrOf k) PreA Wt Post := fun m hpre =>
  Eventually.bindWX (entryW hp hpre.toPre) fun s0 h0 =>
  Eventually.bindWX (tasksW hp hpre (hR m hpre) hca hfr htr s0 (h0.imp (fun h => ⟨_, h⟩) id)) fun s1 h1 =>
  exitW hp hpre.toPre s1 h1

end

end X86.Pilot.NC7Spec

end
