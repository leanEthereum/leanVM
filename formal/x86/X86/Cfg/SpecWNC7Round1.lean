module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round1
public import X86.Cfg.SpecWNC7Spec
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
# The Keccak permutation's pool task, every step's writes confined: `NC7Round1`

`roundOk_of`, `specR` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps22
open X86.Cfg

section
variable [AllocModel] [XHost]

theorem roundOk_ofW {k : Nat} {m : MachineData} (hA : RoundAW k m) (hB : RoundBW k m) : RoundOkW k m :=
  fun g sP uP oP r st hH => Eventually.bindWX (hA g sP uP oP r st hH) fun s1 h1 => by
    rcases h1 with h | h | h
    · exact .done _ h
    · exact hB.1 g sP uP oP r s1 h
    · exact hB.2 g sP uP oP r s1 h

/-- **`New_call_7`'s contract over `PreR`**, the two halves of a round assumed. -/
theorem specRW {k : Nat} (hp : Placed code k)
    (hca : SpecWX Alloc.Reg (Labels.label "calloc") CallocPre Alloc.Win (MallocKit.NonNull CallocPost))
    (hfr : SpecWX Alloc.Reg (Labels.label "free") FreePre Alloc.OldWin FreePost)
    (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre Transpose64.Wt Transpose64.Post) (hA : ∀ m, PreR
        m → RoundAW k m)
    (hB : ∀ m, PreR m → RoundBW k m) : SpecWX Alloc.Reg (Host.addrOf k) PreR Wt Post := fun m hpre =>
  Eventually.bindWX (entryW hp hpre.toPre) fun s0 h0 =>
  Eventually.bindWX (tasksW hp hpre.toPreA (roundOk_ofW (hA m hpre) (hB m hpre)) hca hfr htr s0
    (h0.imp (fun h => ⟨_, h⟩) id)) fun s1 h1 =>
  exitW hp hpre.toPre s1 h1

end

end X86.Pilot.NC7Round1

end
