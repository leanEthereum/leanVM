module

public import X86.Pilot.LayoutOfFinRet
public import X86.Pilot.LayoutOfFinGrow
public import X86.Pilot.LayoutOfFinS362

/-!
# `cpu::layout::layout_of`: from block 56 to the return

The committed kappas' scan (`scan`) and `FinOk'` (`finOk'`): to the scan, the scan, `stack_offsets`,
`__rust_alloc`, the placements' loop, the three `free`s, the result and the return.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **The committed kappas' scan**, from column `j` with `n` columns left. -/
theorem scan {k : Nat} (hp : Placed code k) (hg : GrowOk k) {m : MachineData} (hpre : Pre m) {d0 : DataMem}
    {q : BitVec 64} : ∀ n j st, j + n = nCols → SC k m d0 q j st → Eventually (stepX) (SX k m d0 q) st
  | 0, j, st, hn, h => (stepSC hp hg hpre st h).bind fun st' h' => by
    rcases h' with ⟨hj, _⟩ | ⟨kk, h'⟩ | h'
    · exact absurd hj (by omega)
    · exact absurd h'.jlt (by omega)
    · exact .done _ h'
  | n + 1, j, st, hn, h => (stepSC hp hg hpre st h).bind fun st' h' => by
    rcases h' with ⟨_, h'⟩ | ⟨kk, h'⟩ | h'
    · exact scan hp hg hpre n (j + 1) st' (by omega) h'
    · exact (stepP392 hp hpre st' h').bind fun st'' h'' => scan hp hg hpre n (j + 1) st'' (by omega) h''
    · exact .done _ h'

/-- **`FinOk'`**: block 56 with its base to the return, the callees' contracts given. -/
theorem finOk' {k : Nat} (hp : Placed code k) (hgo : Spec (Labels.label goL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8))
    (hmso : Spec (Labels.label msoL) Mso.Pre Mso.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hfree : Spec (Labels.label "free") FreePre FreePost) : FinOk' k := fun m hpre st h =>
  (stepF362 hp hpre st h).bind fun _ ⟨_, h1⟩ =>
    (scan hp (growOk hp hgo) hpre nCols 0 _ (by omega) h1).bind fun _ h2 =>
      (stepSX hp hmso hpre _ h2).bind fun _ ⟨_, h3⟩ =>
        (stepM407 hp hra hpre _ h3).bind fun _ h4 =>
          (stepA426 hp hpre _ h4).bind fun _ h5 =>
            (ploop hp hpre nCols 0 _ (by omega) h5).bind fun _ h6 =>
              (stepD463 hp hfree hpre _ h6).bind fun _ h7 =>
                (stepD473 hp hfree hpre _ h7).bind fun _ h8 =>
                  (stepD478 hp hfree hpre _ h8).bind fun _ h9 => stepD483 hp hpre _ h9

end

end X86.Pilot.LayoutOf
