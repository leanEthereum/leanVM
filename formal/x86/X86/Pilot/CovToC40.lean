module

public import X86.Pilot.CovEntry
public import X86.Pilot.CovFill2

/-!
# `coverage::sorted_firsts`: from the entry to `c40`, `n` positive

`fillLoop`: the fill loop's turns (`fillTurn`) until the last one reaches `c40`, by the count `n - i`. `toC40`: the
entry (`toC16`, `toC21`) then the loop: the order `0, 1, ..., n - 1` and the new block of `8 n` bytes.
-/

namespace X86.Pilot.Cov

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData}

/-- **The fill loop** from any turn to `c40`. -/
theorem fillLoop (hp : Placed code k) (hpre : Pre m0)
    (hfe : Spec (Labels.label CovFill.feL) FromElemUsize.Pre FromElemUsize.Post) :
    ∀ c g st, (reg m0 .rdx).toNat - (g 19).toNat = c →
      At2H k m0 176 (allocO m0 176 120) CovFill.c21 (FillP m0) g st →
      Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) CovFill.c40 (CovFill.P40 m0) g' st') st
  | c, g, st, hc, hA => by
    refine X86.Eventually.bind (CovFill.fillTurn hp hpre hfe hA) fun st' h => ?_
    rcases h with ⟨g', hA', h19⟩ | h
    · have hN : g Reg64.rdx.idx = reg m0 .rdx := hA.fixed.regs .rdx
      have hlt := hA.p.1.1
      rw [hN] at hlt
      exact fillLoop hp hpre hfe ((reg m0 .rdx).toNat - (g' 19).toNat) g' st' rfl hA'
    · exact .done _ h
  termination_by c => c
  decreasing_by
    have hN : g Reg64.rdx.idx = reg m0 .rdx := hA.fixed.regs .rdx
    have hlt := hA.p.1.1
    rw [hN] at hlt
    omega

/-- **The entry to `c40`**, `n` positive. -/
theorem toC40 (hp : Placed code k) (hpre : Pre m0) (hn : nOf m0 ≠ 0)
    (hra : Spec (Labels.label CovEntry.raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hfe : Spec (Labels.label CovFill.feL) FromElemUsize.Pre FromElemUsize.Post) :
    Eventually stepX (fun st => ∃ g, At2H k m0 176 (allocO m0 176 120) CovFill.c40 (CovFill.P40 m0) g st)
      ⟨m0, Host.addrOf k⟩ :=
  X86.Eventually.bind (CovEntry.toC16 hp hpre hn hra) fun _ ⟨_, h16⟩ =>
    X86.Eventually.bind (CovEntry.toC21 hp h16) fun _ ⟨_, h21⟩ => fillLoop hp hpre hfe _ _ _ rfl h21

end

end

end X86.Pilot.Cov
