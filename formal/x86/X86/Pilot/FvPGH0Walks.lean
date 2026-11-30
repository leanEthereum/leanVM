module

public import X86.Spec.Kit
public import X86.Pilot.FvPGFill
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym
public meta import X86.Pilot.FvPTail

/-!
# `leanvm_fv_prove`: the walk of the hints' vector's setup

`w157` (RSP at 16): the hints' vector `(0, 8, 0)` at 6384; with no hint record (the `u32` at 104 zero) to 512, else
8 to 24, RBX and R12 zero, R15 the reader at 10608, to 169.
-/

namespace X86.Pilot.FvPGH0Walks

open X86.Sym X86.Code.F.Leanvm_fv_prove

@[expose] public section

sym_walk w157 := run code jumps [169, 512] 157 FvPOwn.S0

/-- The vector's facts at both leaves. -/
def h0Ok (S : SState) : Bool :=
  S.reg .rsp == some (Sym.ptr 0 16) && S.regions == [19680] &&
    writesWithin S [(0, 24 + 16, 24 + 16 + 8), (0, 6384 + 16, 6384 + 16 + 24)] &&
    loadSym S.mem 0 6400 8 == .lit 0 && loadSym S.mem 0 6408 8 == .lit 8 && loadSym S.mem 0 6416 8 == .lit 0

theorem f157a : h0Ok w157.S0 = true := by decide +kernel
theorem f157b : h0Ok w157.S1 = true := by decide +kernel
theorem f157 : (w157.S1.reg .rbx == some (Sym.lit 0) &&
    w157.S1.reg .r12 == some (Sym.lit 0) && w157.S1.reg .r15 == some (Sym.ptr 0 10624) &&
    loadSym w157.S1.mem 0 40 8 == .lit 8) = true := by decide +kernel

theorem h0_facts {S : SState} (h : h0Ok S = true) : S.reg .rsp = some (Sym.ptr 0 16) ∧ S.regions = [19680] ∧
    writesWithin S [(0, 24 + 16, 24 + 16 + 8), (0, 6384 + 16, 6384 + 16 + 24)] = true ∧
    loadSym S.mem 0 6400 8 = .lit 0 ∧ loadSym S.mem 0 6408 8 = .lit 8 ∧ loadSym S.mem 0 6416 8 = .lit 0 := by
  simp only [h0Ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

end

end X86.Pilot.FvPGH0Walks
