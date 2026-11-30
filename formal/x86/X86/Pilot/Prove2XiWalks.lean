module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: the grind's arguments, `xi_form_base` returned 2

Walk `w519x`: `Prove2WalksE.w519` from a state with RAX the literal 2 (`XiFormBase.Post`), so that the grind's bits
(`grinding_bits(n_xi_powers() - 1)`, computed with `lzcnt`) fold to 0 and `n_xi_powers()` in R15 to 5.
-/

namespace X86.Pilot.Prove2XiWalks

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w519x` from directive 519, `leaq 3(%rax), %r15`, RAX 2. -/
def S519x : SState := (init [2464] [(.rax, .lit 2), (.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w519x := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 519 S519x

theorem w519x_ok : (keeps w519x.S0 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w519x.S0.reg .rbx == some
    (.ptr 0 1552) && w519x.S0.reg .rsi == some (.lit 0) && w519x.S0.reg .rdi == some (.ptr 0 1552) &&
    w519x.S0.reg .rsp == some (.ptr 0 8) && w519x.S0.reg .r15 == some (.lit 5) && loadSym w519x.S0.mem 0 8 8 ==
    .retAddr && writesWithin w519x.S0 [(0, 8, 16), (0, 104, 112)] && w519x.S0.regions == [2464]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2XiWalks
