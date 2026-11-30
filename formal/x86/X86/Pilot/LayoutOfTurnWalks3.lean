module

public import X86.Pilot.LayoutOfTurnWalks2
public meta import X86.Code.F.Layout_layout_of_b7fbef7d
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the flush's two stores' walks

With the push side's store (146, `.L50`) as a cut: back from the push side's `from_iter` to `grow_one` or the store
(`u141`), back from `grow_one` to the store (`u145`), the store and the pulled side's `from_iter` (`u146`: region 1
the push side's slot `RBX + 24 RBP`, region 2 the flush at R12); back from it to `grow_one` or the pulled side's store
(`u169`), the store and the next flush's head or the swap (`u174`: region 1 the pulled side's slot).
-/

namespace X86.Pilot.LayoutOfTurnWalks

open X86.Sym X86.Code.F.Layout_layout_of_b7fbef7d

@[expose] public section

/-- The cuts with the push side's store. -/
def tc3 : List Nat :=
  [50, 55, 94, 101, 107, 141, 145, 169, 174, 185, 227, 242, 245, 262, 280, 289, 298, 302, 306, 146]

/-- The frame. -/
def VF : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4

def go18L : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecAhj20_EE8grow_oneCs7AEUeLLfiuW_10stable_pcs"

/-- The push side's store: region 1 the slot `RBX + 24 RBP`, region 2 the flush at R12. -/
def U146 : SState := (((init [960, 24, 456] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2)))
    (.lit 8))) 1 0).withAlias (.reg .r12) 2 0

/-- The pulled side's store: region 1 the slot `word 40 + 24 R12`. -/
def U174 : SState := ((init [960, 24] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 56 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2)))
    (.lit 8))) 1 0

sym_walk u141 := run code jumps tc3 141 VF
sym_walk u145 := run code jumps tc3 145 VF
sym_walk u146 := run code jumps tc3 146 U146
sym_walk u169 := run code jumps tc3 169 VF
sym_walk u174 := run code jumps tc3 174 U174

end

end X86.Pilot.LayoutOfTurnWalks
