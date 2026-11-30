module

public import X86.Pilot.LayoutOfTurnWalks2
public meta import X86.Code.F.Layout_layout_of
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the flush's two stores' walks

With the push side's store (146, `.L50`) as a cut: back from the push side's `from_iter` to `grow_one` or the store
(`u141`), back from `grow_one` to the store (`u145`), the store and the pulled side's `from_iter` (`u146`: region 1
the push side's slot `RBX + 24 RBP`, region 2 the flush at R12); back from it to `grow_one` or the pulled side's store
(`u169`), the store and the next flush's head or the swap (`u174`: region 1 the pulled side's slot).
-/

namespace X86.Pilot.LayoutOfTurnWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

/-- The cuts with the push side's store. -/
def tc3 : List Nat :=
  [50, 55, 94, 101, 107, 141, 145, 169, 174, 185, 227, 242, 245, 262, 280, 289, 298, 302, 306, 146]

/-- The frame. -/
def VF : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4

def go18L : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecAhj20_EE8grow_oneCs0YqWd25m9hN_10stable_pcs"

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

theorem u141_ok : (kps u141.S0 [.rbx, .rbp, .r12, .r14, .r15] && u141.S0.reg .rsp == some (.ptr 0 16) &&
    u141.S0.reg .r13 == some (.ptr 0 176) && writesWithin u141.S0 [] && u141.S0.regions == [960] &&
    kps u141.S1 [.rbx, .rbp, .r12, .r14, .r15] && u141.S1.reg .rdi == some (.ptr 0 120) &&
    u141.S1.reg .rsp == some (.ptr 0 8) && u141.S1.reg .r13 == some (.ptr 0 176) &&
    loadSym u141.S1.mem 0 8 8 == .retAddr && writesWithin u141.S1 [(0, 8, 16)] && u141.S1.regions == [960]) =
    true := by
  decide +kernel

theorem u145_ok : (kps u145.S0 [.rbp, .r12, .r14, .r15] && u145.S0.reg .rbx == some (.load 0 128 8) &&
    u145.S0.reg .rsp == some (.ptr 0 16) && u145.S0.reg .r13 == some (.ptr 0 176) && writesWithin u145.S0 [] &&
    u145.S0.regions == [960]) = true := by
  decide +kernel

theorem u146_ok : (kps u146.S1 [.rbx, .r12, .r14, .r15] &&
    u146.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && u146.S1.reg .rdi == some (.ptr 0 96) &&
    u146.S1.reg .rsi == some (.ptr 0 160) && u146.S1.reg .rsp == some (.ptr 0 8) &&
    u146.S1.reg .r13 == some (.ptr 0 176) && loadSym u146.S1.mem 0 8 8 == .retAddr &&
    loadSym u146.S1.mem 0 176 8 == .ptr 0 152 && loadSym u146.S1.mem 0 160 8 == .ptr 0 520 &&
    loadSym u146.S1.mem 0 168 8 == .bin .add .W64 (.lit 504) (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64
      (.bin .add .W64 (.load 2 448 8) (.bin .mul .W64 (.load 2 448 8) (.lit 2))) (.lit 8))) &&
    loadSym u146.S1.mem 0 136 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym u146.S1.mem 1 0 8 == .load 0 96 8 && loadSym u146.S1.mem 1 8 8 == .load 0 104 8 &&
    loadSym u146.S1.mem 1 16 8 == .load 0 112 8 &&
    writesWithin u146.S1 [(0, 8, 16), (0, 136, 144), (0, 160, 184), (1, 0, 24)] &&
    u146.S1.regions == [960, 24, 456]) = true := by
  decide +kernel

theorem u169_ok : (kps u169.S0 [.rbx, .rbp, .r14, .r15] && u169.S0.reg .r12 == some (.load 0 64 8) &&
    u169.S0.reg .rsp == some (.ptr 0 16) && u169.S0.reg .r13 == some (.ptr 0 176) && writesWithin u169.S0 [] &&
    u169.S0.regions == [960] && kps u169.S1 [.rbx, .rbp, .r14, .r15] && u169.S1.reg .r12 == some (.load 0 64 8) &&
    u169.S1.reg .rdi == some (.ptr 0 48) && u169.S1.reg .rsp == some (.ptr 0 8) &&
    u169.S1.reg .r13 == some (.ptr 0 176) && loadSym u169.S1.mem 0 8 8 == .retAddr &&
    writesWithin u169.S1 [(0, 8, 16)] && u169.S1.regions == [960]) = true := by
  decide +kernel

theorem u174_ok : (kps u174.S0 [.rbx, .rbp, .r14, .r15] &&
    u174.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && u174.S0.reg .rsp == some (.ptr 0 16) &&
    u174.S0.reg .r13 == some (.ptr 0 176) && loadSym u174.S0.mem 0 64 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym u174.S0.mem 1 0 8 == .load 0 96 8 && loadSym u174.S0.mem 1 8 8 == .load 0 104 8 &&
    loadSym u174.S0.mem 1 16 8 == .load 0 112 8 && writesWithin u174.S0 [(0, 64, 72), (1, 0, 24)] &&
    u174.S0.regions == [960, 24]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutOfTurnWalks
