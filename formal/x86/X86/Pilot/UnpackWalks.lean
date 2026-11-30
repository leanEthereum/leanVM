module

public import X86.Spec.Kit
public import X86.Spec.CallStep
public import X86.Sym.Div
public import X86.Code.F.Constraints_unpack_f164af3b
public meta import X86.Code.F.Constraints_unpack_f164af3b
public meta import X86.Sym

/-!
# `constraints::unpack`'s walks

The pushes and the alignment (`wE`, region 0 the pushes and the return address); the size's checks to
`posix_memalign`, or the empty vector's return (`wA`); after the call, to the loop's `DIV` (`wB`); a turn from past the
`DIV` with lane `j = v / width` known (`fT j`, decided for `j < 8` by `tOk`): the bounds check's trap, the next turn's
`DIV`, or the return. Regions: the aligned frame from 32 below the aligned RSP (0), the pushes and the return address
(1), `out` (2), then the state's header (3), or in a turn the state's element (3) and the output's (4).
-/

namespace X86.Pilot.UnpackWalks

open X86.Sym X86.Code.F.Constraints_unpack_f164af3b

@[expose] public section

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
sym_walk wE := run code jumps [10] 0 SE

/-- RSP after the alignment, from the pushes' region. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 192)

/-- The callee-saved registers in push order from the lowest. -/
def pushed : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    [Reg64.rdi, .rsi, .rdx, .rcx].all (fun q => wE.S0.reg q == some (.reg q)) &&
    (List.range 6).all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 == .reg (pushed.getD i .rax)) &&
    loadSym wE.S0.mem 0 48 8 == .load 0 48 8 && writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by
  decide +kernel

/-- The pops at the return, from region 1. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

def SA : SState :=
  (init [224, 56, 24, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.rdi, .ptr 2 0), (.rsi, .ptr 3 0)]).withAlign 0 5
sym_walk wA := run code jumps [64] 10 SA

/-- `rows * width` and its byte size. -/
def nS : Sym := .bin .mul .W64 (.reg .rcx) (.reg .rdx)
def bS : Sym := .bin .shl .W64 nS (.lit 7)

/-- The size's check: `n >> 57` nonzero or `n << 7` past `isize::MAX - 31`, its byte tested (a trap when set). -/
def ovf : Sym := .bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775776) (.ite (.and (.not (.cmp .ult .W64 bS
  (.lit 9223372036854775776))) (.not (.cmp .eq .W64 bS (.lit 9223372036854775776)))) (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.bin .shr .W64 nS (.lit 57)) (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 nS (.lit 57)) (.lit 0)))
  (.lit 1) (.lit 0)))
def cBig : SBool := .cmp .eq .W8 ovf (.lit 0)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 1 56) && popsOk wA.S0 1 pops && loadSym wA.S0.mem 2 0 8 == .lit 0 &&
    loadSym wA.S0.mem 2 8 8 == .lit 32 && loadSym wA.S0.mem 2 16 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 40, 64), (2, 0, 24)] && wA.S0.regions == [224, 56, 24, 24] &&
    wA.S2.reg .rdi == some (.ptr 0 64) && wA.S2.reg .rsi == some (.lit 32) && wA.S2.reg .rdx == some bS &&
    wA.S2.reg .rsp == some (.ptr 0 24) && wA.S2.reg .rbx == some (.ptr 2 0) && wA.S2.reg .rbp == some (.ptr 1 40) &&
    wA.S2.reg .r12 == some (.reg .rcx) && wA.S2.reg .r13 == some nS && wA.S2.reg .r14 == some (.reg .rdx) &&
    wA.S2.reg .r15 == some (.ptr 3 0) && writesWithin wA.S2 [(0, 24, 32), (0, 64, 72)] &&
    wA.S2.regions == [224, 56, 24, 24]) = true := by decide +kernel

def SB : SState :=
  (init [224, 56, 24, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.rbx, .ptr 2 0), (.r15, .ptr 3 0)]).withAlign 0 5
sym_walk wB := run code jumps [64] 35 SB

/-- The vector register zero. -/
def zeroV : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)

/-- The facts at the loop's head past the `DIV`, common to its entry and its turns. -/
def headOk (S : SState) : Bool :=
  S.reg .r9 == some (.lit 0) && S.reg .rsp == some (.ptr 0 32) && S.reg .rbp == some (.ptr 1 40) &&
    S.reg .rbx == some (.ptr 2 0) && S.reg .r13 == some (.reg .r13) && S.reg .r14 == some (.reg .r14) &&
    S.vreg .mm0 == some zeroV

/-- `wB`'s `DIV` leaf, past the `DIV`. -/
def bDiv (S : SState) : Bool :=
  headOk S && S.reg .rax == some (.bin .udiv .W64 (.lit 0) (.reg .r14)) && S.reg .rcx == some (.lit 0) &&
    S.reg .r11 == some (.lit 0) &&
    S.reg .r10 == some (.ite (.cmp .eq .W64 (.lit 1) (.reg .r14)) (.lit 0) (.lit 1)) &&
    S.reg .rsi == some (.bin .add .W64 (.lit 16) (.load 0 64 8)) && S.reg .rdi == some (.load 3 8 8) &&
    S.reg .r8 == some (.load 3 16 8) && loadSym S.mem 0 40 8 == .reg .r13 && loadSym S.mem 0 48 8 == .load 0 64 8 &&
    writesWithin S [(0, 40, 64)] && S.regions == [224, 56, 24, 24]

theorem wB_ok : (wB.S2.reg .rsp == some (.ptr 1 56) && popsOk wB.S2 1 pops &&
    wB.S3.reg .rdx == some (.lit 0) && wB.S3.reg .r14 == some (.reg .r14) &&
    (match divState .W64 .r14 wB.S3 with | some S => bDiv S | none => false)) = true := by decide +kernel

/-- A turn's start past the `DIV`, lane `j`: the state's element at `rdi + (r11 << 7)` (region 3), the output's from
16 below RSI (region 4). -/
def srcA : Sym := .bin .add .W64 (.reg .rdi) (.bin .shl .W64 (.reg .r11) (.lit 7))
def ST (j : Nat) : SState :=
  (((((init [224, 56, 24, 128, 128] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.rbx, .ptr 2 0), (.rsi, .ptr 4 16),
    (.rax, .lit j), (.r9, .lit 0)]).withAlign 0 5).withAlign 3 5).withAlign 4 5).withAlias srcA 3 0).setVReg .mm0
    (some zeroV)
def fT (j : Nat) : Option (List Leaf) := run code jumps [64] 65 (ST j)

/-- The bounds check's trap; another turn; `v + 1`; the next `r10`. -/
def cTrap : SBool := .not (.cmp .ult .W64 (.reg .r11) (.reg .r8))
def cNext : SBool := .not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.reg .rcx) (.lit 1)))
def v1S : Sym := .bin .add .W64 (.reg .rcx) (.lit 1)
def r10S : Sym :=
  .ite (.cmp .eq .W64 (.bin .add .W64 (.reg .r10) (.lit 1)) (.reg .r14)) (.lit 0) (.bin .add .W64 (.reg .r10) (.lit 1))

/-- The output element: lane `j` of the state's element in lane 0, zero elsewhere. -/
def elemOk (S : SState) (j : Nat) : Bool :=
  (List.range 16).all fun h => loadSym S.mem 4 (8 * h) 8 == if h < 2 then .load 3 (16 * j + 8 * h) 8 else .lit 0

/-- The next turn's head, past its `DIV`. -/
def tDiv (j : Nat) (S : SState) : Bool :=
  headOk S && S.reg .rax == some (.bin .udiv .W64 v1S (.reg .r14)) && S.reg .rcx == some v1S &&
    S.reg .r11 == some (.reg .r10) && S.reg .r10 == some r10S && S.reg .rsi == some (.ptr 4 144) &&
    S.reg .rdi == some (.reg .rdi) && S.reg .r8 == some (.reg .r8) && elemOk S j &&
    loadSym S.mem 0 40 8 == .load 0 40 8 && loadSym S.mem 0 48 8 == .load 0 48 8 &&
    writesWithin S [(0, 56, 192), (2, 0, 24), (4, 0, 128)] &&
    S.regions == [224, 56, 24, 128, 128]

/-- The return after the last turn. -/
def tRet (j : Nat) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 1 56) && popsOk S 1 pops && loadSym S.mem 2 0 8 == .load 0 40 8 &&
    loadSym S.mem 2 8 8 == .load 0 48 8 && loadSym S.mem 2 16 8 == v1S && elemOk S j &&
    writesWithin S [(0, 56, 192), (2, 0, 24), (4, 0, 128)] && S.regions == [224, 56, 24, 128, 128]

def tOk (j : Nat) : Bool :=
  match fT j with
  | some [l0, l1, l2] => l0.stop == .stuck 25 && l0.conds.head? == some (cTrap, true) && l1.stop == .at 64 &&
      l1.conds.head? == some (cNext, true) && l1.S.reg .rdx == some (.lit 0) && l1.S.reg .r14 == some (.reg .r14) &&
      (match divState .W64 .r14 l1.S with | some S => tDiv j S | none => false) &&
      l2.stop == .ret (.load 1 48 8) && l2.conds.head? == some (cNext, false) && tRet j l2.S
  | _ => false

theorem tOk_all : ∀ j < 8, tOk j = true := by decide +kernel

theorem fT_some {j : Nat} (hj : j < 8) : ∃ l0 l1 l2 S, fT j = some [l0, l1, l2] ∧ l0.stop = .stuck 25 ∧
    l0.conds.head? = some (cTrap, true) ∧ l1.stop = .at 64 ∧ l1.conds.head? = some (cNext, true) ∧
    l1.S.reg .rdx = some (.lit 0) ∧ l1.S.reg .r14 = some (.reg .r14) ∧ divState .W64 .r14 l1.S = some S ∧
    tDiv j S = true ∧ l2.stop = .ret (.load 1 48 8) ∧
    l2.conds.head? = some (cNext, false) ∧ tRet j l2.S = true := by
  have h := tOk_all j hj
  unfold tOk at h
  split at h
  next l0 l1 l2 hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hx⟩, hy⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    revert h5
    split
    next S hS => exact fun h5 => ⟨l0, l1, l2, S, hf, h1, h2, h3, h4, hx, hy, hS, h5, h6, h7, h8⟩
    next => exact fun h5 => absurd h5 (by decide)
  next => exact absurd h (by decide)

end

end X86.Pilot.UnpackWalks
