module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_fc11af1c
public meta import X86.Code.F.New_call_fc11af1c
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# The walks of `New_call_32` (`Folded::transpose`'s pool task)

Region 0 is the stack, 328 bytes up to the return address's end, RSP at 120 after the prologue: the closure's first
word at 0, the eight scratch elements at `8 + 16 j`, the copy at 136, the pushes from 272. The entry `wA`; the row's
head `wB` to the `DIV` and `wC` after it; the element turn `wI j` (zero, the bounds trap, or past both tests) and
`wJ j` (the element owned), one walk per `j < 8` with R12 the literal `16 j`; the copy `wE`.
-/

namespace X86.Pilot.NC32Walks

open X86 X86.Sym X86.Code.F.New_call_fc11af1c

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The entry: the stack (0), the closure (1). -/
def SA : SState := (init [328, 48] [(.rsp, .ptr 0 320)]).withAlias (.reg .rdi) 1 0
/-- The row's head: the stack (0), `stride`'s cell (1), `len`'s cell (2). -/
def SB : SState := ((init [328, 8, 8] [(.rsp, .ptr 0 120)]).withAlias (.load 0 0 8) 1 0).withAlias (.reg .r10) 2 0
/-- Past the `DIV`. -/
def SC : SState := (divState .W64 .r14 (leafState (run code jumps [25] 18 SB) 1 SB)).getD SB
/-- Element `j`'s turn: the stack (0), `n_lanes`' cell (1). -/
def SI (j : Nat) : SState := (init [328, 8] [(.rsp, .ptr 0 120), (.r12, .lit (16 * j))]).withAlias (.reg .rdi) 1 0
/-- The source element's address. -/
def srcS : Sym := .bin .add .W64 (.reg .r11) (.bin .shl .W64 (.reg .rbp) (.lit 4))
/-- Element `j` owned: the stack (0), the source element (1). -/
def SJ (j : Nat) : SState := (init [328, 16] [(.rsp, .ptr 0 120), (.r12, .lit (16 * j))]).withAlias srcS 1 0
/-- The output row's address. -/
def outS : Sym := .bin .add .W64 (.reg .r8) (.bin .shl .W64 (.reg .rsi) (.lit 7))
/-- The copy: the stack (0), the output row (1). -/
def SE : SState := (init [328, 128] [(.rsp, .ptr 0 120)]).withAlias outS 1 0

sym_walk wA := run code jumps [18] 0 SA
sym_walk wB := run code jumps [25] 18 SB
sym_walk wC := run code jumps [30] 26 SC
/-- Element `j`'s turn. -/
def wI (j : Nat) : Option (List Leaf) := run code jumps [30, 38, 52] 30 (SI j)
/-- Element `j` owned. -/
def wJ (j : Nat) : Option (List Leaf) := run code jumps [30, 38, 52] 38 (SJ j)
sym_walk wE := run code jumps [18] 52 SE

theorem wA_ok : (csOk wA.S0 && wA.S0.reg .rsp == some (.ptr 0 328) && writesWithin wA.S0 [(0, 272, 320)] &&
    wA.S0.regions == [328, 48] &&
    keeps wA.S1 [.rdx, .rsi] && wA.S1.reg .rbx == some (.load 1 24 8) && wA.S1.reg .rcx == some (.reg .rdx) &&
    wA.S1.reg .rdi == some (.load 1 32 8) && wA.S1.reg .rsp == some (.ptr 0 120) &&
    wA.S1.reg .r8 == some (.load 1 40 8) && wA.S1.reg .r10 == some (.load 1 8 8) &&
    wA.S1.reg .r11 == some (.load 1 16 8) && loadSym wA.S1.mem 0 0 8 == .load 1 0 8 &&
    loadSym wA.S1.mem 0 272 8 == .reg .rbx && loadSym wA.S1.mem 0 280 8 == .reg .r12 &&
    loadSym wA.S1.mem 0 288 8 == .reg .r13 && loadSym wA.S1.mem 0 296 8 == .reg .r14 &&
    loadSym wA.S1.mem 0 304 8 == .reg .r15 && loadSym wA.S1.mem 0 312 8 == .reg .rbp &&
    loadSym wA.S1.mem 0 320 8 == .load 0 320 8 && writesWithin wA.S1 [(0, 0, 8), (0, 272, 320)] &&
    wA.S1.regions == [328, 48]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S1 [.rbx, .rcx, .rsi, .rdi, .r8, .r10, .r11] &&
    wB.S1.reg .rax == some (.bin .mul .W64 (.reg .rsi) (.lit 8)) && wB.S1.getR (.low .rdx .W64) == some (.lit 0) &&
    wB.S1.reg .rsp == some (.ptr 0 120) && wB.S1.reg .r14 == some (.load 1 0 8) && wB.S1.mem == []) = true := by
  decide +kernel

theorem wB_d : (divState .W64 .r14 wB.S1).isSome = true := by decide +kernel
theorem lB1 : leafState (run code jumps [25] 18 SB) 1 SB = wB.S1 := by rw [wB]; rfl

/-- `8 i` from RSI. -/
def x8S : Sym := .bin .mul .W64 (.reg .rsi) (.lit 8)

theorem wC_ok : (keeps wC.S0 [.rbx, .rcx, .rsi, .rdi, .r8, .r10, .r11] &&
    wC.S0.reg .rax == some (.bin .udiv .W64 x8S (.load 1 0 8)) &&
    wC.S0.reg .rdx == some (.bin .umod .W64 x8S (.load 1 0 8)) && wC.S0.reg .rsp == some (.ptr 0 120) &&
    wC.S0.reg .r12 == some (.lit 0) && wC.S0.reg .r13 == some (.lit 0) &&
    wC.S0.reg .r14 == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && wC.S0.reg .r15 == some (.load 2 0 8) &&
    wC.S0.mem == []) = true := by
  decide +kernel

/-- `r + j` against `len`: not below. -/
def cH : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (.reg .rdx) (.reg .r13)) (.reg .r15))
/-- The source index `(r + j) n_lanes + q`. -/
def idxS : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.reg .r13)) (.load 1 0 8))
/-- The source index against the source's length: not below. -/
def cB : SBool := .not (.cmp .ult .W64 idxS (.reg .rbx))

/-- Where element `j`'s turn goes next. -/
def nx (j : Nat) : Nat := if j = 7 then 52 else 30

/-- The registers an element's turn keeps. -/
def kI : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11, .r14, .r15]

/-- A zero element: both words zero, the next turn. -/
def iLeaf0 (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at (nx j) && lf.conds == [(cH, true)] && lf.S.regions == [328, 8] &&
    lf.S.reg .rsp == some (.ptr 0 120) && lf.S.reg .r12 == some (.lit (16 * j + 16)) &&
    lf.S.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && keeps lf.S kI &&
    loadSym lf.S.mem 0 (8 + 16 * j) 8 == .lit 0 && loadSym lf.S.mem 0 (16 + 16 * j) 8 == .lit 0 &&
    writesWithin lf.S [(0, 8 + 16 * j, 24 + 16 * j)] && writesWithin lf.S [(0, 8, 136)]

/-- The bounds trap. -/
def iLeaf1 (lf : Leaf) : Bool := lf.stop == .stuck 79 && lf.conds == [(cB, true), (cH, false)]

/-- Past both tests, the index in RBP. -/
def iLeaf2 (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 38 && lf.conds == [(cB, false), (cH, false)] && lf.S.regions == [328, 8] &&
    lf.S.reg .rsp == some (.ptr 0 120) && lf.S.reg .r12 == some (.lit (16 * j)) && lf.S.reg .rbp == some idxS &&
    keeps lf.S (.r13 :: kI) && lf.S.mem == []

def wIOk (j : Nat) : Bool :=
  match wI j with
  | some [a, b, c] => iLeaf0 j a && iLeaf1 b && iLeaf2 j c
  | _ => false

theorem wI_ok : ∀ j < 8, wIOk j = true := by decide +kernel

theorem wI_some {j : Nat} (hj : j < 8) :
    ∃ a b c, wI j = some [a, b, c] ∧ iLeaf0 j a = true ∧ iLeaf1 b = true ∧ iLeaf2 j c = true := by
  have h := wI_ok j hj
  unfold wIOk at h
  split at h
  next a b c he =>
    simp only [Bool.and_eq_true] at h
    exact ⟨a, b, c, he, h.1.1, h.1.2, h.2⟩
  next => exact absurd h Bool.false_ne_true

/-- The owned element into slot `j`, the next turn. -/
def jLeaf (j : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at (nx j) && lf.conds == [] && lf.S.regions == [328, 16] && lf.S.reg .rsp == some (.ptr 0 120) &&
    lf.S.reg .r12 == some (.lit (16 * j + 16)) && lf.S.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    keeps lf.S kI && loadSym lf.S.mem 0 (8 + 16 * j) 8 == .load 1 0 8 &&
    loadSym lf.S.mem 0 (16 + 16 * j) 8 == .load 1 8 8 && writesWithin lf.S [(0, 8 + 16 * j, 24 + 16 * j)] &&
    writesWithin lf.S [(0, 8, 136)]

def wJOk (j : Nat) : Bool :=
  match wJ j with
  | some [a] => jLeaf j a
  | _ => false

theorem wJ_ok : ∀ j < 8, wJOk j = true := by decide +kernel

theorem wJ_some {j : Nat} (hj : j < 8) : ∃ a, wJ j = some [a] ∧ jLeaf j a = true := by
  have h := wJ_ok j hj
  unfold wJOk at h
  split at h
  next a he => exact ⟨a, he, h⟩
  next => exact absurd h Bool.false_ne_true

/-- The copy's words: word `u` of the row from the scratch. -/
def rowOk (S : SState) : Bool :=
  (List.range 16).all fun u => loadSym S.mem 1 (8 * u) 8 == .load 0 (8 + 8 * u) 8

/-- The pushes' slots. -/
def pops : List (Reg64 × Nat) := [(.rbx, 272), (.r12, 280), (.r13, 288), (.r14, 296), (.r15, 304), (.rbp, 312)]

theorem wE_ok : (keeps wE.S0 [.rcx, .rdi, .r8, .r10, .r11, .r14] && wE.S0.reg .rsi == some (.reg .r14) &&
    wE.S0.reg .rbx == some (.reg .rbx) && wE.S0.reg .rsp == some (.ptr 0 120) && rowOk wE.S0 &&
    writesWithin wE.S0 [(0, 136, 264), (1, 0, 128)] && wE.S0.regions == [328, 128] &&
    wE.S1.reg .rsp == some (.ptr 0 328) && popsOk wE.S1 0 pops && rowOk wE.S1 &&
    writesWithin wE.S1 [(0, 136, 264), (1, 0, 128)] && wE.S1.regions == [328, 128]) = true := by
  decide +kernel

end

end X86.Pilot.NC32Walks
