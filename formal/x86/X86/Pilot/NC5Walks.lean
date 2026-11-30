module

public import X86.Spec.Kit
public import X86.Code.F.New_call_a0181791
public meta import X86.Code.F.New_call_a0181791
public meta import X86.Sym

/-!
# `keccak_gkr::open::slices`' pool task: the walks

The task of `slices` (`crates/stable_prover/keccak_gkr/src/open.rs`, through `parallel::chunks_mut`) over its slots
`s..e`. Region 0 is the stack, 1256 bytes from 8 below the frame's RSP to the return address's end: frame word `o`
(`o(%rsp)`) at offset `8 + o`. The loops: slots (head 37, latch 30), fold chunks (head 83), instances (head 96, latch
90), the 64 gathered words (head 111, read 102: one walk per word, `wA`, `wB`), the 64 rows of the fold (head 143,
one walk per row, `wR`, its table lookups indexed by the row's bytes, bounded).
-/

namespace X86.Pilot.NC5Walks

open X86.Sym X86.Code.F.New_call_a0181791

@[expose] public section

def t64L : Label := "_RNvNtCs115nMNGgPDe_17stable_keccak_gkr7witness11transpose64"

/-- The registers a state leaves as they were. -/
def kept (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-! ## States -/

/-- The entry: the stack, the closure (RDI), `n`'s cell (closure word 16). -/
def SE : SState := ((init [1256, 56, 8] [(.rsp, .ptr 0 1248)]).withAlias (.reg .rdi) 1 0).withAlias (.load 1 16 8) 2 0
/-- A slot's head: the stack, the folds' `Vec` (frame word 8). -/
def S37 : SState := (init [1256, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 16 8) 1 0
/-- The stack alone. -/
def SF : SState := init [1256] [(.rsp, .ptr 0 8)]
/-- Back from the first `memcpy` and from `transpose64`: R14 the transpose's buffer. -/
def SM : SState := init [1256] [(.rsp, .ptr 0 8), (.r14, .ptr 0 688)]
/-- Back from the second `memcpy`: R12 the rows, the fold (frame word 104). -/
def S130 : SState := (init [1256, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 0 160)]).withAlias (.load 0 112 8) 1 0
/-- A gathered word's head and its read (the word at RCX). -/
def SA (t : Nat) : SState := init [1256] [(.rsp, .ptr 0 8), (.rdx, .lit t)]
def SB (t : Nat) : SState := (init [1256, 8] [(.rsp, .ptr 0 8), (.rdx, .lit t)]).withAlias (.reg .rcx) 1 0

/-- Byte `k` of row `r` times 16, a table index. -/
def ixS (r k : Nat) : Sym :=
  .bin .shl .W32 (.un (.zext .W8) .W32 (.un (.bytes k 1) .W64 (.load 0 (160 + 8 * r) 8))) (.lit 4)
/-- Row `r`'s head: the instance's output (RBP), the fold's eight tables (RCX), each index bounded. -/
def SR (r : Nat) : SState := init [1256, 1024, 32768] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0), (.rcx, .ptr 2 0),
  (.rax, .lit 8), (.rsi, .lit (16 * r)), (.rdx, .lit r)] [] ((List.range 8).map fun k => (ixS r k, 4081))

/-! ## Walks -/

sym_walk wE := run code jumps [37, 175] 0 SE
sym_walk wX := run code jumps [] 175 SF
sym_walk w30 := run code jumps [37, 175] 30 SF
sym_walk w37 := run code jumps [30, 83] 37 S37
sym_walk w83 := run code jumps [96] 83 SF
sym_walk w96 := run code jumps [111] 96 SF
sym_walk w90 := run code jumps [96, 83, 30] 90 SF
sym_walk w123 := run code jumps [] 123 SM
sym_walk w125 := run code jumps [] 125 SM
sym_walk w130 := run code jumps [143, 168] 130 S130

def wA (t : Nat) : Option (List Leaf) := run code jumps [102, 111] 111 (SA t)
def wB (t : Nat) : Option (List Leaf) := run code jumps [111] 102 (SB t)
def wR (r : Nat) : Option (List Leaf) := run code jumps [143, 90] 143 (SR r)

/-! ## Checks -/

theorem wE_ok : (csOk wE.S0 && kept wE.S0 [.rsi, .rdx] &&
    wE.S0.reg .rsp == some (.ptr 0 8) && loadSym wE.S0.mem 0 64 8 == .reg .rdx &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (1200 + 8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 64, 72), (0, 1200, 1248)] && wE.S0.regions == [1256, 56, 8] &&
    kept wE.S1 [.rsi, .rdx] &&
    wE.S1.reg .rbx == some (.load 2 0 8) && wE.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym wE.S1.mem 0 8 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 0 8) (.reg .rsi))
      (.lit 3)) && loadSym wE.S1.mem 0 16 8 == .load 1 24 8 && loadSym wE.S1.mem 0 40 8 == .load 1 8 8 &&
    loadSym wE.S1.mem 0 48 8 == .load 1 48 8 && loadSym wE.S1.mem 0 32 8 == .load 1 32 8 &&
    loadSym wE.S1.mem 0 56 8 == .load 1 40 8 && loadSym wE.S1.mem 0 64 8 == .reg .rdx &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S1.mem 0 (1200 + 8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S1 [(0, 8, 24), (0, 32, 72), (0, 1200, 1248)] && wE.S1.regions == [1256, 56, 8]) = true := by
  decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 1256) &&
    [0, 1, 2, 3, 4, 5].all (fun i => wX.S0.reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) ==
      some (.load 0 (1200 + 8 * i) 8)) && wX.S0.mem == [] && wX.S0.regions == [1256]) = true := by decide +kernel

/-- The slot latch: the next slot's words, its index; the exit or the next head. -/
def nS : Sym := .bin .add .W64 (.load 0 72 8) (.lit 1)
def wpS : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .rbx) (.lit 8)) (.load 0 8 8)
theorem w30_ok : (w30.S0.reg .rsi == some nS && w30.S0.reg .rsp == some (.ptr 0 8) && kept w30.S0 [.rbx] &&
    loadSym w30.S0.mem 0 8 8 == wpS && writesWithin w30.S0 [(0, 8, 16)] && w30.S0.regions == [1256]) = true := by
  decide +kernel

/-- A slot's head to its first fold chunk: the output's range, the folds' range. -/
def oS : Sym := .bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (.bin .mul .W64 (.reg .rsi) (.load 0 56 8)) (.lit 4))
def fE : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.load 1 16 8) (.bin .mul .W64
  (.load 1 16 8) (.lit 2))) (.lit 8))
theorem w37_4 : (kept w37.S4 [.rbx, .rsi] && w37.S4.reg .rsp == some (.ptr 0 8) &&
    w37.S4.reg .r13 == some (.lit 0) && w37.S4.reg .r14 == some (.load 1 8 8) &&
    w37.S4.reg .r15 == some (.load 0 8 8) && loadSym w37.S4.mem 0 88 8 == oS && loadSym w37.S4.mem 0 80 8 == fE &&
    loadSym w37.S4.mem 0 72 8 == .reg .rsi && writesWithin w37.S4 [(0, 24, 32), (0, 72, 96)] &&
    w37.S4.regions == [1256, 24]) = true := by decide +kernel
/-- The output chunk's bytes, `min(chunk, len - slot * chunk) * 16` rounded down to 1024, and the output's end. -/
def szS : Sym := .bin .sub .W64 (.load 0 48 8) (.bin .mul .W64 (.reg .rsi) (.load 0 56 8))
def obS : Sym := .bin .and .W64 (.bin .shl .W64 (.ite (.cmp .ult .W64 (.load 0 56 8) szS) (.load 0 56 8) szS) (.lit 4))
  (.lit 18446744073709550592)
theorem w37_24 : (loadSym w37.S4.mem 0 24 8 == .bin .add .W64 oS obS) = true := by decide +kernel
theorem w37_2 : (kept w37.S2 [.rbx, .rsi] && w37.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w37.S2.mem 0 72 8 == .reg .rsi && writesWithin w37.S2 [(0, 72, 80)] &&
    w37.S2.regions == [1256, 24]) = true := by decide +kernel
theorem w37_3 : (kept w37.S3 [.rbx, .rsi] && w37.S3.reg .rsp == some (.ptr 0 8) &&
    loadSym w37.S3.mem 0 72 8 == .reg .rsi && writesWithin w37.S3 [(0, 24, 32), (0, 72, 80)] &&
    w37.S3.regions == [1256, 24]) = true := by decide +kernel

theorem w83_ok : (kept w83.S0 [.rbx, .r13, .r14, .r15] &&
    w83.S0.reg .rbp == some (.load 0 88 8) && w83.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w83.S0.mem 0 112 8 == .reg .r14 && loadSym w83.S0.mem 0 96 8 == .reg .r15 &&
    loadSym w83.S0.mem 0 104 8 == .reg .r13 && writesWithin w83.S0 [(0, 96, 120)] &&
    w83.S0.regions == [1256]) = true := by decide +kernel

theorem w96_ok : (kept w96.S0 [.rbx, .rbp, .r13, .r14, .r15] &&
    w96.S0.reg .rax == some (.reg .r13) && w96.S0.reg .rcx == some (.reg .r15) && w96.S0.reg .rdx == some (.lit 0) &&
    w96.S0.reg .rsp == some (.ptr 0 8) && w96.S0.mem == [] && w96.S0.regions == [1256]) = true := by decide +kernel

/-- The instance latch: past the output's end the next fold chunk (or the slot's latch past the last), else the next
instance. -/
theorem w90_ok : (kept w90.S0 [.rbx] && w90.S0.reg .rsp == some (.ptr 0 8) &&
    w90.S0.reg .r13 == some (.bin .add .W64 (.lit 1024) (.load 0 104 8)) &&
    w90.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    w90.S0.reg .r15 == some (.bin .add .W64 (.lit 8192) (.load 0 96 8)) && w90.S0.mem == [] &&
    w90.S0.regions == [1256] && kept w90.S1 [.rbx, .r14] && w90.S1.reg .rsp == some (.ptr 0 8) &&
    w90.S1.reg .rbp == some (.bin .add .W64 (.lit 1024) (.reg .rbp)) &&
    w90.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w90.S1.reg .r15 == some (.bin .add .W64 (.lit 8) (.reg .r15)) && w90.S1.mem == [] &&
    w90.S1.regions == [1256]) = true := by decide +kernel

theorem w123_ok : (kept w123.S0 [.rbx, .rbp, .r12, .r13, .r15] &&
    w123.S0.reg .rdi == some (.ptr 0 688) && w123.S0.reg .rsp == some (.ptr 0 0) &&
    w123.S0.reg .r14 == some (.ptr 0 688) && loadSym w123.S0.mem 0 0 8 == .retAddr &&
    writesWithin w123.S0 [(0, 0, 8)] && w123.S0.regions == [1256]) = true := by decide +kernel

theorem w125_ok : (kept w125.S0 [.rbx, .rbp, .r13, .r15] &&
    w125.S0.reg .rdx == some (.lit 512) && w125.S0.reg .rsi == some (.ptr 0 688) &&
    w125.S0.reg .rdi == some (.ptr 0 160) && w125.S0.reg .rsp == some (.ptr 0 0) &&
    w125.S0.reg .r12 == some (.ptr 0 160) && loadSym w125.S0.mem 0 0 8 == .retAddr &&
    writesWithin w125.S0 [(0, 0, 8)] && w125.S0.regions == [1256]) = true := by decide +kernel

/-- The fold's table count, the lookups per row: at least eight takes the row loop. -/
def cntS : Sym := .load 1 16 8
theorem w130_1 : (kept w130.S1 [.rbx, .rbp, .r13, .r15] &&
    w130.S1.reg .rax == some (.ite (.cmp .ult .W64 cntS (.lit 8)) cntS (.lit 8)) &&
    w130.S1.reg .rcx == some (.load 1 8 8) && w130.S1.reg .rdx == some (.lit 0) &&
    w130.S1.reg .rsi == some (.lit 0) && w130.S1.reg .rsp == some (.ptr 0 8) &&
    w130.S1.reg .r14 == some (.load 0 112 8) && writesWithin w130.S1 [(0, 672, 688)] &&
    w130.S1.regions == [1256, 24]) = true := by decide +kernel

/-! ### The gathered words -/

def ltS : SBool := .cmp .ult .W64 (.reg .rax) (.reg .rbx)
def axS : Sym := .bin .add .W64 (.lit 16) (.reg .rax)
def cxS : Sym := .bin .sub .W64 (.reg .rcx) (.lit 18446744073709551488)

/-- Past the gather: the first copy's call. -/
def callLeaf (v : Sym) (lf : Leaf) : Bool :=
  lf.stop == .call "memcpy" 123 && kept lf.S [.rbx, .rbp, .r12, .r13, .r15] &&
    lf.S.reg .rdi == some (.ptr 0 688) &&
    lf.S.reg .rsi == some (.ptr 0 128) && lf.S.reg .rdx == some (.lit 512) && lf.S.reg .rsp == some (.ptr 0 0) &&
    lf.S.reg .r14 == some (.ptr 0 688) && loadSym lf.S.mem 0 0 8 == .retAddr && loadSym lf.S.mem 0 632 8 == v &&
    writesWithin lf.S [(0, 0, 8), (0, 632, 640)]
/-- To the next word's head. -/
def nextLeaf (t : Nat) (v : Sym) (lf : Leaf) : Bool :=
  lf.stop == .at 111 && kept lf.S [.rbx, .rbp, .r12, .r13, .r14, .r15] && lf.S.reg .rax == some axS &&
    lf.S.reg .rcx == some cxS &&
    lf.S.reg .rdx == some (.lit (t + 1)) && lf.S.reg .rsp == some (.ptr 0 8) &&
    loadSym lf.S.mem 0 (128 + 8 * t) 8 == v &&
    writesWithin lf.S [(0, 128 + 8 * t, 136 + 8 * t)]
def aOk (t : Nat) : Bool :=
  match wA t with
  | some [l0, l1] => l0.stop == .at 102 && l0.conds == [(ltS, true)] && l1.conds == [(ltS, false)] &&
    kept l0.S [.rax, .rbx, .rcx, .rbp, .r12, .r13, .r14, .r15] && l0.S.reg .rdx == some (.lit t) &&
    l0.S.reg .rsp == some (.ptr 0 8) &&
    l0.S.mem == [] && l0.S.regions == [1256] && l1.S.regions == [1256] &&
    (if t < 63 then nextLeaf t (.lit 0) l1 else callLeaf (.lit 0) l1)
  | _ => false
def bOk (t : Nat) : Bool :=
  match wB t with
  | some [l0] => l0.S.regions == [1256, 8] &&
    (if t < 63 then nextLeaf t (.load 1 0 8) l0 else callLeaf (.load 1 0 8) l0)
  | _ => false
theorem wA_ok : ∀ t < 64, aOk t = true := by decide +kernel
theorem wB_ok : ∀ t < 64, bOk t = true := by decide +kernel

theorem wA_some {t : Nat} (ht : t < 64) : ∃ l0 l1, wA t = some [l0, l1] ∧
    (l0.stop == .at 102 && l0.conds == [(ltS, true)] && l1.conds == [(ltS, false)] &&
    kept l0.S [.rax, .rbx, .rcx, .rbp, .r12, .r13, .r14, .r15] && l0.S.reg .rdx == some (.lit t) &&
    l0.S.reg .rsp == some (.ptr 0 8) &&
    l0.S.mem == [] && l0.S.regions == [1256] && l1.S.regions == [1256] &&
    (if t < 63 then nextLeaf t (.lit 0) l1 else callLeaf (.lit 0) l1)) = true := by
  have h := wA_ok t ht
  unfold aOk at h
  split at h
  next l0 l1 hl => exact ⟨l0, l1, hl, h⟩
  next => exact absurd h Bool.false_ne_true

theorem wB_some {t : Nat} (ht : t < 64) : ∃ l0, wB t = some [l0] ∧ (l0.S.regions == [1256, 8] &&
    (if t < 63 then nextLeaf t (.load 1 0 8) l0 else callLeaf (.load 1 0 8) l0)) = true := by
  have h := wB_ok t ht
  unfold bOk at h
  split at h
  next l0 hl => exact ⟨l0, hl, h⟩
  next => exact absurd h Bool.false_ne_true

/-! ### The rows -/

/-- Lookup `k` of row `r`, limb `h`, and their running sum, as the executor forms them. -/
def accT (r h : Nat) : Nat → Sym
  | 0 => .lit 0
  | k + 1 => mkBin .xor .W64 (accT r h k) (.loadx 2 (4096 * k + h) (ixS r k) 8)
/-- Row `r`'s output limb `h` after its fold. -/
def outT (r h : Nat) : Sym := mkBin .xor .W64 (.load 1 (16 * r + h) 8) (accT r h 8)

def rLeaf (r : Nat) (lf : Leaf) : Bool :=
  lf.stop == (if r < 63 then .at 143 else .at 90) && lf.conds == [] && lf.S.regions == [1256, 1024, 32768] &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rbp == some (.ptr 1 0) && lf.S.reg .rcx == some (.ptr 2 0) &&
    lf.S.reg .rax == some (.lit 8) && lf.S.reg .rsi == some (.lit (16 * (r + 1))) &&
    lf.S.reg .rdx == some (.lit (r + 1)) && kept lf.S [.rbx, .r13, .r14, .r15] &&
    loadSym lf.S.mem 1 (16 * r) 8 == outT r 0 && loadSym lf.S.mem 1 (16 * r + 8) 8 == outT r 8 &&
    writesWithin lf.S [(0, 120, 128), (1, 16 * r, 16 * r + 16)]
def rOk (r : Nat) : Bool :=
  match wR r with
  | some [lf] => rLeaf r lf
  | _ => false

end

end X86.Pilot.NC5Walks
