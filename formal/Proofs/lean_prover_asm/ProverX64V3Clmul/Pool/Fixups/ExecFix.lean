module

public import ProverX64V3Clmul.Pool.Fixups.States
public meta import ProverX64V3Clmul.Pool.Fixups.States
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# A fixup's walks (x86-64)

The walks of a fixup, from its head (`L12`, directive `94`) to its count's update (`L32`, `277`),
but the probe's (`ExecProbe`):

- `wFix`: the fixup's cell (EDX), its hash (RDI), its `h2` broadcast in XMM1, R14 zero;
- `wDisp`: at the hit (`L18`, `133`), the delta to the frame's `u32` at `12`, the fixup's row
  (R15), chunk (R14) and count's place (RDI), and the jump through the table to the table's arm;
- `wArm0`, `wArm1`, `wArm3`, `wArm4`: a table of three-count rows (`arm24Good`): the bounds, the
  row's three counts' addresses to the frame, then the pick (`L23`, `253`);
- `wArm2` (`Set`, one count) and `wArm5` (`Keccak`, `ROW_CELLS` counts): the count's address in
  RDI, then `L32`;
- `wPick`: the count's address from the frame;
- `wCnt`: the update.

Each `…Good` is the boolean check of a walk's leaves that are not panics (`walk_good`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

@[expose] public section

/-- The key's hash (`mulx` by `Fold`'s constant, its halves xored). -/
def hashS : Sym :=
  .bin .xor .W64 (.bin .mulhi .W64 (.reg .rbx) (.load 1 4 4))
    (.bin .mul .W64 (.reg .rbx) (.load 1 4 4))

/-- The key's `h2` (the product's low half shifted right by `57`). -/
def r11h2 : Sym := .bin .shr .W64 (.bin .mul .W64 (.reg .rbx) (.load 1 4 4)) (.lit 57)

/-- XMM1 after `vmovd` and `vpbroadcastb`: `h2` in each byte. -/
def h2Lanes : List Sym := mkLanes 2 fun _ ↦ rep8 (mkUn .trunc .W8 (.un .trunc .W32 r11h2))

/-- The registers a fixup's head keeps. -/
def fixKeep : List Reg64 := [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r12, .r13]

def fixGood (lf : Leaf) : Bool :=
  lf.stop == .at 102 && LeafOk lf.S 0 0 fixKeep && lf.S.reg .rdx == some (.load 1 4 4) &&
    lf.S.reg .rdi == some hashS && lf.S.reg .r14 == some (.lit 0) &&
    lf.S.reg .r8 == some (.ptr 1 0) && lf.S.vreg .mm1 == some h2Lanes

/-- The jump table's target. -/
def jtTarget : Sym :=
  .bin .add .W64 (.label ".LJTI506_0")
    (.un (.sext .W32) .W64 (.loadx 3 0 (.bin .mul .W64 tblSym (.lit 4)) 4))

/-- The registers the dispatch keeps. -/
def dispKeep : List Reg64 := [.rax, .rbx, .rcx, .rsi, .rbp, .r10, .r12, .r13]

def dispGood (lf : Leaf) : Bool :=
  lf.stop == .jmpAt jtTarget && LeafOk lf.S 20 24 dispKeep && lf.S.reg .rdx == some (.reg .r9) &&
    lf.S.reg .rdi == some (.un (.zext .W8) .W32 (.load 2 8 1)) &&
    lf.S.reg .r14 == some (.bin .shr .W32 (.load 2 0 4) (.lit 14)) &&
    lf.S.reg .r15 == some (.load 2 0 4) && lf.S.reg .r8 == some (.ptr 2 0) &&
    lf.S.mem == [⟨0, 20, 4, .load 1 0 4⟩]

/-- The row within its chunk (`row & 16383`). -/
def rowS : Sym := .bin .and .W32 (.reg .r15) (.lit 16383)

/-- The row's address in a chunk of rows of 24 bytes. -/
def base24 : Sym :=
  .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .add .W64 rowS (.bin .mul .W64 rowS (.lit 2)))
    (.lit 8))

/-- The three counts' addresses, to the frame's words at `32`, `40` and `48`. -/
def arm24Mem : List Write :=
  [⟨0, 56, 8, .bin .add .W64 base24 (.lit 16)⟩, ⟨0, 48, 8, .bin .add .W64 base24 (.lit 12)⟩,
    ⟨0, 40, 8, .bin .add .W64 (.lit 8) base24⟩]

/-- The bounds: the place below `3`, the row below the chunk's length, the chunk below the chunks'
count (the frame's word at region offset `o`). -/
def arm24Conds (o : Nat) : List (SBool × Bool) :=
  [((SBool.cmp .ult .W8 (.reg .rdi) (.lit 3)).not, false),
    ((SBool.cmp .ult .W64 rowS (.load 1 8 8)).not, false),
    ((SBool.cmp .ult .W64 (.reg .r14) (.load 0 o 8)).not, false)]

def arm24Keep : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r10, .r12, .r13]

def arm24Good (o : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at 253 && lf.conds == arm24Conds o && LeafOk lf.S 40 64 arm24Keep &&
    lf.S.reg .r9 == some (.reg .rbx) && lf.S.mem == arm24Mem

/-- `Set`'s count's address. -/
def setAddr : Sym :=
  .bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .shl .W32 rowS (.lit 4)) (.load 1 0 8))

def armSetKeep : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r10, .r11, .r12, .r13]

def armSetGood (lf : Leaf) : Bool :=
  lf.stop == .at 277 && LeafOk lf.S 0 0 armSetKeep && lf.S.reg .r9 == some (.reg .rdx) &&
    lf.S.reg .rdi == some setAddr && lf.S.mem == []

/-- `Keccak`'s count's address. -/
def kAddr : Sym :=
  .bin .add .W64 (.lit 32) (.bin .add .W64 (.bin .add .W64 (.load 1 0 8)
    (.bin .mul .W64 rowS (.lit 176))) (.bin .mul .W64 (.reg .rdi) (.lit 4)))

def armKKeep : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r10, .r12, .r13]

def armKGood (lf : Leaf) : Bool :=
  lf.stop == .at 277 && LeafOk lf.S 0 0 armKKeep && lf.S.reg .r9 == some (.reg .rdx) &&
    lf.S.reg .rdi == some kAddr && lf.S.mem == []

def pickKeep : List Reg64 :=
  [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15]

def pickGood (lf : Leaf) : Bool :=
  lf.stop == .at 277 && LeafOk lf.S 0 0 pickKeep && lf.S.reg .rbx == some (.reg .r9) &&
    lf.S.reg .r9 == some (.reg .rdx) &&
    lf.S.reg .rdi == some (.loadx 0 40 (.bin .mul .W64 (.reg .rdi) (.lit 8)) 8) && lf.S.mem == []

/-- The leaves are panics or good ones. -/
def Shaped (good : Leaf → Bool) (r : Option (List Leaf)) : Bool :=
  (r.getD []).all fun lf ↦ panicLeaf lf || (good lf && nonCall lf.stop)

end

set_option Elab.async false

sym_walk wFix := run code (jumpTable code) cuts 94 fixS
sym_walk wDisp := run code (jumpTable code) cuts 133 dispS
sym_walk wArm0 := run code (jumpTable code) cuts 147 (armS 112)
sym_walk wArm1 := run code (jumpTable code) cuts 231 (armS 120)
sym_walk wArm2 := run code (jumpTable code) cuts 193 arm2S
sym_walk wArm3 := run code (jumpTable code) cuts 208 (armS 128)
sym_walk wArm4 := run code (jumpTable code) cuts 170 (armS 136)
sym_walk wArm5 := run code (jumpTable code) cuts 256 (armS 104)
sym_walk wPick := run code (jumpTable code) cuts 253 pickS
sym_walk wCnt := run code (jumpTable code) cuts 277 cntS

public section

theorem wFix_ok : Shaped fixGood (run code (jumpTable code) cuts 94 fixS) := by
  rw [wFix]; heavy_decide

theorem wDisp_ok : Shaped dispGood (run code (jumpTable code) cuts 133 dispS) := by
  rw [wDisp]; heavy_decide

theorem wArm0_ok : Shaped (arm24Good 64) (run code (jumpTable code) cuts 147 (armS 112)) := by
  rw [wArm0]; heavy_decide

theorem wArm1_ok : Shaped (arm24Good 72) (run code (jumpTable code) cuts 231 (armS 120)) := by
  rw [wArm1]; heavy_decide

theorem wArm2_ok : Shaped armSetGood (run code (jumpTable code) cuts 193 arm2S) := by
  rw [wArm2]; heavy_decide

theorem wArm3_ok : Shaped (arm24Good 88) (run code (jumpTable code) cuts 208 (armS 128)) := by
  rw [wArm3]; heavy_decide

theorem wArm4_ok : Shaped (arm24Good 96) (run code (jumpTable code) cuts 170 (armS 136)) := by
  rw [wArm4]; heavy_decide

theorem wArm5_ok : Shaped armKGood (run code (jumpTable code) cuts 256 (armS 104)) := by
  rw [wArm5]; heavy_decide

theorem wPick_ok : Shaped pickGood (run code (jumpTable code) cuts 253 pickS) := by
  rw [wPick]; heavy_decide

end

public section

/-- The count's update (`L32`): R8 past the fixup, the delta added to the count, the other registers
kept. -/
theorem wCnt_S : wCnt.S0.reg .r8 = some (.bin .add .W64 (.lit 12) (.reg .r8)) ∧
    wCnt.S0.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wCnt.S0 [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] =
      true ∧
    wCnt.S0.mem = [⟨1, 0, 4, .bin .add .W32 (.load 0 20 4) (.load 1 0 4)⟩] := by
  heavy_decide

end

end ProverX64V3Clmul.Pool.Fixups
