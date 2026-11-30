module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.New_call_8c44fde2
public meta import X86.Code.F.New_call_8c44fde2
public meta import X86.Sym

/-!
# Walks of `layout::build`'s keccak input task

The walks of `X86.Pilot.KeccakInputsTask` (`New_call_19`), in a module of their own so the proof rebuilds without
redeciding them. The frame is region 0 from `RSP - 584` (memcpy's red zone, the call slot, the 488 bytes of locals, the
six saves, the return address); after the pushes and `sub` RSP is offset 48.
-/

namespace X86.Pilot.KeccakInputsWalks

open X86.Sym X86.Code.F.New_call_8c44fde2

@[expose] public section

def tL : Label := ".Lanon.f689912efc3e"
def zL : Label := ".Lanon.5596d99aa89b"
def lcL : Label := "_RNvNtCs6aX68PUoJQI_19stable_lean_vm_core6keccak14lanes_of_cells"

/-- `KECCAK_CELLS`: cell `c`'s operand and step. -/
def kcIdx (c : Nat) : Nat := if c < 4 then c else if c < 8 then 4 else if c = 8 then 5 else 6
def kcOff (c : Nat) : Nat := if c < 4 then 0 else if c < 8 then c - 4 else if c = 8 then 0 else c - 9

/-- The table's bytes: entry `c` its operand as a `u64` and its step as a `u32`, zero padded. -/
def tBytes : List UInt8 := (List.range 13).flatMap fun c =>
  ((List.range 8).map fun i => UInt8.ofNat (kcIdx c / 2 ^ (8 * i))) ++
    ((List.range 4).map fun i => UInt8.ofNat (kcOff c / 2 ^ (8 * i))) ++ [0, 0, 0, 0]

def tKnown : List Write :=
  (List.range 13).flatMap fun c => [⟨1, 16 * c, 8, .lit (kcIdx c)⟩, ⟨1, 16 * c + 8, 4, .lit (kcOff c)⟩]

theorem tKnown_ok : knownOk 1 tBytes tKnown = true := by decide +kernel
theorem tBytes_length : tBytes.length = 208 := by decide +kernel

/-- Entry: the frame (region 0), the closure (region 1). -/
def S0 : SState := init [592, 40] [(.rsp, .ptr 0 584), (.rdi, .ptr 1 0)]

/-- Item `i`'s row, its instruction, the program's and the memory's headers. -/
def rowS : Sym := .bin .add .W64 (.reg .r11) (.bin .mul .W64 (.reg .rsi) (.lit 116))
def pc5 : Sym := .bin .add .W64 (.load 1 0 4) (.bin .mul .W64 (.load 1 0 4) (.lit 4))
def insS : Sym := .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 pc5 (.lit 8))
def SO : SState := (((init [592, 8, 24, 40, 24] [(.rsp, .ptr 0 48), (.rbx, .ptr 2 0)]).withAlias rowS 1 0).withAlias insS 3
  0).withAlias (.load 0 56 8) 4 0

/-- Cell `c`'s table entry (region 1, at the table's label). -/
def aT (c : Nat) : Sym := .bin .add .W64 (.lit (8 + 16 * c)) (.bin .sub .W64 (.label tL) (.lit 8))
def SA (c : Nat) : SState :=
  ((init [592, 208] [(.rsp, .ptr 0 48), (.rdi, .lit (8 + 16 * c))] [(tL, 1)]).withAlias (aT c) 1 (16 * c)).withKnownList
    tKnown

/-- The page's header (region 1). -/
def hdS : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .r10)
  (.lit 2))) (.lit 8))
def SB : SState := (init [592, 24] [(.rsp, .ptr 0 48)]).withAlias hdS 1 0

/-- The cell read (region 1). -/
def SC (c : Nat) : SState := (init [592, 16] [(.rsp, .ptr 0 48), (.rdi, .lit (8 + 16 * c))]).withAlias (.reg .r9) 1 0

def SF : SState := init [592] [(.rsp, .ptr 0 48)]

sym_walk wE := run code jumps [21] 0 S0
sym_walk wO := run code jumps [47] 21 SO
def wA (c : Nat) : Option (List Leaf) := run code jumps [47, 57, 65] 47 (SA c)
sym_walk wB := run code jumps [47, 65] 57 SB
def wC (c : Nat) : Option (List Leaf) := run code jumps [47] 65 (SC c)
sym_walk wD := run code jumps [] 81 SF
sym_walk wM := run code jumps [] 85 SF
sym_walk wF := run code jumps [21] 89 SF

def kept6 : List Reg64 := [.rax, .rcx, .rdx, .rsi, .r11, .rbx, .r14, .r15]

/-- Cell `c`'s address, 32 bits. -/
def r8S (c : Nat) : Sym := mkBin .add .W32 (.load 0 (84 + 4 * kcIdx c) 4) (mkBin .add .W32 (.reg .rax) (.lit (kcOff c)))
def r10S (c : Nat) : Sym := mkBin .shr .W32 (r8S c) (.lit 16)
def zC (c : Nat) : SBool := .not (.cmp .ult .W64 (r10S c) (.reg .rdx))

def aOk (c : Nat) : Bool :=
  match wA c with
  | some [l1, l2] => l1.stop == .at 65 && l2.stop == .at 57 && l1.conds == [(zC c, true)] &&
      l2.conds == [(zC c, false)] && l1.S.reg .r9 == some (.un .trunc .W32 (.label zL)) &&
      l2.S.reg .r8 == some (r8S c) && l2.S.reg .r10 == some (r10S c) &&
      [l1, l2].all (fun l => l.S.reg .rdi == some (.lit (8 + 16 * c)) && l.S.reg .rsp == some (.ptr 0 48) &&
        kept6.all (fun q => l.S.reg q == some (.reg q)) && csOk l.S && l.S.mem == [])
  | _ => false

/-- The cell's 16-bit offset and its address in the page. -/
def wS : Sym := .un (.zext .W16) .W32 (.reg .r8)
def cellS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W32 (.bin .add .W64 wS (.bin .mul .W64 wS (.lit 2))) (.lit 3))

def cOk (c : Nat) : Bool :=
  match wC c with
  | some [l] =>
    if c < 12 then
      l.stop == .at 47 && l.S.reg .rdi == some (.lit (24 + 16 * c)) && l.S.reg .rsp == some (.ptr 0 48) &&
        kept6.all (fun q => l.S.reg q == some (.reg q)) && csOk l.S &&
        loadSym l.S.mem 0 (328 + 16 * c) 8 == .load 1 0 8 && loadSym l.S.mem 0 (336 + 16 * c) 8 == .load 1 8 8 &&
        writesWithin l.S [(0, 328 + 16 * c, 344 + 16 * c)] && l.S.regions == [592, 16]
    else
      l.stop == .call "memcpy" 81 && l.S.reg .rdi == some (.ptr 0 120) && l.S.reg .rsi == some (.ptr 0 328) &&
        l.S.reg .rdx == some (.lit 208) && l.S.reg .rsp == some (.ptr 0 40) &&
        l.S.reg .r12 == some (.bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.reg .rsi) (.lit 200))) &&
        l.S.reg .r13 == some (.ptr 0 328) && l.S.reg .rbx == some (.reg .r11) && l.S.reg .rbp == some (.reg .rbx) &&
        l.S.reg .r14 == some (.reg .r14) && l.S.reg .r15 == some (.reg .r15) &&
        loadSym l.S.mem 0 520 8 == .load 1 0 8 && loadSym l.S.mem 0 528 8 == .load 1 8 8 &&
        writesWithin l.S [(0, 40, 48), (0, 520, 536)] && l.S.regions == [592, 16]
  | _ => false

/-- The traps' conditions and the head's facts. -/
def mxS : Sym := .load 0 64 8
end

end X86.Pilot.KeccakInputsWalks
