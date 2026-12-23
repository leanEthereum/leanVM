module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Got

/-!
# What the closures' cuts share

Each closure of `AdditiveNttF64::run_layers` (`Lone`, `Quad`, `Oct`) starts the same way: six pushes
below the return address (region `0`, ghost `17`, 56 bytes), the captures at RDI (region `1`,
ghost `5`, 72 bytes), `memcpy`'s GOT slot and a 32-byte shuffle table `tab` as label regions (`2`,
`3`; ghosts `18`, `19`), then the frame realigned to 32 (region `4`). Only the table's label and the
frame's vector slots differ.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The label regions: `memcpy`'s GOT slot and the shuffle table `tab`. -/
def labsOf (tab : Label) : List (Label × Nat) := [(gotLabel "memcpy", 8), (tab, 32)]

/-- The label regions' indices. -/
def labROf (tab : Label) : List (Label × Nat) := [(gotLabel "memcpy", 2), (tab, 3)]

/-- The shuffle table's two words, each twice. -/
def w0 : Nat := 0x6c77415a362d1b00
def w1 : Nat := 0xc3d8eef59982b4af
def tabW : List Write := [⟨3, 0, 8, .lit w0⟩, ⟨3, 8, 8, .lit w1⟩,
  ⟨3, 16, 8, .lit w0⟩, ⟨3, 24, 8, .lit w1⟩]
def gotW : List Write := [⟨2, 0, 8, .label "memcpy"⟩]
/-- The shuffle table's lanes. -/
def tabL : List Sym := [.lit w0, .lit w1, .lit w0, .lit w1]

/-- The frame's 32-byte slots at offsets `os` of region `4`, which `vmovdqa` reads and writes, and
the table. -/
def bndsOf (os : List Nat) : List (Sym × Nat) := os.map (alignFactAt 4 · 32) ++ [alignFact 3 32]

/-- The entry: the pushes' frame, the captures, the label regions. -/
abbrev entryOf (tab : Label) : Cut2 := Cut2.entry 48 [(5, 72)] (labsOf tab) (gotW ++ tabW) 0 [1, 2, 3]

/-- The pushes: RBX, R12 to R15, RBP and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- A panic block's cut at directive `i`, its call returning to `ret`: RSP 8 into region `0`, 48
bytes of the stack. -/
def pcut (i ret : Nat) : Cut :=
  { i, rs := [(0, 48)], regs := [(.rsp, .ptr 0 8)], words := [], ret }

end

end ProverAsm.Commit.X64.RunLayers
