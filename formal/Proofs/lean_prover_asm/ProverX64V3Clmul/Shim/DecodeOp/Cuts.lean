module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeOp
public meta import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeOp

/-!
# `leanvm_prover_pin::decode_op`'s cuts

`decode_op(out, rec)` (`Bridge/rustc_prover/shim/src/lib.rs:214`) decodes the 12-word instruction
record at RSI into the `Status<Op>` at RDI. It calls nothing; it pushes the six callee-saved
registers and uses 40 bytes of the red zone below them (`-8(%rsp)` to `-40(%rsp)`, the `KECCAK`
arm). Region `0` is those 96 bytes (`88` below the entry's RSP and the return address), `1` the 48
bytes at RDI, `2` the record's 96 bytes at RSI (read-only), `3` the jump table `.LJTI20_0` (24
bytes, read-only).

The cuts: the entry; `disp` at the indirect jump (directive `10`), RAX the record's tag (ghost
`20`, below `6`); `arm i` at each arm's block, the jump table's targets in tag order `xor` (`14`),
`mul` (`78`), `set` (`44`), `deref` (`59`), `jump` (`30`), `keccak` (`102`); in `KECCAK`, `kFlags`
at `.LBB20_26` (`136`, the flag word and the placed byte's registers) and `kWords` past the flags'
check (`218`, also the flag bytes), which bound the walk's terms.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The frame: the six pushes, the red zone's 40 bytes and the return address. -/
abbrev frameSize : Nat := 88

/-- The jump table's label. -/
def tableLabel : Label := ".LJTI20_0"

/-- The arms' directives, in the record's tag order. -/
def armAt : List Nat := [14, 78, 44, 59, 30, 102]

/-- The entry. -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 48), (Reg64.rsi.idx, 96)] [(tableLabel, 24)] [] 0 [2, 3]

/-- The registers past the pushes: RSP, RDI, RSI and the callee-saved registers. -/
def keepRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rbx, .var Reg64.rbx.idx),
    (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx),
    (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]

/-- The pushed registers and the return address. -/
def pushed : List Write :=
  [⟨0, 88, 8, .var 16⟩, ⟨0, 80, 8, .var Reg64.rbp.idx⟩, ⟨0, 72, 8, .var Reg64.r15.idx⟩,
    ⟨0, 64, 8, .var Reg64.r14.idx⟩, ⟨0, 56, 8, .var Reg64.r13.idx⟩, ⟨0, 48, 8, .var Reg64.r12.idx⟩,
    ⟨0, 40, 8, .var Reg64.rbx.idx⟩]

/-- A cut past the pushes, at directive `i`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := [(17, frameSize + 8), (Reg64.rdi.idx, 48), (Reg64.rsi.idx, 96), (18, 24)]
  regs := keepRegs ++ regs
  words := pushed
  bounds := bounds
  ro := [2, 3]
  dirty := [(0, 0, frameSize)]
  labels := [(tableLabel, 3)]

/-- At the jump through the table: RAX the tag (ghost `20`), below `6`. -/
def disp : Cut2 := mk 10 [(.rax, .var 20)] [(.var 20, 6)]

/-- An arm's block. -/
def arm (i : Nat) : Cut2 := mk i []

/-- A `KECCAK` cut past the pushes, at directive `i`: RSP, RDI, RSI and the registers `regs`, the
callee-saved ones holding flags. -/
def mkK (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  { mk i [] with regs := [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] ++ regs }

/-- `KECCAK` at `.LBB20_26`: RAX the flag word (ghost `21`), R8 the placed flag (`22`), R9 the
placed bit's index shifted by `25` (`23`). -/
def kFlags : Cut2 :=
  mk 136 [(.rax, .var 21), (.r8, .var 22), (.r9, .var 23)]

/-- `KECCAK` at the flag word's rebuild (directive `173`, `movl %ecx, %edx`): also the flag bytes in
R11, R15, RBX, RBP (ghosts `24` to `27`) and RCX the word the flags give back (`28`). -/
def kMid : Cut2 :=
  mkK 173 [(.rax, .var 21), (.r8, .var 22), (.r9, .var 23), (.r11, .var 24), (.r15, .var 25),
    (.rbx, .var 26), (.rbp, .var 27), (.rcx, .var 28)]

/-- `KECCAK` past the flags' check (directive `218`): also the flag bytes in R11, R15, RBX, RBP
(ghosts `24` to `27`). -/
def kWords : Cut2 :=
  mkK 218 [(.rax, .var 21), (.r8, .var 22), (.r9, .var 23), (.r11, .var 24), (.r15, .var 25),
    (.rbx, .var 26), (.rbp, .var 27)]

def cuts : List Nat := [10, 136, 173, 218]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wDisp := run code (jumpTable code) cuts disp.i disp.S

sym_walk wXor := run code (jumpTable code) cuts (arm 14).i (arm 14).S

sym_walk wMul := run code (jumpTable code) cuts (arm 78).i (arm 78).S

sym_walk wSet := run code (jumpTable code) cuts (arm 44).i (arm 44).S

sym_walk wDeref := run code (jumpTable code) cuts (arm 59).i (arm 59).S

sym_walk wJump := run code (jumpTable code) cuts (arm 30).i (arm 30).S

sym_walk wKeccak := run code (jumpTable code) cuts (arm 102).i (arm 102).S

sym_walk wFlags := run code (jumpTable code) cuts kFlags.i kFlags.S

sym_walk wMid := run code (jumpTable code) cuts kMid.i kMid.S

sym_walk wWords := run code (jumpTable code) cuts kWords.i kWords.S


end

end ProverX64V3Clmul.Shim.DecodeOp
