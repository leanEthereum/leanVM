module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeHint
public meta import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeHint

/-!
# `leanvm_prover_pin::decode_hint`'s cuts

`decode_hint(out, rec, names, len, arm)` (`Bridge/rustc_prover/shim/src/lib.rs:316`) decodes the
11-word hint record at RSI into the `Status<RHint>` (40 bytes) at RDI. It pushes the six
callee-saved registers and keeps 56 bytes below them: the frame is 104 bytes and the return
address. Its regions: `0` the frame, `1` `out`, `2` `arm` (the `&[u64]` slice's header), `3` the
record (read-only); the label regions `4` `.LJTI18_0` (the arms by kind), `5` `.LJTI18_1` (the
frees by tag when an unused word is not zero), `6` the pool `.LCPI18_0`, `7` `free`'s GOT slot.

The cuts (directive indices of `code`):
- `entry`; `disp` (`13`, the kind in RAX below `16`), whose walk runs every arm through the
  jump table (`jtCands` reads the table's words);
- `nm i` (`183`, `216`, `345`): a name's index checked, RAX `16 ·` the index and RDX the names'
  slice, region `8` the name's 16-byte `&str` (an alias of their sum);
- `strRet i` (`187`, `220`, `349`): after `string_of`, its result in the frame's first 24 bytes;
- `vwRet` (`66`): after `vec_with::<u32>`, its result there, R15 the count, the sizes at `48`;
- `vwCp` (`76`): the result copied to the `Vec`'s words at `24`;
- `szLoop` (`89`): `AllocArm`'s loop on the sizes, RBP `8 ·` the next one's index, R15 `8 ·` the
  count, region `8` the size read, region `9` the `u32` slot written;
- `chk` (`292`): the check of the unused words, R9 the next one's offset (at most `80`), R11 the
  tag, RAX to R8 and XMM0 the hint's fields as `.LBB18_65` stores them; `arm` among its dirty
  ranges (`AllocArm` advances the sizes' slice before it);
- `freed` (`515`): after `free` of `AllocArm`'s sizes.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

/-- The frame: the callee's return slot, 56 bytes, the six pushes. -/
abbrev frameSize : Nat := 112

/-- `.LJTI18_0`'s targets, by kind. -/
def jt0 : List Label :=
  [".LLeanvmProverPinDecodeHint_2", ".LLeanvmProverPinDecodeHint_49",
    ".LLeanvmProverPinDecodeHint_35", ".LLeanvmProverPinDecodeHint_41",
    ".LLeanvmProverPinDecodeHint_10", ".LLeanvmProverPinDecodeHint_54",
    ".LLeanvmProverPinDecodeHint_70", ".LLeanvmProverPinDecodeHint_43",
    ".LLeanvmProverPinDecodeHint_81", ".LLeanvmProverPinDecodeHint_29",
    ".LLeanvmProverPinDecodeHint_77", ".LLeanvmProverPinDecodeHint_6",
    ".LLeanvmProverPinDecodeHint_19", ".LLeanvmProverPinDecodeHint_66",
    ".LLeanvmProverPinDecodeHint_4", ".LLeanvmProverPinDecodeHint_37"]

/-- The arms' directives, by kind: `jt0`'s labels' indices in `code`. -/
def armAt : List Nat := [17, 242, 165, 198, 50, 266, 337, 208, 391, 143, 375, 37, 101, 319, 27, 175]

/-- `.LJTI18_1`'s targets, by tag. -/
def jt1 : List Label :=
  [".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_64", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_64", ".LLeanvmProverPinDecodeHint_64",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_116",
    ".LLeanvmProverPinDecodeHint_116", ".LLeanvmProverPinDecodeHint_110"]

/-- A relative jump table's words in region `r`: entry `j` the target less the table. -/
def jtWords (r : Nat) (tab : Label) (ts : List Label) : List Write :=
  ts.mapIdx fun j t ↦ ⟨r, 4 * j, 4, .bin .sub .W64 (.label t) (.label tab)⟩

/-- The label regions: the two jump tables, the pool, `free`'s GOT slot. -/
def labs : List (Label × Nat) :=
  [(".LJTI18_0", 64), (".LJTI18_1", 64), (".LCPI18_0", 16), (gotLabel "free", 8)]

/-- What the pool and `free`'s GOT slot hold. -/
def poolWords : List Write := [⟨6, 0, 8, .lit 1⟩, ⟨6, 8, 8, .lit 0⟩, ⟨7, 0, 8, .label "free"⟩]

/-- What the label regions hold. -/
def labWords : List Write := jtWords 4 ".LJTI18_0" jt0 ++ jtWords 5 ".LJTI18_1" jt1 ++ poolWords

/-- XMM0's eight lanes, the ghosts `30` to `37`. -/
def lanes : List Sym := (List.range 8).map fun i ↦ .var (30 + i)

/-- XMM0's eight lanes, the environment's. -/
def lanes0 : List Sym := (List.range 8).map fun i ↦ .vreg .mm0 i

/-- The read-only regions: the record and the label regions. -/
def roRs : List Nat := [3, 4, 5, 6, 7]

/-- The entry's cut without XMM0. -/
def entry0 : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 40), (Reg64.r8.idx, 16), (Reg64.rsi.idx, 88)] labs
    labWords 0 roRs

/-- The entry: XMM0 the environment's (`.LBB18_65` stores its low lane whatever the arm). -/
def entry : Cut2 := { entry0 with vregs := [(.mm0, lanes0)] }

/-- The regions past the pushes. -/
def stdRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 40), (Reg64.r8.idx, 16), (Reg64.rsi.idx, 88), (18, 64),
    (19, 64), (20, 16), (21, 8)]

/-- The pushed registers and the return address. -/
def pushed : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var Reg64.rbp.idx⟩, ⟨0, 96, 8, .var Reg64.r15.idx⟩,
    ⟨0, 88, 8, .var Reg64.r14.idx⟩, ⟨0, 80, 8, .var Reg64.r13.idx⟩, ⟨0, 72, 8, .var Reg64.r12.idx⟩,
    ⟨0, 64, 8, .var Reg64.rbx.idx⟩]

/-- A cut past the pushes at directive `i`: RSP the frame, RBX `out`, R14 the record, and `regs`;
the frame's words `ws`, the pool's; the regions `extra` from `8`; its walks' calls return to `ret`.
The jump tables' words are not known: a jump through one is one leaf, its target the proof's
(`relJt_jump`). -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write := []) (extra : List (Nat × Nat) := [])
    (vr : List (RegMm × List Sym) := []) (bounds : List (Sym × Nat) := [])
    (aliases : List (Sym × Nat × Int) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := stdRs ++ extra
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 3 0)] ++ regs
  vregs := vr
  words := pushed ++ poolWords ++ ws
  bounds := bounds
  aliases := aliases
  ret := ret
  ro := roRs
  dirty := [(0, 0, frameSize)]
  labels := [(".LJTI18_0", 4), (".LJTI18_1", 5), (".LCPI18_0", 6), (gotLabel "free", 7)]

/-- The names' slice and `arm`. -/
def argRegs : List (Reg64 × Sym) :=
  [(.rcx, .var Reg64.rcx.idx), (.rdx, .var Reg64.rdx.idx), (.r8, .ptr 2 0)]

/-- At the jump on the kind: RAX the kind (ghost `28`), below `16`. -/
def disp : Cut2 :=
  mk 13 ((.rax, .var 28) :: argRegs) (vr := [(.mm0, lanes)]) (bounds := [(.var 28, 16)])

/-- An arm's block, at directive `i`; `AllocArm`'s calls `vec_with::<u32>`, returning to `66`. -/
def arm (i : Nat) : Cut2 :=
  mk i argRegs (vr := [(.mm0, lanes)]) (ret := if i = 50 then 66 else 0)
    (bounds := if i = 37 then [alignFact 6 16] else [])

/-- A name's `&str` read at directive `i`: RAX `16 ·` the index (ghost `39`), RDX the slice
(ghost `40`), region `8` the 16 bytes at their sum, read-only; the call of `string_of` returns to
`i + 4`. -/
def nm (i : Nat) : Cut2 :=
  { mk i [(.rax, .var 39), (.rdx, .var 40)] (extra := [(41, 16)])
      (aliases := [(.bin .add .W64 (.var 40) (.var 39), 8, 0)]) (ret := i + 4) with
    ro := roRs ++ [8] }

/-- After `string_of`: its result's words, the ghosts `42` to `44`. -/
def strRet (i : Nat) : Cut2 :=
  mk i [] [⟨0, 8, 8, .var 42⟩, ⟨0, 16, 8, .var 43⟩, ⟨0, 24, 8, .var 44⟩]

/-- After `vec_with::<u32>`: its result's words (ghosts `42` to `44`), R15 the count (`45`), the
sizes' pointer at `56` (`46`); `arm` advanced past the sizes. -/
def vwRet : Cut2 :=
  { mk 66 [(.r15, .var 45)] [⟨0, 8, 8, .var 42⟩, ⟨0, 16, 8, .var 43⟩, ⟨0, 24, 8, .var 44⟩,
      ⟨0, 56, 8, .var 46⟩] with
    dirty := [(0, 0, frameSize), (2, 0, 16)] }

/-- After the copy of `vec_with`'s result to `32` (`.LBB18_10`'s `testq`): R15 the count (`45`),
the sizes' pointer at `56` (`46`); the `Vec`'s words at `32`, `40`, `48` are the proof's (the copy
writes them in pieces). -/
def vwCp : Cut2 :=
  { mk 76 [(.r15, .var 45)] [⟨0, 56, 8, .var 46⟩] with dirty := [(0, 0, frameSize), (2, 0, 16)] }

/-- `AllocArm`'s loop at `.LBB18_16`: RBP `8 ·` the index (ghost `47`), R15 `8 ·` the count
(`45`), the sizes' pointer at `56` (`46`); region `8` the size read (at `46 + 47`), region `9` the
slot written (at the `Vec`'s pointer plus `4 ·` its length, the words at `40` and `48`, born: the
`Vec`'s block). Its dead call of `grow_one` returns to `100`. -/
def szLoop : Cut2 :=
  { mk 89 [(.r15, .var 45), (.rbp, .var 47)] [⟨0, 56, 8, .var 46⟩]
      (extra := [(51, 8), (52, 4)])
      (aliases := [(.bin .add .W64 (.var 46) (.var 47), 8, 0),
        (.bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.load 0 48 8) (.lit 4)), 9, 0)])
      (ret := 100) with
    ro := roRs ++ [8]
    born := [9]
    dirty := [(0, 0, frameSize), (2, 0, 16)] }

/-- `BAD_INPUT` past the allocation, at `.LBB18_108`: the `Vec`'s words in the frame (the proof's);
the call of `free` returns to `513`. -/
def err108 : Cut2 :=
  { mk 506 [] (ret := 513) with dirty := [(0, 0, frameSize), (2, 0, 16)] }

/-- The unused words' check past `cmpq $88, %r9` (`290`): R9 the word's offset (ghost `28`, at most
`80`), R11 the tag (`29`, below `16`), RAX, RCX, RDX, RSI, RDI, R8 the fields (`22` to `27`),
XMM0's lanes. -/
def chk : Cut2 :=
  { mk 290 [(.rax, .var 22), (.rcx, .var 23), (.rdx, .var 24), (.rsi, .var 25), (.rdi, .var 26),
        (.r8, .var 27), (.r9, .var 28), (.r11, .var 29)]
      (vr := [(.mm0, lanes)]) (bounds := [(.var 28, 81), (.var 29, 16), (.un .trunc .W32 (.var 29), 16)])
    with dirty := [(0, 0, frameSize), (2, 0, 16)] }

/-- The fields' registers past the jump through `.LJTI18_1`, as `chk` has them (RCX the target). -/
def fieldRegs : List (Reg64 × Sym) :=
  [(.rax, .var 22), (.rdx, .var 24), (.rsi, .var 25), (.rdi, .var 26), (.r8, .var 27)]

/-- An unused word not zero, `.LJTI18_1`'s targets: `.LBB18_116` (`543`, the return), `.LBB18_64`
(`300`, a `Vec`'s free), `.LBB18_110` (`514`, `Print`'s label's free); the status's word at `out`
written, `arm` as at `chk`. -/
def jE (i : Nat) : Cut2 := { mk i fieldRegs with dirty := [(0, 0, frameSize), (1, 0, 8), (2, 0, 16)] }

/-- After `free` of `AllocArm`'s sizes: the status at `out` written. -/
def freed : Cut2 := { mk 513 [] with dirty := [(0, 0, frameSize), (1, 0, 8), (2, 0, 16)] }

/-- The cuts the walks stop at. -/
def cuts : List Nat := [13, 76, 89, 181, 214, 290, 343, 506] ++ armAt


end

end ProverX64V3Clmul.Shim.DecodeHint
