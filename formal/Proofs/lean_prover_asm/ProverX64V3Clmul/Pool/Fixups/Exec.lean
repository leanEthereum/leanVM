module

public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02

/-!
# `finish`'s fixups trampoline's scalar blocks, run by the symbolic executor (x86-64)

The trampoline of `finish`'s fixups dispatch (`ExecuteRunClosure02`, `segments.rs:449`), its
scalar blocks (those without the probe's vector instructions, `tzcnt` and the jump table's
indirect jump, which the executor does not yet model):

- `b0`: the prologue (six pushes, a 152-byte frame), `start ≥ stop` to the epilogue (`b51`);
- the chunk's head (`b2` to `b10`): the next task, the view's width and length, the task count
  by a 64- or a 32-bit `div`, the chunk's first output and one past its last;
- a segment's head (`b11` to `b13`): its fixups' count, the overlay's `items` (none: the panic
  `b52`), the fixups' end, the overlay's mask and control bytes, and each table's chunk vector,
  copied to the frame;
- the arms of the jump table (`b23` to `b45`, one per table): the bounds checks of the chunk and
  the row (the panics `b57` to `b59`), the count's address, the place's bound (the panics `b53`
  to `b55`);
- the fixup's end (`b46`, `b47`): the delta added to the count, the next fixup;
- the segment's end (`b49`, `b50`) and the epilogue (`b51`).

A block splits around a load through a chunk vector's entry (`slice`), which runs in an
environment with the entry as a region (`chunkS`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

@[expose] public section

/-- At the entry: region 0 the frame (RSP at its offset 200), region 1 the word at RDI. -/
def entryS : SState := init [208, 8] [(.rsp, .ptr 0 200), (.rdi, .ptr 1 0)]

/-- At the epilogue: region 0 the frame (RSP at its offset 0). -/
def exitS : SState := init [208] [(.rsp, .ptr 0 0)]

def noneS : SState := init []

/-- The frame alone: region 0 (RSP at 0). -/
def frameS : SState := init [208] [(.rsp, .ptr 0 0)]

/-- A call's frame: region 0 with RSP at 8, the return address's slot below it. -/
def callS : SState := init [216] [(.rsp, .ptr 0 8)]

/-- An entry of a table's chunk vector at `b + 8 i`: region 1 (24 bytes). -/
def entryAt (b i : Reg64) : Sym := mkAdd64 (.reg b) (mkBin .mul .W64 (.reg i) (.lit 8))

/-- The frame and a chunk vector's entry at `b + 8 i`. -/
def chunkS (b i : Reg64) : SState := init [208, 24] [(.rsp, .ptr 0 0)] [] [] [(entryAt b i, 1, 0)]

/-- Whether `S` holds each of `rs` as its atom. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- The frame with the count's place below 3 in RDI. -/
def pickS : SState := init [208] [(.rsp, .ptr 0 0)] [] [(.reg .rdi, 3)]

/-- The frame and the count, 4 bytes at RDI. -/
def countS : SState := init [208, 4] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

/-- At the chunk loop's head: region 0 the word at `e + 8` (R12 is `e`), region 1 the view. -/
def headS : SState :=
  initRo [0, 1] [8, 24] [(.r12, .ptr 0 (-8))] [] [] [(.load 0 0 8, 1, 0)]

/-- In a segment's output: region 0 the frame (RSP at 0), region 1 the output (R13 at 0). -/
def outS : SState := initRo [1] [208, 584] [(.rsp, .ptr 0 0), (.r13, .ptr 1 0)]

end

set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part s2 := exec b2 noneS
sym_part h3 := exec b3 headS
sym_part h4 := exec b4 h3.out
sym_part h9 := exec b9 noneS
sym_part h10 := exec b10 (initRo [0] [8] [(.r8, .ptr 0 0)])
sym_part o11 := exec b11 outS
sym_part o12 := exec b12 o11.out
sym_part o13 := exec b13 o12.out
sym_part p17 := exec b17 noneS
sym_part p20 := exec b20 noneS
sym_part x51 := exec b51 exitS
sym_part n49 := exec b49 noneS

sym_part a23 := exec b23 frameS
sym_part a24a := exec (slice b24 0 4) frameS
sym_part a24b := exec (slice b24 4 3) (chunkS .rbx .r11)
sym_part a25 := exec b25 (chunkS .rbx .r11)
sym_part a26 := exec b26 noneS
sym_part a41 := exec b41 pickS
sym_part a46 := exec b46 noneS
sym_part a47 := exec b47 countS
sym_part a43a := exec (slice b43 0 3) frameS
sym_part a43b := exec (slice b43 3 3) (chunkS .r9 .r11)
sym_part a44 := exec b44 noneS
sym_part a45a := exec (slice b45 0 2) frameS
sym_part a45b := exec (slice b45 2 5) (chunkS .rbx .r11)
sym_part a32a := exec (slice b32 0 3) frameS
sym_part a32b := exec (slice b32 3 3) (chunkS .rdx .rdi)
sym_part a33 := exec b33 (chunkS .r9 .rdi)
sym_part p52 := exec b52 callS
sym_part p57 := exec b57 callS
sym_part a27 := exec b27 frameS
sym_part a28a := exec (slice b28 0 4) frameS
sym_part a28b := exec (slice b28 4 3) (chunkS .rbx .r11)
sym_part a29 := exec b29 (chunkS .rbx .r11)
sym_part a30 := exec b30 noneS
sym_part a31 := exec b31 frameS
sym_part a34 := exec b34 frameS
sym_part a35a := exec (slice b35 0 4) frameS
sym_part a35b := exec (slice b35 4 3) (chunkS .rbx .r11)
sym_part a36 := exec b36 (chunkS .rbx .r11)
sym_part a37 := exec b37 noneS
sym_part a38 := exec b38 frameS
sym_part a39a := exec (slice b39 0 4) frameS
sym_part a39b := exec (slice b39 4 3) (chunkS .rbx .r11)
sym_part a40 := exec b40 (chunkS .rbx .r11)
sym_part a42 := exec b42 frameS
sym_part p53 := exec b53 callS
sym_part p54 := exec b54 callS
sym_part p55 := exec b55 callS
sym_part p56 := exec b56 callS
sym_part p58 := exec b58 callS
sym_part p59 := exec b59 callS

public section

theorem a47_out : a47.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 12) (.reg .r8))
      (.load 0 144 8))) label_12 ∧
    a47.out.reg .rdx = some (.load 0 12 4) ∧
    a47.out.reg .r8 = some (.bin .add .W64 (.lit 12) (.reg .r8)) ∧
    keepsAll a47.out [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
      = true ∧
    a47.out.mem = [⟨1, 0, 4, .bin .add .W32 (.load 0 12 4) (.load 1 0 4)⟩] := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.Fixups
