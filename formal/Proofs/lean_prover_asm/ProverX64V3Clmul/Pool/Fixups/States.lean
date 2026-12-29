module

public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02

/-!
# The fixups trampoline's cuts (x86-64)

The trampoline of `finish`'s fixups dispatch (`ExecuteRunClosure02.code`) is run by walks of the
symbolic executor (`Elf.X64.Sym.Walk`) from cut to cut. The cuts (directive indices of `code`):

- `19` (`L2`): a task's head;
- `59` (`L9`): a segment's head;
- `94` (`L12`): a fixup's head;
- `102` (`L13`): a group of the overlay's probe;
- `109` (`L14`): a matching byte of the group;
- `116`: its bucket's key compared with the cell;
- `133` (`L18`): the hit, the jump table's dispatch;
- `253` (`L23`): a three-count row's count picked from the frame;
- `277` (`L32`): the count's update;
- `284` (`L33`): the segment's end;
- the panic blocks (`panics`), each a walk of its own to its call.

Each walk starts from a symbolic state with the frame as region `0`: the 216 bytes from 8 below the
frame's RSP (where a panic's call pushes its return address) to the return address, so that frame
offset `o` of the code is region offset `o + 8`.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

@[expose] public section

/-- The panic blocks: each calls a panic entry (`expect_failed`, `unwrap_failed`,
`panic_bounds_check`, `panic_const_div_by_zero`). -/
def panics : List Nat := [298, 303, 306, 309, 312, 315, 320, 325, 330, 335, 340, 345, 349]

/-- The walks' cuts. -/
def cuts : List Nat :=
  [19, 59, 94, 102, 109, 116, 133, 253, 277, 284] ++ panics

/-- RSP at frame offset `0`, region `0`'s offset `8`. -/
def frameRsp : List (Reg64 × Sym) := [(.rsp, .ptr 0 8)]

/-- At the entry: region 0 the frame from 208 below RSP (RSP at its offset 208), region 1 the job's
data word (RDI), read-only. -/
def entryS : SState := initRo [1] [216, 8] [(.rsp, .ptr 0 208), (.rdi, .ptr 1 0)]

/-- At a task's head: the frame, region 1 the environment's word at `e + 8` (R12 is `e`), region 2
the chunk view (`v`, 24 bytes) it points to. -/
def taskS : SState :=
  initRo [1, 2] [216, 8, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 1 (-8))] [] [] [(.load 1 0 8, 2, 0)]

/-- At a segment's head: the frame, region 1 the segment's output (R13, 584 bytes). -/
def segS : SState := initRo [1] [216, 584] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

/-- After a `div`: RAX and RDX the variables `0` and `1`, the flags unknown. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- The frame alone. -/
def frameS : SState := init [216] frameRsp

/-- At a fixup's head: the frame, region 1 the fixup's ten bytes it reads (R8). -/
def fixS : SState := initRo [1] [216, 10] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0)]

/-- The lanes of the group in region 1. -/
def grpL : List Sym := [.load 1 0 8, .load 1 8 8]

/-- XMM0's, XMM1's and XMM2's lanes, as they are: the probe's walks know the vector registers only
by their atoms. -/
def x0L : List Sym := mkLanes 8 (Sym.vreg .mm0)

def h2L : List Sym := mkLanes 8 (Sym.vreg .mm1)

def x2L : List Sym := mkLanes 8 (Sym.vreg .mm2)

/-- `S` with XMM0 to XMM2 their atoms. -/
def withX (S : SState) : SState := ((S.setVReg .mm0 x0L).setVReg .mm1 h2L).setVReg .mm2 x2L

/-- At a group: the frame, region 1 the group's 16 control bytes at `RBP + (RDI & R10)`. -/
def grpS : SState :=
  withX (initRo [1] [216, 16] frameRsp [] []
    [(mkAdd64 (.reg .rbp) (mkBin .and .W64 (.reg .rdi) (.reg .r10)), 1, 0)])

/-- At a matching byte: the frame. -/
def bitS : SState := withX frameS

/-- At the key's comparison: the frame, region 1 the bucket's key, 48 below `RBP + R11`. -/
def cmpS : SState :=
  withX (initRo [1] [216, 4] frameRsp [] [] [(mkAdd64 (.reg .rbp) (.reg .r11), 1, 48)])

/-- The jump table's index: the fixup's table, zero-extended. -/
def tblSym : Sym := .un (.zext .W8) .W32 (.load 2 9 1)

/-- At the hit: the frame, region 1 the bucket's delta (44 past the bucket, 4 below `RBP + R11`),
region 2 the fixup (R8), region 3 the jump table, its index below 6. -/
def dispS : SState :=
  initRo [1, 2, 3] [216, 4, 10, 24] [(.rsp, .ptr 0 8), (.r8, .ptr 2 0)] [(".LJTI506_0", 3)]
    [(tblSym, 6)] [(mkAdd64 (.reg .rbp) (.reg .r11), 1, 4)]

/-- Entry `c` of a chunk vector at `b`: `b + 8 · 3c`. -/
def entAt (b i : Sym) : Sym := mkAdd64 b (mkBin .mul .W64 i (.lit 8))

/-- `3 · R14`, as `lea (%r14, %r14, 2)` computes it. -/
def tri : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))

/-- At an arm whose chunk vector is the frame's word at code offset `o`: the frame, region 1 the
chunk's entry's buffer and length (16 bytes, 8 past the entry). -/
def armS (o : Nat) : SState :=
  initRo [1] [216, 16] frameRsp [] [] [(entAt (.load 0 (o + 8) 8) tri, 1, -8)]

/-- At the `Set` arm: the chunk vector in RDX. -/
def arm2S : SState := initRo [1] [216, 16] frameRsp [] [] [(entAt (.reg .rdx) tri, 1, -8)]

/-- At a three-count row's pick: the frame, the place below 3. -/
def pickS : SState := init [216] frameRsp [] [(.reg .rdi, 3)]

/-- At the count's update: the frame, region 1 the count (RDI). -/
def cntS : SState := init [216, 4] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

/-- Whether `S` holds each of `rs` as its atom. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- A leaf at a panic block, RSP at the frame's offset `8`. -/
def panicLeaf (lf : Leaf) : Bool :=
  (panics.any fun j ↦ lf.stop == .at j) && lf.S.reg .rsp == some (.ptr 0 8)

/-- A stop that is not a call. -/
def nonCall : Stop → Bool
  | .call _ _ => false
  | .callAt _ _ => false
  | _ => true

/-- Whether `S`'s writes are all in the frame, within its offsets `[lo, hi)`. -/
def memIn (S : SState) (lo hi : Nat) : Bool :=
  S.mem.all fun w ↦ w.r == 0 && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi)

/-- A leaf's standard facts: RSP at the frame's offset `8`, its writes in the frame within
`[lo, hi)`, the registers `rs` kept. -/
def LeafOk (S : SState) (lo hi : Nat) (rs : List Reg64) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && memIn S lo hi && keepsAll S rs

end

end ProverX64V3Clmul.Pool.Fixups
