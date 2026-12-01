module

public import X86.Pilot.Block
public import X86.Code.F.New_call_f0940e8a
public meta import X86.Code.F.New_call_f0940e8a
public meta import X86.Sym

/-!
# Pilot: the pool task of `layout::build`'s memory columns

`map_reduce_chunks_mut([lo, hi, count], [CHUNK; 3], ...)` in `layout::build` (`crates/stable_prover/lean_vm_core/src/cpu/layout.rs`;
`map_reduce_chunks_mut`, `fold_reduce`, `map_collect`, `block` in `crates/stable_prover/parallel/src/lib.rs`), the pool task over
its range `s..e`: task `i` folds the chunk indices `block(i, n, blocks)`; chunk `c` takes chunk `c` of each buffer
(`Chunks::get`: from `c * width`, `min(width, len - c * width)` words, empty past the count) and writes, at column
`j` below the three chunks' common length, `exec.mem.cell(c * CHUNK + j)`'s word limbs and `gpow[cell.count]`
(`Mem::cell`: page `x >> 16`, the static unwritten cell past the pages). Walks: the entry, the task head to `block`,
back from it, the chunk head, the column (page test, page, cell), the chunk's end, the task's end.
-/

namespace X86.Pilot.CellsTask

open X86.Sym X86.Code.F.New_call_f0940e8a

@[expose] public section

def blkL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"
def zL : Label := ".Lanon.5596d99aa89b"

/-- At the entry: the frame (region 0, from RSP - 184: the slot below the call's return address, the locals, the
pushes, the return address), the closure (1). -/
def SA : SState := init [192, 32] [(.rsp, .ptr 0 184), (.rdi, .ptr 1 0)]
/-- At the task head: `n` (1) and `blocks` (2), at the locals' pointers. -/
def SO : SState := ((init [192, 8, 8] [(.rsp, .ptr 0 16)]).withAlias (.load 0 32 8) 1 0).withAlias (.load 0 24 8) 2 0
/-- Back from `block`: the closure's captures (1). -/
def SP : SState := (init [192, 16] [(.rsp, .ptr 0 16)]).withAlias (.load 0 16 8) 1 0

/-- The chunk views, at the local's pointer. -/
def dS : Sym := .load 0 56 8
def d1S : Sym := .bin .add .W64 (.lit 32) dS
def d2S : Sym := .bin .add .W64 (.lit 32) d1S
/-- At the chunk head: the views (1), the build closure's captures (2); the frame 16-aligned. -/
def SC : SState := (((((init [192, 96, 16] [(.rsp, .ptr 0 16)]).withAlias dS 1 0).withAlias d1S 1 32).withAlias d2S 1
  64).withAlias (.reg .rsi) 2 0).withAlign 0 4

/-- At a column: the memory (0). -/
def SJ0 : SState := (init [24] []).withAlias (.reg .rbp) 0 0
/-- The page's address. -/
def pgS : Sym := .bin .add .W64 (.load 0 8 8)
  (.bin .shl .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 3))
/-- At a page: the memory (0), the page (1). -/
def SJ1 : SState := ((init [24, 24] []).withAlias (.reg .rbp) 0 0).withAlias pgS 1 0
/-- `gpow[count]`'s address. -/
def gS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.load 0 16 4) (.lit 8))
/-- Column `j`'s word of a chunk. -/
def eS (r : Reg64) : Sym := .bin .add .W64 (.reg r) (.bin .mul .W64 (.reg .r12) (.lit 8))
/-- At the cell: the cell (0), `gpow` (1), its element (2), the three chunks' words (3, 4, 5). -/
def SJ2 : SState := ((((((init [24, 24, 8, 8, 8, 8] []).withAlias (.reg .r13) 0 0).withAlias (.reg .r15) 1 0).withAlias
  gS 2 0).withAlias (eS .r9) 3 0).withAlias (eS .r10) 4 0).withAlias (eS .r11) 5 0
def SE : SState := init [192] [(.rsp, .ptr 0 16)]

sym_walk wA := run code jumps [18] 0 SA
sym_walk wO := run code jumps [] 18 SO
sym_walk wP := run code jumps [35, 120] 26 SP
def wC : Option (List Leaf) := run code jumps [85, 115] 35 SC
sym_walk wJ0 := run code jumps [92, 101] 85 SJ0
sym_walk wJ1 := run code jumps [101] 92 SJ1
sym_walk wJ2 := run code jumps [85, 115] 101 SJ2
sym_walk wF := run code jumps [35, 120] 115 (init [] [])
sym_walk wT := run code jumps [18] 120 SE

def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def keepR (S : SState) (l : List Reg64) : Bool := l.all fun r => S.reg r == some (.reg r)

/-- The pushes' slots. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 136), (.r12, 144), (.r13, 152), (.r14, 160), (.r15, 168), (.rbp, 176)]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 192) && csOk wA.S0 && writesWithin wA.S0 [(0, 40, 184)] &&
    wA.S0.regions == [192, 32] &&
    regsAre wA.S1 [(.rax, .reg .rsi), (.rsp, .ptr 0 16)] && loadSym wA.S1.mem 0 16 8 == .load 1 24 8 &&
    loadSym wA.S1.mem 0 24 8 == .load 1 16 8 && loadSym wA.S1.mem 0 32 8 == .load 1 8 8 &&
    loadSym wA.S1.mem 0 40 8 == .reg .rdx && pushL.all (fun p => loadSym wA.S1.mem 0 p.2 8 == .reg p.1) &&
    writesWithin wA.S1 [(0, 16, 184)] && wA.S1.regions == [192, 32]) = true := by decide +kernel

theorem wO_ok : (regsAre wO.S0 [(.rdi, .reg .rax), (.rsi, .load 1 0 8), (.rdx, .load 2 0 8), (.rsp, .ptr 0 8)] &&
    loadSym wO.S0.mem 0 48 8 == .reg .rax && writesWithin wO.S0 [(0, 8, 16), (0, 48, 56)] &&
    wO.S0.regions == [192, 8, 8]) = true := by decide +kernel

theorem wP_ok : (keepR wP.S0 [.rax, .rdx] && wP.S0.reg .rsp == some (.ptr 0 16) && wP.S0.mem == [] &&
    keepR wP.S1 [.rax, .rdx] && regsAre wP.S1 [(.rsi, .load 1 8 8), (.rdi, .bin .shl .W64 (.reg .rax) (.lit 12)),
      (.rsp, .ptr 0 16)] && loadSym wP.S1.mem 0 56 8 == .load 1 0 8 && writesWithin wP.S1 [(0, 56, 64)] &&
    wP.S1.regions == [192, 16]) = true := by decide +kernel

/-- The column's index, its page. -/
def xS : Sym := .bin .add .W64 (.reg .rdi) (.reg .r12)
def pS : Sym := .bin .shr .W64 xS (.lit 16)
/-- The registers a column keeps. -/
def colR : List Reg64 := [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .rbp, .r15, .rsp]

theorem wJ0_ok : (keepR wJ0.S0 (.r12 :: colR) &&
    regsAre wJ0.S0 [(.r13, .un .trunc .W32 (.label zL)), (.r14, xS), (.rbx, pS)] && wJ0.S0.mem == []) = true := by
  decide +kernel

/-- The column's offset in its page, the cell's address. -/
def zxS : Sym := .un (.zext .W16) .W32 (.reg .r14)
def cellS : Sym := .bin .add .W64 (.load 1 8 8)
  (.bin .shl .W32 (.bin .add .W64 zxS (.bin .mul .W64 zxS (.lit 2))) (.lit 3))

theorem wJ1_ok : (keepR wJ1.S1 (.r12 :: colR) && wJ1.S1.reg .r13 == some cellS && wJ1.S1.mem == []) = true := by
  decide +kernel

theorem wJ2_ok : (keepR wJ2.S1 colR && wJ2.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    loadSym wJ2.S1.mem 3 0 8 == .load 0 0 8 && loadSym wJ2.S1.mem 4 0 8 == .load 0 8 8 &&
    loadSym wJ2.S1.mem 5 0 8 == .load 2 0 8 && writesWithin wJ2.S1 [(3, 0, 8), (4, 0, 8), (5, 0, 8)] &&
    wJ2.S1.regions == [24, 24, 8, 8, 8, 8]) = true := by decide +kernel

theorem wF_ok : (regsAre wF.S0 [(.rax, .bin .add .W64 (.reg .rax) (.lit 1)),
      (.rdi, .bin .add .W64 (.lit 4096) (.reg .rdi))] && keepR wF.S0 [.rdx, .rsi, .rsp] && wF.S0.mem == []) = true := by decide +kernel

theorem wT_ok : (regsAre wT.S0 [(.rax, .bin .add .W64 (.load 0 48 8) (.lit 1)), (.rsp, .ptr 0 16)] && wT.S0.mem == [] &&
    wT.S1.reg .rsp == some (.ptr 0 192) && pushL.all (fun p => wT.S1.reg p.1 == some (.load 0 p.2 8)) &&
    wT.S1.mem == []) = true := by decide +kernel

/-! ## The chunk head's leaves -/

def wDS (k : Nat) : Sym := .load 1 (32 * k + 8) 8
def lDS (k : Nat) : Sym := .load 1 (32 * k + 16) 8
def bDS (k : Nat) : Sym := .load 1 (32 * k) 8
def cDS (k : Nat) : Sym := .load 1 (32 * k + 24) 8
def startS (k : Nat) : Sym := .bin .mul .W64 (wDS k) (.reg .rax)
def subS (k : Nat) : Sym := .bin .sub .W64 (lDS k) (startS k)
/-- Chunk `k`'s length and start, in the count (`b`) or past it. -/
def lenT (k : Nat) (b : Bool) : Sym := if b then .ite (.cmp .ult .W64 (wDS k) (subS k)) (wDS k) (subS k) else .lit 0
def ptrT (k : Nat) (b : Bool) : Sym := if b then .bin .add .W64 (bDS k) (.bin .mul .W64 (startS k) (.lit 8)) else .lit 8
def min01T (b0 b1 : Bool) : Sym := mkIte (mkCmp .ult .W64 (lenT 0 b0) (lenT 1 b1)) (lenT 0 b0) (lenT 1 b1)
/-- The three chunks' common length. -/
def mlenT (b0 b1 b2 : Bool) : Sym :=
  mkIte (mkNot (mkCmp .ult .W64 (min01T b0 b1) (lenT 2 b2))) (lenT 2 b2) (min01T b0 b1)
def testC (b0 b1 b2 : Bool) : SBool := .cmp .eq .W64 (.bin .and .W64 (mlenT b0 b1 b2) (mlenT b0 b1 b2)) (.lit 0)
def descC (k : Nat) : SBool := .not (.cmp .ult .W64 (.reg .rax) (cDS k))

def bvecs : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true), (true, false, false),
    (true, false, true), (true, true, false), (true, true, true)]

/-- A chunk head leaf, its views' branches `b`. -/
def cLeafB (lf : Leaf) (b : Bool × Bool × Bool) : Bool :=
  lf.conds.contains (descC 0, !b.1) && lf.conds.contains (descC 1, !b.2.1) && lf.conds.contains (descC 2, !b.2.2) &&
  loadSym lf.S.mem 0 88 8 == ptrT 0 b.1 && loadSym lf.S.mem 0 96 8 == lenT 0 b.1 &&
  loadSym lf.S.mem 0 104 8 == ptrT 1 b.2.1 && loadSym lf.S.mem 0 112 8 == lenT 1 b.2.1 &&
  loadSym lf.S.mem 0 120 8 == ptrT 2 b.2.2 && loadSym lf.S.mem 0 128 8 == lenT 2 b.2.2 &&
  (if lf.stop == .at 85 then
    lf.conds.contains (testC b.1 b.2.1 b.2.2, false) &&
    regsAre lf.S [(.r8, mlenT b.1 b.2.1 b.2.2), (.r9, ptrT 0 b.1), (.r10, ptrT 1 b.2.1), (.r11, ptrT 2 b.2.2),
      (.r12, .lit 0), (.rbp, .load 2 0 8), (.r15, .load 2 8 8)]
  else lf.stop == .at 115 && (lf.conds.contains (testC b.1 b.2.1 b.2.2, true) || mlenT b.1 b.2.1 b.2.2 == .lit 0))

def cLeafOk (lf : Leaf) : Bool :=
  keepR lf.S [.rax, .rdx, .rsi, .rdi] && lf.S.reg .rsp == some (.ptr 0 16) && writesWithin lf.S [(0, 64, 136)] &&
  lf.S.regions == [192, 96, 16] && bvecs.any (cLeafB lf)

def cOk : Bool := match wC with
  | some lv => lv.all cLeafOk
  | none => false

theorem c_ok : cOk = true := by decide +kernel


/-! ## The model -/

/-- The frame: from RSP - 184, 16-aligned at a call. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 184
def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def nPOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def bPOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def pOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def nOf (m : MachineData) : BitVec 64 := word m.dmem (nPOf m)
def nbOf (m : MachineData) : BitVec 64 := word m.dmem (bPOf m)
/-- The three chunk views, the build closure's captures. -/
def dBOf (m : MachineData) : BitVec 64 := word m.dmem (pOf m)
def capOf (m : MachineData) : BitVec 64 := word m.dmem (pOf m + BitVec.ofNat 64 8)
def memOf (m : MachineData) : BitVec 64 := word m.dmem (capOf m)
def gpOf (m : MachineData) : BitVec 64 := word m.dmem (capOf m + BitVec.ofNat 64 8)
/-- View `k` (`Chunks`): base, width, length, count. -/
def dA (m : MachineData) (k : Nat) : BitVec 64 := dBOf m + BitVec.ofNat 64 (32 * k)
def baseK (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (dA m k)
def widthK (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (dA m k + BitVec.ofNat 64 8)
def lenK (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (dA m k + BitVec.ofNat 64 16)
def cntK (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (dA m k + BitVec.ofNat 64 24)
/-- Chunk `c` of view `k` (`Chunks::get`, empty past the count): its address and length. -/
def startK (m : MachineData) (k : Nat) (c : BitVec 64) : BitVec 64 := widthK m k * c
def clen (m : MachineData) (k : Nat) (c : BitVec 64) : BitVec 64 :=
  if c < cntK m k then (if widthK m k < lenK m k - startK m k c then widthK m k else lenK m k - startK m k c) else 0
def cptr (m : MachineData) (k : Nat) (c : BitVec 64) : BitVec 64 :=
  if c < cntK m k then baseK m k + startK m k c * 8 else 8
/-- The three chunks' common length (the `zip`). -/
def mlen (m : MachineData) (c : BitVec 64) : BitVec 64 :=
  let a := if clen m 0 c < clen m 1 c then clen m 0 c else clen m 1 c
  if a < clen m 2 c then a else clen m 2 c
/-- Task `i`'s chunks (`block`). -/
def loOf (m : MachineData) (i : Nat) : BitVec 64 := nOf m * BitVec.ofNat 64 i / nbOf m
def hiOf (m : MachineData) (i : Nat) : BitVec 64 := nOf m * (BitVec.ofNat 64 i + 1) / nbOf m
/-- Buffer `k`'s first word of task `i`'s block, at most its length. -/
def wLo (m : MachineData) (i k : Nat) : Nat := min (lenK m k).toNat ((widthK m k).toNat * (loOf m i).toNat)
/-- Buffer `k`'s words the range `s..e` writes: from task `s`'s block to task `e`'s. -/
def spA (m : MachineData) (k : Nat) : BitVec 64 := baseK m k + BitVec.ofNat 64 (8 * wLo m (sOf m) k)
def spN (m : MachineData) (k : Nat) : Nat := 8 * (wLo m (eOf m) k - wLo m (sOf m) k)
/-- Column `j` of chunk `c`'s cell index, `c * CHUNK + j`. -/
def idxOf (c : BitVec 64) (j : Nat) : BitVec 64 := (c <<< 12) + BitVec.ofNat 64 j
/-- `Mem::cell`: the pages, page `x >> 16`, cell `x & 0xffff`. -/
def pagesOf (m : MachineData) : BitVec 64 := word m.dmem (memOf m + BitVec.ofNat 64 8)
def npOf (m : MachineData) : BitVec 64 := word m.dmem (memOf m + BitVec.ofNat 64 16)
def pageA (m : MachineData) (x : BitVec 64) : BitVec 64 := pagesOf m + (x >>> 16) * 24
def offOf (x : BitVec 64) : BitVec 64 := x &&& 0xffff
def gpPtr (m : MachineData) : BitVec 64 := word m.dmem (gpOf m + BitVec.ofNat 64 8)
def gpLen (m : MachineData) : BitVec 64 := word m.dmem (gpOf m + BitVec.ofNat 64 16)

def Ap (x y : BitVec 64 × Nat) : Prop := Apart x.1 x.2 y.1 y.2
def MN (d : DataMem) (x : BitVec 64 × Nat) : Prop := Mapped d x.1 x.2 ∧ NoWrap x.1 x.2

section
variable [XHostV]

/-- The static unwritten cell. -/
def zA : BitVec 64 := (Labels.label zL).toBitVec
def cellA (m : MachineData) (x : BitVec 64) : BitVec 64 :=
  if x >>> 16 < npOf m then word m.dmem (pageA m x + BitVec.ofNat 64 8) + offOf x * 24 else zA
def cntOf (m : MachineData) (x : BitVec 64) : BitVec 64 := wordN m.dmem (cellA m x + BitVec.ofNat 64 16) 4
def gElemA (m : MachineData) (x : BitVec 64) : BitVec 64 := gpPtr m + cntOf m x * 8
/-- Column values: the cell's word limbs, `gpow[cell.count]`. -/
def val (m : MachineData) (k : Nat) (x : BitVec 64) : BitVec 64 :=
  if k = 0 then word m.dmem (cellA m x) else if k = 1 then word m.dmem (cellA m x + BitVec.ofNat 64 8)
  else word m.dmem (gElemA m x)

/-- The regions every step reads or writes. -/
def fixL (m : MachineData) : List (BitVec 64 × Nat) :=
  [(B m, 192), (clOf m, 32), (nPOf m, 8), (bPOf m, 8), (pOf m, 16), (dBOf m, 96), (capOf m, 16), (memOf m, 24),
    (gpOf m, 24), (spA m 0, spN m 0), (spA m 1, spN m 1), (spA m 2, spN m 2)]
/-- A column's reads: the cell, `gpow`'s element. -/
def rdL (m : MachineData) (x : BitVec 64) : List (BitVec 64 × Nat) := [(cellA m x, 24), (gElemA m x, 8)]

/-- A column's reads are memory, apart from what the task writes, in bounds. -/
structure RdOk (m : MachineData) (x : BitVec 64) : Prop where
  pg : x >>> 16 < npOf m → (fixL m ++ [(pageA m x, 24)]).Pairwise Ap ∧ MN m.dmem (pageA m x, 24) ∧
    offOf x < word m.dmem (pageA m x + BitVec.ofNat 64 16)
  z32 : ¬x >>> 16 < npOf m → zA.toNat < 2 ^ 32
  cnt : cntOf m x < gpLen m
  rd : (fixL m ++ rdL m x).Pairwise Ap
  rdM : AllOf (MN m.dmem) (rdL m x)

/-- A column a task writes: task `i`, chunk `c` of its block, column `j` below the common length. -/
def Vld (m : MachineData) (i c j : Nat) : Prop :=
  sOf m ≤ i ∧ i < eOf m ∧ (loOf m i).toNat ≤ c ∧ c < (hiOf m i).toNat ∧ j < (mlen m (BitVec.ofNat 64 c)).toNat

/-- The precondition: `blocks` nonzero, `n * e` not wrapping (`block`'s product); the views' chunks inside their
buffers; every column's reads in bounds (the Rust panics otherwise); the regions (each buffer's words of the range)
memory, apart, not wrapping; RSP as at a call. -/
structure Pre (m : MachineData) : Prop where
  nb0 : nbOf m ≠ 0
  ov : (nOf m).toNat * eOf m < 2 ^ 64
  kLo : 184 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  fix : (fixL m).Pairwise Ap
  fixM : AllOf (MN m.dmem) (fixL m)
  geo : ∀ k < 3, ∀ c : BitVec 64, c < cntK m k → (widthK m k).toNat * c.toNat < (lenK m k).toNat
  rd : ∀ i c j, Vld m i c j → RdOk m (idxOf (BitVec.ofNat 64 c) j)

/-- Column `j` of chunk `c` written. -/
def W (m : MachineData) (d : DataMem) (c j : Nat) : Prop :=
  ∀ k < 3, word d (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) = val m k (idxOf (BitVec.ofNat 64 c) j)

/-- What the task writes: the three buffers' words of the range, the frame below the return address. -/
def Frm (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (spA m 0) (spN m 0) p ∨ InRange (spA m 1) (spN m 1) p ∨
    InRange (spA m 2) (spN m 2) p ∨ InRange (B m) 184 p

/-- The postcondition: every column of the range written; nothing else but the range's words and the frame;
the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i c j, Vld m i c j → W m m'.dmem c j) ∧ SameOutside m.dmem m'.dmem (Frm m) ∧ Saved m m'

/-- `(i', c', j')` before `(i, c, j)`. -/
def lexLt (i c j i' c' j' : Nat) : Prop := i' < i ∨ (i' = i ∧ (c' < c ∨ (c' = c ∧ j' < j)))
/-- Every column before `(i, c, j)` written. -/
def Done (m : MachineData) (d : DataMem) (i c j : Nat) : Prop :=
  ∀ i' c' j', Vld m i' c' j' → lexLt i c j i' c' j' → W m d c' j'

/-- What every point keeps: the locals, the pushes, the return address, memory's domain, DF. -/
structure Fix (m d : MachineData) : Prop where
  s16 : word d.dmem (B m + BitVec.ofNat 64 16) = pOf m
  s24 : word d.dmem (B m + BitVec.ofNat 64 24) = bPOf m
  s32 : word d.dmem (B m + BitVec.ofNat 64 32) = nPOf m
  s40 : word d.dmem (B m + BitVec.ofNat 64 40) = m.regs.get64 .rdx
  push : ∀ p ∈ pushL, word d.dmem (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word d.dmem (B m + BitVec.ofNat 64 184) = word m.dmem (rspOf m)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df
  fr : SameOutside m.dmem d.dmem (Frm m)

/-- At the task head, task `i`. -/
structure T (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 18)
  ge : sOf m ≤ i
  lt : i < eOf m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  fix : Fix m st.data
  done : Done m st.data.dmem i 0 0

/-- At `block`'s entry for task `i`. -/
structure AtBlk (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label blkL
  ret : retOf st.data = Host.addrOf (k + 26)
  ge : sOf m ≤ i
  lt : i < eOf m
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 i
  rsi : st.data.regs.get64 .rsi = nOf m
  rdx : st.data.regs.get64 .rdx = nbOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  s48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 i
  fix : Fix m st.data
  done : Done m st.data.dmem i 0 0

/-- Back from `block`: task `i`'s chunks. -/
structure A26 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  ge : sOf m ≤ i
  lt : i < eOf m
  rax : st.data.regs.get64 .rax = loOf m i
  rdx : st.data.regs.get64 .rdx = hiOf m i
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  s48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 i
  fix : Fix m st.data
  done : Done m st.data.dmem i 0 0

/-- The chunk loop's registers and locals, task `i`, chunk `c`. -/
structure CR (m : MachineData) (i c : Nat) (d : MachineData) : Prop where
  rax : d.regs.get64 .rax = BitVec.ofNat 64 c
  rdx : d.regs.get64 .rdx = hiOf m i
  rdi : d.regs.get64 .rdi = BitVec.ofNat 64 c <<< 12
  rsi : d.regs.get64 .rsi = capOf m
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  s48 : word d.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 i
  s56 : word d.dmem (B m + BitVec.ofNat 64 56) = dBOf m

/-- At the chunk head, task `i`, chunk `c`. -/
structure C (k : Nat) (m : MachineData) (i c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  ge : sOf m ≤ i
  lt : i < eOf m
  lo : (loOf m i).toNat ≤ c
  hi : c < (hiOf m i).toNat
  regs : CR m i c st.data
  fix : Fix m st.data
  done : Done m st.data.dmem i c 0

/-- The column loop's registers, chunk `c`, column `j`. -/
structure JR (m : MachineData) (c j : Nat) (d : MachineData) : Prop where
  r8 : d.regs.get64 .r8 = mlen m (BitVec.ofNat 64 c)
  r9 : d.regs.get64 .r9 = cptr m 0 (BitVec.ofNat 64 c)
  r10 : d.regs.get64 .r10 = cptr m 1 (BitVec.ofNat 64 c)
  r11 : d.regs.get64 .r11 = cptr m 2 (BitVec.ofNat 64 c)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 j
  rbp : d.regs.get64 .rbp = memOf m
  r15 : d.regs.get64 .r15 = gpOf m

/-- At the column head, task `i`, chunk `c`, column `j`. -/
structure J (k : Nat) (m : MachineData) (i c j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  ge : sOf m ≤ i
  lt : i < eOf m
  lo : (loOf m i).toNat ≤ c
  hi : c < (hiOf m i).toNat
  jlt : j < (mlen m (BitVec.ofNat 64 c)).toNat
  regs : CR m i c st.data
  jr : JR m c j st.data
  fix : Fix m st.data
  done : Done m st.data.dmem i c j

/-- At the chunk's end, task `i`, chunk `c` written. -/
structure E115 (k : Nat) (m : MachineData) (i c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 115)
  ge : sOf m ≤ i
  lt : i < eOf m
  lo : (loOf m i).toNat ≤ c
  hi : c < (hiOf m i).toNat
  regs : CR m i c st.data
  fix : Fix m st.data
  done : Done m st.data.dmem i (c + 1) 0

/-- At the task's end, task `i` written. -/
structure E120 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 120)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  s48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 i
  fix : Fix m st.data
  done : Done m st.data.dmem (i + 1) 0 0

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data


/-! ## Helpers -/

omit [XHostV] in
theorem b_add (m : MachineData) : B m + BitVec.ofNat 64 184 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem b_nat {m : MachineData} (h : 184 ≤ (rspOf m).toNat) : (B m).toNat + 184 = (rspOf m).toNat := by
  unfold B
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem pwg {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {i j : Nat} (hij : i < j)
    (hj : j < l.length) : R (l[i]'(by omega)) (l[j]'hj) :=
  List.pairwise_iff_getElem.mp h i j (by omega) hj hij

theorem fixAp {m : MachineData} (hpre : Pre m) {i j : Nat} (hij : i < j) (hj : j < 12) :
    Ap ((fixL m)[i]'(by simp only [fixL, List.length_cons, List.length_nil]; omega))
      ((fixL m)[j]'(by simp only [fixL, List.length_cons, List.length_nil]; omega)) :=
  pwg hpre.fix hij (by simp only [fixL, List.length_cons, List.length_nil]; omega)

theorem fixMN {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 12) :
    MN m.dmem ((fixL m)[i]'(by simp only [fixL, List.length_cons, List.length_nil]; omega)) :=
  mem_of_allOf hpre.fixM (List.getElem_mem _)

theorem done0 {m : MachineData} {d : DataMem} : Done m d (sOf m) 0 0 := fun i' c' j' hv hl => by
  obtain ⟨h1, -⟩ := hv
  unfold lexLt at hl
  omega

/-- The frame's writes after the entry: `block`'s return slot, the loop's locals. -/
def SW (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 8) 8 q ∨ InRange (B m + BitVec.ofNat 64 48) 88 q

omit [XHostV] in
/-- A walk's writes in those slots lie in them. -/
theorem inSW {m : MachineData} {env : Env} {lim : List (Nat × Nat × Nat)}
    (hall : lim.all (fun p => p.1 == 0 && ((decide (8 ≤ p.2.1) && decide (p.2.2 ≤ 16)) ||
      (decide (48 ≤ p.2.1) && decide (p.2.2 ≤ 136)))) = true)
    (hb0 : env.regions[0]? = some (B m, 192)) (hk : NoWrap (B m) 192) :
    ∀ q, (∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
      SW m q := by
  intro q ⟨p, hp, b, sz, hb, h1, h2⟩
  have hq := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
  obtain ⟨h0, hr⟩ := hq
  rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  unfold NoWrap at hk
  rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
  · exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
  · exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)

omit [XHostV] in
theorem sw_frm {m : MachineData} {q : BitVec 64} (hk : NoWrap (B m) 192) (h : SW m q) : InRange (B m) 184 q := by
  rcases h with h | h
  · exact h.widen (by decide) (hk.mono (by decide)) (by decide)
  · exact h.widen (by decide) (hk.mono (by decide)) (by decide)

/-- A word of the frame outside those slots. -/
theorem sw_word {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h : SameOutside d d' (SW m)) {o : Nat}
    (ho : o + 8 ≤ 8 ∨ (16 ≤ o ∧ o + 8 ≤ 48) ∨ (136 ≤ o ∧ o + 8 ≤ 192)) :
    word d' (B m + BitVec.ofNat 64 o) = word d (B m + BitVec.ofNat 64 o) := by
  have hk := (fixMN hpre (i := 0) (by decide)).2
  change NoWrap (B m) 192 at hk
  unfold NoWrap at hk
  exact h.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega

/-- What every point keeps survives writes in those slots. -/
theorem fix_sw {m : MachineData} (hpre : Pre m) {d d' : MachineData} (hF : Fix m d)
    (h : SameOutside d.dmem d'.dmem (SW m)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Fix m d' := by
  have hkB := (fixMN hpre (i := 0) (by decide)).2
  change NoWrap (B m) 192 at hkB
  refine ⟨(sw_word hpre h (by omega)).trans hF.s16, (sw_word hpre h (by omega)).trans hF.s24,
    (sw_word hpre h (by omega)).trans hF.s32, (sw_word hpre h (by omega)).trans hF.s40, fun p hp => ?_,
    (sw_word hpre h (by omega)).trans hF.retS, hF.kept.trans hk, hdf.trans hF.df,
    (hF.fr.trans h).mono fun q hq => ?_⟩
  · have hb : 136 ≤ p.2 ∧ p.2 + 8 ≤ 192 := by
      simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (sw_word hpre h (.inr (.inr hb))).trans (hF.push p hp)
  · rcases hq with hq | hq
    · exact hq
    · exact .inr (.inr (.inr (sw_frm hkB hq)))

omit [XHostV] in
theorem mlen_le (m : MachineData) (x : BitVec 64) :
    (mlen m x).toNat ≤ (clen m 0 x).toNat ∧ (mlen m x).toNat ≤ (clen m 1 x).toNat ∧
      (mlen m x).toNat ≤ (clen m 2 x).toNat := by
  unfold mlen
  simp only [BitVec.lt_def]
  split <;> split <;> omega

omit [XHostV] in
theorem clen_pos {m : MachineData} {k : Nat} {x : BitVec 64}
    (hg : x < cntK m k → (widthK m k).toNat * x.toNat < (lenK m k).toNat) (h : 0 < (clen m k x).toNat) :
    x < cntK m k ∧ (widthK m k).toNat * x.toNat + (clen m k x).toNat ≤ (lenK m k).toNat ∧
      (clen m k x).toNat ≤ (widthK m k).toNat := by
  unfold clen at h ⊢
  by_cases hc : x < cntK m k
  · have hw := hg hc
    have hs : (lenK m k - startK m k x).toNat = (lenK m k).toNat - (widthK m k).toNat * x.toNat := by
      unfold startK
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := (lenK m k).isLt; omega)]; omega),
        BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := (lenK m k).isLt; omega)]
    simp only [hc, ↓reduceIte, BitVec.lt_def] at h ⊢
    refine ⟨trivial, ?_⟩
    split <;> omega
  · simp only [hc, ↓reduceIte] at h
    exact absurd h (by decide)

omit [XHostV] in
theorem lo_nat {m : MachineData} (hov : (nOf m).toNat * eOf m < 2 ^ 64) {i : Nat} (hi : i ≤ eOf m) :
    (loOf m i).toNat = (nOf m).toNat * i / (nbOf m).toNat := by
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hni : (nOf m).toNat * i ≤ (nOf m).toNat * eOf m := Nat.mul_le_mul_left _ hi
  unfold loOf
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

omit [XHostV] in
theorem hi_lo (m : MachineData) (i : Nat) : hiOf m i = loOf m (i + 1) := by
  unfold hiOf loOf
  rw [BitVec.ofNat_add]
  rfl

omit [XHostV] in
/-- Task `i`'s first word, monotone in `i` up to `e`. -/
theorem wLo_mono {m : MachineData} (hov : (nOf m).toNat * eOf m < 2 ^ 64) {i i' k : Nat} (h : i ≤ i')
    (h' : i' ≤ eOf m) : wLo m i k ≤ wLo m i' k := by
  unfold wLo
  rw [lo_nat hov (by omega), lo_nat hov h']
  have := Nat.mul_le_mul_left (widthK m k).toNat
    (Nat.div_le_div_right (c := (nbOf m).toNat) (Nat.mul_le_mul_left (nOf m).toNat h))
  omega

/-- Column `j` of chunk `c` of buffer `k`, in the range's words. -/
theorem geoW {m : MachineData} (hpre : Pre m) {i c j k : Nat} (hv : Vld m i c j) (hk : k < 3) :
    (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) =
        spA m k + BitVec.ofNat 64 (8 * ((widthK m k).toNat * c + j - wLo m (sOf m) k)) ∧
      8 * ((widthK m k).toNat * c + j - wLo m (sOf m) k) + 8 ≤ spN m k ∧
      wLo m (sOf m) k ≤ (widthK m k).toNat * c + j ∧ j < (widthK m k).toNat := by
  obtain ⟨hs, he, hlo, hc, hj⟩ := hv
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (hiOf m i).isLt
  have hcn : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  have hml := mlen_le m (BitVec.ofNat 64 c)
  have h3 : (mlen m (BitVec.ofNat 64 c)).toNat ≤ (clen m k (BitVec.ofNat 64 c)).toNat := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact hml.1
    · exact hml.2.1
    · exact hml.2.2
  have hpos : 0 < (clen m k (BitVec.ofNat 64 c)).toNat := by omega
  obtain ⟨hlt, hle, hwle⟩ := clen_pos (hpre.geo k hk _) hpos
  rw [hcn] at hle
  have hlo' : wLo m (sOf m) k ≤ wLo m i k := wLo_mono hpre.ov hs (by omega)
  have hhi : wLo m (i + 1) k ≤ wLo m (eOf m) k := wLo_mono hpre.ov he (Nat.le_refl _)
  rw [hi_lo] at hc
  have hA : wLo m i k ≤ (widthK m k).toNat * c := by
    unfold wLo
    have := Nat.mul_le_mul_left (widthK m k).toNat hlo
    omega
  have hB : (widthK m k).toNat * c + j + 1 ≤ wLo m (i + 1) k := by
    unfold wLo
    have := Nat.mul_le_mul_left (widthK m k).toNat (show c + 1 ≤ (loOf m (i + 1)).toNat by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hx : (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) =
      baseK m k + BitVec.ofNat 64 (8 * ((widthK m k).toNat * c + j)) := by
    unfold cptr startK
    simp only [hlt, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hlen := (lenK m k).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hcn]
    rw [show (8 : BitVec 64).toNat = 8 from rfl]
    generalize (widthK m k).toNat * c = P at *
    omega
  refine ⟨?_, by unfold spN; omega, by omega, by omega⟩
  rw [hx, spA, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- A buffer's apartness and map, from the precondition. -/
theorem bufF {m : MachineData} (hpre : Pre m) {k : Nat} (hk : k < 3) :
    Apart (B m) 192 (spA m k) (spN m k) ∧ NoWrap (spA m k) (spN m k) ∧
      Mapped m.dmem (spA m k) (spN m k) := by
  have ha := fixAp hpre (i := 0) (j := 9 + k) (by omega) (by omega)
  have hm := fixMN hpre (i := 9 + k) (by omega)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> exact ⟨ha, hm.2, hm.1⟩

/-- A buffer word survives writes in those slots. -/
theorem w_sw {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h : SameOutside d d' (SW m)) {c j : Nat}
    (hv : ∃ i, Vld m i c j) (hw : W m d c j) : W m d' c j := fun k hk => by
  obtain ⟨i, hv'⟩ := hv
  obtain ⟨he, -, -, -⟩ := geoW hpre hv' hk
  obtain ⟨hap, hnw, -⟩ := bufF hpre hk
  have hkB := (fixMN hpre (i := 0) (by decide)).2
  change NoWrap (B m) 192 at hkB
  rw [← hw k hk, he]
  exact h.word fun t ht hq => (Apart.notIn hap hkB hnw (n := 184) (by decide)
    (by obtain ⟨-, h2, -, -⟩ := geoW hpre hv' hk; omega) ht) (sw_frm hkB hq)

/-- The fixed regions' facts the steps use. -/
structure FF (m : MachineData) : Prop where
  kB : Mapped m.dmem (B m) 192 ∧ NoWrap (B m) 192
  kC : Mapped m.dmem (clOf m) 32 ∧ NoWrap (clOf m) 32
  kN : Mapped m.dmem (nPOf m) 8 ∧ NoWrap (nPOf m) 8
  kBP : Mapped m.dmem (bPOf m) 8 ∧ NoWrap (bPOf m) 8
  kP : Mapped m.dmem (pOf m) 16 ∧ NoWrap (pOf m) 16
  kD : Mapped m.dmem (dBOf m) 96 ∧ NoWrap (dBOf m) 96
  kCap : Mapped m.dmem (capOf m) 16 ∧ NoWrap (capOf m) 16
  kMem : Mapped m.dmem (memOf m) 24 ∧ NoWrap (memOf m) 24
  kGp : Mapped m.dmem (gpOf m) 24 ∧ NoWrap (gpOf m) 24
  bC : Apart (B m) 192 (clOf m) 32
  bN : Apart (B m) 192 (nPOf m) 8
  bBP : Apart (B m) 192 (bPOf m) 8
  bP : Apart (B m) 192 (pOf m) 16
  bD : Apart (B m) 192 (dBOf m) 96
  bCap : Apart (B m) 192 (capOf m) 16
  bMem : Apart (B m) 192 (memOf m) 24
  bGp : Apart (B m) 192 (gpOf m) 24
  nBP : Apart (nPOf m) 8 (bPOf m) 8
  dCap : Apart (dBOf m) 96 (capOf m) 16

theorem ff {m : MachineData} (hpre : Pre m) : FF m :=
  ⟨fixMN hpre (i := 0) (by decide), fixMN hpre (i := 1) (by decide), fixMN hpre (i := 2) (by decide),
    fixMN hpre (i := 3) (by decide), fixMN hpre (i := 4) (by decide), fixMN hpre (i := 5) (by decide),
    fixMN hpre (i := 6) (by decide), fixMN hpre (i := 7) (by decide), fixMN hpre (i := 8) (by decide),
    fixAp hpre (i := 0) (j := 1) (by decide) (by decide), fixAp hpre (i := 0) (j := 2) (by decide) (by decide),
    fixAp hpre (i := 0) (j := 3) (by decide) (by decide), fixAp hpre (i := 0) (j := 4) (by decide) (by decide),
    fixAp hpre (i := 0) (j := 5) (by decide) (by decide), fixAp hpre (i := 0) (j := 6) (by decide) (by decide),
    fixAp hpre (i := 0) (j := 7) (by decide) (by decide), fixAp hpre (i := 0) (j := 8) (by decide) (by decide),
    fixAp hpre (i := 2) (j := 3) (by decide) (by decide), fixAp hpre (i := 5) (j := 6) (by decide) (by decide)⟩

/-- A word of a region apart from the frame and the buffers keeps its value. -/
theorem keepW {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Frm m)) {a : BitVec 64}
    {n o : Nat} (hB : Apart (B m) 192 a n) (h0 : Apart (spA m 0) (spN m 0) a n)
    (h1 : Apart (spA m 1) (spN m 1) a n) (h2 : Apart (spA m 2) (spN m 2) a n)
    (ha : NoWrap a n) (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  obtain ⟨-, n0, -⟩ := bufF hpre (k := 0) (by decide)
  obtain ⟨-, n1, -⟩ := bufF hpre (k := 1) (by decide)
  obtain ⟨-, n2, -⟩ := bufF hpre (k := 2) (by decide)
  have nB := (fixMN hpre (i := 0) (by decide)).2
  change NoWrap (B m) 192 at nB
  exact hf.word fun j hj => by
    rintro (h | h | h | h)
    · exact Apart.notIn h0 n0 ha (n := spN m 0) (Nat.le_refl _) ho hj h
    · exact Apart.notIn h1 n1 ha (n := spN m 1) (Nat.le_refl _) ho hj h
    · exact Apart.notIn h2 n2 ha (n := spN m 2) (Nat.le_refl _) ho hj h
    · exact Apart.notIn hB nB ha (n := 184) (by decide) ho hj h

/-! ## The entry -/

/-- **The entry**: an empty range returns; else the task head at `s`. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ T k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have hF := ff hpre
  have k0 := hF.kB.2
  unfold NoWrap at k0
  let E := Env.ofMachine m [(B m, 192), (clOf m, 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1, hF.kB.2⟩, ⟨hF.kC.1, hF.kC.2⟩, trivial⟩ (by simp [E, hF.bC])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 184).trans (b_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 32 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hF.kC.1 ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hrg⟩, h16⟩, h24⟩, h32⟩, h40⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hax, hsp1⟩ := hrg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 192) (lo := 40) (hi := 184) rfl
      (hF.kB.2.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun i c j hv => absurd hv.2.1 (by have := hv.1; omega), hf.mono fun p h => .inr (.inr (.inr
      (h.widen (by decide) (hF.kB.2.mono (by decide)) (by decide)))), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 184 8).eval E = E.load 0 184 8 from rfl, load_eq (r := 0) rfl hF.kB.1 (by decide),
        b_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 192) rfl 192).trans ?_
      rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 192 → word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 192) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 192) (lo := 16) (hi := 184) rfl
      (hF.kB.2.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ hax).trans (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 16),
      ⟨?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df, hf.mono fun q h => .inr (.inr (.inr
        (h.widen (by decide) (hF.kB.2.mono (by decide)) (by decide))))⟩, done0⟩
    · rw [hw0 16 (by decide), h16]; exact hl1 24 (by decide)
    · rw [hw0 24 (by decide), h24]; exact hl1 16 (by decide)
    · rw [hw0 32 (by decide), h32]; exact hl1 8 (by decide)
    · rw [hw0 40 (by decide), h40]; rfl
    · have hb : p.2 + 8 ≤ 192 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, b_add]
      rfl

/-! ## The task head and back from `block` -/

theorem done_sw {m : MachineData} (hpre : Pre m) {d d' : DataMem} (h : SameOutside d d' (SW m)) {i c j : Nat}
    (hD : Done m d i c j) : Done m d' i c j := fun _ _ _ hv hl => w_sw hpre h ⟨_, hv⟩ (hD _ _ _ hv hl)

theorem done_eq {m : MachineData} {d d' : DataMem} (h : d' = d) {i c j : Nat} (hD : Done m d i c j) :
    Done m d' i c j := h ▸ hD

omit [XHostV] in
theorem fix_eq {m d d' : MachineData} (hF : Fix m d) (h : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Fix m d' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hF
  exact ⟨h ▸ a1, h ▸ a2, h ▸ a3, h ▸ a4, fun p hp => h ▸ a5 p hp, h ▸ a6, h ▸ a7, hdf.trans a8, h ▸ a9⟩

/-- A region's words, from what every point keeps (its index in `fixL`). -/
theorem keepI {m d : MachineData} (hpre : Pre m) (hF : Fix m d) {i : Nat} (hi1 : 1 ≤ i) (hi : i < 9) {o : Nat}
    (ho : o + 8 ≤ ((fixL m)[i]'(by simp only [fixL, List.length_cons, List.length_nil]; omega)).2) :
    word d.dmem (((fixL m)[i]'(by simp only [fixL, List.length_cons, List.length_nil]; omega)).1 + BitVec.ofNat 64 o) =
      word m.dmem (((fixL m)[i]'(by simp only [fixL, List.length_cons, List.length_nil]; omega)).1 +
        BitVec.ofNat 64 o) :=
  keepW hpre hF.fr (fixAp hpre (i := 0) (j := i) (by omega) (by omega))
    (fixAp hpre (i := i) (j := 9) (by omega) (by decide)).symm (fixAp hpre (i := i) (j := 10) (by omega) (by decide)).symm
    (fixAp hpre (i := i) (j := 11) (by omega) (by decide)).symm (fixMN hpre (i := i) (by omega)).2 ho

/-- **The task head**: `block`'s arguments, the call. -/
theorem toBlk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : T k m i st) : Eventually (stepX) (AtBlk k m i) st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have k0 := hF.kB.2
  let E := Env.ofMachine st.data [(B m, 192), (nPOf m, 8), (bPOf m, 8)] (fun _ => 0) (Host.addrOf (k + 26)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, ⟨hF.kN.1.of_kept hkd, hF.kN.2⟩,
    ⟨hF.kBP.1.of_kept hkd, hF.kBP.2⟩, trivial⟩ (by simp [E, hF.bN, hF.bBP, hF.nBP])
  have hl0 : ∀ o, o + 8 ≤ 192 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) ho
  have hm : Match E SO st.data := by
    have h0 : Match E (init [192, 8, 8] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 32 8 = E.base 1 + BitVec.ofInt 64 0
      rw [hl0 32 (by decide), hH.fix.s32, Env.base_eq (b := nPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 0 24 8 = E.base 2 + BitVec.ofInt 64 0
      rw [hl0 24 (by decide), hH.fix.s24, Env.base_eq (b := bPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hrg, h48⟩, hww⟩, hr⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hdi, hsi, hdx, hsp⟩ := hrg
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hpc'' : st'.pc = Labels.label blkL ∧ retOf st'.data = Host.addrOf (k + 26) := hpc'
  have hf : SameOutside st.data.dmem st'.data.dmem (SW m) :=
    (hm'.sameOutside_within hwf hww).mono (inSW (by decide) rfl k0)
  have hn := keepI hpre hH.fix (i := 2) (by decide) (by decide) (o := 0) (Nat.le_refl _)
  have hb := keepI hpre hH.fix (i := 3) (by decide) (by decide) (o := 0) (Nat.le_refl _)
  simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_zero] at hn hb
  refine ⟨hpc''.1, hpc''.2, hH.ge, hH.lt, (hm'.regs .rdi _ hdi).trans hH.rax,
    (hm'.regs .rsi _ hsi).trans ((load_eq (r := 1) rfl (hF.kN.1.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hn)),
    (hm'.regs .rdx _ hdx).trans ((load_eq (r := 2) rfl (hF.kBP.1.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hb)),
    (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 8), ?_, fix_sw hpre hH.fix hf (hm'.kept hwf) hm'.df,
    done_sw hpre hf hH.done⟩
  rw [hm'.word hwf (r := 0) (sz := 192) (by rw [hr]; rfl) rfl (by decide), h48]
  exact hH.rax

/-- **`block`'s precondition**. -/
theorem blkPre {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : AtBlk k m i st) :
    Block.Pre st.data := by
  have hF := ff hpre
  refine ⟨by rw [hH.rdx]; exact hpre.nb0, ?_, ?_⟩
  · rw [hH.rsp]
    exact (hF.kB.1.shift (by decide)).of_kept hH.fix.kept
  · rw [hH.rsp]
    exact hF.kB.2.shift (by decide) (by decide)

/-- **Back from `block`**. -/
theorem a26_of {k : Nat} {m : MachineData} {i : Nat} {st1 st2 : MachineState} (hH : AtBlk k m i st1)
    (hpc2 : st2.pc = Host.addrOf (k + 26)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : Block.Post st1.data st2.data) : A26 k m i st2 := by
  obtain ⟨hax, hdx, hd, -, -, hdf⟩ := hQ
  refine ⟨hpc2, hH.ge, hH.lt, by rw [hax, hH.rsi, hH.rdi, hH.rdx]; rfl, by rw [hdx, hH.rsi, hH.rdi, hH.rdx]; rfl,
    hsp2.trans (by rw [hH.rsp, BitVec.add_assoc]; rfl), by rw [hd]; exact hH.s48, fix_eq hH.fix hd hdf,
    by rw [hd]; exact hH.done⟩

theorem done_lo {m : MachineData} {d : DataMem} {i : Nat} (hD : Done m d i 0 0) :
    Done m d i (loOf m i).toNat 0 := fun i' c' j' hv hl => hD i' c' j' hv (by
  unfold lexLt at hl ⊢
  rcases hl with h | ⟨rfl, h⟩
  · exact .inl h
  · exfalso
    obtain ⟨-, -, h3, -, -⟩ := hv
    omega)

theorem done_empty {m : MachineData} {d : DataMem} {i : Nat} (hD : Done m d i 0 0)
    (he : (hiOf m i).toNat ≤ (loOf m i).toNat) : Done m d (i + 1) 0 0 := fun i' c' j' hv hl => by
  unfold lexLt at hl
  rcases Nat.lt_or_ge i' i with h | h
  · exact hD i' c' j' hv (.inl h)
  · obtain ⟨-, -, h3, h4, -⟩ := hv
    have : i' = i := by omega
    subst this
    omega

theorem done_last {m : MachineData} {d : DataMem} {i c : Nat} (hD : Done m d i (c + 1) 0)
    (he : c + 1 = (hiOf m i).toNat) : Done m d (i + 1) 0 0 := fun i' c' j' hv hl => hD i' c' j' hv (by
  unfold lexLt at hl ⊢
  rcases Nat.lt_or_ge i' i with h | h
  · exact .inl h
  · have : i' = i := by omega
    subst this
    obtain ⟨-, -, -, h4, -⟩ := hv
    omega)

omit [XHostV] in
theorem shl12 (c : Nat) : BitVec.ofNat 64 c <<< 12 + BitVec.ofNat 64 4096 = BitVec.ofNat 64 (c + 1) <<< 12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **Back from `block`**: an empty block ends the task, else the chunk head at its first chunk. -/
theorem postBlk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : A26 k m i st) :
    Eventually (stepX) (fun st' => C k m i (loOf m i).toNat st' ∨ E120 k m i st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have k0 := hF.kB.2
  let E := Env.ofMachine st.data [(B m, 192), (pOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, ⟨hF.kP.1.of_kept hkd, hF.kP.2⟩, trivial⟩
    (by simp [E, hF.bP])
  have hm : Match E SP st.data := by
    have h0 : Match E (init [192, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 0 16 8 = E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) (by decide), hH.fix.s16, Env.base_eq (b := pOf m) (n := 16) rfl]
    exact (BitVec.add_zero _).symm
  have hok := wP_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hk0, hsp0⟩, hm0⟩, hk1⟩, hrg⟩, h56⟩, hww⟩, hr⟩ := hok
  simp only [keepR, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk0 hk1 hrg
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E = b →
      (b = true ↔ (hiOf m i).toNat ≤ (loOf m i).toNat) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rax).eval E = _ from hH.rax, show (Sym.reg .rdx).eval E = _ from hH.rdx]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  have hlo : BitVec.ofNat 64 (loOf m i).toNat = loOf m i :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (loOf m i).isLt])
  refine walk_then hp wP hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have he := (hc _ hc'.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', hH.ge, hH.lt, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 16), by rw [hd]; exact hH.s48,
      fix_eq hH.fix hd hm'.df, by rw [hd]; exact done_empty hH.done he⟩
  · have hlt : (loOf m i).toNat < (hiOf m i).toNat := by
      have := hc _ hc'.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (SW m) :=
      (hm'.sameOutside_within hwf hww).mono (inSW (by decide) rfl k0)
    have hcp := keepI hpre hH.fix (i := 4) (by decide) (by decide) (o := 8) (Nat.le_refl _)
    have hdb := keepI hpre hH.fix (i := 4) (by decide) (by decide) (o := 0) (by decide : 0 + 8 ≤ 16)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_zero] at hcp hdb
    obtain ⟨hax, hdx⟩ := hk1
    obtain ⟨hsi, hdi, hsp⟩ := hrg
    refine ⟨hpc', hH.ge, hH.lt, Nat.le_refl _, hlt, ⟨(hm'.regs .rax _ hax).trans (hH.rax.trans hlo.symm),
      (hm'.regs .rdx _ hdx).trans hH.rdx, ?_, (hm'.regs .rsi _ hsi).trans
        ((load_eq (r := 1) rfl (hF.kP.1.of_kept hkd) (by decide)).trans hcp),
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 16), ?_, ?_⟩, fix_sw hpre hH.fix hf (hm'.kept hwf) hm'.df,
      done_sw hpre hf (done_lo hH.done)⟩
    · rw [hm'.regs .rdi _ hdi]
      show BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 12) = _
      rw [hH.rax, ← hlo]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 12) = 12 from rfl]
      simp only [hlo]
    · have hf56 := hm'.sameOutside_range hwf hww (r := 0) (sz := 192) (lo := 56) (hi := 64) rfl
        (k0.mono (by decide)) (by decide)
      have k1 := k0
      unfold NoWrap at k1
      rw [hf56.word fun j hj => by range_omega]
      exact hH.s48
    · rw [hm'.word hwf (r := 0) (sz := 192) (by rw [hr]; rfl) rfl (by decide), h56]
      exact (load_eq (r := 1) rfl (hF.kP.1.of_kept hkd) (by decide)).trans (by rw [BitVec.add_zero]; exact hdb)

/-! ## The chunk's and the task's ends -/

omit [XHostV] in
theorem bv_beq_ofNat {x : Nat} (hx : x < 2 ^ 64) (y : BitVec 64) : (BitVec.ofNat 64 x == y) = decide (x = y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  · intro h
    rw [h]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt y.isLt])

/-- **The chunk's end**: the next chunk, or the task's end. -/
theorem chunkEnd {k : Nat} (hp : Placed code k) {m : MachineData} {i c : Nat} (st : MachineState)
    (hH : E115 k m i c st) :
    Eventually (stepX) (fun st' => C k m i (c + 1) st' ∨ E120 k m i st') st := by
  have hhi := hH.hi
  have hlo := hH.lo
  have h64 : c + 1 < 2 ^ 64 := by have := (hiOf m i).isLt; omega
  let E := Env.ofMachine st.data [] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of trivial List.Pairwise.nil
  have hm : Match E (init [] []) st.data := match_ofMachine trivial trivial trivial trivial trivial
  have hok := wF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hrg, hkp⟩, hm0⟩ := hok
  simp only [keepR, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg hkp
  obtain ⟨hax, hdi⟩ := hrg
  obtain ⟨hdx, hsi, hsp⟩ := hkp
  have hax' : BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1) := by
    rw [hH.regs.rax]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .rdx))).eval E =
      b → (b = true ↔ c + 1 ≠ (hiOf m i).toNat) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, show (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval E = _ from hax',
      show (Sym.reg .rdx).eval E = _ from hH.regs.rdx, bv_beq_ofNat h64]
    simp
  refine walk_then hp wF hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', hH.ge, hH.lt, by omega, by omega, ⟨(hm'.regs .rax _ hax).trans hax',
      (hm'.regs .rdx _ hdx).trans hH.regs.rdx, ?_, (hm'.regs .rsi _ hsi).trans hH.regs.rsi,
      (hm'.regs .rsp _ hsp).trans hH.regs.rsp, by rw [hd]; exact hH.regs.s48, by rw [hd]; exact hH.regs.s56⟩,
      fix_eq hH.fix hd hm'.df, by rw [hd]; exact hH.done⟩
    rw [hm'.regs .rdi _ hdi]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4096) (st.data.regs.get64 .rdi) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.regs.rdi, BitVec.add_comm, shl12]
  · have hn : c + 1 = (hiOf m i).toNat := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', hH.ge, hH.lt, (hm'.regs .rsp _ hsp).trans hH.regs.rsp, by rw [hd]; exact hH.regs.s48,
      fix_eq hH.fix hd hm'.df, by rw [hd]; exact done_last hH.done hn⟩

/-- **The task's end**: the next task, or the return. -/
theorem taskEnd {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : E120 k m i st) :
    Eventually (stepX) (fun st' => T k m (i + 1) st' ∨ Ret m st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hlt := hH.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  let E := Env.ofMachine st.data [(B m, 192)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hl0 : ∀ o, o + 8 ≤ 192 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) ho
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hrg, hm0⟩, hsp1⟩, hpush⟩, hm1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hax, hsp0⟩ := hrg
  have hax' : BinOp.apply .add .W64 (E.load 0 48 8) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
    rw [hl0 48 (by decide), hH.s48]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1))
      (.load 0 40 8))).eval E = b → (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, show (Sym.bin .add .W64 (.load 0 48 8) (.lit 1)).eval E = _ from hax',
      show (Sym.load 0 40 8).eval E = E.load 0 40 8 from rfl, hl0 40 (by decide), hH.fix.s40,
      bv_beq_ofNat (by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]
    rfl
  refine walk_then hp wT hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', by have := hH.ge; omega, by omega, (hm'.regs .rax _ hax).trans hax',
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 16), fix_eq hH.fix hd hm'.df, by rw [hd]; exact hH.done⟩
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    refine ⟨?_, ?_, ⟨fun i' c' j' hv => ?_, by rw [hd]; exact hH.fix.fr, ⟨fun r hr => ?_, by rw [hd]; exact hkd,
      hm'.df.trans hH.fix.df⟩⟩⟩
    · rw [hpc', show (Sym.load 0 184 8).eval E = E.load 0 184 8 from rfl, hl0 184 (by decide), hH.fix.retS]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp1]
      refine (eval_ptr (env := E) (sz := 192) rfl 192).trans ?_
      rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hd]
      exact hH.done i' c' j' hv (.inl (by have := hv.2.1; omega))
    · have hmem : ∃ o, (r, o) ∈ pushL := by cases r <;> simp_all [calleeSaved, pushL]
      obtain ⟨o, ho⟩ := hmem
      have hob : o + 8 ≤ 192 := by
        simp only [pushL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
        rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      rw [hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hpush _ ho)),
        show (Sym.load 0 o 8).eval E = E.load 0 o 8 from rfl, hl0 o hob]
      exact hH.fix.push _ ho

/-! ## The chunk head's templates -/

/-- The views' words in an environment: base, width, length, count. -/
structure DV (m : MachineData) (env : Env) : Prop where
  b : ∀ k < 3, env.load 1 (32 * k) 8 = baseK m k
  w : ∀ k < 3, env.load 1 (32 * k + 8) 8 = widthK m k
  l : ∀ k < 3, env.load 1 (32 * k + 16) 8 = lenK m k
  c : ∀ k < 3, env.load 1 (32 * k + 24) 8 = cntK m k

omit [XHostV] in
theorem ult_eq (x y : BitVec 64) : x.ult y = decide (x < y) := by
  by_cases h : x < y
  · rw [decide_eq_true h]; exact BitVec.ult_iff_lt.mpr h
  · rw [decide_eq_false h]; exact Bool.eq_false_iff.mpr fun h' => h (BitVec.ult_iff_lt.mp h')

omit [XHostV] in
theorem ite_ult (x y a b : BitVec 64) : (if x.ult y = true then a else b) = (if x < y then a else b) := by
  by_cases h : x < y <;> simp only [ult_eq, h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

omit [XHostV] in
theorem ite_not_ult (x y a b : BitVec 64) : (if (!x.ult y) = true then a else b) = (if x < y then b else a) := by
  by_cases h : x < y <;> simp only [ult_eq, h, decide_true, decide_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]

theorem desc_eval {m : MachineData} {env : Env} (hD : DV m env) {c : BitVec 64} (hax : env.regs .rax = c)
    {k : Nat} (hk : k < 3) : (descC k).eval env = !decide (c < cntK m k) := by
  show (!(CmpOp.apply .ult .W64 (env.regs .rax) (env.load 1 (32 * k + 24) 8))) = _
  rw [hax, hD.c k hk]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.lt_def]

theorem lenT_eval {m : MachineData} {env : Env} (hD : DV m env) {c : BitVec 64} (hax : env.regs .rax = c)
    {k : Nat} (hk : k < 3) {b : Bool} (hb : b = decide (c < cntK m k)) : (lenT k b).eval env = clen m k c := by
  unfold lenT clen startK
  cases b
  · have hn : ¬c < cntK m k := by simpa using hb.symm
    simp only [Bool.false_eq_true, ↓reduceIte, hn]
    rfl
  · have hy : c < cntK m k := by simpa using hb.symm
    simp only [↓reduceIte, hy]
    show (if CmpOp.apply .ult .W64 (env.load 1 (32 * k + 8) 8) (BinOp.apply .sub .W64 (env.load 1 (32 * k + 16) 8)
      (BinOp.apply .mul .W64 (env.load 1 (32 * k + 8) 8) (env.regs .rax))) then env.load 1 (32 * k + 8) 8 else
      BinOp.apply .sub .W64 (env.load 1 (32 * k + 16) 8) (BinOp.apply .mul .W64 (env.load 1 (32 * k + 8) 8)
        (env.regs .rax))) = _
    rw [hax, hD.w k hk, hD.l k hk]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, BitVec.lt_def, decide_eq_true_eq]

theorem ptrT_eval {m : MachineData} {env : Env} (hD : DV m env) {c : BitVec 64} (hax : env.regs .rax = c)
    {k : Nat} (hk : k < 3) {b : Bool} (hb : b = decide (c < cntK m k)) : (ptrT k b).eval env = cptr m k c := by
  unfold ptrT cptr startK
  cases b
  · have hn : ¬c < cntK m k := by simpa using hb.symm
    simp only [Bool.false_eq_true, ↓reduceIte, hn]
    rfl
  · have hy : c < cntK m k := by simpa using hb.symm
    simp only [↓reduceIte, hy]
    show BinOp.apply .add .W64 (env.load 1 (32 * k) 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
      (env.load 1 (32 * k + 8) 8) (env.regs .rax)) (BitVec.ofNat 64 8)) = _
    rw [hax, hD.w k hk, hD.b k hk]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl

theorem mlenT_eval {m : MachineData} {env : Env} (hD : DV m env) {c : BitVec 64} (hax : env.regs .rax = c)
    {b0 b1 b2 : Bool} (h0 : b0 = decide (c < cntK m 0)) (h1 : b1 = decide (c < cntK m 1))
    (h2 : b2 = decide (c < cntK m 2)) : (mlenT b0 b1 b2).eval env = mlen m c := by
  have e0 := lenT_eval hD hax (k := 0) (by decide) h0
  have e1 := lenT_eval hD hax (k := 1) (by decide) h1
  have e2 := lenT_eval hD hax (k := 2) (by decide) h2
  unfold mlenT min01T mlen
  simp only [eval_mkIte, eval_mkNot, eval_mkCmp, e0, e1, e2, CmpOp.apply, low_W64, ite_not_ult, ite_ult]

theorem testC_eval {m : MachineData} {env : Env} (hD : DV m env) {c : BitVec 64} (hax : env.regs .rax = c)
    {b0 b1 b2 : Bool} (h0 : b0 = decide (c < cntK m 0)) (h1 : b1 = decide (c < cntK m 1))
    (h2 : b2 = decide (c < cntK m 2)) : (testC b0 b1 b2).eval env = decide (mlen m c = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((mlenT b0 b1 b2).eval env) ((mlenT b0 b1 b2).eval env))
    (BitVec.ofNat 64 0) = _
  rw [mlenT_eval hD hax h0 h1 h2]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rfl

/-! ## The chunk head -/

theorem done_mlen0 {m : MachineData} {d : DataMem} {i c : Nat} (hD : Done m d i c 0)
    (h0 : (mlen m (BitVec.ofNat 64 c)).toNat = 0) : Done m d i (c + 1) 0 := fun i' c' j' hv hl => by
  unfold lexLt at hl
  rcases hl with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact hD _ _ _ hv (.inl h)
  · rcases Nat.lt_or_ge c' c with h' | h'
    · exact hD _ _ _ hv (.inr ⟨rfl, .inl h'⟩)
    · have : c' = c := by omega
      subst this
      exact absurd hv.2.2.2.2 (by omega)
  · omega

/-- **The chunk head**: the chunks' views; the column head at its first column, or the chunk's end. -/
theorem chunk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c : Nat} (st : MachineState)
    (hH : C k m i c st) : Eventually (stepX) (fun st' => J k m i c 0 st' ∨ E115 k m i c st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have k0 := hF.kB.2
  have hal := hpre.al
  have hkLo := hpre.kLo
  let E := Env.ofMachine st.data [(B m, 192), (dBOf m, 96), (capOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, ⟨hF.kD.1.of_kept hkd, hF.kD.2⟩,
    ⟨hF.kCap.1.of_kept hkd, hF.kCap.2⟩, trivial⟩ (by simp [E, hF.bD, hF.bCap, hF.dCap])
  have hl0 : ∀ o, o + 8 ≤ 192 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) ho
  have hl1 : ∀ o, o + 8 ≤ 96 → E.load 1 o 8 = word m.dmem (dBOf m + BitVec.ofNat 64 o) := fun o ho => by
    have h := keepI hpre hH.fix (i := 5) (by decide) (by decide) (o := o) ho
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 1) rfl (hF.kD.1.of_kept hkd) ho).trans h
  have hl2 : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (capOf m + BitVec.ofNat 64 o) := fun o ho => by
    have h := keepI hpre hH.fix (i := 6) (by decide) (by decide) (o := o) ho
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 2) rfl (hF.kCap.1.of_kept hkd) ho).trans h
  have hdA : ∀ k' o, dA m k' + BitVec.ofNat 64 o = dBOf m + BitVec.ofNat 64 (32 * k' + o) := fun k' o => by
    unfold dA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hDV : DV m E := ⟨fun k' hk' => (hl1 _ (by omega)).trans rfl,
    fun k' hk' => (hl1 _ (by omega)).trans (by rw [← hdA]; rfl), fun k' hk' => (hl1 _ (by omega)).trans
      (by rw [← hdA]; rfl), fun k' hk' => (hl1 _ (by omega)).trans (by rw [← hdA]; rfl)⟩
  have hax : E.regs .rax = BitVec.ofNat 64 c := hH.regs.rax
  have hm : Match E SC st.data := by
    have h0 : Match E (init [192, 96, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.regs.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    have hdS : dS.eval E = dBOf m := (hl0 56 (by decide)).trans hH.regs.s56
    refine ((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlign ?_
    · rw [hdS, Env.base_eq (b := dBOf m) (n := 96) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (dS.eval E) = _
      rw [hdS, Env.base_eq (b := dBOf m) (n := 96) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
      rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (dS.eval E)) = _
      rw [hdS, Env.base_eq (b := dBOf m) (n := 96) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.add_assoc, BitVec.add_comm]
      rfl
    · show st.data.regs.get64 .rsi = _
      rw [hH.regs.rsi, Env.base_eq (b := capOf m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := B m) (n := 192) rfl]
      have := b_nat hkLo
      show (B m).toNat % 16 = 0
      omega
  have hok := c_ok
  unfold cOk at hok
  split at hok
  next lv hlv =>
    have hall := List.all_eq_true.mp hok
    have hstop : ∀ lf ∈ lv, lf.stop = .at 85 ∨ lf.stop = .at 115 := fun lf hlf => by
      have h := hall lf hlf
      simp only [cLeafOk, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨-, b, -, hB⟩ := h
      simp only [cLeafB, Bool.and_eq_true] at hB
      obtain ⟨-, hB⟩ := hB
      by_cases h85 : (lf.stop == .at 85) = true
      · exact .inl (beq_iff_eq.mp h85)
      · simp only [h85, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hB
        exact .inr hB.1
    refine walk_cases hp hlv hwf (fun lf hlf => ?_) hH.pc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
    · rcases hstop lf hlf with h | h <;> rw [h] <;> trivial
    have h := hall lf hlf
    simp only [cLeafOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hk4, hsp⟩, hww⟩, hr⟩, hany⟩ := h
    simp only [keepR, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk4
    obtain ⟨hka, hkd', hks, hki⟩ := hk4
    rw [beq_iff_eq] at hsp
    obtain ⟨b, -, hB⟩ := List.any_eq_true.mp hany
    simp only [cLeafB, Bool.and_eq_true, List.contains_iff_mem] at hB
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, sp0⟩, sl0⟩, sp1⟩, sl1⟩, sp2⟩, sl2⟩, hrest⟩ := hB
    have hb : ∀ k' < 3, ∀ bk : Bool, (descC k', !bk) ∈ lf.conds → bk = decide (BitVec.ofNat 64 c < cntK m k') :=
      fun k' hk' bk hm => by
        have h1 := CondsOk.of_mem hc hm
        rw [desc_eval hDV hax hk'] at h1
        exact Bool.not_inj h1.symm
    have hb0 := hb 0 (by decide) _ hd0
    have hb1 := hb 1 (by decide) _ hd1
    have hb2 := hb 2 (by decide) _ hd2
    have hf : SameOutside st.data.dmem st'.data.dmem (SW m) :=
      (hm'.sameOutside_within hwf hww).mono (inSW (by decide) rfl k0)
    have hf64 := hm'.sameOutside_range hwf hww (r := 0) (sz := 192) (lo := 64) (hi := 136) rfl (k0.mono (by decide))
      (by decide)
    have k1 := k0
    unfold NoWrap at k1
    have hcr : CR m i c st'.data := ⟨(hm'.regs .rax _ hka).trans hH.regs.rax, (hm'.regs .rdx _ hkd').trans hH.regs.rdx,
      (hm'.regs .rdi _ hki).trans hH.regs.rdi, (hm'.regs .rsi _ hks).trans hH.regs.rsi,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 16), by rw [hf64.word fun j hj => by range_omega]; exact hH.regs.s48,
      by rw [hf64.word fun j hj => by range_omega]; exact hH.regs.s56⟩
    have hfix := fix_sw hpre hH.fix hf (hm'.kept hwf) hm'.df
    by_cases h85 : (lf.stop == .at 85) = true
    · simp only [h85, ↓reduceIte] at hrest
      rw [beq_iff_eq.mp h85] at hpc'
      refine .done _ (.inl ?_)
      simp only [Bool.and_eq_true, regsAre, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq,
        List.contains_iff_mem] at hrest
      obtain ⟨htc, h8, h9, h10, h11, h12, hbp, h15⟩ := hrest
      have ht := CondsOk.of_mem hc htc
      rw [testC_eval hDV hax hb0 hb1 hb2] at ht
      have hne : mlen m (BitVec.ofNat 64 c) ≠ 0 := by simpa using ht
      refine ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, ?_, hcr, ⟨(hm'.regs .r8 _ h8).trans (mlenT_eval hDV hax hb0 hb1 hb2),
        (hm'.regs .r9 _ h9).trans (ptrT_eval hDV hax (by decide) hb0),
        (hm'.regs .r10 _ h10).trans (ptrT_eval hDV hax (by decide) hb1),
        (hm'.regs .r11 _ h11).trans (ptrT_eval hDV hax (by decide) hb2), (hm'.regs .r12 _ h12).trans rfl,
        (hm'.regs .rbp _ hbp).trans ((hl2 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)),
        (hm'.regs .r15 _ h15).trans (hl2 8 (by decide))⟩, hfix, done_sw hpre hf hH.done⟩
      rcases Nat.eq_zero_or_pos (mlen m (BitVec.ofNat 64 c)).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hne
      · exact h
    · refine .done _ (.inr ?_)
      simp only [h85, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hrest
      obtain ⟨h115, hz⟩ := hrest
      rw [h115] at hpc'
      have h0 : (mlen m (BitVec.ofNat 64 c)).toNat = 0 := by
        rcases hz with htc | hl
        · have ht := CondsOk.of_mem hc htc
          rw [testC_eval hDV hax hb0 hb1 hb2] at ht
          rw [of_decide_eq_true ht]
          rfl
        · have := mlenT_eval hDV hax hb0 hb1 hb2
          rw [hl] at this
          rw [← this]
          rfl
      exact ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, hcr, hfix, done_sw hpre hf (done_mlen0 hH.done h0)⟩
  next => exact absurd hok Bool.false_ne_true

/-! ## A column -/

/-- At the page branch: the column's index in R14, its page in RBX. -/
structure At92 (k : Nat) (m : MachineData) (i c j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 92)
  hJ : J k m i c j ⟨st.data, Host.addrOf (k + 85)⟩
  r14 : st.data.regs.get64 .r14 = idxOf (BitVec.ofNat 64 c) j
  rbx : st.data.regs.get64 .rbx = idxOf (BitVec.ofNat 64 c) j >>> 16
  plt : idxOf (BitVec.ofNat 64 c) j >>> 16 < npOf m

/-- At the cell: its address in R13. -/
structure At101 (k : Nat) (m : MachineData) (i c j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 101)
  hJ : J k m i c j ⟨st.data, Host.addrOf (k + 85)⟩
  r13 : st.data.regs.get64 .r13 = cellA m (idxOf (BitVec.ofNat 64 c) j)

theorem vldJ {k : Nat} {m : MachineData} {i c j : Nat} {st : MachineState} (hH : J k m i c j st) : Vld m i c j :=
  ⟨hH.ge, hH.lt, hH.lo, hH.hi, hH.jlt⟩

/-- A column's state moved to another machine with the same memory and loop registers. -/
theorem jMove {k : Nat} {m : MachineData} {i c j : Nat} {st : MachineState} (hH : J k m i c j st) {d : MachineData}
    (hd : d.dmem = st.data.dmem) (hdf : d.df = st.data.df)
    (hr : ∀ r ∈ (.r12 :: colR : List Reg64), d.regs.get64 r = st.data.regs.get64 r) :
    J k m i c j ⟨d, Host.addrOf (k + 85)⟩ := by
  have g : ∀ r ∈ (.r12 :: colR : List Reg64), d.regs.get64 r = st.data.regs.get64 r := hr
  simp only [colR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g
  obtain ⟨g12, gax, gdx, gsi, gdi, g8, g9, g10, g11, gbp, g15, gsp⟩ := g
  exact ⟨rfl, hH.ge, hH.lt, hH.lo, hH.hi, hH.jlt,
    ⟨gax.trans hH.regs.rax, gdx.trans hH.regs.rdx, gdi.trans hH.regs.rdi, gsi.trans hH.regs.rsi,
      (show rspOf d = rspOf st.data from gsp).trans hH.regs.rsp, by rw [hd]; exact hH.regs.s48,
      by rw [hd]; exact hH.regs.s56⟩,
    ⟨g8.trans hH.jr.r8, g9.trans hH.jr.r9, g10.trans hH.jr.r10, g11.trans hH.jr.r11, g12.trans hH.jr.r12,
      gbp.trans hH.jr.rbp, g15.trans hH.jr.r15⟩, fix_eq hH.fix hd hdf, by rw [hd]; exact hH.done⟩

theorem keepRegs {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {l : List Reg64}
    (h : keepR S l = true) : ∀ r ∈ l, d.regs.get64 r = env.regs r := fun r hr =>
  hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp h r hr))

omit [XHostV] in
theorem shr16 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 16) = x >>> 16 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

/-- **The page test**: the page branch, or the cell at the unwritten static. -/
theorem col0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c j : Nat} (st : MachineState)
    (hH : J k m i c j st) :
    Eventually (stepX) (fun st' => At92 k m i c j st' ∨ At101 k m i c j st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hrd := hpre.rd i c j (vldJ hH)
  let E := Env.ofMachine st.data [(memOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kMem.1.of_kept hkd, hF.kMem.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SJ0 st.data := by
    have h0 : Match E (init [24] []) st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial trivial
    refine h0.withAlias ?_
    show st.data.regs.get64 .rbp = _
    rw [hH.jr.rbp, Env.base_eq (b := memOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have hnp : E.load 0 16 8 = npOf m := by
    have h := keepI hpre hH.fix (i := 7) (by decide) (by decide) (o := 16) (by decide : 16 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 0) rfl (hF.kMem.1.of_kept hkd) (by decide)).trans h
  have hx : xS.eval E = idxOf (BitVec.ofNat 64 c) j := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r12) = _
    rw [hH.regs.rdi, hH.jr.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hps : pS.eval E = idxOf (BitVec.ofNat 64 c) j >>> 16 := by
    show BinOp.apply .shr .W64 (xS.eval E) (BitVec.ofNat 64 16) = _
    rw [hx, shr16]
  have hok := wJ0_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hk0, hrg⟩, hm0⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  rw [beq_iff_eq] at hm0
  obtain ⟨h13, h14, hbx⟩ := hrg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 pS (.load 0 16 8))).eval E = b →
      (b = true ↔ ¬idxOf (BitVec.ofNat 64 c) j >>> 16 < npOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, hps, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl, hnp, ult_eq]
    simp
  refine walk_then hp wJ0 hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hno := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', jMove hH hd hm'.df (keepRegs hm' hk0), ?_⟩
    rw [hm'.regs .r13 _ h13]
    show UnOp.apply .trunc .W32 zA = _
    have hz := hrd.z32 hno
    unfold cellA
    simp only [hno, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  · have hin : idxOf (BitVec.ofNat 64 c) j >>> 16 < npOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', jMove hH hd hm'.df (keepRegs hm' hk0), (hm'.regs .r14 _ h14).trans hx,
      (hm'.regs .rbx _ hbx).trans hps, hin⟩

omit [XHostV] in
theorem zx_off (x : BitVec 64) : UnOp.apply (.zext .W16) .W32 x = offOf x := by
  apply BitVec.eq_of_toNat_eq
  unfold offOf
  rw [BitVec.toNat_and, show (0xffff : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

omit [XHostV] in
theorem off_lt (x : BitVec 64) : (offOf x).toNat < 2 ^ 16 := by
  unfold offOf
  rw [BitVec.toNat_and, show (0xffff : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

omit [XHostV] in
theorem pg_eq (P p : BitVec 64) :
    BinOp.apply .add .W64 P (BinOp.apply .shl .W64 (BinOp.apply .add .W64 p (BinOp.apply .mul .W64 p
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = P + p * 24 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  rw [show (24 : BitVec 64).toNat = 24 from rfl]
  omega

omit [XHostV] in
theorem cell_eq (Q o : BitVec 64) (ho : o.toNat < 2 ^ 16) :
    BinOp.apply .add .W64 Q (BinOp.apply .shl .W32 (BinOp.apply .add .W64 o (BinOp.apply .mul .W64 o
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = Q + o * 24 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W32 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, Nat.shiftLeft_eq, Width.bits, Nat.reducePow, Nat.reduceMod]
  rw [show (24 : BitVec 64).toNat = 24 from rfl]
  rw [Nat.mod_eq_of_lt (a := o.toNat * 2) (by omega), Nat.mod_eq_of_lt (a := o.toNat + o.toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := o.toNat + o.toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := (o.toNat + o.toNat * 2) * 8) (by omega),
    Nat.mod_eq_of_lt (a := (o.toNat + o.toNat * 2) * 8) (by omega), Nat.mod_eq_of_lt (a := o.toNat * 24) (by omega)]
  omega

/-- **The page**: its cells' bound (the trap refuted), the cell's address. -/
theorem col1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c j : Nat} (st : MachineState)
    (hA : At92 k m i c j st) : Eventually (stepX) (At101 k m i c j) st := by
  have hH := hA.hJ
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hrd := hpre.rd i c j (vldJ hH)
  obtain ⟨hpw, hpm, hoff⟩ := hrd.pg hA.plt
  have hpa : ∀ {a b : Nat} (hab : a < b) (hb : b < 13),
      Ap ((fixL m ++ [(pageA m (idxOf (BitVec.ofNat 64 c) j), 24)])[a]'(by simp [fixL]; omega))
        ((fixL m ++ [(pageA m (idxOf (BitVec.ofNat 64 c) j), 24)])[b]'(by simp [fixL]; omega)) :=
    fun hab hb => pwg hpw hab (by simp [fixL]; omega)
  have hmp : Apart (memOf m) 24 (pageA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hpa (a := 7) (b := 12) (by decide) (by decide)
  have hpW : ∀ o, o + 8 ≤ 24 → word st.data.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) =
      word m.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) := fun o ho =>
    keepW hpre hH.fix.fr (hpa (a := 0) (b := 12) (by decide) (by decide)) (hpa (a := 9) (b := 12) (by decide) (by decide))
      (hpa (a := 10) (b := 12) (by decide) (by decide)) (hpa (a := 11) (b := 12) (by decide) (by decide)) hpm.2 ho
  let E := Env.ofMachine st.data [(memOf m, 24), (pageA m (idxOf (BitVec.ofNat 64 c) j), 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kMem.1.of_kept hkd, hF.kMem.2⟩, ⟨hpm.1.of_kept hkd, hpm.2⟩, trivial⟩
    (by simp [E, hmp])
  have hl8 : E.load 0 8 8 = pagesOf m := by
    have h := keepI hpre hH.fix (i := 7) (by decide) (by decide) (o := 8) (by decide : 8 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 0) rfl (hF.kMem.1.of_kept hkd) (by decide)).trans h
  have hm : Match E SJ1 st.data := by
    have h0 : Match E (init [24, 24] []) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .rbp = _
      rw [hH.jr.rbp, Env.base_eq (b := memOf m) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 0 8 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 3)) = _
      rw [pg_eq, hl8, hA.rbx, Env.base_eq (b := pageA m (idxOf (BitVec.ofNat 64 c) j)) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
  have hzx : zxS.eval E = offOf (idxOf (BitVec.ofNat 64 c) j) := by
    show UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .r14) = _
    rw [hA.r14, zx_off]
  have hl16 : E.load 1 16 8 = word m.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 16) :=
    (load_eq (r := 1) (n := 24) rfl (hpm.1.of_kept hkd) (by decide)).trans (hpW 16 (by decide))
  have hl8' : E.load 1 8 8 = word m.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 8) :=
    (load_eq (r := 1) (n := 24) rfl (hpm.1.of_kept hkd) (by decide)).trans (hpW 8 (by decide))
  have hok := wJ1_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hk1, h13⟩, hm1⟩ := hok
  refine walk_then hp wJ1 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 zxS (.load 1 16 8))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [hzx, show (Sym.load 1 16 8).eval E = E.load 1 16 8 from rfl, hl16, ult_eq] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h hoff
  · have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    refine ⟨hpc', jMove hH hd hm'.df (keepRegs hm' hk1), ?_⟩
    rw [hm'.regs .r13 _ h13]
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (zxS.eval E)
      (BinOp.apply .mul .W64 (zxS.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
    rw [hzx, cell_eq _ _ (off_lt _), hl8']
    unfold cellA
    simp only [hA.plt, ↓reduceIte]

/-! ## The cell: the column written -/

omit [XHostV] in
theorem uniq {w c j c' j' : Nat} (hj : j < w) (hj' : j' < w) (h : w * c' + j' = w * c + j) : c' = c ∧ j' = j := by
  have hw : 0 < w := by omega
  have h1 : (w * c' + j') / w = c' := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj', Nat.add_zero]
  have h2 : (w * c + j) / w = c := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
  rw [h, h2] at h1
  subst h1
  constructor
  · rfl
  · omega

theorem bufAp {m : MachineData} (hpre : Pre m) {k1 k2 : Nat} (h1 : k1 < 3) (h2 : k2 < 3) (hne : k1 ≠ k2) :
    Apart (spA m k1) (spN m k1) (spA m k2) (spN m k2) := by
  rcases (show k1 = 0 ∨ k1 = 1 ∨ k1 = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show k2 = 0 ∨ k2 = 1 ∨ k2 = 2 by omega) with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact fixAp hpre (i := 9) (j := 10) (by decide) (by decide)
    | exact fixAp hpre (i := 9) (j := 11) (by decide) (by decide)
    | exact fixAp hpre (i := 10) (j := 11) (by decide) (by decide)
    | exact (fixAp hpre (i := 9) (j := 10) (by decide) (by decide)).symm
    | exact (fixAp hpre (i := 9) (j := 11) (by decide) (by decide)).symm
    | exact (fixAp hpre (i := 10) (j := 11) (by decide) (by decide)).symm

/-- A word of column `j'` of chunk `c'` misses column `j` of chunk `c` of any buffer, the columns distinct. -/
theorem colMiss {m : MachineData} (hpre : Pre m) {i c j i' c' j' : Nat} (hv : Vld m i c j) (hv' : Vld m i' c' j')
    (he : ¬(c' = c ∧ j' = j)) {k k2 : Nat} (hk : k < 3) (hk2 : k2 < 3) {t : Nat} (ht : t < 8) :
    ¬InRange (cptr m k2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8
      (spA m k + BitVec.ofNat 64 (8 * ((widthK m k).toNat * c' + j' - wLo m (sOf m) k)) + BitVec.ofNat 64 t) := by
  obtain ⟨hA2, hx2, hl2, hjw2⟩ := geoW hpre hv hk2
  obtain ⟨-, hx, hl, hjw⟩ := geoW hpre hv' hk
  rw [hA2]
  obtain ⟨-, hn1, -⟩ := bufF hpre hk
  obtain ⟨-, hn2, -⟩ := bufF hpre hk2
  by_cases hkk : k2 = k
  · subst hkk
    have hne : (widthK m k2).toNat * c' + j' ≠ (widthK m k2).toNat * c + j := fun h => he (uniq hjw2 hjw h)
    unfold NoWrap at hn1
    generalize (widthK m k2).toNat * c' + j' = x at *
    generalize (widthK m k2).toNat * c + j = x2 at *
    generalize wLo m (sOf m) k2 = L at *
    range_omega
  · have h' := (bufAp hpre hk2 hk hkk).shift hn2 hn1 (o := 8 * ((widthK m k2).toNat * c + j - wLo m (sOf m) k2))
      (m := 8) (o' := 0) (m' := spN m k) hx2 (by omega) (by decide) (by omega)
    rw [BitVec.add_zero] at h'
    exact Apart.notIn h' (hn2.shift hx2 (by decide)) hn1 (n := 8) (Nat.le_refl _) (by omega) ht

/-- **The writes keep every other column**. -/
theorem w_step {m : MachineData} (hpre : Pre m) {d d' : DataMem} {i c j : Nat} (hv : Vld m i c j)
    (hf : SameOutside d d' (fun q => InRange (cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q ∨
      InRange (cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q ∨
      InRange (cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q))
    (hnew : W m d' c j) {i' c' j' : Nat} (hv' : Vld m i' c' j') (hold : W m d c' j') : W m d' c' j' := by
  intro k hk
  by_cases he : c' = c ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := he
    exact hnew k hk
  · rw [← hold k hk]
    obtain ⟨hA, -, -, -⟩ := geoW hpre hv' hk
    rw [hA]
    refine hf.word fun t ht hq => ?_
    rcases hq with h | h | h
    · exact colMiss hpre hv hv' he hk (k2 := 0) (by decide) ht h
    · exact colMiss hpre hv hv' he hk (k2 := 1) (by decide) ht h
    · exact colMiss hpre hv hv' he hk (k2 := 2) (by decide) ht h

theorem done_col {m : MachineData} (hpre : Pre m) {d d' : DataMem} {i c j : Nat} (hv : Vld m i c j)
    (hf : SameOutside d d' (fun q => InRange (cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q ∨
      InRange (cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q ∨
      InRange (cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q))
    (hnew : W m d' c j) (hD : Done m d i c j) : Done m d' i c (j + 1) := fun i' c' j' hv' hl => by
  unfold lexLt at hl
  rcases hl with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact w_step hpre hv hf hnew hv' (hD _ _ _ hv' (.inl h))
  · exact w_step hpre hv hf hnew hv' (hD _ _ _ hv' (.inr ⟨rfl, .inl h⟩))
  · rcases Nat.lt_or_ge j' j with h' | h'
    · exact w_step hpre hv hf hnew hv' (hD _ _ _ hv' (.inr ⟨rfl, .inr ⟨rfl, h'⟩⟩))
    · have : j' = j := by omega
      subst this
      exact hnew

theorem done_end {m : MachineData} {d : DataMem} {i c : Nat} (hD : Done m d i c (mlen m (BitVec.ofNat 64 c)).toNat) :
    Done m d i (c + 1) 0 := fun i' c' j' hv hl => by
  unfold lexLt at hl
  rcases hl with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact hD _ _ _ hv (.inl h)
  · rcases Nat.lt_or_ge c' c with h' | h'
    · exact hD _ _ _ hv (.inr ⟨rfl, .inl h'⟩)
    · have : c' = c := by omega
      subst this
      exact hD _ _ _ hv (.inr ⟨rfl, .inr ⟨rfl, hv.2.2.2.2⟩⟩)
  · omega

/-- Column `j`'s word of chunk `k`: in its buffer, mapped. -/
theorem eF {m : MachineData} (hpre : Pre m) {i c j k : Nat} (hv : Vld m i c j) (hk : k < 3) :
    Mapped m.dmem (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 ∧
      NoWrap (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 := by
  obtain ⟨hA, hx, -, -⟩ := geoW hpre hv hk
  obtain ⟨-, hn, hmp⟩ := bufF hpre hk
  rw [hA]
  exact ⟨hmp.shift (by omega), hn.shift (by omega) (by decide)⟩

/-- A region apart from the buffers' column words misses them. -/
theorem eAp {m : MachineData} (hpre : Pre m) {i c j k : Nat} (hv : Vld m i c j) (hk : k < 3) {a : BitVec 64} {n : Nat}
    (h : Apart a n (spA m k) (spN m k)) (ha : NoWrap a n) (hn0 : 0 < n) :
    Apart a n (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 := by
  obtain ⟨hA, hx, -, -⟩ := geoW hpre hv hk
  obtain ⟨-, hn, -⟩ := bufF hpre hk
  rw [hA]
  exact Apart.part h ha hn (by omega) hn0 (by decide)

/-- The column's words of two buffers apart. -/
theorem eAp2 {m : MachineData} (hpre : Pre m) {i c j k1 k2 : Nat} (hv : Vld m i c j) (h1 : k1 < 3) (h2 : k2 < 3)
    (hne : k1 ≠ k2) : Apart (cptr m k1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8
      (cptr m k2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 := by
  obtain ⟨hA1, hx1, -, -⟩ := geoW hpre hv h1
  obtain ⟨hA2, hx2, -, -⟩ := geoW hpre hv h2
  obtain ⟨-, hn1, -⟩ := bufF hpre h1
  obtain ⟨-, hn2, -⟩ := bufF hpre h2
  rw [hA1, hA2]
  exact (bufAp hpre h1 h2 hne).shift hn1 hn2 (by omega) (by omega) (by decide) (by decide)

omit [XHostV] in
theorem j8 (j : Nat) : BitVec.ofNat 64 j * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- Column `j` of chunk `c`'s words of the three buffers. -/
def C3 (m : MachineData) (c j : Nat) (q : BitVec 64) : Prop :=
  InRange (cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q ∨ InRange (cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q ∨ InRange (cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q

theorem c3B {m : MachineData} (hpre : Pre m) {i c j : Nat} (hv : Vld m i c j) {o : Nat} (ho : o + 8 ≤ 192) :
    ∀ t < 8, ¬C3 m c j (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := by
  have nB := (fixMN hpre (i := 0) (by decide)).2
  change NoWrap (B m) 192 at nB
  have hb : ∀ k < 3, Apart (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 (B m) 192 := fun k hk =>
    (eAp hpre hv hk (bufF hpre hk).1 nB (by decide)).symm
  intro t ht hq
  rcases hq with h | h | h
  · exact Apart.notIn (hb 0 (by decide)) (eF hpre hv (by decide)).2 nB (n := 8) (Nat.le_refl _) ho ht h
  · exact Apart.notIn (hb 1 (by decide)) (eF hpre hv (by decide)).2 nB (n := 8) (Nat.le_refl _) ho ht h
  · exact Apart.notIn (hb 2 (by decide)) (eF hpre hv (by decide)).2 nB (n := 8) (Nat.le_refl _) ho ht h

theorem eIn {m : MachineData} (hpre : Pre m) {i c j k : Nat} (hv : Vld m i c j) (hk : k < 3) {q : BitVec 64}
    (h : InRange (cptr m k (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)) 8 q) :
    InRange (spA m k) (spN m k) q := by
  obtain ⟨hA, hx, -, -⟩ := geoW hpre hv hk
  obtain ⟨-, hn, -⟩ := bufF hpre hk
  rw [hA] at h
  exact h.widen (by omega) hn (by decide)

/-- What every point keeps survives the column's writes. -/
theorem fix_col {m d d' : MachineData} (hpre : Pre m) {i c j : Nat} (hv : Vld m i c j) (hF : Fix m d)
    (h : SameOutside d.dmem d'.dmem (C3 m c j)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : Fix m d' := by
  have bw : ∀ o, o + 8 ≤ 192 → word d'.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => h.word (c3B hpre hv ho)
  refine ⟨(bw 16 (by decide)).trans hF.s16, (bw 24 (by decide)).trans hF.s24, (bw 32 (by decide)).trans hF.s32,
    (bw 40 (by decide)).trans hF.s40, fun p hp => ?_, (bw 184 (by decide)).trans hF.retS, hF.kept.trans hk,
    hdf.trans hF.df, (hF.fr.trans h).mono fun q hq => ?_⟩
  · have hb : p.2 + 8 ≤ 192 := by
      simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (bw _ hb).trans (hF.push p hp)
  · rcases hq with hq | hq | hq | hq
    · exact hq
    · exact .inl (eIn hpre hv (by decide) hq)
    · exact .inr (.inl (eIn hpre hv (by decide) hq))
    · exact .inr (.inr (.inl (eIn hpre hv (by decide) hq)))

omit [XHostV] in
theorem crMove {m : MachineData} {i c : Nat} {d d' : MachineData} (hR : CR m i c d)
    (hr : ∀ r ∈ colR, d'.regs.get64 r = d.regs.get64 r)
    (hw : ∀ o, o + 8 ≤ 192 → word d'.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o)) :
    CR m i c d' := by
  simp only [colR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨gax, gdx, gsi, gdi, -, -, -, -, -, -, gsp⟩ := hr
  exact ⟨gax.trans hR.rax, gdx.trans hR.rdx, gdi.trans hR.rdi, gsi.trans hR.rsi,
    (show rspOf d' = rspOf d from gsp).trans hR.rsp, (hw 48 (by decide)).trans hR.s48,
    (hw 56 (by decide)).trans hR.s56⟩

omit [XHostV] in
theorem jrMove {m : MachineData} {c j : Nat} {d d' : MachineData} (hJ : JR m c j d)
    (hr : ∀ r ∈ colR, d'.regs.get64 r = d.regs.get64 r) (h12 : d'.regs.get64 .r12 = BitVec.ofNat 64 (j + 1)) :
    JR m c (j + 1) d' := by
  simp only [colR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨-, -, -, -, g8, g9, g10, g11, gbp, g15, -⟩ := hr
  exact ⟨g8.trans hJ.r8, g9.trans hJ.r9, g10.trans hJ.r10, g11.trans hJ.r11, h12, gbp.trans hJ.rbp, g15.trans hJ.r15⟩

/-- A region apart from the frame and the buffers misses what the task writes. -/
theorem frmMiss {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hB : Apart (B m) 192 a n)
    (h0 : Apart (spA m 0) (spN m 0) a n) (h1 : Apart (spA m 1) (spN m 1) a n)
    (h2 : Apart (spA m 2) (spN m 2) a n) (ha : NoWrap a n) {o w : Nat} (ho : o + w ≤ n) {t : Nat}
    (ht : t < w) : ¬Frm m (a + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := by
  obtain ⟨-, n0, -⟩ := bufF hpre (k := 0) (by decide)
  obtain ⟨-, n1, -⟩ := bufF hpre (k := 1) (by decide)
  obtain ⟨-, n2, -⟩ := bufF hpre (k := 2) (by decide)
  have nB := (fixMN hpre (i := 0) (by decide)).2
  change NoWrap (B m) 192 at nB
  rintro (h | h | h | h)
  · exact Apart.notIn h0 n0 ha (Nat.le_refl _) ho ht h
  · exact Apart.notIn h1 n1 ha (Nat.le_refl _) ho ht h
  · exact Apart.notIn h2 n2 ha (Nat.le_refl _) ho ht h
  · exact Apart.notIn hB nB ha (n := 184) (by decide) ho ht h

/-- **The cell**: the column's three words; the next column, or the chunk's end. -/
theorem col2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c j : Nat} (st : MachineState)
    (hA : At101 k m i c j st) :
    Eventually (stepX) (fun st' => J k m i c (j + 1) st' ∨ E115 k m i c st') st := by
  have hH := hA.hJ
  have hv := vldJ hH
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hrd := hpre.rd i c j hv
  have nB := hF.kB.2
  have hq : ∀ {a b : Nat} (hab : a < b) (hb : b < 14),
      Ap ((fixL m ++ rdL m (idxOf (BitVec.ofNat 64 c) j))[a]'(by simp [fixL, rdL]; omega)) ((fixL m ++ rdL m (idxOf (BitVec.ofNat 64 c) j))[b]'(by simp [fixL, rdL]; omega)) :=
    fun hab hb => pwg hrd.rd hab (by simp [fixL, rdL]; omega)
  have mC : MN m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j), 24) := mem_of_allOf hrd.rdM (by simp [rdL])
  have mG : MN m.dmem (gElemA m (idxOf (BitVec.ofNat 64 c) j), 8) := mem_of_allOf hrd.rdM (by simp [rdL])
  have e0 := eF hpre hv (k := 0) (by decide)
  have e1 := eF hpre hv (k := 1) (by decide)
  have e2 := eF hpre hv (k := 2) (by decide)
  have cB : Apart (B m) 192 (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hq (a := 0) (b := 12) (by decide) (by decide)
  have gB : Apart (B m) 192 (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 := hq (a := 0) (b := 13) (by decide) (by decide)
  have cb0 : Apart (spA m 0) (spN m 0) (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 :=
    hq (a := 9) (b := 12) (by decide) (by decide)
  have cb1 : Apart (spA m 1) (spN m 1) (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 :=
    hq (a := 10) (b := 12) (by decide) (by decide)
  have cb2 : Apart (spA m 2) (spN m 2) (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 :=
    hq (a := 11) (b := 12) (by decide) (by decide)
  have gb0 : Apart (spA m 0) (spN m 0) (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 :=
    hq (a := 9) (b := 13) (by decide) (by decide)
  have gb1 : Apart (spA m 1) (spN m 1) (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 :=
    hq (a := 10) (b := 13) (by decide) (by decide)
  have gb2 : Apart (spA m 2) (spN m 2) (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 :=
    hq (a := 11) (b := 13) (by decide) (by decide)
  have cP : Apart (gpOf m) 24 (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 :=
    hq (a := 8) (b := 12) (by decide) (by decide)
  have gP : Apart (gpOf m) 24 (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 :=
    hq (a := 8) (b := 13) (by decide) (by decide)
  have cG : Apart (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 :=
    hq (a := 12) (b := 13) (by decide) (by decide)
  have pb0 : Apart (gpOf m) 24 (spA m 0) (spN m 0) := fixAp hpre (i := 8) (j := 9) (by decide) (by decide)
  have pb1 : Apart (gpOf m) 24 (spA m 1) (spN m 1) := fixAp hpre (i := 8) (j := 10) (by decide) (by decide)
  have pb2 : Apart (gpOf m) 24 (spA m 2) (spN m 2) := fixAp hpre (i := 8) (j := 11) (by decide) (by decide)
  let E := Env.ofMachine st.data [(cellA m (idxOf (BitVec.ofNat 64 c) j), 24), (gpOf m, 24), (gElemA m (idxOf (BitVec.ofNat 64 c) j), 8), ((cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8), ((cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8), ((cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨mC.1.of_kept hkd, mC.2⟩, ⟨hF.kGp.1.of_kept hkd, hF.kGp.2⟩, ⟨mG.1.of_kept hkd, mG.2⟩,
      ⟨e0.1.of_kept hkd, e0.2⟩, ⟨e1.1.of_kept hkd, e1.2⟩, ⟨e2.1.of_kept hkd, e2.2⟩, trivial⟩ ?_
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (List.pairwise_singleton _ _)))))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨cP.symm, cG, eAp hpre hv (by decide) cb0.symm mC.2 (by decide),
        eAp hpre hv (by decide) cb1.symm mC.2 (by decide), eAp hpre hv (by decide) cb2.symm mC.2 (by decide)⟩
    · exact ⟨gP, eAp hpre hv (by decide) pb0 hF.kGp.2 (by decide), eAp hpre hv (by decide) pb1 hF.kGp.2 (by decide),
        eAp hpre hv (by decide) pb2 hF.kGp.2 (by decide)⟩
    · exact ⟨eAp hpre hv (by decide) gb0.symm mG.2 (by decide), eAp hpre hv (by decide) gb1.symm mG.2 (by decide),
        eAp hpre hv (by decide) gb2.symm mG.2 (by decide)⟩
    · exact ⟨eAp2 hpre hv (by decide) (by decide) (by decide), eAp2 hpre hv (by decide) (by decide) (by decide)⟩
    · exact eAp2 hpre hv (by decide) (by decide) (by decide)
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a => BitVec.add_zero a
  have kC : ∀ o, o + 8 ≤ 24 → word st.data.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) =
      word m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) := fun o ho =>
    keepW hpre hH.fix.fr cB cb0 cb1 cb2 mC.2 ho
  have hlP8 : E.load 1 8 8 = gpPtr m := by
    have h := keepI hpre hH.fix (i := 8) (by decide) (by decide) (o := 8) (by decide : 8 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 1) rfl (hF.kGp.1.of_kept hkd) (by decide)).trans h
  have hlP16 : E.load 1 16 8 = gpLen m := by
    have h := keepI hpre hH.fix (i := 8) (by decide) (by decide) (o := 16) (by decide : 16 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 1) rfl (hF.kGp.1.of_kept hkd) (by decide)).trans h
  have hlC16 : E.load 0 16 4 = cntOf m (idxOf (BitVec.ofNat 64 c) j) :=
    (load_eqN (r := 0) (n := 24) rfl (mC.1.of_kept hkd) (by decide)).trans
      (hH.fix.fr.wordN fun t ht => frmMiss hpre cB cb0 cb1 cb2 mC.2 (by decide : 16 + 4 ≤ 24) ht)
  have hlC0 : E.load 0 0 8 = word m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j)) := by
    rw [load_eq (r := 0) (n := 24) rfl (mC.1.of_kept hkd) (by decide), kC 0 (by decide), z0]
  have hlC8 : E.load 0 8 8 = word m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 8) := by
    rw [load_eq (r := 0) (n := 24) rfl (mC.1.of_kept hkd) (by decide), kC 8 (by decide)]
  have hlG0 : E.load 2 0 8 = word m.dmem (gElemA m (idxOf (BitVec.ofNat 64 c) j)) := by
    rw [load_eq (r := 2) (n := 8) rfl (mG.1.of_kept hkd) (by decide),
      keepW hpre hH.fix.fr gB gb0 gb1 gb2 mG.2 (o := 0) (by decide), z0]
  have hm : Match E SJ2 st.data := by
    have h0 : Match E (init [24, 24, 8, 8, 8, 8] []) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .r13 = _
      rw [hA.r13, Env.base_eq (b := cellA m (idxOf (BitVec.ofNat 64 c) j)) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show st.data.regs.get64 .r15 = _
      rw [hH.jr.r15, Env.base_eq (b := gpOf m) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (E.load 0 16 4) (BitVec.ofNat 64 8)) = _
      rw [hlP8, hlC16, Env.base_eq (b := gElemA m (idxOf (BitVec.ofNat 64 c) j)) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hH.jr.r9, hH.jr.r12, Env.base_eq (b := (cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j))) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [j8]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hH.jr.r10, hH.jr.r12, Env.base_eq (b := (cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j))) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [j8]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hH.jr.r11, hH.jr.r12, Env.base_eq (b := (cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j))) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [j8]
  have h12v : (Sym.bin .add .W64 (.reg .r12) (.lit 1)).eval E = BitVec.ofNat 64 (j + 1) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
    rw [hH.jr.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hok := wJ2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hk2, h12⟩, h3⟩, h4⟩, h5⟩, hww⟩, hreg⟩ := hok
  have hml := (mlen m (BitVec.ofNat 64 c)).isLt
  have hjl := hH.jlt
  -- what both exits share: the writes, the kept registers and frame
  have post : ∀ st' : MachineState, Match E wJ2.S1 st'.data →
      W m st'.data.dmem c j ∧ SameOutside st.data.dmem st'.data.dmem (C3 m c j) ∧
        (∀ r ∈ colR, st'.data.regs.get64 r = st.data.regs.get64 r) ∧
        st'.data.regs.get64 .r12 = BitVec.ofNat 64 (j + 1) := by
    intro st' hm'
    have hw : ∀ r b, E.regions[r]? = some (b, 8) → 3 ≤ r → r < 6 →
        word st'.data.dmem b = (loadSym wJ2.S1.mem r 0 8).eval E := fun r b hb h3 h6 => by
      have h := hm'.word hwf (r := r) (o := 0) (sz := 8) (by
        rw [hreg]; rcases (show r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl <;> rfl) hb (by decide)
      rwa [z0] at h
    refine ⟨fun kk hkk => ?_, (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, hb1, hb2⟩ => ?_,
      keepRegs hm' hk2, (hm'.regs .r12 _ h12).trans h12v⟩
    · rcases (show kk = 0 ∨ kk = 1 ∨ kk = 2 by omega) with rfl | rfl | rfl
      · rw [hw 3 _ rfl (by decide) (by decide), h3]
        exact hlC0.trans (by simp [val])
      · rw [hw 4 _ rfl (by decide) (by decide), h4]
        exact hlC8.trans (by simp [val])
      · rw [hw 5 _ rfl (by decide) (by decide), h5]
        exact hlG0.trans (by simp [val])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [show E.regions[3]? = some ((cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ((inRange_iff e0.2).mpr ⟨by omega, by omega⟩)
      · rw [show E.regions[4]? = some ((cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inl ((inRange_iff e1.2).mpr ⟨by omega, by omega⟩))
      · rw [show E.regions[5]? = some ((cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr ((inRange_iff e2.2).mpr ⟨by omega, by omega⟩))
  refine walk_then hp wJ2 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · exfalso
    have h : (SBool.or (SBool.cmp .ult .W64 (.load 1 16 8) (.load 0 16 4))
      (SBool.cmp .eq .W64 (.load 1 16 8) (.load 0 16 4))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [show (Sym.load 1 16 8).eval E = E.load 1 16 8 from rfl, show (Sym.load 0 16 4).eval E = E.load 0 16 4 from rfl,
      hlP16, hlC16, ult_eq] at h
    have hc' := hrd.cnt
    rw [BitVec.lt_def] at hc'
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · rw [BitVec.lt_def] at h
      omega
    · rw [h] at hc'
      omega
  · obtain ⟨hW, hf, hkr, h12'⟩ := post st' hm'
    have hne : mlen m (BitVec.ofNat 64 c) ≠ BitVec.ofNat 64 (j + 1) := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.reg .r12) (.lit 1)))).eval E = true := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64] at h
      rw [show (Sym.reg .r8).eval E = mlen m (BitVec.ofNat 64 c) from hH.jr.r8, h12v] at h
      simpa using h
    have hlt1 : j + 1 < (mlen m (BitVec.ofNat 64 c)).toNat := by
      have : (mlen m (BitVec.ofNat 64 c)).toNat ≠ j + 1 := fun h => hne (BitVec.eq_of_toNat_eq (by
        rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
      omega
    exact ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, hlt1, crMove hH.regs hkr fun o ho => hf.word (c3B hpre hv ho),
      jrMove hH.jr hkr h12', fix_col hpre hv hH.fix hf (hm'.kept hwf) hm'.df, done_col hpre hv hf hW hH.done⟩
  · obtain ⟨hW, hf, hkr, -⟩ := post st' hm'
    have heq : (mlen m (BitVec.ofNat 64 c)).toNat = j + 1 := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.reg .r12) (.lit 1)))).eval E = false :=
        hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64] at h
      rw [show (Sym.reg .r8).eval E = mlen m (BitVec.ofNat 64 c) from hH.jr.r8, h12v] at h
      have h' : mlen m (BitVec.ofNat 64 c) = BitVec.ofNat 64 (j + 1) := by simpa using h
      rw [h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, crMove hH.regs hkr fun o ho => hf.word (c3B hpre hv ho),
      fix_col hpre hv hH.fix hf (hm'.kept hwf) hm'.df, done_end (by rw [heq]; exact done_col hpre hv hf hW hH.done)⟩

/-! ## The task -/

/-- **The task**: every column of the range written. -/
theorem spec {k : Nat} (hp : Placed code k) (hblk : Spec (Labels.label blkL) Block.Pre Block.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hR | hT
  · exact .done _ hR
  have hX : ∀ i, i < eOf m → (eOf m - i) * 2 ^ 140 = (eOf m - (i + 1)) * 2 ^ 140 + 2 ^ 140 := fun i hi => by
    rw [show eOf m - i = (eOf m - (i + 1)) + 1 by omega, Nat.succ_mul]
  have hY : ∀ h c : Nat, c < h → (h - c) * 2 ^ 66 = (h - (c + 1)) * 2 ^ 66 + 2 ^ 66 := fun h c hc => by
    rw [show h - c = (h - (c + 1)) + 1 by omega, Nat.succ_mul]
  have hB : ∀ h c : Nat, h < 2 ^ 64 → (h - c) * 2 ^ 66 + 2 ^ 66 ≤ 2 ^ 130 := fun h c hh => by
    rw [← Nat.succ_mul, show (2 : Nat) ^ 130 = 2 ^ 64 * 2 ^ 66 by rw [← Nat.pow_add]]
    exact Nat.mul_le_mul_right _ (by omega)
  have p64 : 0 < (2 : Nat) ^ 64 := Nat.two_pow_pos 64
  have p65 : (2 : Nat) ^ 65 = 2 * 2 ^ 64 := by rw [Nat.pow_succ, Nat.mul_comm]
  have p66 : (2 : Nat) ^ 66 = 2 * 2 ^ 65 := by rw [Nat.pow_succ, Nat.mul_comm]
  have p139 : (2 : Nat) ^ 130 < 2 ^ 139 := Nat.pow_lt_pow_right (by decide) (by decide)
  have p140 : (2 : Nat) ^ 140 = 2 * 2 ^ 139 := by rw [Nat.pow_succ, Nat.mul_comm]
  refine Sym.loop (Q := Ret m)
    (fun n st => (∃ i, n = (eOf m - i) * 2 ^ 140 + 2 ^ 139 ∧ T k m i st) ∨
      (∃ i c, n = (eOf m - i) * 2 ^ 140 + ((hiOf m i).toNat - c) * 2 ^ 66 + 2 ^ 65 + 1 ∧ C k m i c st) ∨
      (∃ i c j, n = (eOf m - i) * 2 ^ 140 + ((hiOf m i).toNat - c) * 2 ^ 66 + 2 ^ 65 - j ∧ J k m i c j st) ∨
      (∃ i c, n = (eOf m - i) * 2 ^ 140 + ((hiOf m i).toNat - c) * 2 ^ 66 + 1 ∧ E115 k m i c st) ∨
      (∃ i, n = (eOf m - i) * 2 ^ 140 ∧ E120 k m i st)) (fun n st hI => ?_) (.inl ⟨sOf m, rfl, hT⟩)
  rcases hI with ⟨i, rfl, hT⟩ | ⟨i, c, rfl, hC⟩ | ⟨i, c, j, rfl, hJ⟩ | ⟨i, c, rfl, hE⟩ | ⟨i, rfl, hE⟩
  · have hh := hB (hiOf m i).toNat (loOf m i).toNat (hiOf m i).isLt
    exact Eventually.bind (toBlk hp hpre st hT) fun st2 hA =>
      call_leaf (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 26) ⟨hA.pc, hA.ret⟩ hblk
        (blkPre hpre hA) fun st3 hpc3 hsp3 hQ =>
        Eventually.mono (postBlk hp hpre st3 (a26_of hA hpc3 hsp3 hQ)) fun st4 h4 => by
          rcases h4 with hC | hE
          · exact .inr ⟨_, by omega, .inr (.inl ⟨i, _, rfl, hC⟩)⟩
          · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inr ⟨i, rfl, hE⟩)))⟩
  · exact Eventually.mono (chunk hp hpre st hC) fun st2 h2 => by
      rcases h2 with hJ | hE
      · exact .inr ⟨_, by omega, .inr (.inr (.inl ⟨i, c, 0, rfl, hJ⟩))⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inl ⟨i, c, rfl, hE⟩)))⟩
  · have hj := hJ.jlt
    have hml := (mlen m (BitVec.ofNat 64 c)).isLt
    have key : ∀ st2, (At92 k m i c j st2 ∨ At101 k m i c j st2) →
        Eventually (stepX) (fun st' => J k m i c (j + 1) st' ∨ E115 k m i c st') st2 := fun st2 h2 => by
      rcases h2 with h92 | h101
      · exact Eventually.bind (col1 hp hpre st2 h92) fun st3 h3 => col2 hp hpre st3 h3
      · exact col2 hp hpre st2 h101
    exact Eventually.mono (Eventually.bind (col0 hp hpre st hJ) key) fun st2 h2 => by
      rcases h2 with hJ' | hE
      · exact .inr ⟨_, by omega, .inr (.inr (.inl ⟨i, c, j + 1, rfl, hJ'⟩))⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inl ⟨i, c, rfl, hE⟩)))⟩
  · have hy := hY (hiOf m i).toNat c hE.hi
    exact Eventually.mono (chunkEnd hp st hE) fun st2 h2 => by
      rcases h2 with hC | hE'
      · exact .inr ⟨_, by omega, .inr (.inl ⟨i, c + 1, rfl, hC⟩)⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inr ⟨i, rfl, hE'⟩)))⟩
  · have hx := hX i hE.lt
    exact Eventually.mono (taskEnd hp hpre st hE) fun st2 h2 => by
      rcases h2 with hT' | hR
      · exact .inr ⟨_, by omega, .inl ⟨i + 1, rfl, hT'⟩⟩
      · exact .inl hR

end

end

end X86.Pilot.CellsTask
