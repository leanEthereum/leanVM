module

public import X86.Pilot.NC7Model
public import X86.Pilot.MallocKit
public import X86.Pilot.Transpose64

/-!
# `New_call_7`'s contract and the invariants of its task and input loops

The pool task `g ∈ s..e` of `run_blocks` (`NC7Model`), its closure at RDI: `&depth`, `&inputs` (four words: the
committed words' pointer, their length, `n`, `count`; or zero, the rows' pointer, their count), `&keep`, `out`.
Region 0 of every walk is the frame `G` (41720 bytes from 41712 below the return address); below it the callees'
windows (the allocator's `stack`, `transpose64`'s 96 bytes).

Frame words (region offsets): 23 `keep`'s byte, 24 the inputs' second word (later the output's pointer), 32 the
output's length in words, 40 `u`, 48 `g`, 56 `512 g`, 64 `last`, 72 the state, 80 the round, 96 the next round,
104 `102400 g`, 112 `depth`, 120 `out`, 128 `&keep`, 136 `&inputs`, 144 `&depth`, 152 `e`, 160 `g + 1`, 168
`4096 g`, 176 the state plus 32, 184 the 64 rows, 704 θ's `C`, 21184 θ's `D`, 41664 the saves, 41712 the return
address.
-/

namespace X86.Pilot.NC7Inv1

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC7Model

@[expose] public section

variable [XHostV] [AllocModel]

/-! ## The entry's values -/

def clo (m : MachineData) : BitVec 64 := reg m .rdi
def depthP (m : MachineData) : BitVec 64 := word m.dmem (clo m)
def inpP (m : MachineData) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 8)
def keepP (m : MachineData) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 16)
def outP (m : MachineData) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 24)
def sOf (m : MachineData) : Nat := (reg m .rsi).toNat
def eOf (m : MachineData) : Nat := (reg m .rdx).toNat
def depthOf (m : MachineData) : Nat := (word m.dmem (depthP m)).toNat
/-- `keep`'s byte. -/
def keepB (m : MachineData) : UInt8 := (m.dmem.get? (keepP m)).getD 0
def keepOf (m : MachineData) : Bool := keepB m != 0
/-- The inputs' word `i`. -/
def inW (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (inpP m + BitVec.ofNat 64 (8 * i))
/-- The inputs' words, from the entry's memory. -/
def inpOf (m : MachineData) : Lanes :=
  if inW m 0 ≠ 0 then
    committed (fun j => word m.dmem (inW m 0 + BitVec.ofNat 64 (8 * j))) (inW m 2).toNat (inW m 3).toNat
  else rows (fun j => word m.dmem (inW m 1 + BitVec.ofNat 64 (8 * j))) (inW m 2).toNat
/-- The inputs' data: its start and length in bytes. -/
def dataP (m : MachineData) : BitVec 64 := if inW m 0 ≠ 0 then inW m 0 else inW m 1
def dataN (m : MachineData) : Nat := if inW m 0 ≠ 0 then 8 * (inW m 1).toNat else 200 * (inW m 2).toNat
/-- The output's length in words. -/
def lenOf (m : MachineData) : Nat := outLen (depthOf m) (keepOf m)
/-- The output's word `j` of block `g`. -/
def outW (m : MachineData) (g j : Nat) : BitVec 64 := outWord (depthOf m) (inpOf m) g (keepOf m) j
/-- Slot `g`: `out + 24 g`. -/
def slot (m : MachineData) (g : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (24 * g)

/-- The frame's base. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 41712
/-- The callees' windows below the frame. -/
def WIN : Nat := stack + 96
def WB (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (WIN + 41712)

/-! ## The contract -/

/-- The precondition: the closure's targets readable; `1 ≤ depth ≤ 24`; committed inputs with `count ≤ n` and
`25 n` words, or rows of 25 words; the range's slots data memory; the frame and windows below the return address
data memory; what is written (the frame, the slots, the registry) apart from what is read and from each other; the
masks of `transpose64` in memory; bounds keeping the instance arithmetic exact. -/
structure Pre (m : MachineData) : Prop where
  sp : WIN + 41712 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (WB m) (WIN + 41720)
  fNw : NoWrap (WB m) (WIN + 41720)
  df : m.df = false
  cMap : Mapped m.dmem (clo m) 32
  cNw : NoWrap (clo m) 32
  dMap : Mapped m.dmem (depthP m) 8
  dNw : NoWrap (depthP m) 8
  kMap : Mapped m.dmem (keepP m) 1
  kNw : NoWrap (keepP m) 1
  iMap : Mapped m.dmem (inpP m) 32
  iNw : NoWrap (inpP m) 32
  xMap : Mapped m.dmem (dataP m) (dataN m)
  xNw : NoWrap (dataP m) (dataN m)
  tAt : BytesAt m.dmem Transpose64.tbl Transpose64.maskBytes
  tNw : NoWrap Transpose64.tbl 48
  oMap : Mapped m.dmem (slot m (sOf m)) (24 * (eOf m - sOf m))
  oNw : NoWrap (slot m (sOf m)) (24 * (eOf m - sOf m))
  d1 : 1 ≤ depthOf m
  d24 : depthOf m ≤ 24
  cnt : inW m 0 ≠ 0 → (inW m 3).toNat ≤ (inW m 2).toNat ∧ 25 * (inW m 2).toNat ≤ (inW m 1).toNat
  big : 102400 * (eOf m + 1) + 25 * (inW m 2).toNat < 2 ^ 62
  fC : Apart (WB m) (WIN + 41720) (clo m) 32
  fD : Apart (WB m) (WIN + 41720) (depthP m) 8
  fK : Apart (WB m) (WIN + 41720) (keepP m) 1
  fI : Apart (WB m) (WIN + 41720) (inpP m) 32
  fX : Apart (WB m) (WIN + 41720) (dataP m) (dataN m)
  fT : Apart (WB m) (WIN + 41720) Transpose64.tbl 48
  fO : Apart (WB m) (WIN + 41720) (slot m (sOf m)) (24 * (eOf m - sOf m))
  fR : Apart (WB m) (WIN + 41720) base size
  oD : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (depthP m) 8
  oK : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (keepP m) 1
  oI : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (inpP m) 32
  oX : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (dataP m) (dataN m)
  oT : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) Transpose64.tbl 48
  oR : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) base size
  rC : Apart base size (clo m) 32
  rD : Apart base size (depthP m) 8
  rK : Apart base size (keepP m) 1
  rI : Apart base size (inpP m) 32
  rX : Apart base size (dataP m) (dataN m)
  rT : Apart base size Transpose64.tbl 48

/-- A block of `n` bytes allocated since the entry, live in `d`. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

/-- Slot `g` done: `Vec { cap, ptr, len }` with `cap = len` the output's length, `ptr` a block holding the output. -/
structure Done (m : MachineData) (g : Nat) (d : DataMem) : Prop where
  cap : word d (slot m g) = BitVec.ofNat 64 (lenOf m)
  len : word d (slot m g + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m)
  blk : Blk m d (word d (slot m g + BitVec.ofNat 64 8)) (8 * lenOf m)
  val : ∀ j < lenOf m, word d (word d (slot m g + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * j)) = outW m g j

/-- What a call may change: the frame and windows, the slots before `g`, the registry, and bytes that were not data
memory at the entry. -/
def XT (m : MachineData) (g : Nat) (q : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 41712) q ∨ InRange (slot m (sOf m)) (24 * (g - sOf m)) q ∨ InRange base size q ∨
    m.dmem.get? q = none

/-- The postcondition: every slot of the range done; every byte outside `XT` at `e` as it was; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ g, sOf m ≤ g → g < eOf m → Done m g m'.dmem) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧ Saved m m'

/-! ## The frame's words -/

/-- The saves (from 41664: RBX, R12, R13, R14, R15, RBP) and the return address. -/
def wsX (m : MachineData) : List (Nat × BitVec 64) :=
  [(41664, reg m .rbx), (41672, reg m .r12), (41680, reg m .r13), (41688, reg m .r14), (41696, reg m .r15),
    (41704, reg m .rbp), (41712, word m.dmem (rspOf m))]

/-- With the closure's words and `e`. -/
def wsE (m : MachineData) : List (Nat × BitVec 64) :=
  wsX m ++ [(120, outP m), (128, keepP m), (136, inpP m), (144, depthP m), (152, reg m .rdx)]

/-- At a task's head: `g` and its multiples too. -/
def wsG (m : MachineData) (g : Nat) : List (Nat × BitVec 64) :=
  wsE m ++ [(48, BitVec.ofNat 64 g), (56, BitVec.ofNat 64 (512 * g)), (104, BitVec.ofNat 64 (102400 * g))]

/-- In a task past its two `calloc`s: `depth`, `u` (`uP`), the state (`sP`), `4096 g`. -/
def wsB (m : MachineData) (g : Nat) (sP uP : BitVec 64) : List (Nat × BitVec 64) :=
  wsG m g ++ [(112, BitVec.ofNat 64 (depthOf m)), (40, uP), (72, sP), (168, BitVec.ofNat 64 (4096 * g))]

/-- Past the output's `calloc` (`oP`): its length, `last`, `g + 1`, `C`'s base and the state plus 32. -/
def wsR (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) : List (Nat × BitVec 64) :=
  wsB m g sP uP ++ [(24, oP), (32, BitVec.ofNat 64 (lenOf m)),
    (64, BitVec.ofNat 64 (if keepOf m then 24 else 24 - depthOf m)), (160, BitVec.ofNat 64 (g + 1)),
    (88, sP + BitVec.ofNat 64 20512), (176, sP + BitVec.ofNat 64 32)]

/-- **The task head** (directive 58): slots `s..g` done, RBX `4096 g`. -/
structure TH (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 58)
  lo : sOf m ≤ g
  hi : g < eOf m
  cf : CallFrame m (G m) (wsG m g) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (4096 * g)
  done : ∀ g', sOf m ≤ g' → g' < g → Done m g' st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m g)

/-- What every point of task `g` past its `calloc`s keeps: the head's facts, the state and `u` blocks apart from
the slots' blocks and each other, `keep`'s byte at 23. -/
structure TF (m : MachineData) (g : Nat) (sP uP : BitVec 64) (ws : List (Nat × BitVec 64)) (d : MachineData) :
    Prop where
  lo : sOf m ≤ g
  hi : g < eOf m
  cf : CallFrame m (G m) ws d
  rsp : rspOf d = G m + BitVec.ofNat 64 8
  done : ∀ g', sOf m ≤ g' → g' < g → Done m g' d.dmem
  frame : SameOutside m.dmem d.dmem (XT m g)
  sB : Blk m d.dmem sP 102400
  uB : Blk m d.dmem uP 102400
  su : Apart sP 102400 uP 102400
  sD : ∀ g', sOf m ≤ g' → g' < g → Apart sP 102400 (word d.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)
  uD : ∀ g', sOf m ≤ g' → g' < g → Apart uP 102400 (word d.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)
  keep : d.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m)

/-- The state's words as the inputs' loops leave them: lanes before `l`, and lane `l`'s words before `w`, loaded;
the rest zero. -/
def Loaded (m : MachineData) (g : Nat) (sP : BitVec 64) (l w : Nat) (d : DataMem) : Prop :=
  ∀ k < 12800, word d (sP + BitVec.ofNat 64 (8 * k)) =
    if k / 512 < l ∨ (k / 512 = l ∧ k % 8 < w) then load (inpOf m) g k else 0

/-- The rows buffer's first `i` words: instances `512 g + 64 w + i'` of lane `l`. -/
def RowsAt (m : MachineData) (g l w i : Nat) (d : DataMem) : Prop :=
  ∀ i' < i, word d (G m + BitVec.ofNat 64 (184 + 8 * i')) = inpOf m (512 * g + 64 * w + i') l

/-- **Committed inputs, lane head** (111): lane `l`; RAX its first word, R13 its state column. -/
structure K111 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 111)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  com : inW m 0 ≠ 0
  l25 : l < 25
  w24 : word st.data.dmem (G m + BitVec.ofNat 64 24) = inW m 1
  rcx : reg st.data .rcx = BitVec.ofNat 64 l
  rax : reg st.data .rax = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g))
  rbx : reg st.data .rbx = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g)
  r13 : reg st.data .r13 = sP + BitVec.ofNat 64 (4096 * l)
  r12 : reg st.data .r12 = inW m 3
  r14 : reg st.data .r14 = inW m 2
  rdi : reg st.data .rdi = inW m 1
  st0 : Loaded m g sP l 0 st.data.dmem

/-- What the committed lane `l`'s inner points keep: the lane's words in frame words 64, 80, 88, 96. -/
structure KL (m : MachineData) (g : Nat) (sP : BitVec 64) (l : Nat) (d : MachineData) : Prop where
  w24 : word d.dmem (G m + BitVec.ofNat 64 24) = inW m 1
  w64 : word d.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g)
  w80 : word d.dmem (G m + BitVec.ofNat 64 80) = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g))
  w88 : word d.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 (l + 1)
  w96 : word d.dmem (G m + BitVec.ofNat 64 96) = sP + BitVec.ofNat 64 (4096 * l)
  r12 : reg d .r12 = inW m 3
  r14 : reg d .r14 = inW m 2

/-- **Committed inputs, block head** (121): lane `l`'s block `w`. -/
structure K121 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 121)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  com : inW m 0 ≠ 0
  l25 : l < 25
  w8 : w < 8
  kl : KL m g sP l st.data
  r9 : reg st.data .r9 = BitVec.ofNat 64 w
  rbp : reg st.data .rbp = BitVec.ofNat 64 (512 * g + 64 * w)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w))
  r13 : reg st.data .r13 = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rdi : reg st.data .rdi = inW m 1
  st0 : Loaded m g sP l w st.data.dmem

/-- **Committed inputs, row turn** (137): row `i` of block `w`, the rows before it read. -/
structure K137 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 137)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  com : inW m 0 ≠ 0
  l25 : l < 25
  w8 : w < 8
  i64 : i < 64
  kl : KL m g sP l st.data
  r9 : reg st.data .r9 = BitVec.ofNat 64 (w + 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (512 * g + 64 * w)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w))
  r13 : reg st.data .r13 = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rdi : reg st.data .rdi = inW m 1
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * i)
  rax : reg st.data .rax = BitVec.ofNat 64 (512 * g + 64 * w + i)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g + 64 * w + i)
  rows : RowsAt m g l w i st.data.dmem
  st0 : Loaded m g sP l w st.data.dmem

/-- **Rows, lane head** (183): lane `l`; RBX its state column, RDI its word in instance `512 g`'s row. -/
structure R183 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 183)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  l25 : l < 25
  rax : reg st.data .rax = BitVec.ofNat 64 l
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l)
  rdi : reg st.data .rdi = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l)
  r14 : reg st.data .r14 = inW m 2
  st0 : Loaded m g sP l 0 st.data.dmem

/-- What the rows lane `l`'s inner points keep: the lane in frame words 24 and 32, RDI saved across the block. -/
structure RL (m : MachineData) (g : Nat) (sP : BitVec 64) (l : Nat) (d : MachineData) : Prop where
  w24 : word d.dmem (G m + BitVec.ofNat 64 24) = BitVec.ofNat 64 l
  w32 : word d.dmem (G m + BitVec.ofNat 64 32) = sP + BitVec.ofNat 64 (4096 * l)
  r14 : reg d .r14 = inW m 2

/-- **Rows, block head** (190): lane `l`'s block `w`. -/
structure R190 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 190)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  l25 : l < 25
  w8 : w < 8
  rl : RL m g sP l st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 w
  r13 : reg st.data .r13 = BitVec.ofNat 64 (512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l + 12800 * w)
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rdi : reg st.data .rdi = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l)
  st0 : Loaded m g sP l w st.data.dmem

/-- **Rows, row turn** (205): row `i` of block `w`, RCX instance `512 g + 64 w + i`'s word `l`. -/
structure R205 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 205)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  l25 : l < 25
  w8 : w < 8
  i64 : i < 64
  rl : RL m g sP l st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 w
  r13 : reg st.data .r13 = BitVec.ofNat 64 (512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l + 12800 * w)
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rdi : reg st.data .rdi = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * i)
  rax : reg st.data .rax = BitVec.ofNat 64 (512 * g + 64 * w + i)
  rcx : reg st.data .rcx = inW m 1 + BitVec.ofNat 64 (200 * (512 * g + 64 * w + i) + 8 * l)
  rows : RowsAt m g l w i st.data.dmem
  st0 : Loaded m g sP l w st.data.dmem

end

end X86.Pilot.NC7Inv1
