module

public import X86.Pilot.NC3BodyModel

/-!
# `product::polynomial`'s pool task (`New_call_3`): the fold's body, its cuts

The points of task `j`'s body (directives 67 to 385, `X86.Code.F.New_call_b312df2e`), frame offsets (RSP + 32):

- 87 (`B87`): the bits allocated (first task: `calloc(307200, 1)`), 38400 words at frame word 56, R15 38400.
- 93 (`M93`): back from `memset` of `block` (frame 10984, 24576 bytes).
- 127 (`R127`): back from `Layer::state(W, step, j / held, j % held)`, the block in RAX, `j + 1` at 152, the maps'
  count and pointer at 176 and 184, R12 frame 736 (`e`, `[[[u64; 8]; 32]; 5]`, 10240 bytes).
- 145 (`H145`): row `r`'s head (`memset` of `e` done); RCX `r`, RAX `320 r`.
- 152 (`H152`): step `z`'s head; RAX `jsN r z 0`, `r + 1`, `8 - z`, `320 r` at 192, 104, 200.
- 168 (`H168`): `embed_run` number `c` (R15), into `e[c]` (R12); the positions at frame 256 and 320.
- 186 (`H186`): run `x`'s head (RDX), the constants in YMM8 to YMM12.
- 218 (`H218`): pack `q`'s head (R8, R9 `48 q`): `chi` of `e[x]`, `e[x + 1]`, `e[x + 2]` (RSI, RDI, RDX), its
  `transpose_bits` stored to `bits[js[x] / 8]` (RCX) at `48 q`.
- 298 (`H298`): `map_sums` number `v`, into `block[64 v ..]`; RCX `38400 - 8 v`, RDX the bits from `64 v` bytes.
- 327 (`H327`): sums chunk `g` (R12 `128 g`, R15 the sums): `mul_unreduced(block[8 g ..], weight)` XORed in.

The runs go in the order `t = 40 r + 5 z + x`, run `t` filling `bits[chunkOf t]` (`BitsT`).
-/

namespace X86.Pilot.NC3BodyCuts

open X86.Sym X86.Pilot.NC3Model X86.Pilot.NC3BodyModel

@[expose] public section

/-- A YMM register's four words. -/
def V4 (a b c d : BitVec 64) : BitVec 512 := ((d ++ c) ++ (b ++ a)).zeroExtend 512

/-! ## What the cuts know of memory -/

/-- Runs `t' < t` written to the bits, and run `t`'s packs `q' < q`. -/
def BitsT (m : MachineData) (j : Nat) (d : DataMem) (bp : BitVec 64) (t q : Nat) : Prop :=
  ∀ t' w, t' ≤ t → w < 192 → (t' < t ∨ w < 6 * q) →
    word d (bp + BitVec.ofNat 64 (1536 * chunkOf t' + 8 * w)) = bitW m j (chunkOf t') w

/-- `e[c']` for `c' < c`: `embed_run` of row `(r, z)`'s position `c'`. -/
def ExtD (m : MachineData) (j r z : Nat) (d : DataMem) (c : Nat) : Prop :=
  ∀ c' < c, ∀ n < 32, ∀ l < 8, fw m d (736 + 2048 * c' + 64 * n + 8 * l) = embL m j (jsN r z c') n l

/-- The positions of row `(r, z)` at frame words 256 (the copy at 320 is overwritten by the pack turn). -/
def PosD (m : MachineData) (d : DataMem) (r z : Nat) : Prop :=
  ∀ c < 5, fw m d (256 + 8 * c) = BitVec.ofNat 64 (jsN r z c)

/-- `block[e]` for `e < 64 v`. -/
def BlkD (m : MachineData) (j : Nat) (d : DataMem) (v : Nat) : Prop :=
  ∀ e < 64 * v, ∀ h < 2, fw m d (10984 + 16 * e + 8 * h) = blkW m j e h

/-- The sums with task `j`'s contribution XORed into chunks `g' < g`, after `n` tasks before it. -/
def AccG (c : Cf) (m : MachineData) (i n j g : Nat) (d : DataMem) (sp : BitVec 64) : Prop :=
  ∀ w < 6144, word d (sp + BitVec.ofNat 64 (8 * w)) =
    if w / 32 < g then accV c m i n w ^^^ cF m j w else accV c m i n w

section
variable [AllocModel] [XHostV]

/-- The constants' addresses. -/
def tabA (l : Label) : BitVec 64 := (Labels.label l).toBitVec
def t3 : BitVec 64 := tabA ".LCPI.Product_block_sums_9273493d.3"
def t5 : BitVec 64 := tabA ".LCPI.Product_block_sums_9273493d.5"
def t6 : BitVec 64 := tabA ".LCPI.Product_block_sums_9273493d.6"
def t7 : BitVec 64 := tabA ".LCPI.Product_block_sums_9273493d.7"

/-- The run loop's constants: `ONES`, the two byte shuffles, the dword order, the affine map's source. -/
structure VRegs (m : MachineData) (st : MachineState) : Prop where
  y8 : st.data.zmms.get512 .mm8 = V4 onesV onesV onesV onesV
  y9 : st.data.zmms.get512 .mm9 =
    V4 (word m.dmem t5) (word m.dmem (t5 + 8#64)) (word m.dmem t5) (word m.dmem (t5 + 8#64))
  y10 : st.data.zmms.get512 .mm10 =
    V4 (word m.dmem t6) (word m.dmem (t6 + 8#64)) (word m.dmem t6) (word m.dmem (t6 + 8#64))
  y11 : st.data.zmms.get512 .mm11 =
    V4 (word m.dmem t3) (word m.dmem (t3 + 8#64)) (word m.dmem (t3 + 16#64)) (word m.dmem (t3 + 24#64))
  y12 : st.data.zmms.get512 .mm12 = V4 (word m.dmem t7) (word m.dmem t7) (word m.dmem t7) (word m.dmem t7)

/-! ## The cuts -/

/-- What every point of task `j`'s body keeps: the item, the task's range, the frame's words, the blocks. -/
structure Bk (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (st : MachineState) :
    Prop where
  it : It c m i d0 st
  ge : loN m i ≤ j
  lt : j < hiN m i
  w56 : fw m st.data.dmem 56 = bp
  w64 : fw m st.data.dmem 64 = 38400
  w80 : fw m st.data.dmem 80 = sp
  w96 : fw m st.data.dmem 96 = BitVec.ofNat 64 j
  w144 : fw m st.data.dmem 144 = hiV m i
  snb : NB d0 st.data.dmem sp 49152
  sal : sp.toNat % 32 = 0
  bnb : NB d0 st.data.dmem bp 307200
  bsp : Apart bp 307200 sp 49152

/-- The bits allocated (87). -/
structure B87 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 87)
  bk : Bk c m i j d0 sp bp st
  r15 : st.data.regs.get64 .r15 = 38400
  acc : Acc c m i (j - loN m i) st.data.dmem sp

/-- Back from `memset` of `block` (93). -/
structure M93 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 93)
  bk : Bk c m i j d0 sp bp st
  r15 : st.data.regs.get64 .r15 = 38400
  acc : Acc c m i (j - loN m i) st.data.dmem sp

/-- Back from `Layer::state` (127). -/
structure R127 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 127)
  bk : Bk c m i j d0 sp bp st
  r15 : st.data.regs.get64 .r15 = 38400
  acc : Acc c m i (j - loN m i) st.data.dmem sp
  rax : st.data.regs.get64 .rax = blkT m j
  r12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 736
  w152 : fw m st.data.dmem 152 = BitVec.ofNat 64 (j + 1)
  w176 : fw m st.data.dmem 176 = mN m
  w184 : fw m st.data.dmem 184 = mpP m

/-- What the points after `Layer::state` keep: the sums, `j + 1`, the bits' length and its multiples, the maps. -/
structure Kt (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (st : MachineState) :
    Prop where
  bk : Bk c m i j d0 sp bp st
  w152 : fw m st.data.dmem 152 = BitVec.ofNat 64 (j + 1)
  w160 : fw m st.data.dmem 160 = 38400
  w168 : fw m st.data.dmem 168 = 38400
  w176 : fw m st.data.dmem 176 = mN m
  w184 : fw m st.data.dmem 184 = mpP m
  w216 : fw m st.data.dmem 216 = 200

/-- What the rows' points keep: `Kt`, the sums, the block at frame word 224. -/
structure Kr (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (st : MachineState) :
    Prop where
  kt : Kt c m i j d0 sp bp st
  acc : Acc c m i (j - loN m i) st.data.dmem sp
  w224 : fw m st.data.dmem 224 = blkT m j

/-- Row `r`'s head (145). -/
structure H145 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 145)
  kr : Kr c m i j d0 sp bp st
  lr : r < 5
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 r
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (320 * r)
  r12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 736
  bits : BitsT m j st.data.dmem bp (40 * r) 0

/-- Step `z`'s head (152). -/
structure H152 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 152)
  kr : Kr c m i j d0 sp bp st
  lr : r < 5
  lz : z < 8
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (jsN r z 0)
  r12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 736
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 (8 - z)
  w192 : fw m st.data.dmem 192 = BitVec.ofNat 64 (r + 1)
  w200 : fw m st.data.dmem 200 = BitVec.ofNat 64 (320 * r)
  bits : BitsT m j st.data.dmem bp (40 * r + 5 * z) 0

/-- What the points of step `z` keep: `Kr`, its counters, the positions. -/
structure Kz (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z : Nat)
    (st : MachineState) : Prop where
  kr : Kr c m i j d0 sp bp st
  lr : r < 5
  lz : z < 8
  w192 : fw m st.data.dmem 192 = BitVec.ofNat 64 (r + 1)
  w200 : fw m st.data.dmem 200 = BitVec.ofNat 64 (320 * r)
  w208 : fw m st.data.dmem 208 = BitVec.ofNat 64 (jsN r z 0)
  pos : PosD m st.data.dmem r z

/-- `embed_run` number `c`'s head (168). -/
structure H168 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z e : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 168)
  kz : Kz c m i j d0 sp bp r z st
  le : e < 5
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 e
  r12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 (736 + 2048 * e)
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 (8 - z)
  ext : ExtD m j r z st.data.dmem e
  bits : BitsT m j st.data.dmem bp (40 * r + 5 * z) 0

/-- Run `x`'s head (186). -/
structure H186 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z x : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 186)
  kz : Kz c m i j d0 sp bp r z st
  lx : x < 5
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 x
  vr : VRegs m st
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 (7 - z)
  ext : ExtD m j r z st.data.dmem 5
  bits : BitsT m j st.data.dmem bp (40 * r + 5 * z + x) 0

/-- Pack `q`'s head (218). -/
structure H218 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z x q : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 218)
  kz : Kz c m i j d0 sp bp r z st
  lx : x < 5
  lq : q < 32
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 q
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (48 * q)
  rcx : st.data.regs.get64 .rcx = bp + BitVec.ofNat 64 (1536 * chunkOf (40 * r + 5 * z + x))
  rsi : st.data.regs.get64 .rsi = F m + BitVec.ofNat 64 (736 + 2048 * x)
  rdi : st.data.regs.get64 .rdi = F m + BitVec.ofNat 64 (736 + 2048 * ((x + 1) % 5))
  rdx : st.data.regs.get64 .rdx = F m + BitVec.ofNat 64 (736 + 2048 * ((x + 2) % 5))
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (x + 1)
  vr : VRegs m st
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 (7 - z)
  ext : ExtD m j r z st.data.dmem 5
  bits : BitsT m j st.data.dmem bp (40 * r + 5 * z + x) q

/-- `map_sums` number `v`'s head (298): every run's bits written, `block[e]` for `e < 64 v`. -/
structure H298 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (v : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 298)
  kt : Kt c m i j d0 sp bp st
  acc : Acc c m i (j - loN m i) st.data.dmem sp
  lv : v < 24
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (38400 - 8 * v)
  rdx : st.data.regs.get64 .rdx = bp + BitVec.ofNat 64 (64 * v)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (1024 * v)
  bits : BitsT m j st.data.dmem bp 200 0
  blk : BlkD m j st.data.dmem v

/-- Sums chunk `g`'s head (327): the weight at frame 224, chunks `g' < g` done. -/
structure H327 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (g : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 327)
  kt : Kt c m i j d0 sp bp st
  lg : g < 192
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * g)
  r15 : st.data.regs.get64 .r15 = sp
  wt : ∀ t < 4, fw m st.data.dmem (224 + 8 * t) = tk m j (t % 2)
  blk : BlkD m j st.data.dmem 24
  acc : AccG c m i (j - loN m i) j g st.data.dmem sp

end

end

end X86.Pilot.NC3BodyCuts
