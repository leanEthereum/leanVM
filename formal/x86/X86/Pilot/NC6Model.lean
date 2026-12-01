module

public import X86.Pilot.NC6Walks
public import X86.Pilot.Block
public import X86.Pilot.PairValuesModel
public import X86.Code.F.Table_pair_values_4db91217
public import X86.Code.F.Stable_parallel_block_433b8b13

/-!
# `New_call_6`, the pool task of `table::write_pairs`: the model and the contract

The Rust (`fold_reduce`'s `map_collect` in `crates/stable_prover/parallel/src/lib.rs`, its closures from
`map_reduce_chunks_mut` and `write_pairs` in `crates/stable_prover/keccak_gkr/src/table.rs`), block `b` of the task's
range `s..e`: `acc = [ZERO; 2]` (two `F128Unreduced`, eight words); for `i` in `block(b, n, blocks)`, `rows` the
`i`th chunk of `out` (`2 BITS` elements, the last shorter), `acc ^= pair_values(summand, source, i, rows, eq[i])`;
`slots[b] = acc`.

The closure: `&n` (8), `&blocks` (16), the fold closure (24), the slots (32). The fold closure: the chunk view of `out`
(pointer, width, length, count), the captures (`&Summand`, `&Source`, `eq`'s pointer and length).

`pair_values`' contract is taken through `PVOk`: in every memory that differs from the entry's only in what the task
writes (`XT`), at the call's registers, its precondition holds and its result is pair `i`'s values `P.val i` and rows
`P.rows i` (a property of the chunk's bytes, `Pre.rst`). The caller of the task (`write_pairs`) gives `P`.
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Code.F.New_call_2f8a699f X86.Pilot.NC6Walks

@[expose] public section

def blockL : Label := X86.Code.F.Stable_parallel_block_433b8b13.sym
def pvL : Label := X86.Code.F.Table_pair_values_4db91217.sym

/-- The XOR of `f k` for `k < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-! ## The inputs -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def nP (m : MachineData) : BitVec 64 := cw m 8
def bP (m : MachineData) : BitVec 64 := cw m 16
def fc (m : MachineData) : BitVec 64 := cw m 24
def slP (m : MachineData) : BitVec 64 := cw m 32
def nN (m : MachineData) : Nat := (word m.dmem (nP m)).toNat
def bN (m : MachineData) : Nat := (word m.dmem (bP m)).toNat
/-- The fold closure: the view, the captures. -/
def vP (m : MachineData) : BitVec 64 := word m.dmem (fc m)
def cP (m : MachineData) : BitVec 64 := word m.dmem (fc m + BitVec.ofNat 64 8)
def vw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (vP m + BitVec.ofNat 64 o)
def oP (m : MachineData) : BitVec 64 := vw m 0
def wd (m : MachineData) : Nat := (vw m 8).toNat
def oLen (m : MachineData) : Nat := (vw m 16).toNat
def cnt (m : MachineData) : Nat := (vw m 24).toNat
def kw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (cP m + BitVec.ofNat 64 o)
def smP (m : MachineData) : BitVec 64 := kw m 0
def srcP (m : MachineData) : BitVec 64 := kw m 8
def eqP (m : MachineData) : BitVec 64 := kw m 16
def eqN (m : MachineData) : Nat := (kw m 24).toNat

/-- `block(b, n, blocks)`'s start; block `b` ends at `lo (b + 1)`. -/
def lo (m : MachineData) (b : Nat) : Nat := nN m * b / bN m
/-- Word `h` of `eq[i]`. -/
def eqw (m : MachineData) (i h : Nat) : BitVec 64 := word m.dmem (eqP m + BitVec.ofNat 64 (16 * i + 8 * h))
/-- Chunk `i` of `out`. -/
def rowsA (m : MachineData) (i : Nat) : BitVec 64 := oP m + BitVec.ofNat 64 (16 * (wd m * i))
def rowsL (m : MachineData) (i : Nat) : Nat := min (wd m) (oLen m - wd m * i)
/-- Output slot `b` (two `F128Unreduced`, 64 bytes). -/
def slotA (m : MachineData) (b : Nat) : BitVec 64 := slP m + BitVec.ofNat 64 (64 * b)

/-- The frame (region 0): from `pair_values`' return address up; the stack, `pair_values`' 12224 bytes below it. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 304
def K (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 12528

/-- What the caller gives: pair `i`'s word `j`, and what its rows are. -/
structure PV where
  val : Nat → Nat → BitVec 64
  rows : Nat → DataMem → Prop

/-- Block `b`'s accumulator after its first `t` pairs, and at its end. -/
def accV (P : PV) (m : MachineData) (b t j : Nat) : BitVec 64 := xs t fun u => P.val (lo m b + u) j
def slotV (P : PV) (m : MachineData) (b j : Nat) : BitVec 64 := accV P m b (lo m (b + 1) - lo m b) j

/-- What the task may write: the stack below the return address, the range's slots, the chunks of its pairs. -/
def XT (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (K m) 12528 q ∨ InRange (slotA m (sOf m)) (64 * (eOf m - sOf m)) q ∨
    ∃ i, lo m (sOf m) ≤ i ∧ i < lo m (eOf m) ∧ InRange (rowsA m i) (16 * rowsL m i) q

/-- `pair_values`' call for pair `i`: its arguments, `eq[i]` on the stack, DF clear. -/
structure Shape (m : MachineData) (i : Nat) (c : MachineData) : Prop where
  rsp : rspOf c = B m
  rdi : c.regs.get64 .rdi = B m + BitVec.ofNat 64 184
  rsi : c.regs.get64 .rsi = smP m
  rdx : c.regs.get64 .rdx = srcP m
  rcx : c.regs.get64 .rcx = BitVec.ofNat 64 i
  r8 : c.regs.get64 .r8 = rowsA m i
  r9 : c.regs.get64 .r9 = BitVec.ofNat 64 (rowsL m i)
  e0 : word c.dmem (B m + BitVec.ofNat 64 8) = eqw m i 0
  e1 : word c.dmem (B m + BitVec.ofNat 64 16) = eqw m i 1
  df : c.df = false

section
variable [XHostV]

/-- **Pair `i`'s call**: in any memory differing from the entry's only in `XT`, `pair_values`' precondition, and its
result `P.val i`, its rows `P.rows i`. -/
def PVOk (P : PV) (m : MachineData) (i : Nat) : Prop :=
  ∀ c, Shape m i c → Kept m.dmem c.dmem → SameOutside m.dmem c.dmem (XT m) →
    PairValuesModel.Pre c ∧ ∀ r, PairValuesModel.Post c r →
      (∀ j < 8, word r.dmem (B m + BitVec.ofNat 64 (184 + 8 * j)) = P.val i j) ∧ P.rows i r.dmem

/-- A read-only input: data memory, not wrapping, apart from the stack, the slots and `out`. -/
structure Ro (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (K m) 12536
  sl : Apart a n (slotA m (sOf m)) (64 * (eOf m - sOf m))
  ob : Apart a n (oP m) (16 * oLen m)

/-- **The precondition**: the stack (12528 bytes below the return address, and it), the range's slots (from the
slots' start not wrapping), `out` not wrapping, apart (the range's
chunks from the stack); the closures, the cells, the view, the captures and `eq`
read-only, those a walk reads together apart; DF clear. The Rust's invariants the binary's checks need: `blocks`
nonzero (`block`'s division), the products `n b` not wrapping, the pairs within the view's count and `eq`
(`eq[i]`), each chunk's start inside `out`. Each pair's call (`pv`), its rows' property local to its
chunk (`rst`). -/
structure Pre (P : PV) (m : MachineData) : Prop where
  sp : 12528 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (K m) 12536
  kNw : NoWrap (K m) 12536
  df : m.df = false
  sMap : Mapped m.dmem (slotA m (sOf m)) (64 * (eOf m - sOf m))
  sNw : NoWrap (slotA m (sOf m)) (64 * (eOf m - sOf m))
  sLt : (slP m).toNat + 64 * eOf m ≤ 2 ^ 64
  sK : Apart (slotA m (sOf m)) (64 * (eOf m - sOf m)) (K m) 12536
  oNw : NoWrap (oP m) (16 * oLen m)
  oK : ∀ i, lo m (sOf m) ≤ i → i < lo m (eOf m) → ∀ q, InRange (rowsA m i) (16 * rowsL m i) q →
    ¬InRange (K m) 12536 q
  oS : Apart (oP m) (16 * oLen m) (slotA m (sOf m)) (64 * (eOf m - sOf m))
  cl : Ro m (clOf m) 40
  nC : Ro m (nP m) 8
  bC : Ro m (bP m) 8
  fC : Ro m (fc m) 16
  vC : Ro m (vP m) 32
  cC : Ro m (cP m) 32
  eC : Ro m (eqP m) (16 * eqN m)
  nb : Apart (nP m) 8 (bP m) 8
  fv : Apart (fc m) 16 (vP m) 32
  fk : Apart (fc m) 16 (cP m) 32
  fe : Apart (fc m) 16 (eqP m) (16 * eqN m)
  vk : Apart (vP m) 32 (cP m) 32
  ve : Apart (vP m) 32 (eqP m) (16 * eqN m)
  ke : Apart (cP m) 32 (eqP m) (16 * eqN m)
  bk : bN m ≠ 0
  ov : nN m * eOf m < 2 ^ 64
  hiC : lo m (eOf m) ≤ cnt m
  hiE : lo m (eOf m) ≤ eqN m
  rw : ∀ i, i < lo m (eOf m) → wd m * i < oLen m
  pv : ∀ i, lo m (sOf m) ≤ i → i < lo m (eOf m) → PVOk P m i
  rst : ∀ i, lo m (sOf m) ≤ i → i < lo m (eOf m) → ∀ d d' : DataMem,
    (∀ q, InRange (rowsA m i) (16 * rowsL m i) q → d'.get? q = d.get? q) → P.rows i d → P.rows i d'

/-- **The postcondition**: each slot of the range its block's XOR of its pairs' values; each pair's rows; nothing
written outside `XT`; the callee-saved registers kept. -/
def Post (P : PV) (m m' : MachineData) : Prop :=
  (∀ b, sOf m ≤ b → b < eOf m → ∀ j < 8, word m'.dmem (slotA m b + BitVec.ofNat 64 (8 * j)) = slotV P m b j) ∧
    (∀ i, lo m (sOf m) ≤ i → i < lo m (eOf m) → P.rows i m'.dmem) ∧ SameOutside m.dmem m'.dmem (XT m) ∧ Saved m m'

def Ret (P : PV) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post P m st.data

/-! ## The invariants -/

/-- The frame's words: the cells, the slots, `e`, the fold closure, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(96, bP m), (104, nP m), (112, slP m), (120, m.regs.get64 .rdx), (136, fc m), (256, m.regs.get64 .rbx),
    (264, m.regs.get64 .r12), (272, m.regs.get64 .r13), (280, m.regs.get64 .r14), (288, m.regs.get64 .r15),
    (296, m.regs.get64 .rbp), (304, word m.dmem (rspOf m))]

/-- Slots `s..b` and pairs `lo s..i` done. -/
structure Done (P : PV) (m : MachineData) (d : DataMem) (b i : Nat) : Prop where
  slot : ∀ b', sOf m ≤ b' → b' < b → ∀ j < 8, word d (slotA m b' + BitVec.ofNat 64 (8 * j)) = slotV P m b' j
  rows : ∀ i', lo m (sOf m) ≤ i' → i' < i → P.rows i' d

/-- What every point past the entry keeps. -/
structure Bs (P : PV) (m : MachineData) (b i : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  done : Done P m d.dmem b i
  fr : SameOutside m.dmem d.dmem (XT m)
  rsp : rspOf d = B m + BitVec.ofNat 64 8

/-- The registers between blocks: `&n`, `&blocks`, `b`, `e`, the slots, `&acc[1]`. -/
structure Rg (m : MachineData) (b : Nat) (d : MachineData) : Prop where
  r12 : d.regs.get64 .r12 = B m + BitVec.ofNat 64 56
  r13 : d.regs.get64 .r13 = nP m
  rbp : d.regs.get64 .rbp = bP m
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 b
  rbx : d.regs.get64 .rbx = m.regs.get64 .rdx
  r15 : d.regs.get64 .r15 = slP m

/-- At block `b`'s head (51). -/
structure H51 (k : Nat) (P : PV) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 51)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs P m b (lo m b) st.data
  rg : Rg m b st.data

/-- The accumulator's zeroed words. -/
def zs : List Nat := [24, 32, 40, 48, 56, 64, 72, 80]

/-- Back from `block` (60): its range in RAX and RDX, the accumulator zero. -/
structure A60 (k : Nat) (P : PV) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs P m b (lo m b) st.data
  rg : Rg m b st.data
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (lo m b)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (lo m (b + 1))
  z : ∀ o ∈ zs, word st.data.dmem (B m + BitVec.ofNat 64 o) = 0

/-- At the slot store (35): block `b`'s eight words, in R10, R11, at 40, 48, in R8, RDI, at 72, 80. -/
structure H35 (k : Nat) (P : PV) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs P m b (lo m (b + 1)) st.data
  rg : Rg m b st.data
  r10 : st.data.regs.get64 .r10 = slotV P m b 0
  r11 : st.data.regs.get64 .r11 = slotV P m b 1
  w40 : word st.data.dmem (B m + BitVec.ofNat 64 40) = slotV P m b 2
  w48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = slotV P m b 3
  r8 : st.data.regs.get64 .r8 = slotV P m b 4
  rdi : st.data.regs.get64 .rdi = slotV P m b 5
  w72 : word st.data.dmem (B m + BitVec.ofNat 64 72) = slotV P m b 6
  w80 : word st.data.dmem (B m + BitVec.ofNat 64 80) = slotV P m b 7

/-- At pair `i`'s head (77): the accumulator after the block's pairs before `i`, in R10, R11, R12, R14, R8, RDI,
R15, RBX; `b` at 128, the block's end at 144. -/
structure I77 (k : Nat) (P : PV) (m : MachineData) (b i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 77)
  ge : sOf m ≤ b
  lt : b < eOf m
  i1 : lo m b ≤ i
  i2 : i < lo m (b + 1)
  bs : Bs P m b i st.data
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 i
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (16 * i + 8)
  w128 : word st.data.dmem (B m + BitVec.ofNat 64 128) = BitVec.ofNat 64 b
  w144 : word st.data.dmem (B m + BitVec.ofNat 64 144) = BitVec.ofNat 64 (lo m (b + 1))
  r10 : st.data.regs.get64 .r10 = accV P m b (i - lo m b) 0
  r11 : st.data.regs.get64 .r11 = accV P m b (i - lo m b) 1
  r12 : st.data.regs.get64 .r12 = accV P m b (i - lo m b) 2
  r14 : st.data.regs.get64 .r14 = accV P m b (i - lo m b) 3
  r8 : st.data.regs.get64 .r8 = accV P m b (i - lo m b) 4
  rdi : st.data.regs.get64 .rdi = accV P m b (i - lo m b) 5
  r15 : st.data.regs.get64 .r15 = accV P m b (i - lo m b) 6
  rbx : st.data.regs.get64 .rbx = accV P m b (i - lo m b) 7

/-- Back from pair `i`'s `pair_values` (118): the accumulator before `i` in RBX, RBP, at 168, in R13, at 176, 160,
in R14, R15; pair `i`'s words from 184; `16 i + 8` in R12, `i + 1` at 152. -/
structure A118 (k : Nat) (P : PV) (m : MachineData) (b i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 118)
  ge : sOf m ≤ b
  lt : b < eOf m
  i1 : lo m b ≤ i
  i2 : i < lo m (b + 1)
  bs : Bs P m b (i + 1) st.data
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (16 * i + 8)
  w128 : word st.data.dmem (B m + BitVec.ofNat 64 128) = BitVec.ofNat 64 b
  w144 : word st.data.dmem (B m + BitVec.ofNat 64 144) = BitVec.ofNat 64 (lo m (b + 1))
  w152 : word st.data.dmem (B m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (i + 1)
  rbx : st.data.regs.get64 .rbx = accV P m b (i - lo m b) 0
  rbp : st.data.regs.get64 .rbp = accV P m b (i - lo m b) 1
  w168 : word st.data.dmem (B m + BitVec.ofNat 64 168) = accV P m b (i - lo m b) 2
  r13 : st.data.regs.get64 .r13 = accV P m b (i - lo m b) 3
  w176 : word st.data.dmem (B m + BitVec.ofNat 64 176) = accV P m b (i - lo m b) 4
  w160 : word st.data.dmem (B m + BitVec.ofNat 64 160) = accV P m b (i - lo m b) 5
  r14 : st.data.regs.get64 .r14 = accV P m b (i - lo m b) 6
  r15 : st.data.regs.get64 .r15 = accV P m b (i - lo m b) 7
  val : ∀ j < 8, word st.data.dmem (B m + BitVec.ofNat 64 (184 + 8 * j)) = P.val i j

end

end

end X86.Pilot.NC6Model
