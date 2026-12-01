module

public import X86.Pilot.HashFromState
public import X86.Pilot.PermuteAvx2
public import X86.Pilot.Memcpy
public import X86.Pilot.Memset
public import X86.Spec.CallStep
public import X86.Spec.EnvKit

/-!
# Pilot: `keccak256::lanes::hash_many_from_state_uninit`, the model and the invariants

`hash_many_from_state_uninit(data, len, state, out)` (`crates/keccak256/src/lanes.rs`, AVX2 lanes): `n = out.len() / 32`
digests, digest `i` Keccak-256 from `state` over `data[i * len..][..len]` (`fin`). Groups of four inputs go through
`hash_group::<Avx2>`: the state splatted (`memset`, a broadcast, `memcpy`), each whole block absorbed word by word and
permuted by `lanes::permute::<Avx2>`, the tail's whole words, its last partial word (`memcpy` of `len % 8` bytes into a
zeroed word) and the padding, the last permutation, the digests scattered. The remaining inputs go one at a time
through `hash_from_state`. Here: the model (`absorbAt`, `tailAt`, `finalAt`, as `HashFromState`'s), the contract and
what each loop head holds.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

def permL : Label := "_RINvNtCsdMKr2rK1sPb_9keccak2565lanes7permuteNtNtB2_3x864Avx2EB4_"
def hfsL : Label := "_RNvCsdMKr2rK1sPb_9keccak25615hash_from_state"
/-- The splatted `END_BIT` constant. -/
def endL : Label := ".LCPI.Lanes_hash_many_from_state_uninit_ef7f690a.0"
def endBytes : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 128]

/-! ## The model: `hash_from_state` on a region of memory -/

/-- Lane `j` of block `q` of the input at `a`, little-endian. -/
def blkAt (d : DataMem) (a : BitVec 64) (q j : Nat) : BitVec 64 := word d (a + BitVec.ofNat 64 (136 * q + 8 * j))

/-- The state at `s` after `q` whole blocks of the input at `a`. -/
def absorbAt (d : DataMem) (s a : BitVec 64) : Nat → KeccakState
  | 0 => lanesAt d s
  | q + 1 => keccakF1600 (xorBlock (absorbAt d s a q) (blkAt d a q))

/-- Tail byte `i` of the `len`-byte input at `a`, byte `i` of its final block, the final block's lane `j`. -/
def msgAt (d : DataMem) (a : BitVec 64) (len i : Nat) : UInt8 :=
  (d.get? (a + BitVec.ofNat 64 (136 * (len / 136) + i))).getD 0
def padAt (d : DataMem) (a : BitVec 64) (len i : Nat) : UInt8 :=
  (if i < len % 136 then msgAt d a len i else 0) ^^^ (if i = len % 136 then 1 else 0) ^^^ (if i = 135 then 128 else 0)
def tailAt (d : DataMem) (a : BitVec 64) (len j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun t => padAt d a len (8 * j + t)))

/-- **Keccak-256 from the state at `s` over the `len` bytes at `a`**, as its permuted state: the digest is its first
four lanes, little-endian (`hash_from_state`). -/
def finalAt (d : DataMem) (s a : BitVec 64) (len : Nat) : KeccakState :=
  keccakF1600 (xorBlock (absorbAt d s a (len / 136)) (tailAt d a len))

theorem absorbN_eq (m : MachineData) : ∀ q, HashFromState.absorbN m q =
    absorbAt m.dmem (HashFromState.stOf m) (HashFromState.dataOf m) q
  | 0 => rfl
  | q + 1 => by rw [HashFromState.absorbN, absorbAt, absorbN_eq m q]; rfl

/-- `hash_from_state`'s state, as `finalAt`. -/
theorem final_eq (m : MachineData) : HashFromState.final m =
    finalAt m.dmem (HashFromState.stOf m) (HashFromState.dataOf m) (HashFromState.lenOf m) := by
  unfold HashFromState.final finalAt
  rw [absorbN_eq]
  rfl

/-! ## The arguments -/

def datOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def dlenOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def stOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8
def olenOf (m : MachineData) : Nat := (m.regs.get64 .r9).toNat
/-- The digests, the groups of four. -/
def nOf (m : MachineData) : Nat := olenOf m / 32
def ngOf (m : MachineData) : Nat := nOf m / 4
/-- The whole blocks, the tail's whole words, its last partial word's length. -/
def nbOf (m : MachineData) : Nat := lenOf m / 136
def wOf (m : MachineData) : Nat := lenOf m % 136 / 8
def ptOf (m : MachineData) : Nat := lenOf m % 136 % 8

/-- Input `i`. -/
def inp (m : MachineData) (i : Nat) : BitVec 64 := datOf m + BitVec.ofNat 64 (i * lenOf m)

/-- **Digest `i`'s state**: Keccak-256 from `state` over input `i`. -/
def fin (m : MachineData) (i : Nat) : KeccakState := finalAt m.dmem (stOf m) (inp m i) (lenOf m)

/-- Input `i`'s state after `b` whole blocks, its lane `j` of block `b`, its last partial word. -/
def Ab (m : MachineData) (i b : Nat) : KeccakState := absorbAt m.dmem (stOf m) (inp m i) b
def Bk (m : MachineData) (i b j : Nat) : BitVec 64 := blkAt m.dmem (inp m i) b j
def pw (m : MachineData) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun t =>
    if t < ptOf m then msgAt m.dmem (inp m i) (lenOf m) (8 * wOf m + t) else 0))

/-- The state's lanes while block `b`'s first `i` words are absorbed into input `i'`'s. -/
def stK (m : MachineData) (i' b i j : Nat) : BitVec 64 :=
  if j < i then (lane (Ab m i' b) j).toBitVec ^^^ Bk m i' b j else (lane (Ab m i' b) j).toBitVec

/-! ## The stack -/

/-- The pushes and the return address (`SA`), the frame (`F`, the aligned RSP), the region the walks see (`G`, with
the callees' frames below `F`), the stack the function and its callees write (`T`). -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def F (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1920
def G (m : MachineData) : BitVec 64 := F m - BitVec.ofNat 64 1024
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 3024

/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

def endV : BitVec 64 := BitVec.ofNat 64 9223372036854775808
def padV (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (2 ^ (8 * ptOf m))

/-- The frame's words set before the groups, from `G`. -/
def cs (m : MachineData) : List (Nat × BitVec 64) :=
  [(1048, BitVec.ofNat 64 (ptOf m)), (1088, F m + BitVec.ofNat 64 (1088 + 32 * wOf m)), (1096, m.regs.get64 .r9),
    (1104, BitVec.ofNat 64 (nOf m)), (1112, m.regs.get64 .rsi), (1120, datOf m), (1128, outOf m),
    (1144, BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m)),
    (1152, BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m)), (1160, BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m)),
    (1168, BitVec.ofNat 64 (136 * nbOf m)), (1176, BitVec.ofNat 64 (32 * wOf m)), (1208, BitVec.ofNat 64 (nbOf m)),
    (1248, endV), (1256, endV), (1264, endV), (1272, endV), (1280, padV m), (1288, padV m), (1296, padV m),
    (1304, padV m)]

/-- Group `g`'s inputs, and its block-`nb` words. -/
def gw (m : MachineData) (g : Nat) : List (Nat × BitVec 64) :=
  [(1064, inp m (4 * g)), (1080, inp m (4 * g) + BitVec.ofNat 64 (136 * nbOf m))]

/-- Set by group `g`'s head: the next group's digests, its index, the bytes of digests left after it. -/
def gw2 (m : MachineData) (g : Nat) : List (Nat × BitVec 64) :=
  [(1184, outOf m + BitVec.ofNat 64 (128 * (g + 1))), (1192, BitVec.ofNat 64 (g + 1)),
    (1200, BitVec.ofNat 64 (128 * ngOf m - 128 * (g + 1)))]

/-- What the remaining inputs read. -/
def rs (m : MachineData) : List (Nat × BitVec 64) :=
  [(1096, m.regs.get64 .r9), (1104, BitVec.ofNat 64 (nOf m)), (1112, m.regs.get64 .rsi), (1120, datOf m),
    (1128, outOf m)]

/-- Lane `j` of state `s` of the four, as a function of `(s, j)`. -/
def StAt (m : MachineData) (d : DataMem) (v : Nat → Nat → BitVec 64) : Prop :=
  ∀ j < 25, ∀ s < 4, word d (F m + BitVec.ofNat 64 (1088 + 32 * j + 8 * s)) = v s j

/-- Digests `0 .. c` written. -/
def Done (m : MachineData) (d : DataMem) (c : Nat) : Prop :=
  ∀ i < c, ∀ j < 4, word d (outOf m + BitVec.ofNat 64 (32 * i + 8 * j)) = (lane (fin m i) j).toBitVec

/-- Written once digests `0 .. c` are: those digests and the stack. -/
def Wr (m : MachineData) (c : Nat) (p : BitVec 64) : Prop := InRange (outOf m) (32 * c) p ∨ InRange (T m) 3024 p

section
variable [XHostV]

/-- The precondition: `out.len()` a multiple of 32 and `data.len()` its count times `len` (else the asserts panic),
`out.len()` below `2^63` (a Rust slice's length is at most `isize::MAX`); `data`, the state, `out` and the stack
(3024 bytes below the return address) data memory, not wrapping, `data`'s end an address; the stack apart from all,
`out` apart from what is read; DF clear; the round constants, `permute`'s index vectors and the `END_BIT` constant. -/
structure Pre (m : MachineData) : Prop where
  oAl : olenOf m % 32 = 0
  oLt : olenOf m < 2 ^ 63
  dEq : dlenOf m = nOf m * lenOf m
  dMap : Mapped m.dmem (datOf m) (dlenOf m)
  dNw : NoWrap (datOf m) (dlenOf m)
  dLt : (datOf m).toNat + dlenOf m < 2 ^ 64
  sMap : Mapped m.dmem (stOf m) 200
  sNw : NoWrap (stOf m) 200
  oMap : Mapped m.dmem (outOf m) (olenOf m)
  oNw : NoWrap (outOf m) (olenOf m)
  kLo : 3024 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 3032
  kNw : NoWrap (T m) 3032
  df : m.df = false
  dK : Apart (datOf m) (dlenOf m) (T m) 3032
  sK : Apart (stOf m) 200 (T m) 3032
  oK : Apart (outOf m) (olenOf m) (T m) 3032
  dO : Apart (datOf m) (dlenOf m) (outOf m) (olenOf m)
  sO : Apart (stOf m) 200 (outOf m) (olenOf m)
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  eAt : BytesAt m.dmem (tbl endL) endBytes
  eNw : NoWrap (tbl endL) 8
  rcK : Apart (tbl rcL) 192 (T m) 3032
  m0K : Apart (tbl m0L) 32 (T m) 3032
  m1K : Apart (tbl m1L) 32 (T m) 3032
  eK : Apart (tbl endL) 8 (T m) 3032
  rcO : Apart (tbl rcL) 192 (outOf m) (olenOf m)
  m0O : Apart (tbl m0L) 32 (outOf m) (olenOf m)
  m1O : Apart (tbl m1L) 32 (outOf m) (olenOf m)
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- The postcondition: digest `i` the first four lanes of Keccak-256 from `state` over input `i`; every byte as it
was but `out` and the stack below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (nOf m) ∧ SameOutside m.dmem m'.dmem (Wr m (nOf m)) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The invariants -/

/-- What every point of group `g` keeps. -/
structure GC (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  lt : 4 * g + 4 ≤ nOf m
  cf : CallFrame m (SA m) (ws m) st.data
  cc : CallFrame m (G m) (cs m ++ gw m g) st.data
  rsp : rspOf st.data = F m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (4 * lenOf m)
  rbx : st.data.regs.get64 .rbx = outOf m + BitVec.ofNat 64 (128 * g)
  done : Done m st.data.dmem (4 * g)
  frame : SameOutside m.dmem st.data.dmem (Wr m (4 * g))

/-- At group `g`'s head. -/
structure H72 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 72)
  gc : GC m g st
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 g
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (128 * ngOf m - 128 * g)
  r15 : st.data.regs.get64 .r15 = stOf m

/-- Back from `memset`. -/
structure A92 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 92)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m

/-- Back from `memcpy`: the state splatted. -/
structure A105 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 105)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  st : StAt m st.data.dmem fun s j => (lane (Ab m (4 * g + s) 0) j).toBitVec

/-- At word `i` of block `b`'s absorption. -/
structure K207 (k : Nat) (m : MachineData) (g b i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 207)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  bl : b < nbOf m
  il : i < 17
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (136 * b + 8 * i)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i)
  rdx : st.data.regs.get64 .rdx = inp m (4 * g) + BitVec.ofNat 64 (136 * b + 8 * i)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (32 * i)
  r14 : st.data.regs.get64 .r14 = inp m (4 * g) + BitVec.ofNat 64 (136 * b)
  z1 : st.data.zmms.get512 .mm1 = 0
  w192 : word st.data.dmem (G m + BitVec.ofNat 64 1216) = BitVec.ofNat 64 (b + 1)
  w16 : word st.data.dmem (G m + BitVec.ofNat 64 1040) = BitVec.ofNat 64 (136 * b)
  w48 : word st.data.dmem (G m + BitVec.ofNat 64 1072) = BitVec.ofNat 64 (5 * lenOf m - 136 * b)
  st : StAt m st.data.dmem fun s j => stK m (4 * g + s) b i j

/-- Back from block `b`'s permutation. -/
structure A240 (k : Nat) (m : MachineData) (g b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 240)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  bl : b < nbOf m
  r14 : st.data.regs.get64 .r14 = inp m (4 * g) + BitVec.ofNat 64 (136 * b)
  w192 : word st.data.dmem (G m + BitVec.ofNat 64 1216) = BitVec.ofNat 64 (b + 1)
  w16 : word st.data.dmem (G m + BitVec.ofNat 64 1040) = BitVec.ofNat 64 (136 * b)
  w48 : word st.data.dmem (G m + BitVec.ofNat 64 1072) = BitVec.ofNat 64 (5 * lenOf m - 136 * b)
  st : StAt m st.data.dmem fun s j => (lane (Ab m (4 * g + s) (b + 1)) j).toBitVec

/-- Every whole block absorbed. -/
structure C107 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 107)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  st : StAt m st.data.dmem fun s j => (lane (Ab m (4 * g + s) (nbOf m)) j).toBitVec

/-- At the tail's word `i`. -/
structure W117 (k : Nat) (m : MachineData) (g i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 117)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  il : i < wOf m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (136 * nbOf m + 8 * i)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (5 * lenOf m - 136 * nbOf m - 8 * i)
  rdx : st.data.regs.get64 .rdx = inp m (4 * g) + BitVec.ofNat 64 (136 * nbOf m + 8 * i)
  rdi : st.data.regs.get64 .rdi = F m + BitVec.ofNat 64 (1088 + 32 * i)
  r14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 (1088 + 32 * wOf m)
  z1 : st.data.zmms.get512 .mm1 = 0
  st : StAt m st.data.dmem fun s j => stK m (4 * g + s) (nbOf m) i j

/-- The tail's whole words absorbed. -/
structure B147 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 147)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  r14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 (1088 + 32 * wOf m)
  z1 : st.data.zmms.get512 .mm1 = 0
  st : StAt m st.data.dmem fun s j => stK m (4 * g + s) (nbOf m) (wOf m) j

/-- What the partial words' loop keeps: lane `w` of each state at 192, the state's address at 32. -/
structure PW (m : MachineData) (g : Nat) (d : DataMem) : Prop where
  w32 : word d (G m + BitVec.ofNat 64 1056) = stOf m
  sw : ∀ s < 4, word d (G m + BitVec.ofNat 64 (1216 + 8 * s)) = (lane (Ab m (4 * g + s) (nbOf m)) (wOf m)).toBitVec
  st : StAt m d fun s j => stK m (4 * g + s) (nbOf m) (wOf m) j

/-- At input `4 g + l`'s partial word, those before it at 288. -/
structure T160 (k : Nat) (m : MachineData) (g l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 160)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  ll : l < 4
  pp : 0 < ptOf m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (8 * l)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (ptOf m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m + l * lenOf m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m - l * lenOf m)
  pk : PW m g st.data.dmem
  pws : ∀ s < l, word st.data.dmem (G m + BitVec.ofNat 64 (1312 + 8 * s)) = pw m (4 * g + s)

/-- Back from input `4 g + l`'s partial word's `memcpy`. -/
structure U177 (k : Nat) (m : MachineData) (g l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 177)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  ll : l < 4
  pp : 0 < ptOf m
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m + (l + 1) * lenOf m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m - (l + 1) * lenOf m)
  w112 : word st.data.dmem (G m + BitVec.ofNat 64 1136) = pw m (4 * g + l)
  w48 : word st.data.dmem (G m + BitVec.ofNat 64 1072) = BitVec.ofNat 64 (8 * l)
  w16 : word st.data.dmem (G m + BitVec.ofNat 64 1040) = BitVec.ofNat 64 (8 * l + 8)
  pk : PW m g st.data.dmem
  pws : ∀ s < l, word st.data.dmem (G m + BitVec.ofNat 64 (1312 + 8 * s)) = pw m (4 * g + s)

/-- Four lanes, as a YMM register holds them. -/
def L4 (a b c d : BitVec 64) : BitVec 512 := ((d ++ c) ++ (b ++ a)).zeroExtend 512

/-- Lane `w` of state `s` with its partial word. -/
def vw (m : MachineData) (g s : Nat) : BitVec 64 :=
  (lane (Ab m (4 * g + s) (nbOf m)) (wOf m)).toBitVec ^^^ pw m (4 * g + s)

/-- Before the padding: lane `w` with the partial words in YMM0. -/
structure V251 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 251)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  r14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 (1088 + 32 * wOf m)
  z0 : st.data.zmms.get512 .mm0 = L4 (vw m g 0) (vw m g 1) (vw m g 2) (vw m g 3)
  st : StAt m st.data.dmem fun s j => stK m (4 * g + s) (nbOf m) (wOf m) j

/-- Back from the last permutation: the four digests' states. -/
structure A260 (k : Nat) (m : MachineData) (g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 260)
  gc : GC m g st
  c2 : CallFrame m (G m) (gw2 m g) st.data
  r15 : st.data.regs.get64 .r15 = stOf m
  st : StAt m st.data.dmem fun s j => (lane (fin m (4 * g + s)) j).toBitVec

/-- Past the groups. -/
structure R304 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 304)
  cf : CallFrame m (SA m) (ws m) st.data
  rw : CallFrame m (G m) (rs m) st.data
  rsp : rspOf st.data = F m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = stOf m
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  done : Done m st.data.dmem (4 * ngOf m)
  frame : SameOutside m.dmem st.data.dmem (Wr m (4 * ngOf m))

/-- What the remaining inputs' loop keeps. -/
structure RC (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  ge : 4 * ngOf m ≤ i
  cf : CallFrame m (SA m) (ws m) st.data
  rw : CallFrame m (G m) (rs m) st.data
  rsp : rspOf st.data = F m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  w32 : word st.data.dmem (G m + BitVec.ofNat 64 1056) = stOf m
  done : Done m st.data.dmem i
  frame : SameOutside m.dmem st.data.dmem (Wr m i)

/-- At remaining input `i`. -/
structure Q324 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 324)
  rc : RC m i st
  lt : i < nOf m
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 i
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (32 * i)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (olenOf m - 32 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (i * lenOf m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((nOf m - i + 1) * lenOf m)

/-- Back from input `i`'s `hash_from_state`: its digest at 288. -/
structure Q349 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 349)
  rc : RC m i st
  lt : i < nOf m
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (32 * i + 32)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (olenOf m - 32 * i - 32)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 ((i + 1) * lenOf m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((nOf m - i) * lenOf m)
  w24 : word st.data.dmem (G m + BitVec.ofNat 64 1048) = BitVec.ofNat 64 (i + 1)
  w16 : word st.data.dmem (G m + BitVec.ofNat 64 1040) = outOf m + BitVec.ofNat 64 (32 * i)
  dg : ∀ j < 4, word st.data.dmem (G m + BitVec.ofNat 64 (1312 + 8 * j)) = (lane (fin m i) j).toBitVec

/-- At the epilogue, every digest written. -/
structure X356 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 356)
  cf : CallFrame m (SA m) (ws m) st.data
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  done : Done m st.data.dmem (nOf m)
  frame : SameOutside m.dmem st.data.dmem (Wr m (nOf m))

end

/-! ## Geometry -/

/-- The places as numbers. -/
structure Geo (m : MachineData) : Prop where
  sa : (SA m).toNat = (rspOf m).toNat - 48
  f : (F m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 1920
  g : (G m).toNat = (F m).toNat - 1024
  t : (T m).toNat = (rspOf m).toNat - 3024
  lo : 3024 ≤ (rspOf m).toNat
  hi : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem geo {m : MachineData} (h : 3024 ≤ (rspOf m).toNat) (hn : NoWrap (T m) 3032) : Geo m := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ht : (T m).toNat = (rspOf m).toNat - 3024 := by
    unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hf : (F m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 1920 := by
    unfold F
    have ha := and_m32 (SA m)
    rw [hsa] at ha
    rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
    omega
  refine ⟨hsa, hf, ?_, ht, h, ?_⟩
  · unfold G; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hf]; omega
  · unfold NoWrap at hn; omega

theorem Geo.g_al {m : MachineData} (h : Geo m) : (G m).toNat % 2 ^ 5 = 0 := by
  have := h.g; have := h.f; have := h.lo; omega

theorem fg (m : MachineData) : F m = G m + BitVec.ofNat 64 1024 := by
  unfold G; exact (BitVec.sub_add_cancel _ _).symm

theorem fo (m : MachineData) (o : Nat) :
    F m + BitVec.ofNat 64 o = G m + BitVec.ofNat 64 (1024 + o) := by
  rw [fg, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sa_add (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

end

end X86.Pilot.HashMany
