module

public import X86.Pilot.NewCall0SCuts1

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's cuts, the layers and the error

Per layer `l` (the loop's head, 782; the heights' sum, 790): `Enc`'s hasher (831 `memset`, 835, 839 the prefix, 843
the clone, 847 the message, 851 the clone, 858 the counter, 861 `finalize`); the chains (895 a chain's head, 917 a
step's head, 938 back from a step); the ends' copy (959) and the leaf (974); `sp_counter` (1019 `from_iter`, 1024 its
push); `digit_hints` (1029) and its pushes (1038, 1043 `malloc`, 1055 the push, 1063 `free`); the chain values
(1067, 1074); `path_range` (1079); `tree_fold` (1092, 1109 `malloc`, 1123 the push, 1138 the node). The error: back
from the streams' drop (1233) and from the hints' `free` (1237).
-/

namespace X86.Pilot.NewCall0SCuts

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.HasherModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0SModel

@[expose] public section

/-! ## A layer's model values -/

section
variable [XHostV]

/-- The message layer `l` signs and the streams before it. -/
def sgOf (m : MachineData) (i l : Nat) : List UInt8 := ((stL m.dmem (sT m i) l).getD ([], [])).1
def hsOf (m : MachineData) (i l : Nat) : List Strm := ((stL m.dmem (sT m i) l).getD ([], [])).2
/-- Layer `l`'s codeword digest and leaf. -/
def enL (m : MachineData) (i l : Nat) : List UInt8 := encD m.dmem (sT m i) l (sgOf m i l)
def lfB (m : MachineData) (i l : Nat) : List UInt8 := wleaf m.dmem (sT m i) l (enL m i l)
/-- Layer `l`'s key. -/
def trS (m : MachineData) (i l : Nat) : Nat := trL m.dmem (sT m i) l
def lfS (m : MachineData) (i l : Nat) : Nat := lfL m.dmem (sT m i) l
/-- Layer `l`'s counter. -/
def ctS (m : MachineData) (i l : Nat) : Nat := ctrN m.dmem (sT m i) l
/-- `Enc`'s hash input. -/
def encI (m : MachineData) (i l : Nat) : List UInt8 :=
  seedB m.dmem (sT m i) ++ adrs l (trS m i l) 7 (lfS m i l) 0 0 ++ sgOf m i l ++ be32 (ctS m i l)

end

/-- The digits of `e` as bytes at `a`. -/
def DgAt (d : DataMem) (a : BitVec 64) (e : List UInt8) : Prop :=
  ∀ j < 64, d.get? (a + BitVec.ofNat 64 j) = some (UInt8.ofNat (dgt e j))

section
variable [AllocModel] [XHostV]

/-- The layer's words: the tuple, layer `l`'s signature at 80, the index, the paths at 440; the message at 784; the
state before `l` some. -/
structure LF (m : MachineData) (i l : Nat) (d : DataMem) : Prop where
  lt : l < 3
  ok : stL m.dmem (sT m i) l ≠ none
  ws : WordsAt d (SP m) [(56, sT m i), (80, lyA (sT m i) l), (248, BitVec.ofNat 64 (ixS m i)), (440, tO m i 4288)]
  sg : bytesOf d (SP m + BitVec.ofNat 64 784) 16 = sgOf m i l

/-- The key's words, from 831: the tree, the layer and the leaf big endian at 16, 72, 88; `l` at 128, `l + 1` at
448, the leaf at 456. -/
structure KF (m : MachineData) (i l : Nat) (d : DataMem) : Prop where
  tr : bytesOf d (SP m + BitVec.ofNat 64 16) 8 = be64 (trS m i l)
  ly : bytesOf d (SP m + BitVec.ofNat 64 72) 4 = be32 l
  lf : bytesOf d (SP m + BitVec.ofNat 64 88) 4 = be32 (lfS m i l)
  ws : WordsAt d (SP m) [(128, BitVec.ofNat 64 l), (448, BitVec.ofNat 64 (l + 1)), (456, BitVec.ofNat 64 (lfS m i l))]

/-- **The layers' head** (782) at layer `l`: the streams before it; RDI `l`, R15 `4656 + 1028 l`, RBP 1, R12 1216,
RBX 2240. -/
structure X782 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 782)
  sh : SH m i d0 (hsOf m i l) st
  lf : LF m i l st.data.dmem
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 l
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (4656 + 1028 * l)
  rbp : st.data.regs.get64 .rbp = 1
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **The heights' sum** (790) at `q < l`: RCX the first `q` heights' sum, RDX `q`, RAX layer `l`'s height, RSI the
index, R14 208. -/
structure X790 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l q : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 790)
  sh : SH m i d0 (hsOf m i l) st
  lf : LF m i l st.data.dmem
  lt : q < l
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * q)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 q
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (hL l)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (ixS m i)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 l
  r14 : st.data.regs.get64 .r14 = SP m + BitVec.ofNat 64 208
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (4656 + 1028 * l)
  rbp : st.data.regs.get64 .rbp = 1
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- `Enc`'s hasher's common facts: the key's words; R13 the counter, R14 208, R15 `4656 + 1028 (l + 1)`, RBP 1,
R12 1216, RBX 2240. -/
structure EK (m : MachineData) (i l : Nat) (d : MachineData) : Prop where
  lf : LF m i l d.dmem
  kf : KF m i l d.dmem
  r14 : d.regs.get64 .r14 = SP m + BitVec.ofNat 64 208
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (4656 + 1028 * (l + 1))
  rbp : d.regs.get64 .rbp = 1
  r12 : d.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  rbx : d.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Between `Enc`'s hasher calls** (831 to 858): the address at 208 (its first four bytes the counter's from 858),
R13 the counter until 851; the hasher at 1216 has absorbed `n1` bytes of the input, the clone at 2240 `n2` (from
843). -/
structure XE (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l p n1 n2 : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  sh : SH m i d0 (hsOf m i l) st
  ek : EK m i l st.data
  ad : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 212) 28 = (adrs l (trS m i l) 7 (lfS m i l) 0 0).drop 4
  ad4 : p < 858 → bytesOf st.data.dmem (SP m + BitVec.ofNat 64 208) 4 = be32 l
  ct : p ≤ 851 → st.data.regs.get64 .r13 = BitVec.ofNat 64 (ctS m i l)
  cb : p = 858 → bytesOf st.data.dmem (SP m + BitVec.ofNat 64 136) 4 = be32 (ctS m i l) ∧
    bytesOf st.data.dmem (SP m + BitVec.ofNat 64 208) 4 = be32 (ctS m i l)
  h1 : HVs st.data.dmem (SP m + BitVec.ofNat 64 1216) ((encI m i l).take n1)
  h2 : 843 ≤ p → HVs st.data.dmem (SP m + BitVec.ofNat 64 2240) ((encI m i l).take n2)

/-- **Back from `Enc`'s `finalize`** (861): its output at 2240. -/
structure X861 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 861)
  sh : SH m i d0 (hsOf m i l) st
  ek : EK m i l st.data
  cb : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 136) 4 = be32 (ctS m i l)
  o : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = k32 (encI m i l)

/-- The chains' common facts: a codeword (its digits at 320, their sum at 64), the counter at 136, R15's value at
424; RBP 1. -/
structure CK (m : MachineData) (i l : Nat) (d : DataMem) : Prop where
  lf : LF m i l d
  kf : KF m i l d
  cw : dsum (enL m i l) = 128
  dg : DgAt d (SP m + BitVec.ofNat 64 320) (enL m i l)
  ws : WordsAt d (SP m) [(64, 128), (424, BitVec.ofNat 64 (4656 + 1028 * (l + 1)))]
  cb : bytesOf d (SP m + BitVec.ofNat 64 136) 4 = be32 (ctS m i l)

/-- The ends of the first `c` chains at `a`. -/
def EnAt (m : MachineData) (i l : Nat) (d : DataMem) (a : BitVec 64) (c : Nat) : Prop :=
  ∀ c' < c, bytesOf d (a + BitVec.ofNat 64 (16 * c')) 16 = chainS m.dmem (sT m i) l c' (dgt (enL m i l) c')

/-- **A chain's head** (895) at chain `c`: the ends before it at 1216; RCX `c`. -/
structure X895 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 895)
  sh : SH m i d0 (hsOf m i l) st
  ck : CK m i l st.data.dmem
  lt : c < 64
  en : EnAt m i l st.data.dmem (SP m + BitVec.ofNat 64 1216) c
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 c

/-- Chain `c`'s value after its steps from its digit to `f`. -/
def chP (m : MachineData) (i l c f : Nat) : List UInt8 :=
  let x := dgt (enL m i l) c
  (List.range' x (f - x)).foldl (fun v f => thS (seedB m.dmem (sT m i)) (adrs l (trS m i l) 0 (lfS m i l) c f) v)
    (bytesOf m.dmem (wA (sT m i) l c) 16)

/-- A step's common facts at chain `c`, from position `f` (`digit ≤ f < 3`): the value at 176, `c` at 32, `16 c` at
40, `c` big endian at 48; RBP the tuple, RDI 0, R8 the tree big endian, RBX the layer's, R13 the leaf's, R12 208,
R14 2240, R15 176. -/
structure CS (m : MachineData) (i l c f : Nat) (d : MachineData) : Prop where
  ck : CK m i l d.dmem
  lt : c < 64
  lo : dgt (enL m i l) c ≤ f
  hi : f < 3
  en : EnAt m i l d.dmem (SP m + BitVec.ofNat 64 1216) c
  ws : WordsAt d.dmem (SP m) [(32, BitVec.ofNat 64 c), (40, BitVec.ofNat 64 (16 * c))]
  cbe : bytesOf d.dmem (SP m + BitVec.ofNat 64 48) 4 = be32 c
  rbp : d.regs.get64 .rbp = sT m i
  rdi : d.regs.get64 .rdi = 0
  r8 : d.regs.get64 .r8 = word d.dmem (SP m + BitVec.ofNat 64 16)
  rbx : (d.regs.get64 .rbx).toNat % 2 ^ 32 = (wordN d.dmem (SP m + BitVec.ofNat 64 72) 4).toNat
  r13 : (d.regs.get64 .r13).toNat % 2 ^ 32 = (wordN d.dmem (SP m + BitVec.ofNat 64 88) 4).toNat
  r12 : d.regs.get64 .r12 = SP m + BitVec.ofNat 64 208
  r14 : d.regs.get64 .r14 = SP m + BitVec.ofNat 64 2240
  r15 : d.regs.get64 .r15 = SP m + BitVec.ofNat 64 176

/-- **A step's head** (917) from position `f`: the value at 176 after the steps below `f`; RAX `f`. -/
structure X917 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l c f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 917)
  sh : SH m i d0 (hsOf m i l) st
  cs : CS m i l c f st.data
  v : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 176) 16 = chP m i l c f
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 f

/-- `CS` without RDI and R8, which a call does not keep (938). -/
structure CSm (m : MachineData) (i l c f : Nat) (d : MachineData) : Prop where
  ck : CK m i l d.dmem
  lt : c < 64
  lo : dgt (enL m i l) c ≤ f
  hi : f < 3
  en : EnAt m i l d.dmem (SP m + BitVec.ofNat 64 1216) c
  ws : WordsAt d.dmem (SP m) [(32, BitVec.ofNat 64 c), (40, BitVec.ofNat 64 (16 * c))]
  cbe : bytesOf d.dmem (SP m + BitVec.ofNat 64 48) 4 = be32 c
  rbp : d.regs.get64 .rbp = sT m i
  rbx : (d.regs.get64 .rbx).toNat % 2 ^ 32 = (wordN d.dmem (SP m + BitVec.ofNat 64 72) 4).toNat
  r13 : (d.regs.get64 .r13).toNat % 2 ^ 32 = (wordN d.dmem (SP m + BitVec.ofNat 64 88) 4).toNat
  r12 : d.regs.get64 .r12 = SP m + BitVec.ofNat 64 208
  r14 : d.regs.get64 .r14 = SP m + BitVec.ofNat 64 2240
  r15 : d.regs.get64 .r15 = SP m + BitVec.ofNat 64 176

/-- **Back from a step** (938) leaving `f`: the value after it, `f + 1` at 24. -/
structure X938 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l c f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 938)
  sh : SH m i d0 (hsOf m i l) st
  cs : CSm m i l c f st.data
  v : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 176) 16 = chP m i l c (f + 1)
  ws : WordsAt st.data.dmem (SP m) [(24, BitVec.ofNat 64 (f + 1))]

/-- The leaf's common facts: R12 1216, R14 2240, R15 176, RBX 2240. -/
structure LK (m : MachineData) (i l : Nat) (d : MachineData) : Prop where
  ck : CK m i l d.dmem
  r12 : d.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r14 : d.regs.get64 .r14 = SP m + BitVec.ofNat 64 2240
  r15 : d.regs.get64 .r15 = SP m + BitVec.ofNat 64 176
  rbx : d.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Back from the ends' copy** (959): the ends at 2240. -/
structure X959 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 959)
  sh : SH m i d0 (hsOf m i l) st
  lk : LK m i l st.data
  en : EnAt m i l st.data.dmem (SP m + BitVec.ofNat 64 2240) 64

/-- **Back from the leaf** (974): the leaf at 1280. -/
structure X974 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 974)
  sh : SH m i d0 (hsOf m i l) st
  lk : LK m i l st.data
  lf : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 1280) 16 = lfB m i l

/-- The pushes' common facts: the leaf at 144, the digits at 1216; RBP 1. -/
structure PK (m : MachineData) (i l : Nat) (d : MachineData) : Prop where
  lf : LF m i l d.dmem
  kf : KF m i l d.dmem
  cw : dsum (enL m i l) = 128
  ws : WordsAt d.dmem (SP m) [(64, 128), (424, BitVec.ofNat 64 (4656 + 1028 * (l + 1)))]
  leaf : bytesOf d.dmem (SP m + BitVec.ofNat 64 144) 16 = lfB m i l
  dg : DgAt d.dmem (SP m + BitVec.ofNat 64 1216) (enL m i l)
  rbp : d.regs.get64 .rbp = 1

/-- The registers before the digits' pushes: R13 1231, R14 2240, R15 176, R12 1216. -/
structure PR (m : MachineData) (d : MachineData) : Prop where
  r13 : d.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  r14 : d.regs.get64 .r14 = SP m + BitVec.ofNat 64 2240
  r15 : d.regs.get64 .r15 = SP m + BitVec.ofNat 64 176
  r12 : d.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216

/-- **Back from `exponent_bytes(counter)`** (1019): its vector at 2240, its block apart from the hints' blocks; RBX
2240. -/
structure X1019 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1019)
  sh : SH m i d0 (hsOf m i l) st
  pk : PK m i l st.data
  pr : PR m st.data
  v : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 2240) (expB m.dmem (be32 (ctS m i l)))
  dsep : DSep st.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 2240) (hsOf m i l)
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Back from `sp_counter`'s push** (1024). -/
structure X1024 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1024)
  sh : SH m i d0 (hsDig m.dmem (sT m i) l (enL m i l) 0 (hsOf m i l)) st
  pk : PK m i l st.data
  pr : PR m st.data
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Back from `digit_hints`** (1029): its vector at 2240; RBX 2240. -/
structure X1029 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1029)
  sh : SH m i d0 (hsDig m.dmem (sT m i) l (enL m i l) 0 (hsOf m i l)) st
  pk : PK m i l st.data
  pr : PR m st.data
  v : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 2240) (digS m.dmem (enL m i l))
  dsep : DSep st.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 2240)
    (hsDig m.dmem (sT m i) l (enL m i l) 0 (hsOf m i l))
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- The digits' pushes' common facts at hint `g`: the hints' vector's words at 24 (its capacity, at least 22), R13
(its pointer), R14 (its end), its block fresh; RBX entry `g`. -/
structure GK (m : MachineData) (i l g : Nat) (d0 : DataMem) (d : MachineData) : Prop where
  pk : PK m i l d
  lt : g < 22
  cap : 22 ≤ (word d.dmem (SP m + BitVec.ofNat 64 24)).toNat
  els : elV d.dmem (d.regs.get64 .r13) 22 = digS m.dmem (enL m i l)
  blk : FB d0 d.dmem (d.regs.get64 .r13) ((word d.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16)
  r14 : d.regs.get64 .r14 = d.regs.get64 .r13 + BitVec.ofNat 64 (16 * 22)
  rbx : d.regs.get64 .rbx = d.regs.get64 .r13 + BitVec.ofNat 64 (16 * g)

/-- The hints' vector's block (R13, its capacity at 24) apart from the hints' blocks after `g` digits. -/
def DB (m : MachineData) (i l g : Nat) (d : MachineData) : Prop :=
  BSep m d.dmem (hsDig m.dmem (sT m i) l (enL m i l) g (hsOf m i l)) (d.regs.get64 .r13)
    ((word d.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16)

/-- **A digit hint's head** (1038) at `g`. -/
structure X1038 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1038)
  sh : SH m i d0 (hsDig m.dmem (sT m i) l (enL m i l) g (hsOf m i l)) st
  gk : GK m i l g d0 st.data
  db : DB m i l g st.data

/-- **Back from the hint's `malloc`** (1043): the block fresh and apart from the hints' blocks, R12 and R15 the hint's
words. -/
structure X1043 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1043)
  sh : SH m i d0 (hsDig m.dmem (sT m i) l (enL m i l) g (hsOf m i l)) st
  gk : GK m i l g d0 st.data
  r12 : st.data.regs.get64 .r12 = word st.data.dmem (st.data.regs.get64 .rbx)
  r15 : st.data.regs.get64 .r15 = word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 8)
  blk' : Fresh0 d0 st.data.dmem (st.data.regs.get64 .rax) 16
  sep : BSep m st.data.dmem (hsDig m.dmem (sT m i) l (enL m i l) g (hsOf m i l)) (st.data.regs.get64 .rax) 16
  db : DB m i l g st.data
  ap : Apart (st.data.regs.get64 .rax) 16 (st.data.regs.get64 .r13)
    ((word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16)

/-- **Back from the hint's push** (1055). -/
structure X1055 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1055)
  sh : SH m i d0 (hsDig m.dmem (sT m i) l (enL m i l) (g + 1) (hsOf m i l)) st
  gk : GK m i l g d0 st.data
  db : DB m i l (g + 1) st.data

/-- **Back from freeing the hints' vector** (1063). -/
structure X1063 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1063)
  sh : SH m i d0 (hsDig m.dmem (sT m i) l (enL m i l) 22 (hsOf m i l)) st
  pk : PK m i l st.data

/-- The streams through layer `l`'s first `c` chain values. -/
def hsC (m : MachineData) (i l c : Nat) : List Strm :=
  hsCs m.dmem (sT m i) l c (hsDig m.dmem (sT m i) l (enL m i l) 22 (hsOf m i l))

/-- **The chain values' loop** (1067 its head at `c`, `n = c`; 1074 back from value `c`'s push, `n = c + 1`): RBX
`16 n`, R12 the layer's signature, R15 96. -/
structure XV (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l p c n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  sh : SH m i d0 (hsC m i l n) st
  lf : LF m i l st.data.dmem
  kf : KF m i l st.data.dmem
  cw : dsum (enL m i l) = 128
  ws : WordsAt st.data.dmem (SP m) [(64, 128), (424, BitVec.ofNat 64 (4656 + 1028 * (l + 1)))]
  leaf : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 144) 16 = lfB m i l
  lt : c < 64
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * n)
  r12 : st.data.regs.get64 .r12 = lyA (sT m i) l
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 96

/-- The tree's common facts: the frame as for the chain values; R13 the leaf index, RBP `-height`, R14 1, RBX
2240. -/
structure TK (m : MachineData) (i l : Nat) (d : MachineData) : Prop where
  lf : LF m i l d.dmem
  kf : KF m i l d.dmem
  cw : dsum (enL m i l) = 128
  ws : WordsAt d.dmem (SP m) [(64, 128), (424, BitVec.ofNat 64 (4656 + 1028 * (l + 1)))]
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (lfS m i l)
  rbp : d.regs.get64 .rbp = BitVec.ofNat 64 (2 ^ 64 - hL l)
  r14 : d.regs.get64 .r14 = 1
  rbx : d.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240

/-- **Back from `path_range(l)`** (1079): RAX and RDX the range's ends, R15 96. -/
structure X1079 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1079)
  sh : SH m i d0 (hsC m i l 64) st
  lf : LF m i l st.data.dmem
  kf : KF m i l st.data.dmem
  cw : dsum (enL m i l) = 128
  ws : WordsAt st.data.dmem (SP m) [(64, 128), (424, BitVec.ofNat 64 (4656 + 1028 * (l + 1)))]
  leaf : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 144) 16 = lfB m i l
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (sL l)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (sL l + hL l)
  r14 : st.data.regs.get64 .r14 = 1
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 96

/-- The streams through layer `l`'s first `z` sibling pushes. -/
def hsT (m : MachineData) (i l z : Nat) : List Strm :=
  hsSib m.dmem (sT m i) l (lfB m i l) z (hsC m i l 64)

/-- Height `z`'s children over the node below. -/
def tch (m : MachineData) (i l z : Nat) : List UInt8 × List UInt8 :=
  tkids m.dmem (sT m i) l (tcur m.dmem (sT m i) l (lfB m i l) (z - 1)) (z - 1)

/-- A fold step's common facts at height `z` (1 to the layer's height): R12 `z`, R15 the sibling. -/
structure TZ (m : MachineData) (i l z : Nat) (d : MachineData) : Prop where
  tk : TK m i l d
  lo : 1 ≤ z
  hi : z ≤ hL l
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 z
  r15 : d.regs.get64 .r15 = pnA (sT m i) (sL l + (z - 1))

/-- **`tree_fold`'s head** (1092) at height `z`: the node below at 144. -/
structure X1092 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1092)
  sh : SH m i d0 (hsT m i l (z - 1)) st
  tz : TZ m i l z st.data
  cur : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 144) 16 = tcur m.dmem (sT m i) l (lfB m i l) (z - 1)

/-- **Back from the node's `malloc`** (1109): the block fresh and apart from the hints' blocks, the children at 320. -/
structure X1109 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1109)
  sh : SH m i d0 (hsT m i l (z - 1)) st
  tz : TZ m i l z st.data
  ch : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (tch m i l z).1 ++ (tch m i l z).2
  blk : Fresh0 d0 st.data.dmem (st.data.regs.get64 .rax) 32
  sep : BSep m st.data.dmem (hsT m i l (z - 1)) (st.data.regs.get64 .rax) 32

/-- **Back from the siblings' push** (1123). -/
structure X1123 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1123)
  sh : SH m i d0 (hsT m i l z) st
  tz : TZ m i l z st.data
  ch : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 320) 32 = (tch m i l z).1 ++ (tch m i l z).2

/-- **Back from the node** (1138): the node at 144. -/
structure X1138 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l z : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1138)
  sh : SH m i d0 (hsT m i l z) st
  tz : TZ m i l z st.data
  cur : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 144) 16 = tcur m.dmem (sT m i) l (lfB m i l) z

/-! ## The error -/

/-- **Back from the streams' drop** (1233): no hints; RBX the hints' block, its capacity at 96, the block fresh;
RBP 1, R12 1216, R13 1231. -/
structure X1233 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1233)
  sb : SB m i d0 st
  bad : lsHs m.dmem (sT m i) = none
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96)
  blk : capAt st.data.dmem (SP m + BitVec.ofNat 64 96) ≠ 0 →
    FB d0 st.data.dmem (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 48)
  rbp : st.data.regs.get64 .rbp = 1
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

/-- **Back from freeing the hints' block** (1237). -/
structure X1237 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1237)
  sb : SB m i d0 st
  bad : lsHs m.dmem (sT m i) = none
  rbp : st.data.regs.get64 .rbp = 1
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

end

end

end X86.Pilot.NewCall0SCuts
