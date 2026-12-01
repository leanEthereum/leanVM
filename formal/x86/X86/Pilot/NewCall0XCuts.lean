module

public import X86.Pilot.NewCall0XModel

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's cuts

The leanXMSS branch (from the head, directive 42, to the store, 1628) through the walks' starts (`NewCall0W*`), each
a cut: the index loop's head (153) and its calls' returns (158 `grow_one`, 168 `g_pow`, 174 `grow_one`); the two
pushes (199, 204); the bottom digest (212) and codeword (217); the chain values' copy (241); `chain_ends`' loop, one
step from 241 to the ends' copy (1334), its own cuts left to that step; the leaf (1344); the path's head (1367) and
node (1393); the top digest (1438) and codeword (1442); the layers' pushes: their head (1482), the path's (1496,
1504), the randomizer's (1511), the digits' (1517, 1522), the chain values' (1524, 1530); the error's drop (1180) and
free (1184).

What every cut keeps is `XB`: the branch's index at frame 1176, RSP the frame's base, the caller's frame words, the
frame's constants, and relative to the head's memory `d0` the frame `AtJ` asks for. Frame tables are at `SP m` (RSP's
value in the body, the asm's offsets). The hints at `SP m + 176` are `HAt`: `HintsAt`, their header and blocks apart,
the blocks allocated since `d0`.
-/

namespace X86.Pilot.NewCall0XCuts

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0XModel

@[expose] public section

/-- RSP in the body. -/
def SP (m : MachineData) : BitVec 64 := R m + BitVec.ofNat 64 16

/-- The `n` bytes at `a` are the digits of `x` from `s`. -/
def CwSeg (d : DataMem) (a : BitVec 64) (x : BitVec 128) (s n : Nat) : Prop :=
  ∀ j < n, d.get? (a + BitVec.ofNat 64 j) = some (UInt8.ofNat (WotsCodeword.digit x (s + j)))

/-- The 58 bytes at `a` are the digits of `x`. -/
def CwAt (d : DataMem) (a : BitVec 64) (x : BitVec 128) : Prop := CwSeg d a x 0 58

/-- The `n` 16-byte values at `a` are `f`. -/
def DsAt (d : DataMem) (a : BitVec 64) (n : Nat) (f : Nat → List UInt8) : Prop :=
  ∀ j < n, bytesOf d (a + BitVec.ofNat 64 (16 * j)) 16 = f j

/-! ## The model's partial states -/

/-- Layer `l`'s first `k` path pushes. -/
def pathP (d : DataMem) (T : BitVec 64) (l : Nat) (hs : List Strm) (k : Nat) : List Strm :=
  (List.range k).foldl (fun hs k => hPush hs (nm "lx_path") [word128 d (sibA T l k)]) hs

/-- Layer `l`'s path, its randomizer and its digits pushed. -/
def midH [XHostV] (d : DataMem) (T : BitVec 64) (l : Nat) (x : BitVec 128) (hs : List Strm) : List Strm :=
  hPush (hPush (pathP d T l hs 16) (nm "randomizer") [word128 d (rdA T l)]) (nm "lx_digits") (digHs d x)

/-- Layer `l`'s first `c` chain values pushed. -/
def chP (d : DataMem) (T : BitVec 64) (l : Nat) (hs : List Strm) (c : Nat) : List Strm :=
  (List.range c).foldl (fun hs c => hPush hs (nm "chain_starts") [word128 d (cvA T l c)]) hs

theorem layerHs_eq [XHostV] (d : DataMem) (T : BitVec 64) (l : Nat) (x : BitVec 128) (hs : List Strm) :
    layerHs d T l x hs = chP d T l (midH d T l x hs) 58 := rfl

/-- Layer `l`'s codeword. -/
def xL (d : DataMem) (T : BitVec 64) (l : Nat) : BitVec 128 := if l = 0 then dgB d T else dgT d T

/-- The streams before layer `l`'s pushes. -/
def hsL [XHostV] (d : DataMem) (T : BitVec 64) (l : Nat) : List Strm :=
  if l = 0 then hs0 d T else layerHs d T 0 (dgB d T) (hs0 d T)

section
variable [AllocModel]

/-- **The hints at `v` are `hs`**, header and blocks pairwise apart, the blocks allocated since `d0`. -/
def HAt (d0 d : DataMem) (v : BitVec 64) (hs : List Strm) : Prop :=
  HintsAt d v hs ∧ Sep ((v, 24) :: hBlksOf d v hs) ∧ ∀ x ∈ hBlksOf d v hs, x.2 ≠ 0 → FB d0 d x.1 x.2

/-- **The vector at `v` holds `es`**, its block allocated since `d0`. -/
def VAt (d0 d : DataMem) (v : BitVec 64) (es : List V) : Prop :=
  VecAt d v 16 ∧ vecV d v = es ∧ (capAt d v ≠ 0 → FB d0 d (ptrAt d v) (capAt d v * 16))

/-- The vector at `e`'s block apart from the hints' blocks at `v`. -/
def DSep (d : DataMem) (v e : BitVec 64) (hs : List Strm) : Prop :=
  ∀ x ∈ hBlksOf d v hs, x.2 ≠ 0 → capAt d e ≠ 0 → Apart (ptrAt d e) (capAt d e * 16) x.1 x.2

/-- The vectors at `a` and `b`: their blocks apart. -/
def VSep (d : DataMem) (a b : BitVec 64) : Prop :=
  capAt d a ≠ 0 → capAt d b ≠ 0 → Apart (ptrAt d a) (capAt d a * 16) (ptrAt d b) (capAt d b * 16)

variable [XHostV]

/-- **What every cut keeps**. -/
structure XB (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  rng : nC m ≤ i ∧ i < nC m + nX m
  rsp : rspOf st.data = SP m
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  c1176 : fwd m st.data.dmem 1176 = BitVec.ofNat 64 i
  fr : SameOutside d0 st.data.dmem
    (fun q => InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  k0 : Kept m.dmem d0

/-- The tuple and the leaf index at frame 16 and 24, from the index loop on. -/
def tbT (m : MachineData) (i : Nat) : List (Nat × BitVec 64) :=
  [(16, xT m i), (24, BitVec.ofNat 64 (idxN m.dmem (xT m i)))]

/-- The tuple's fields at frame 64, 72, 88, 136, from the codeword on. -/
def tbF (m : MachineData) (i : Nat) : List (Nat × BitVec 64) :=
  [(64, xT m i + BitVec.ofNat 64 1264), (72, xT m i + BitVec.ofNat 64 16), (88, xT m i + BitVec.ofNat 64 64),
    (136, xT m i + BitVec.ofNat 64 32)] ++ tbT m i

/-! ## The cuts -/

/-- **The index loop's head** (153) at shift `s`: `lx_index`'s first `s` entries in the vector at 848 (R13 its
capacity, R14 its pointer, R15 its length), `lx_windows`' in the one at 824; R12 `8 s`, RBP the leaf index. -/
structure X153 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 153)
  xb : XB m i d0 st
  lt : s < 4
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * s)
  r13 : st.data.regs.get64 .r13 = word st.data.dmem (SP m + BitVec.ofNat 64 848)
  r14 : st.data.regs.get64 .r14 = word st.data.dmem (SP m + BitVec.ofNat 64 856)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 s
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (idxN m.dmem (xT m i))
  vi : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 848) ((lxIdx m.dmem (xT m i)).take s)
  vw : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 824) ((lxWin m.dmem (xT m i)).take s)
  vfit : capAt st.data.dmem (SP m + BitVec.ofNat 64 848) < 2 ^ 32 ∧
    capAt st.data.dmem (SP m + BitVec.ofNat 64 824) < 2 ^ 32
  vsep : VSep st.data.dmem (SP m + BitVec.ofNat 64 848) (SP m + BitVec.ofNat 64 824)

/-- **Back from the index vector's growth** (158): as at 153, the vector with room. -/
structure X158 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 158)
  xb : XB m i d0 st
  lt : s < 4
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * s)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 s
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (idxN m.dmem (xT m i))
  vi : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 848) ((lxIdx m.dmem (xT m i)).take s)
  room : s < capAt st.data.dmem (SP m + BitVec.ofNat 64 848)
  vw : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 824) ((lxWin m.dmem (xT m i)).take s)
  vfit : capAt st.data.dmem (SP m + BitVec.ofNat 64 848) < 2 ^ 32 ∧
    capAt st.data.dmem (SP m + BitVec.ofNat 64 824) < 2 ^ 32
  vsep : VSep st.data.dmem (SP m + BitVec.ofNat 64 848) (SP m + BitVec.ofNat 64 824)

/-- **Back from `g_pow`** (168) at shift `s`: RAX the window's power, `lx_index`'s first `s + 1` entries. -/
structure X168 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 168)
  xb : XB m i d0 st
  lt : s < 4
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  rax : 0#64 ++ st.data.regs.get64 .rax = cnt m.dmem (idxN m.dmem (xT m i) >>> (8 * s) % 256)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * s)
  r13 : st.data.regs.get64 .r13 = word st.data.dmem (SP m + BitVec.ofNat 64 848)
  r14 : st.data.regs.get64 .r14 = word st.data.dmem (SP m + BitVec.ofNat 64 856)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (s + 1)
  vi : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 848) ((lxIdx m.dmem (xT m i)).take (s + 1))
  vw : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 824) ((lxWin m.dmem (xT m i)).take s)
  vfit : capAt st.data.dmem (SP m + BitVec.ofNat 64 848) < 2 ^ 32 ∧
    capAt st.data.dmem (SP m + BitVec.ofNat 64 824) < 2 ^ 32
  vsep : VSep st.data.dmem (SP m + BitVec.ofNat 64 848) (SP m + BitVec.ofNat 64 824)

/-- **Back from the windows vector's growth** (174): as at 168, RBX the power, RBP the windows' length `s`, the
windows vector with room. -/
structure X174 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 174)
  xb : XB m i d0 st
  lt : s < 4
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  rbx : 0#64 ++ st.data.regs.get64 .rbx = cnt m.dmem (idxN m.dmem (xT m i) >>> (8 * s) % 256)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (8 * s)
  r13 : st.data.regs.get64 .r13 = word st.data.dmem (SP m + BitVec.ofNat 64 848)
  r14 : st.data.regs.get64 .r14 = word st.data.dmem (SP m + BitVec.ofNat 64 856)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (s + 1)
  vi : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 848) ((lxIdx m.dmem (xT m i)).take (s + 1))
  vw : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 824) ((lxWin m.dmem (xT m i)).take s)
  room : s < capAt st.data.dmem (SP m + BitVec.ofNat 64 824)
  vfit : capAt st.data.dmem (SP m + BitVec.ofNat 64 848) < 2 ^ 32 ∧
    capAt st.data.dmem (SP m + BitVec.ofNat 64 824) < 2 ^ 32
  vsep : VSep st.data.dmem (SP m + BitVec.ofNat 64 848) (SP m + BitVec.ofNat 64 824)

/-- **Back from a push** (199, 204, 1522), from the codeword on (217 on), and the error's drop and free: the hints
`hs` at 176, R14 the tuple, RBX the hints' header. -/
structure XH (m : MachineData) (i : Nat) (d0 : DataMem) (hs : List Strm) (st : MachineState) : Prop where
  xb : XB m i d0 st
  h : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs

/-- **Back from pushing `lx_index`** (199): the windows' vector at 824 (its block apart from the hints'), R13 the
message, R14 the tuple, R15 the public parameter, RBP the leaf index, RBX the hints. -/
structure X199 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 199)
  xh : XH m i d0 (hPush [] (nm "lx_index") (lxIdx m.dmem (xT m i))) st
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  vw : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 824) (lxWin m.dmem (xT m i))
  dsep : DSep st.data.dmem (SP m + BitVec.ofNat 64 176) (SP m + BitVec.ofNat 64 824)
    (hPush [] (nm "lx_index") (lxIdx m.dmem (xT m i)))
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r13 : st.data.regs.get64 .r13 = xT m i + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = xT m i
  r15 : st.data.regs.get64 .r15 = xT m i + BitVec.ofNat 64 16
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (idxN m.dmem (xT m i))

/-- **Back from pushing `lx_windows`** (204). -/
structure X204 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 204)
  xh : XH m i d0 (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  r13 : st.data.regs.get64 .r13 = xT m i + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = xT m i
  r15 : st.data.regs.get64 .r15 = xT m i + BitVec.ofNat 64 16
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (idxN m.dmem (xT m i))
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176

/-- **Back from the bottom digest** (212): the digest at 2240. -/
structure X212 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 212)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  dg : word128 st.data.dmem (SP m + BitVec.ofNat 64 2240) = dgB m.dmem (xT m i)
  r13 : st.data.regs.get64 .r13 = xT m i + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = xT m i
  r15 : st.data.regs.get64 .r15 = xT m i + BitVec.ofNat 64 16
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176

/-- **Back from the bottom codeword** (217): the tag at 1216, the digits after it when a codeword; R12 its address. -/
structure X217 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 217)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbT m i)
  tag : st.data.dmem.get? (SP m + BitVec.ofNat 64 1216) =
    some (if WotsCodeword.isCodeword (dgB m.dmem (xT m i)) then 1 else 0)
  cw : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true →
    CwAt st.data.dmem (SP m + BitVec.ofNat 64 1217) (dgB m.dmem (xT m i))
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = xT m i + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = xT m i
  r15 : st.data.regs.get64 .r15 = xT m i + BitVec.ofNat 64 16
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176

/-- **Back from the chain values' copy** (241): the bottom digest a codeword (its tag at 80), its digits at 256 and
896, the chain values at 1216, the tuple's fields in the frame. -/
structure X241 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 241)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  tag : st.data.dmem.get? (SP m + BitVec.ofNat 64 80) = some 1
  cw1 : CwAt st.data.dmem (SP m + BitVec.ofNat 64 256) (dgB m.dmem (xT m i))
  cw2 : CwAt st.data.dmem (SP m + BitVec.ofNat 64 896) (dgB m.dmem (xT m i))
  cv : DsAt st.data.dmem (SP m + BitVec.ofNat 64 1216) 58 fun c => bytesOf m.dmem (cvA (xT m i) 0 c) 16
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176

/-- **Back from the ends' copy** (1334): the chain ends at 2240 (`chain_ends`), the digits at 256, R12 1216. -/
structure X1334 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1334)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  tag : st.data.dmem.get? (SP m + BitVec.ofNat 64 80) = some 1
  cw1 : CwAt st.data.dmem (SP m + BitVec.ofNat 64 256) (dgB m.dmem (xT m i))
  ends : DsAt st.data.dmem (SP m + BitVec.ofNat 64 2240) 58 fun c =>
    chEnd m.dmem (xT m i) 0 (idxN m.dmem (xT m i)) c (WotsCodeword.digit (dgB m.dmem (xT m i)) c)
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

/-- **Back from the leaf** (1344): the leaf at 634, the digits at 256, RBX 2240, R13 1231. -/
structure X1344 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1344)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  tag : st.data.dmem.get? (SP m + BitVec.ofNat 64 80) = some 1
  cw1 : CwAt st.data.dmem (SP m + BitVec.ofNat 64 256) (dgB m.dmem (xT m i))
  leaf : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 634) 16 =
    leafB m.dmem (xT m i) 0 (idxN m.dmem (xT m i)) (dgB m.dmem (xT m i))
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

/-- The bottom tree's node after `n` levels. -/
def curB (m : MachineData) (i n : Nat) : List UInt8 :=
  rootN m.dmem (xT m i) (idxN m.dmem (xT m i)) (leafB m.dmem (xT m i) 0 (idxN m.dmem (xT m i))
    (dgB m.dmem (xT m i))) n

/-- **The path's head** (1367) at level `lv` (1 to 16): the node below at 378, the digits at 320; RBX `lv`, R14
sibling `lv - 1`, R15 the leaf index, RBP the public parameter, RDI 378. -/
structure X1367 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (lv : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1367)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  lo : 1 ≤ lv
  hi : lv ≤ 16
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  cw : CwAt st.data.dmem (SP m + BitVec.ofNat 64 320) (dgB m.dmem (xT m i))
  cur : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 378) 16 = curB m i (lv - 1)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 lv
  rdi : st.data.regs.get64 .rdi = SP m + BitVec.ofNat 64 378
  r14 : st.data.regs.get64 .r14 = sibA (xT m i) 0 (lv - 1)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (idxN m.dmem (xT m i))
  rbp : st.data.regs.get64 .rbp = xT m i + BitVec.ofNat 64 16
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

/-- **Back from level `lv`'s node** (1393): the node at 378. -/
structure X1393 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (lv : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1393)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  lo : 1 ≤ lv
  hi : lv ≤ 16
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  cw : CwAt st.data.dmem (SP m + BitVec.ofNat 64 320) (dgB m.dmem (xT m i))
  cur : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 378) 16 = curB m i lv
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 lv
  r14 : st.data.regs.get64 .r14 = sibA (xT m i) 0 (lv - 1)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (idxN m.dmem (xT m i))
  rbp : st.data.regs.get64 .rbp = xT m i + BitVec.ofNat 64 16
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

/-- The layers' array at 1232 (72 bytes each: the layer signature's address, its codeword's digits at 8), R13 1231. -/
structure Lays (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  p0 : word d (SP m + BitVec.ofNat 64 1232) = xT m i + BitVec.ofNat 64 64
  p1 : word d (SP m + BitVec.ofNat 64 1304) = xT m i + BitVec.ofNat 64 1264
  c0 : CwAt d (SP m + BitVec.ofNat 64 1240) (dgB m.dmem (xT m i))

/-- **Back from the top digest** (1438): the digest at 576, the bottom digits at 320 and their copies (784, RBX, 1008,
960). -/
structure X1438 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1438)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  dg : word128 st.data.dmem (SP m + BitVec.ofNat 64 576) = dgT m.dmem (xT m i)
  cw : CwAt st.data.dmem (SP m + BitVec.ofNat 64 320) (dgB m.dmem (xT m i))
  t784 : CwSeg st.data.dmem (SP m + BitVec.ofNat 64 784) (dgB m.dmem (xT m i)) 0 7
  rbx : ∀ j < 8, byteOf (st.data.regs.get64 .rbx) j = UInt8.ofNat (WotsCodeword.digit (dgB m.dmem (xT m i)) (7 + j))
  t1008 : CwSeg st.data.dmem (SP m + BitVec.ofNat 64 1008) (dgB m.dmem (xT m i)) 15 16
  t960 : CwSeg st.data.dmem (SP m + BitVec.ofNat 64 960) (dgB m.dmem (xT m i)) 31 27
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

/-- **Back from the top codeword** (1442): the tag at 2240, the digits after it when a codeword. -/
structure X1442 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1442)
  xh : XH m i d0' (hs0 m.dmem (xT m i)) st
  ws : WordsAt st.data.dmem (SP m) (tbF m i)
  ok : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  tag : st.data.dmem.get? (SP m + BitVec.ofNat 64 2240) =
    some (if WotsCodeword.isCodeword (dgT m.dmem (xT m i)) then 1 else 0)
  cw1 : WotsCodeword.isCodeword (dgT m.dmem (xT m i)) = true →
    CwAt st.data.dmem (SP m + BitVec.ofNat 64 2241) (dgT m.dmem (xT m i))
  cw : CwAt st.data.dmem (SP m + BitVec.ofNat 64 320) (dgB m.dmem (xT m i))
  t784 : CwSeg st.data.dmem (SP m + BitVec.ofNat 64 784) (dgB m.dmem (xT m i)) 0 7
  rbx : ∀ j < 8, byteOf (st.data.regs.get64 .rbx) j = UInt8.ofNat (WotsCodeword.digit (dgB m.dmem (xT m i)) (7 + j))
  t1008 : CwSeg st.data.dmem (SP m + BitVec.ofNat 64 1008) (dgB m.dmem (xT m i)) 15 16
  t960 : CwSeg st.data.dmem (SP m + BitVec.ofNat 64 960) (dgB m.dmem (xT m i)) 31 27
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231

/-- The pushes' common facts at layer `l < 2`: both digests codewords, the layers' array complete, layer `l`'s digits
at 2240, `l` at 24. -/
structure XL (m : MachineData) (i : Nat) (d : DataMem) (l : Nat) : Prop where
  lt : l < 2
  ok0 : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  ok1 : WotsCodeword.isCodeword (dgT m.dmem (xT m i)) = true
  ly : Lays m i d
  c1 : CwAt d (SP m + BitVec.ofNat 64 1312) (dgT m.dmem (xT m i))
  cw : CwAt d (SP m + BitVec.ofNat 64 2240) (xL m.dmem (xT m i) l)
  fl : d.get? (SP m + BitVec.ofNat 64 24) = some (UInt8.ofNat l)

/-- **The layers' head** (1482) at layer `l`: RAX `l`, RCX's low byte `l`, the hints before layer `l`. -/
structure X1482 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1482)
  xh : XH m i d0' (hsL m.dmem (xT m i) l) st
  lt : l < 2
  ok0 : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  ok1 : WotsCodeword.isCodeword (dgT m.dmem (xT m i)) = true
  ly : Lays m i st.data.dmem
  c1 : CwAt st.data.dmem (SP m + BitVec.ofNat 64 1312) (dgT m.dmem (xT m i))
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 l
  rcx : (st.data.regs.get64 .rcx).toNat % 256 = l
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Layer `l`'s path head** (1496) at node `k'`: R14 the layer signature, R15 `16 k'`. -/
structure X1496 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1496)
  xh : XH m i d0' (pathP m.dmem (xT m i) l (hsL m.dmem (xT m i) l) k') st
  xl : XL m i st.data.dmem l
  lt : k' < 16
  r14 : st.data.regs.get64 .r14 = sibA (xT m i) l 0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * k')
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Back from node `k'`'s push** (1504): R15 `16 (k' + 1)`. -/
structure X1504 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l k' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1504)
  xh : XH m i d0' (pathP m.dmem (xT m i) l (hsL m.dmem (xT m i) l) (k' + 1)) st
  xl : XL m i st.data.dmem l
  lt : k' < 16
  r14 : st.data.regs.get64 .r14 = sibA (xT m i) l 0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * (k' + 1))
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Back from the randomizer's push** (1511). -/
structure X1511 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1511)
  xh : XH m i d0' (hPush (pathP m.dmem (xT m i) l (hsL m.dmem (xT m i) l) 16) (nm "randomizer")
    [word128 m.dmem (rdA (xT m i) l)]) st
  xl : XL m i st.data.dmem l
  r14 : st.data.regs.get64 .r14 = sibA (xT m i) l 0
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Back from `digit_hints`** (1517): its vector at 576, its block apart from the hints'. -/
structure X1517 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1517)
  xh : XH m i d0' (hPush (pathP m.dmem (xT m i) l (hsL m.dmem (xT m i) l) 16) (nm "randomizer")
    [word128 m.dmem (rdA (xT m i) l)]) st
  xl : XL m i st.data.dmem l
  dv : VAt d0' st.data.dmem (SP m + BitVec.ofNat 64 576) (digHs m.dmem (xL m.dmem (xT m i) l))
  dsep : DSep st.data.dmem (SP m + BitVec.ofNat 64 176) (SP m + BitVec.ofNat 64 576)
    (hPush (pathP m.dmem (xT m i) l (hsL m.dmem (xT m i) l) 16) (nm "randomizer") [word128 m.dmem (rdA (xT m i) l)])
  r14 : st.data.regs.get64 .r14 = sibA (xT m i) l 0
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 576
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Back from pushing the digits** (1522). -/
structure X1522 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1522)
  xh : XH m i d0' (midH m.dmem (xT m i) l (xL m.dmem (xT m i) l) (hsL m.dmem (xT m i) l)) st
  xl : XL m i st.data.dmem l
  r14 : st.data.regs.get64 .r14 = sibA (xT m i) l 0
  r15 : st.data.regs.get64 .r15 = SP m + BitVec.ofNat 64 576
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Layer `l`'s chain values' head** (1524) at value `c`: R14 the values, R15 `16 c`. -/
structure X1524 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1524)
  xh : XH m i d0' (chP m.dmem (xT m i) l (midH m.dmem (xT m i) l (xL m.dmem (xT m i) l)
    (hsL m.dmem (xT m i) l)) c) st
  xl : XL m i st.data.dmem l
  lt : c < 58
  r14 : st.data.regs.get64 .r14 = cvA (xT m i) l 0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * c)
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Back from value `c`'s push** (1530). -/
structure X1530 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (l c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1530)
  xh : XH m i d0' (chP m.dmem (xT m i) l (midH m.dmem (xT m i) l (xL m.dmem (xT m i) l)
    (hsL m.dmem (xT m i) l)) (c + 1)) st
  xl : XL m i st.data.dmem l
  lt : c < 58
  r14 : st.data.regs.get64 .r14 = cvA (xT m i) l 0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * c)
  rbx : st.data.regs.get64 .rbx = SP m + BitVec.ofNat 64 176
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Back from the error's drop** (1180): the hints' entries freed, a layer's digest not a codeword; RBX the hints'
block, R13 1231, RBP 1. -/
structure X1180 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1180)
  xb : XB m i d0' st
  bad : lxHs m.dmem (xT m i) = none
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176)
  blk : capAt st.data.dmem (SP m + BitVec.ofNat 64 176) ≠ 0 →
    FB d0' st.data.dmem (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176))
      (capAt st.data.dmem (SP m + BitVec.ofNat 64 176) * 48)
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

/-- **Back from freeing the hints' block** (1184). -/
structure X1184 (k : Nat) (m : MachineData) (i : Nat) (d0' : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1184)
  xb : XB m i d0' st
  bad : lxHs m.dmem (xT m i) = none
  r12 : st.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216
  r13 : st.data.regs.get64 .r13 = SP m + BitVec.ofNat 64 1231
  rbp : st.data.regs.get64 .rbp = 1

end

end

end X86.Pilot.NewCall0XCuts
