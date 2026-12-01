module

public import X86.Pilot.PSumDefs

/-!
# `sumcheck::product_sumcheck`: the cuts and the steps

RSP is `B m` (200 below the entry's) at every cut; frame offsets are from it. The cuts (`PSumWalks`):

- `At32 g` (32, `.L…_2`): a round's head from the model's state `g` (`a`, `b`, `point`, the fuel left);
- `At62 g c`, `At64 g c j` (62, 64, `.L…_5`, `.L…_6`): the sums at chunk `c`, element `j`;
- `At142 g` (142, `.L…_8`): the sums done (`mul` next);
- `At147 g`, `At154 g`: back from the two `field::mul`s;
- `At167 g`: back from `add_round_poly`; `At169 g c`: back from `sample`, its challenge `c`;
- `At176 g c` (176, `.L…_10`): the point has room (after `grow_one` when it was full);
- `At195 g c`, `At199 g c`: back from `fold(a)` (its result at 104), `a`'s old block freed;
- `At214 g c`, `At218 g c`: back from `fold(b)`, `b`'s old block freed.

Each holds `Body` (the frame, what is written), `Mem` (the live vectors, apart) and the model's values. The steps
(`EntryOk` to `TailOk`) are one `Prop` each; `PSumSpec` composes them into the contract.
-/

namespace X86.Pilot.PSumCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.PSum X86.Pilot.PSumDefs
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (Sep InAny blkR)

@[expose] public section

/-! ## The frame -/

/-- RSP in the body. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 200
/-- Frame address `o`. -/
def fa (m : MachineData) (o : Nat) : BitVec 64 := B m + BitVec.ofNat 64 o
/-- The point's header. -/
def pV (m : MachineData) : BitVec 64 := fa m 8
/-- `fold`'s result. -/
def oV (m : MachineData) : BitVec 64 := fa m 104

/-- The caller's words: the six saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(152, reg m .rbx), (160, reg m .r12), (168, reg m .r13), (176, reg m .r14), (184, reg m .r15), (192, reg m .rbp),
    (200, word m.dmem (rspOf m))]

/-- The rounds' words: `out`, `2 width`, `width`, `&a`, `&b`, `ps`, `scale`, `32 width`. -/
def rWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, outP m), (40, BitVec.ofNat 64 (2 * wOf m)), (48, BitVec.ofNat 64 (wOf m)), (56, aV m), (64, bV m),
    (72, psP m), (80, sc0 m), (88, BitVec.ofNat 64 (32 * wOf m)), (208, sc1 m)]

/-! ## The model's state at a round's head -/

/-- `a`, `b`, `point` and the fuel left. -/
structure G where
  a : List P
  b : List P
  pt : List P
  f : Nat

/-- The state before the first round. -/
def g0 (m : MachineData) : G := ⟨aOf m, bOf m, [], (aOf m).length⟩

/-- The chunks both tables have. -/
def nch (m : MachineData) (g : G) : Nat := min (g.a.length / (2 * wOf m)) (g.b.length / (2 * wOf m))

/-- The sums over the first `n` terms. -/
def psums (m : MachineData) (g : G) (n : Nat) : P × P :=
  ((lows g.a.length g.b.length (wOf m)).take n).foldl (term g.a g.b (wOf m)) (z0, z0)

/-- The round's sums, its coefficients `mul(scale, zero)` and `mul(scale, infinity)`. -/
def sm (m : MachineData) (g : G) : P × P := sums g.a g.b (wOf m)
def c0 (m : MachineData) (g : G) : P := mulX (scaleOf m) (sm m g).1
def c2 (m : MachineData) (g : G) : P := mulX (scaleOf m) (sm m g).2

/-- The rest of the run after the round's polynomial. -/
def rest1 (m : MachineData) (g : G) : Mv (List P × List P × List P) :=
  .sample fun c => roundsM (scaleOf m) (wOf m) (g.f - 1) (foldL g.a (wOf m) (ofV c)) (foldL g.b (wOf m) (ofV c))
    (g.pt ++ [ofV c])

/-- The state after the round with challenge `c`. -/
def nx (m : MachineData) (g : G) (c : V) : G :=
  ⟨foldL g.a (wOf m) (ofV c), foldL g.b (wOf m) (ofV c), g.pt ++ [ofV c], g.f - 1⟩

/-- The rest of the run from a round's head. -/
def restG (m : MachineData) (g : G) : Mv (List P × List P × List P) :=
  roundsM (scaleOf m) (wOf m) g.f g.a g.b g.pt

section
variable [AllocModel]

/-! ## What every cut keeps -/

/-- **The frame and what is written**: RSP, the caller's and the rounds' words, DF; every byte outside `Wr` as at
the entry; data memory and the registry outside the entry's blocks kept. -/
structure Body (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m
  ws : WordsAt st.data.dmem (B m) (svWs m ++ rWs m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (Wr m)
  ko : KeptOut m.dmem st.data.dmem (Blk0 m)
  lv : LiveK m st.data.dmem

/-- **The live vectors** with headers at `vs`: each well formed, their blocks apart from each other and from the
written ranges, made of the entry's blocks and new bytes; the prover state's vectors well formed, nothing held, at
most four scalars pending. -/
structure Mem (m : MachineData) (d : DataMem) (vs : List (BitVec 64)) : Prop where
  vec : ∀ v ∈ vs, VecAt d v 16
  ps : PSOk d (psP m)
  sep : Sep (wrL m ++ vs.map fun v => blkR d v 16)
  nb : ∀ v ∈ vs, NewB m (blkR d v 16)
  ground : word d (psP m) = 0
  n4 : (ProverTr.tOf d (psP m)).n ≤ 4

/-- The live vectors at a round's head and through the sums. -/
def vs0 (m : MachineData) : List (BitVec 64) := [aV m, bV m, sV m, pV m]

/-- **The transcript**: the stream `sl` longer than at the entry; every end of `rest` from the state at `d` an end of
the whole run. -/
structure Tr (m : MachineData) (d : DataMem) (rest : Mv (List P × List P × List P)) (sl : Nat) : Prop where
  slen : lenAt d (sV m) = lenAt m.dmem (sV m) + sl
  cont : ∀ r s', Runs rest (psAt m d) r s' → Runs (whole m) (s0 m) r s'

/-- What the rounds keep of the model's state: a round runs (`width < a`'s length), the fuel and the point's
length add up to `a`'s at the entry and bound `a`'s length, `b` as long as `a`. -/
structure GOk (m : MachineData) (g : G) : Prop where
  gt : wOf m < g.a.length
  fuel : g.pt.length + g.f = (aOf m).length
  alen : g.a.length ≤ g.f
  blen : g.b.length = g.a.length

/-- **What every cut before the point's push keeps**: the frame, the live vectors, `a`, `b` and the point the
model's, the point's length at 0 and its capacity bounded, `G_SPILL`'s and `16 width` registers. -/
structure Rd (m : MachineData) (g : G) (st : MachineState) : Prop where
  bd : Body m st
  mem : Mem m st.data.dmem (vs0 m)
  gk : GOk m g
  ea : vecP st.data.dmem (aV m) = g.a
  eb : vecP st.data.dmem (bV m) = g.b
  ep : vecP st.data.dmem (pV m) = g.pt
  lp : word st.data.dmem (B m) = BitVec.ofNat 64 g.pt.length
  pcap : capAt st.data.dmem (pV m) ≤ 2 * g.pt.length + 4
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * wOf m)

variable [XHostV]

/-! ## The sums -/

/-- **A round's head** (32). -/
structure At32 (k : Nat) (m : MachineData) (g : G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 32)
  rd : Rd m g st
  tr : Tr m st.data.dmem (restG m g) (2 * g.pt.length)
  rax : reg st.data .rax = BitVec.ofNat 64 g.a.length
  r13 : reg st.data .r13 = aV m
  rbx : reg st.data .rbx = bV m
  v7 : st.data.zmms.get512 .mm7 = LayerMulAdd.tVal

/-- The cursors of chunk `c` (each 8 past its element): `a`'s and `b`'s first and second halves. -/
structure Curs (m : MachineData) (c : Nat) (d : MachineData) : Prop where
  rdi : reg d .rdi = ptrAt d.dmem (aV m) + BitVec.ofNat 64 (32 * wOf m * c + 8)
  r8 : reg d .r8 = ptrAt d.dmem (bV m) + BitVec.ofNat 64 (32 * wOf m * c + 8)
  r9 : reg d .r9 = ptrAt d.dmem (aV m) + BitVec.ofNat 64 (32 * wOf m * c + 16 * wOf m + 8)
  rsi : reg d .rsi = ptrAt d.dmem (bV m) + BitVec.ofNat 64 (32 * wOf m * c + 16 * wOf m + 8)

/-- The accumulators: `zero` in RDX:RCX, `infinity` in R12:RBX. -/
def Acc (s : P × P) (d : MachineData) : Prop :=
  reg d .rdx = s.1.1 ∧ reg d .rcx = s.1.2 ∧ reg d .r12 = s.2.1 ∧ reg d .rbx = s.2.2

/-- **The chunks' head** (62) at chunk `c`: the chunks' count at 96, the sums over the chunks before. -/
structure At62 (k : Nat) (m : MachineData) (g : G) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 62)
  rd : Rd m g st
  tr : Tr m st.data.dmem (restG m g) (2 * g.pt.length)
  lt : c < nch m g
  rax : reg st.data .rax = BitVec.ofNat 64 c
  curs : Curs m c st.data
  acc : Acc (psums m g (c * wOf m)) st.data
  w96 : word st.data.dmem (fa m 96) = BitVec.ofNat 64 (nch m g)
  v7 : st.data.zmms.get512 .mm7 = LayerMulAdd.tVal

/-- **The elements' head** (64) at element `j` of chunk `c`: R11 `16 j`. -/
structure At64 (k : Nat) (m : MachineData) (g : G) (c j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 64)
  rd : Rd m g st
  tr : Tr m st.data.dmem (restG m g) (2 * g.pt.length)
  lt : c < nch m g
  jlt : j < wOf m
  rax : reg st.data .rax = BitVec.ofNat 64 c
  r11 : reg st.data .r11 = BitVec.ofNat 64 (16 * j)
  curs : Curs m c st.data
  acc : Acc (psums m g (c * wOf m + j)) st.data
  w96 : word st.data.dmem (fa m 96) = BitVec.ofNat 64 (nch m g)
  v7 : st.data.zmms.get512 .mm7 = LayerMulAdd.tVal

/-- **The sums done** (142). -/
structure At142 (k : Nat) (m : MachineData) (g : G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 142)
  rd : Rd m g st
  tr : Tr m st.data.dmem (restG m g) (2 * g.pt.length)
  acc : Acc (sm m g) st.data

/-! ## The round's polynomial and challenge -/

/-- **Back from `mul(scale, zero)`** (147): it in RAX:RDX, `infinity` in R12:RBX, `scale.lo` in R15. -/
structure At147 (k : Nat) (m : MachineData) (g : G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 147)
  rd : Rd m g st
  tr : Tr m st.data.dmem (restG m g) (2 * g.pt.length)
  rax : reg st.data .rax = (c0 m g).1
  rdx : reg st.data .rdx = (c0 m g).2
  r12 : reg st.data .r12 = (sm m g).2.1
  rbx : reg st.data .rbx = (sm m g).2.2
  r15 : reg st.data .r15 = sc0 m

/-- **Back from `mul(scale, infinity)`** (154): it in RAX:RDX. -/
structure At154 (k : Nat) (m : MachineData) (g : G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 154)
  rd : Rd m g st
  tr : Tr m st.data.dmem (restG m g) (2 * g.pt.length)
  rbp : reg st.data .rbp = (c0 m g).1
  r13 : reg st.data .r13 = (c0 m g).2
  rax : reg st.data .rax = (c2 m g).1
  rdx : reg st.data .rdx = (c2 m g).2

/-- **Back from `add_round_poly`** (167): `c0` and `c2` sent; `ps` in RBX. -/
structure At167 (k : Nat) (m : MachineData) (g : G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 167)
  rd : Rd m g st
  tr : Tr m st.data.dmem (rest1 m g) (2 * g.pt.length + 2)
  rbx : reg st.data .rbx = psP m

/-- **Back from `sample`** (169): the challenge `c` in RAX (low) and RDX (high). -/
structure At169 (k : Nat) (m : MachineData) (g : G) (c : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 169)
  rd : Rd m g st
  tr : Tr m st.data.dmem (restG m (nx m g c)) (2 * g.pt.length + 2)
  rax : reg st.data .rax = (ofV c).1
  rdx : reg st.data .rdx = (ofV c).2

/-! ## The point's push, the folds and the frees -/

/-- **The point has room** (176): the challenge in RBX:R12, the point's length in R15, below its capacity, which the
next length bounds. -/
structure At176 (k : Nat) (m : MachineData) (g : G) (c : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 176)
  bd : Body m st
  mem : Mem m st.data.dmem (vs0 m)
  gk : GOk m g
  ea : vecP st.data.dmem (aV m) = g.a
  eb : vecP st.data.dmem (bV m) = g.b
  ep : vecP st.data.dmem (pV m) = g.pt
  room : g.pt.length < capAt st.data.dmem (pV m)
  pcap : capAt st.data.dmem (pV m) ≤ 2 * (g.pt.length + 1) + 4
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * wOf m)
  tr : Tr m st.data.dmem (restG m (nx m g c)) (2 * g.pt.length + 2)
  rbx : reg st.data .rbx = (ofV c).1
  r12 : reg st.data .r12 = (ofV c).2
  r15 : reg st.data .r15 = BitVec.ofNat 64 g.pt.length

/-- What the cuts after the push keep: the frame, the point pushed (its length at 0 and 24), `b` the model's (until
its fold), the transcript after the round, `width` in R15, `&a` in R13, `16 width` in R14. -/
structure Tl (m : MachineData) (g : G) (c : V) (st : MachineState) : Prop where
  bd : Body m st
  gk : GOk m g
  ep : vecP st.data.dmem (pV m) = (nx m g c).pt
  lp : word st.data.dmem (B m) = BitVec.ofNat 64 (nx m g c).pt.length
  pcap : capAt st.data.dmem (pV m) ≤ 2 * (nx m g c).pt.length + 4
  tr : Tr m st.data.dmem (restG m (nx m g c)) (2 * g.pt.length + 2)
  r13 : reg st.data .r13 = aV m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * wOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (wOf m)

/-- **Back from `fold(a)`** (195): the folded `a` at 104, `a`'s old block in RBP, the challenge in RBX:R12. -/
structure At195 (k : Nat) (m : MachineData) (g : G) (c : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 195)
  tl : Tl m g c st
  mem : Mem m st.data.dmem (vs0 m ++ [oV m])
  ea : vecP st.data.dmem (oV m) = (nx m g c).a
  eb : vecP st.data.dmem (bV m) = g.b
  rbp : reg st.data .rbp = ptrAt st.data.dmem (aV m)
  rbx : reg st.data .rbx = (ofV c).1
  r12 : reg st.data .r12 = (ofV c).2

/-- **`a`'s old block freed** (199). -/
structure At199 (k : Nat) (m : MachineData) (g : G) (c : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 199)
  tl : Tl m g c st
  mem : Mem m st.data.dmem [bV m, sV m, pV m, oV m]
  ea : vecP st.data.dmem (oV m) = (nx m g c).a
  eb : vecP st.data.dmem (bV m) = g.b
  rbx : reg st.data .rbx = (ofV c).1
  r12 : reg st.data .r12 = (ofV c).2

/-- **Back from `fold(b)`** (214): `a` the folded one, the folded `b` at 104, `b`'s old block in RBP, `&b` in RBX. -/
structure At214 (k : Nat) (m : MachineData) (g : G) (c : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 214)
  tl : Tl m g c st
  mem : Mem m st.data.dmem (vs0 m ++ [oV m])
  ea : vecP st.data.dmem (aV m) = (nx m g c).a
  eb : vecP st.data.dmem (oV m) = (nx m g c).b
  rbp : reg st.data .rbp = ptrAt st.data.dmem (bV m)
  rbx : reg st.data .rbx = bV m

/-- **`b`'s old block freed** (218). -/
structure At218 (k : Nat) (m : MachineData) (g : G) (c : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 218)
  tl : Tl m g c st
  mem : Mem m st.data.dmem [aV m, sV m, pV m, oV m]
  ea : vecP st.data.dmem (aV m) = (nx m g c).a
  eb : vecP st.data.dmem (oV m) = (nx m g c).b
  rbx : reg st.data .rbx = bV m

/-- The contract's goal. -/
def Done (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The steps -/

variable (k : Nat)

/-- **The entry** (0 to 32, or the return when no round runs). -/
def EntryOk : Prop := ∀ m, Pre m → Eventually stepX (fun st => At32 k m (g0 m) st ∨ Done m st) ⟨m, Host.addrOf k⟩

/-- **The chunks' count** (32 to 62, or to 142 without chunks): the two `DIV`s. -/
def HeadOk : Prop := ∀ m g st, Pre m → At32 k m g st →
  Eventually stepX (fun st' => At62 k m g 0 st' ∨ At142 k m g st') st

/-- **A chunk's start** (62 to 64). -/
def ChunkOk : Prop := ∀ m g c st, Pre m → At62 k m g c st → Eventually stepX (At64 k m g c 0) st

/-- **An element** (64 to the next element, the next chunk or the sums' end): the two inlined products. -/
def ElemOk : Prop := ∀ m g c j st, Pre m → At64 k m g c j st →
  Eventually stepX (fun st' => At64 k m g c (j + 1) st' ∨ At62 k m g (c + 1) st' ∨ At142 k m g st') st

/-- **`mul(scale, zero)`** (142 to 147). -/
def Mul1Ok : Prop := ∀ m g st, Pre m → At142 k m g st → Eventually stepX (At147 k m g) st

/-- **`mul(scale, infinity)`** (147 to 154). -/
def Mul2Ok : Prop := ∀ m g st, Pre m → At147 k m g st → Eventually stepX (At154 k m g) st

/-- **`add_round_poly`** (154 to 167): the coefficients written, `c0` and `c2` sent. -/
def ArpOk : Prop := ∀ m g st, Pre m → At154 k m g st → Eventually stepX (At167 k m g) st

/-- **`sample`** (167 to 169). -/
def SmpOk : Prop := ∀ m g st, Pre m → At167 k m g st → Eventually stepX (fun st' => ∃ c, At169 k m g c st') st

/-- **The point's room** (169 to 176): `grow_one` when the point is full. -/
def PushOk : Prop := ∀ m g c st, Pre m → At169 k m g c st → Eventually stepX (At176 k m g c) st

/-- **The push and `fold(a)`** (176 to 195). -/
def FoldAOk : Prop := ∀ m g c st, Pre m → At176 k m g c st → Eventually stepX (At195 k m g c) st

/-- **`free(a)`** (195 to 199, the call when `a`'s capacity is nonzero). -/
def FreeAOk : Prop := ∀ m g c st, Pre m → At195 k m g c st → Eventually stepX (At199 k m g c) st

/-- **`a` replaced and `fold(b)`** (199 to 214). -/
def FoldBOk : Prop := ∀ m g c st, Pre m → At199 k m g c st → Eventually stepX (At214 k m g c) st

/-- **`free(b)`** (214 to 218). -/
def FreeBOk : Prop := ∀ m g c st, Pre m → At214 k m g c st → Eventually stepX (At218 k m g c) st

/-- **The round's end** (218 to the next round's head, or the result written and the return). -/
def TailOk : Prop := ∀ m g c st, Pre m → At218 k m g c st →
  Eventually stepX (fun st' => At32 k m (nx m g c) st' ∨ Done m st') st

/-- All the steps. -/
structure Steps : Prop where
  entry : EntryOk k
  head : HeadOk k
  chunk : ChunkOk k
  elem : ElemOk k
  mul1 : Mul1Ok k
  mul2 : Mul2Ok k
  arp : ArpOk k
  smp : SmpOk k
  push : PushOk k
  foldA : FoldAOk k
  freeA : FreeAOk k
  foldB : FoldBOk k
  freeB : FreeBOk k
  tail : TailOk k

end

end

end X86.Pilot.PSumCuts
