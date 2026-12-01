module

public import X86.Pilot.NodeAggDefs
public import X86.Pilot.DispatchKit
public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.SweepDProgram
public import X86.Pilot.SweepTProgram
public import X86.Pilot.SweepNProgram
public import X86.Pilot.DropCallProgram
public import X86.Pilot.DropCall3Program
public import X86.Pilot.DropLoopProgram
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Code.F.Plan_44ada0a6
public import X86.Code.F.Deferred_bytecode_sums_ccb8c562
public import X86.Code.F.From_sums_9778c5b9
public import X86.Code.F.Statement_statement_digest_33f03de4
public import X86.Code.F.Push_e369d0fd
public import X86.Code.F.Push_count_d778356d
public import X86.Code.F.Extend_1a6ad599
public import X86.Code.F.New_call_8b9d0ddb

/-!
# `Node::__aggregate_with`: the interface (cuts, steps, composition)

The function (`Node_aggregate_with`, 1630 directives) is cut at its outer loops' heads on the success path, each
holding what the model has computed so far and what every cut keeps (`Body`: RSP `G m`, 1368 below the entry's, the
six saves and the return address, the stack argument, DF, the frame). Frame offsets are from `G m`.

- `CLen i` (56): the points' lengths, children `< i` checked;
- `CDa i` (81): the DA root's search, children `< i` without one;
- `CLists i` (141): `claim_lists` of children `< i` in the vector at 384;
- `CSort j` (174): `is_sorted` of children `< j`'s lists (inner loops at 180, 187, 193, 198);
- `CResX` (273): the raw leanXMSS claims' vector reserved; `CRawX j` (287): those claims `< j`; `CXDone` (311): all;
- `CResS` (349), `CRawS j` (362), `CSDone` (383): the same for leanSPHINCS;
- `CChild i` (564): after both `Region::plan`s, children `< i`'s carried claims, statements and sums (`L564`);
- `CDisp` (691): every child's (`L691`), or with no child straight from the plans;
- `CScan i` (764): after `dispatch`, witnesses `< i` checked `Ok`;
- `CReg r`, `CDup r`, `CRaw r` (865, 900, 946): the declared claims', duplicates' and raw signatures' pushes of
  regions `< r` (inner loops at 881, 906, 967, 972);
- `CWit i` (1015): children `< i`'s pushes (inner loops at 1059, 1092, 1112);
- `CDefer` (1251): the witnesses dropped; then the deferred claim, `da_pick`, the digest, `prove`, the result.

The hints live at 128 from `CReg` on. The steps (`EntryOk` to `ExitOk`) each run from one cut to the next ones;
`spec_of_steps` composes them, by `loopTo` over each loop's count, into the contract. `Calls`: the callees'
contracts, the proved ones as their program theorems state them, the unproved ones `NodeAggCallees`' hypotheses.
The cuts' frame words beyond `Body` and the hints are to be added as the steps are proved.
-/

namespace X86.Pilot.NodeAggCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs
open X86.Code.F.Node_aggregate_with_457a6d33 (code)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-! ## A loop over a count -/

omit [AllocModel] in
/-- From any point `C i` of a loop whose turn reaches `C (i + 1)` or the exit, with `i ≤ N` at every point, the exit
is reached. -/
theorem loopTo {C : Nat → MachineState → Prop} {Q : MachineState → Prop} (N : Nat)
    (hle : ∀ i st, C i st → i ≤ N)
    (step : ∀ i st, C i st → Eventually stepX (fun st' => C (i + 1) st' ∨ Q st') st) {i : Nat} {st : MachineState}
    (h : C i st) : Eventually stepX Q st :=
  Sym.loop (Q := Q) (fun r st => ∃ i, r = N + 1 - i ∧ C i st)
    (fun _ st ⟨i, hr, hi⟩ => Eventually.mono (step i st hi) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hle i st hi; have := hle _ _ h'; omega, i + 1, rfl, h'⟩) .inl)
    ⟨i, rfl, h⟩

/-! ## The callees -/

/-- **`spec_extend_with`'s postcondition with the registry kept** but at the new buffer and, for a nonzero capacity,
the old one. `SpecExtendWith.Post`'s `Room` keeps it but at the old pointer even for a zero capacity (a dangling
pointer, 8 at the sums' vector's first growth); `grow_amortized`'s `Moved` states it. -/
def SewPost (m m' : MachineData) : Prop := SpecExtendWith.Post m m' ∧
  ∀ q, (SpecExtendWith.capOf m ≠ 0 → q ≠ SpecExtendWith.ptrOf m) →
    q ≠ ExtKit.ptrW m'.dmem (SpecExtendWith.selfOf m) → live m'.dmem q = live m.dmem q

/-! ## What every cut keeps -/

/-- The saves' base and the frame's. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - 48#64
def G (m : MachineData) : BitVec 64 := rspOf m - 1368#64

/-- Frame address `o`. -/
def fa (m : MachineData) (o : Nat) : BitVec 64 := G m + BitVec.ofNat 64 o

/-- The caller's words: the six saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]

/-- **What every cut keeps**: RSP, the caller's words, the stack argument, DF; every byte outside the writable ranges
and bytes not data memory as at the entry; data memory kept, the raw blocks' bytes (freed only past the last cut) and
the entry's blocks in the registry as at the entry. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = G m
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  arg : word st.data.dmem (rspOf m + 8#64) = word m.dmem (rspOf m + 8#64)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)
  ko : Kept m.dmem st.data.dmem
  raw : ∀ q, InAny (rawBlks m) q → st.data.dmem.get? q = m.dmem.get? q
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

/-- A cut at directive `p`: the pc, `Body`, the cut's facts `I` (memory and registers). -/
structure At (k K : Nat) (m : MachineData) (p : Nat) (I : MachineData → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  bd : Body K m st
  inv : I st.data

/-! ## The model's partial states -/

variable (F : Fns)

/-- The children. -/
def nC (m : MachineData) : Nat := (inOf m).children.length

/-- The two regions, as `run` computes them (from the success in `Pre`). -/
def rgX (m : MachineData) : Region := (F.plan (inOf m).xmss ((inOf m).children.map (·.xmss))).getD ⟨[], [], [], []⟩
def rgS (m : MachineData) : Region :=
  (F.plan (inOf m).sphincs ((inOf m).children.map (·.sphincs))).getD ⟨[], [], [], []⟩

/-- The carried claims' sums, the carried claims, the children's statements, as `run` computes them. -/
def cSumsM (m : MachineData) : List (List V) := (cSums F (inOf m)).getD []
def carried (m : MachineData) : List Defer := (cClaims F (inOf m) (cSumsM F m)).getD []
def pisM (m : MachineData) : List (List V) := (cPis F (inOf m) (carried F m)).getD []

/-- The pool's result for index `i`. -/
def itemM (m : MachineData) (i : Nat) : Option (List V × List Strm) := item F (inOf m) (rgX F m) (rgS F m) (pisM F m) i

/-- The pool's results. -/
def wits (m : MachineData) : List (List V × List Strm) :=
  (List.range (nC m + (rgX F m).rawOrder.length + (rgS F m).rawOrder.length)).map fun i => (itemM F m i).getD ([], [])

/-- The children's DA digests. -/
def dasM (m : MachineData) : List (List UInt8) := ((inOf m).children.mapM fun c => F.daDigest c.da).getD []

/-- The hints after `meta`, `fs_seed` and the declared claims of regions `< r`. -/
def hsReg (m : MachineData) (r : Nat) : List Strm :=
  let I := inOf m
  let rx := rgX F m
  let rs := rgS F m
  let mt := [rx.signers.length, rx.dups.length, rx.rawOrder.length, rs.signers.length, rs.dups.length,
    rs.rawOrder.length, I.children.length, 0].map F.count
  ([rx, rs].take r).foldl (fun hs r =>
    let hs := if r.signers.isEmpty then hs else hPush hs (nm "signers_split") (split F r.signers.length)
    r.signers.foldl (fun hs c => hPush hs (nm "claims") (cells c)) hs)
    (hPush (hPush [] (nm "meta") mt) (nm "fs_seed") (h2s I.iv))

/-- Then the duplicates of regions `< r`. -/
def hsDup (m : MachineData) (r : Nat) : List Strm :=
  ([rgX F m, rgS F m].take r).foldl (fun hs r => r.dups.foldl (fun hs c => hPush hs (nm "dup_claims") (cells c)) hs)
    (hsReg F m 2)

/-- The hints before the children's (`headHints`). -/
def hsHead (m : MachineData) : List Strm :=
  headHints F (inOf m) (rgX F m) (rgS F m) (((wits F m).drop (nC m)).map (·.2))

/-! ## The cuts' registers and frame words -/

/-- The DA root's child: the first with a root, or the count (`da_pick`). -/
def daPick (m : MachineData) : Nat := ((inOf m).children.findIdx? (·.da.isSome)).getD (nC m)

/-- The DA root (`da_root`). -/
def daRoot (m : MachineData) : Option Root := ((inOf m).children.getD (daPick m) ⟨[], [], none, []⟩).da

/-- Root byte `j`'s frame offset: bytes 0 to 6 at 152, 7 to 30 at 568, 31 at 7. -/
def rootOff (j : Nat) : Nat := if j < 7 then 152 + j else if j < 31 then 561 + j else 7

/-- The DA root as the frame holds it: the tag's byte at 176 (0 none, 1 the root's bytes at `rootOff`, any other an
empty root, which no `daRoot` is, so `daFr m d = daRoot m` pins the tag to 0 or 1). -/
def daFr (m : MachineData) (d : DataMem) : Option Root :=
  if (d.get? (fa m 176)).getD 0 = 0 then none
  else if (d.get? (fa m 176)).getD 0 = 1 then some ((List.range 32).map fun j => (d.get? (fa m (rootOff j))).getD 0)
  else some []

/-- The table's length word. -/
def nTblW (m : MachineData) : BitVec 64 := word m.dmem (gP m + 120#64)

/-- The frame words the entry and the points' loop set (54, 66 to 73). -/
def ws66 (m : MachineData) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 (32 * nCh m)), (56, BitVec.ofNat 64 (160 * nCh m)), (88, reg m .rcx), (96, chP m),
    (184, gP m), (240, nTblW m), (248, tblP m),
    (640, BitVec.ofNat 64 (vars (inOf m)))]

/-- **At 56**: child `i`'s address in RCX, the bytes left in RAX, the table's length and `vars` in RDI and R10. -/
structure L56 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  rax : d.regs.get64 .rax = BitVec.ofNat 64 (160 * (nCh m - i))
  rcx : d.regs.get64 .rcx = chA m i
  rdx : d.regs.get64 .rdx = chP m
  rsi : d.regs.get64 .rsi = gP m
  rdi : d.regs.get64 .rdi = nTblW m
  r8 : d.regs.get64 .r8 = reg m .rcx
  r9 : d.regs.get64 .r9 = tblP m
  r10 : d.regs.get64 .r10 = BitVec.ofNat 64 (vars (inOf m))
  r11 : d.regs.get64 .r11 = BitVec.ofNat 64 (32 * nCh m)
  r13 : d.regs.get64 .r13 = outOf m
  r14 : d.regs.get64 .r14 = rsH m
  r15 : d.regs.get64 .r15 = rxH m
  w56 : word d.dmem (fa m 56) = BitVec.ofNat 64 (160 * nCh m)

/-- **At 81**: child `i`'s offset in RAX, its index in R12, the end in RCX; the frame words. -/
structure L81 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  rax : d.regs.get64 .rax = BitVec.ofNat 64 (160 * i)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 i
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 (160 * nCh m)
  rdx : d.regs.get64 .rdx = chP m
  r8 : d.regs.get64 .r8 = reg m .rcx
  r15 : d.regs.get64 .r15 = rxH m
  ws : WordsAt d.dmem (G m) ((48, rsH m) :: (80, outOf m) :: ws66 m)

/-- **A block the function allocated** at `p`, of `n` bytes: nonnull, in the registry, data memory, not wrapping, apart
from the registry, no byte of it data memory at the entry. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  nz : p ≠ 0
  live : live d p = some n
  map : Mapped d p n
  nw : NoWrap p n
  ag : Apart p n base size
  fr : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none

/-- Child `j`'s claim vector `s` (0 leanXMSS, 24 leanSPHINCS) in the lists' block at `L`. -/
def lvA (L : BitVec 64) (j s : Nat) : BitVec 64 := L + BitVec.ofNat 64 (48 * j + s)

/-- The blocks of children `< i`'s claim vectors. -/
def lBlks (d : DataMem) (L : BitVec 64) (i : Nat) : List (BitVec 64 × Nat) :=
  (List.range i).flatMap fun j => [blkR d (lvA L j 0) 64, blkR d (lvA L j 24) 64]

/-- **Children `< i`'s claim lists** in the block at `L` (room for `n`): vectors, capacity their length, holding the
child's claims; their blocks apart from each other and from `L`'s, none of their bytes data memory at the entry. -/
structure ListsAt (m : MachineData) (d : DataMem) (L : BitVec 64) (n i : Nat) : Prop where
  vec : ∀ j < i, ∀ s ∈ [0, 24], VecAt d (lvA L j s) 64 ∧ capAt d (lvA L j s) = lenAt d (lvA L j s)
  val : ∀ j < i, claimsV d (lvA L j 0) = (childOf m j).xmss ∧ claimsV d (lvA L j 24) = (childOf m j).sphincs
  sep : Sep ((L, 48 * n) :: lBlks d L i)
  new : ∀ r ∈ lBlks d L i, ∀ t < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 t) = none

omit [XHostV] in
theorem ListsAt.zero (m : MachineData) (d : DataMem) (L : BitVec 64) (n : Nat) : ListsAt m d L n 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    by simp only [lBlks, List.range_zero, List.flatMap_nil]; exact List.pairwise_singleton _ _,
    by simp [lBlks]⟩

/-- **At 141**: the lists' vector allocated (capacity at 384, pointer at 392 and in R13, length 0 at 400), child `i`'s
address in R15, its element's offset in RBX, the end in R14, the result's slot at RBP (704), `da_pick` in R12. -/
structure L141 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  r13 : d.regs.get64 .r13 = word d.dmem (fa m 392)
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (48 * i)
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (48 * nCh m)
  r15 : d.regs.get64 .r15 = chA m i
  rbp : d.regs.get64 .rbp = fa m 704
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  ws : WordsAt d.dmem (G m) ((32, rxH m) :: (48, rsH m) :: (80, outOf m) :: (384, reg m .rcx) :: (400, 0) :: ws66 m)
  ne : (d.dmem.get? (fa m 6)).getD 0 = 1
  da : daFr m d.dmem = daRoot m
  blk : Blk m d.dmem (word d.dmem (fa m 392)) (48 * nCh m)

/-- **At 174**: the lists' vector (capacity 304, pointer 312, length 320; pointer and length also at 8 and 16),
element `j`'s address in RDX, the end in RAX, `da_pick` in R12, the root in the frame, the lists. -/
structure L174 (m : MachineData) (j : Nat) (d : MachineData) : Prop where
  rdx : d.regs.get64 .rdx = word d.dmem (fa m 312) + BitVec.ofNat 64 (48 * j)
  rax : d.regs.get64 .rax = word d.dmem (fa m 312) + BitVec.ofNat 64 (48 * nCh m)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : d.regs.get64 .r13 = outOf m
  r14 : d.regs.get64 .r14 = rsH m
  r15 : d.regs.get64 .r15 = rxH m
  ws : WordsAt d.dmem (G m) ((8, word d.dmem (fa m 312)) :: (16, reg m .rcx) :: (304, reg m .rcx) ::
    (320, reg m .rcx) :: ws66 m)
  ne : (d.dmem.get? (fa m 6)).getD 0 = if nCh m = 0 then 0 else 1
  da : daFr m d.dmem = daRoot m
  ls : ListsAt m d.dmem (word d.dmem (fa m 312)) (nCh m) (nCh m)
  blk : nCh m ≠ 0 → Blk m d.dmem (word d.dmem (fa m 312)) (48 * nCh m)

/-- The raw leanXMSS signers' count. -/
def nRx (m : MachineData) : Nat := lenAt m.dmem (rxH m)

/-- **The memory from 273 to 311**: the frame words; the raw leanXMSS claims' vector at 928 (capacity the count,
length 0, its block fresh and apart from the lists' blocks); the root, the lists. -/
structure M273 (m : MachineData) (d : DataMem) : Prop where
  ws : WordsAt d (G m) ((8, word d (fa m 312)) :: (16, reg m .rcx) :: (32, rxH m) :: (48, rsH m) ::
    (80, outOf m) :: (304, reg m .rcx) :: (320, reg m .rcx) :: ws66 m)
  cap : capAt d (fa m 928) = nRx m
  len : lenAt d (fa m 928) = 0
  vblk : nRx m ≠ 0 → Blk m d (ptrAt d (fa m 928)) (64 * nRx m)
  vsep : nRx m ≠ 0 → Sep ((ptrAt d (fa m 928), 64 * nRx m) :: (word d (fa m 312), 48 * nCh m) ::
    lBlks d (word d (fa m 312)) (nCh m))
  ne : (d.get? (fa m 6)).getD 0 = if nCh m = 0 then 0 else 1
  da : daFr m d = daRoot m
  ls : ListsAt m d (word d (fa m 312)) (nCh m) (nCh m)
  blk : nCh m ≠ 0 → Blk m d (word d (fa m 312)) (48 * nCh m)

/-- **At 273** (`reserve` of the raw leanXMSS claims' vector at 928 returned): the count in RBX, `da_pick` in R12, the
layout bound `2^58 - 1` in R13, the vector's address in R14, the raw signers' pointer in R15; `M273`. -/
structure L273 (m : MachineData) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 288230376151711743
  r14 : d.regs.get64 .r14 = fa m 928
  r15 : d.regs.get64 .r15 = ptrAt m.dmem (rxH m)
  mem : M273 m d.dmem

/-- Raw signer `t`'s claim (the first 64 bytes of its `e`-byte element at `src`) at `p + 64 t`, for `t < j`. -/
def RawAt (m : MachineData) (d : DataMem) (p src : BitVec 64) (e j : Nat) : Prop :=
  ∀ t < j, ∀ i < 64, d.get? (p + BitVec.ofNat 64 (64 * t + i)) = m.dmem.get? (src + BitVec.ofNat 64 (e * t + i))

/-- **At 287** (the raw leanXMSS claims' copy, claim `j` next): the frame's staging slots in RAX and RCX, the
destination in RDX, the counts negated in RDI and RSI, the vector's block in RBP (its length 0 in RBX), the raw
leanSPHINCS header in R8, the source past the key in R15; `M273`; claims `< j` copied. -/
structure L287 (m : MachineData) (j : Nat) (d : MachineData) : Prop where
  rax : d.regs.get64 .rax = fa m 736
  rcx : d.regs.get64 .rcx = fa m 400
  rdx : d.regs.get64 .rdx = ptrAt d.dmem (fa m 928) + BitVec.ofNat 64 (64 * j)
  rdi : d.regs.get64 .rdi = 0 - BitVec.ofNat 64 (nRx m)
  rsi : d.regs.get64 .rsi = 0 - BitVec.ofNat 64 j
  rbx : d.regs.get64 .rbx = 0
  rbp : d.regs.get64 .rbp = ptrAt d.dmem (fa m 928)
  r8 : d.regs.get64 .r8 = rsH m
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 288230376151711743
  r15 : d.regs.get64 .r15 = ptrAt m.dmem (rxH m) + BitVec.ofNat 64 (32 + 2468 * j)
  mem : M273 m d.dmem
  raw : RawAt m d.dmem (ptrAt d.dmem (fa m 928)) (ptrAt m.dmem (rxH m)) 2468 j

/-- **At 311** (the raw leanXMSS claims copied): the count in RBX, the block in RBP, the raw leanSPHINCS header in R8,
`da_pick` in R12, `2^58 - 1` in R13; `M273`; every claim copied. -/
structure L311 (m : MachineData) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)
  rbp : d.regs.get64 .rbp = ptrAt d.dmem (fa m 928)
  r8 : d.regs.get64 .r8 = rsH m
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 288230376151711743
  mem : M273 m d.dmem
  raw : RawAt m d.dmem (ptrAt d.dmem (fa m 928)) (ptrAt m.dmem (rxH m)) 2468 (nRx m)

/-- The raw leanSPHINCS signers' count. -/
def nRs (m : MachineData) : Nat := lenAt m.dmem (rsH m)

/-- **At 349** (`reserve` of the raw leanSPHINCS claims' vector at 928 returned): the leanXMSS claims' count in RBX
and block in RBP (its capacity at 120), `da_pick` in R12, the leanSPHINCS count in R13, the vector's address in R14,
the raw signers' pointer in R15; the frame words; the leanXMSS claims; the leanSPHINCS vector (capacity the count,
length 0, its block fresh and apart from the leanXMSS block and the lists' blocks); the root, the lists. -/
structure L349 (m : MachineData) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (nRs m)
  r14 : d.regs.get64 .r14 = fa m 928
  r15 : d.regs.get64 .r15 = ptrAt m.dmem (rsH m)
  ws : WordsAt d.dmem (G m) ((8, word d.dmem (fa m 312)) :: (16, reg m .rcx) :: (32, rxH m) :: (48, rsH m) ::
    (80, outOf m) :: (120, BitVec.ofNat 64 (nRx m)) :: (304, reg m .rcx) :: (320, reg m .rcx) :: ws66 m)
  xblk : nRx m ≠ 0 → Blk m d.dmem (d.regs.get64 .rbp) (64 * nRx m)
  xraw : RawAt m d.dmem (d.regs.get64 .rbp) (ptrAt m.dmem (rxH m)) 2468 (nRx m)
  cap : capAt d.dmem (fa m 928) = nRs m
  len : lenAt d.dmem (fa m 928) = 0
  vblk : nRs m ≠ 0 → Blk m d.dmem (ptrAt d.dmem (fa m 928)) (64 * nRs m)
  vsep : Sep ((ptrAt d.dmem (fa m 928), if nRs m = 0 then 0 else 64 * nRs m) ::
    (d.regs.get64 .rbp, if nRx m = 0 then 0 else 64 * nRx m) :: (word d.dmem (fa m 312), 48 * nCh m) ::
    lBlks d.dmem (word d.dmem (fa m 312)) (nCh m))
  ne : (d.dmem.get? (fa m 6)).getD 0 = if nCh m = 0 then 0 else 1
  da : daFr m d.dmem = daRoot m
  ls : ListsAt m d.dmem (word d.dmem (fa m 312)) (nCh m) (nCh m)
  blk : nCh m ≠ 0 → Blk m d.dmem (word d.dmem (fa m 312)) (48 * nCh m)

/-- **The memory from 362 to 383**: 349's frame words and the leanSPHINCS claims' block at 104; the leanXMSS claims
(block `P`); the leanSPHINCS claims' vector at 928 (capacity the count, length 0, its block fresh and apart from the
others); the root, the lists. -/
structure M362 (m : MachineData) (d : DataMem) (P : BitVec 64) : Prop where
  ws : WordsAt d (G m) ((8, word d (fa m 312)) :: (16, reg m .rcx) :: (32, rxH m) :: (48, rsH m) ::
    (80, outOf m) :: (104, ptrAt d (fa m 928)) :: (120, BitVec.ofNat 64 (nRx m)) :: (304, reg m .rcx) ::
    (320, reg m .rcx) :: ws66 m)
  xblk : nRx m ≠ 0 → Blk m d P (64 * nRx m)
  xraw : RawAt m d P (ptrAt m.dmem (rxH m)) 2468 (nRx m)
  cap : capAt d (fa m 928) = nRs m
  len : lenAt d (fa m 928) = 0
  vblk : nRs m ≠ 0 → Blk m d (ptrAt d (fa m 928)) (64 * nRs m)
  vsep : Sep ((ptrAt d (fa m 928), if nRs m = 0 then 0 else 64 * nRs m) ::
    (P, if nRx m = 0 then 0 else 64 * nRx m) :: (word d (fa m 312), 48 * nCh m) ::
    lBlks d (word d (fa m 312)) (nCh m))
  ne : (d.get? (fa m 6)).getD 0 = if nCh m = 0 then 0 else 1
  da : daFr m d = daRoot m
  ls : ListsAt m d (word d (fa m 312)) (nCh m) (nCh m)
  blk : nCh m ≠ 0 → Blk m d (word d (fa m 312)) (48 * nCh m)

/-- **At 362** (the raw leanSPHINCS claims' copy, claim `j` next): the staging slots in RAX and RCX, the destination
in RDX, the block in RDI (its length 0 in R8), the counts negated in RSI and R13, the vector's address in R14, the
source past the key in R15, the leanXMSS claims' count in RBX and block in RBP, `da_pick` in R12; `M362`; claims
`< j` copied. -/
structure L362 (m : MachineData) (j : Nat) (d : MachineData) : Prop where
  rax : d.regs.get64 .rax = fa m 736
  rcx : d.regs.get64 .rcx = fa m 400
  rdx : d.regs.get64 .rdx = ptrAt d.dmem (fa m 928) + BitVec.ofNat 64 (64 * j)
  rsi : d.regs.get64 .rsi = 0 - BitVec.ofNat 64 j
  rdi : d.regs.get64 .rdi = ptrAt d.dmem (fa m 928)
  r8 : d.regs.get64 .r8 = 0
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : d.regs.get64 .r13 = 0 - BitVec.ofNat 64 (nRs m)
  r14 : d.regs.get64 .r14 = fa m 928
  r15 : d.regs.get64 .r15 = ptrAt m.dmem (rsH m) + BitVec.ofNat 64 (32 + 7804 * j)
  mem : M362 m d.dmem (d.regs.get64 .rbp)
  raw : RawAt m d.dmem (ptrAt d.dmem (fa m 928)) (ptrAt m.dmem (rsH m)) 7804 j

/-- **At 383** (both raw claims' vectors built): the leanXMSS claims' count in RBX and block in RBP, the leanSPHINCS
claims' count in R8, `da_pick` in R12; `M362`; every leanSPHINCS claim copied. -/
structure L383 (m : MachineData) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)
  r8 : d.regs.get64 .r8 = BitVec.ofNat 64 (nRs m)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  mem : M362 m d.dmem (d.regs.get64 .rbp)
  raw : RawAt m d.dmem (ptrAt d.dmem (fa m 928)) (ptrAt m.dmem (rsH m)) 7804 (nRs m)

/-- A region's vectors: their offsets and element sizes. -/
def regVs : List (Nat × Nat) := [(0, 64), (24, 64), (48, 8), (72, 8)]

/-- **Region `r` at `o`**, its vectors' blocks not data memory at the entry. -/
structure RegFresh (m : MachineData) (d : DataMem) (o : BitVec 64) (r : Region) : Prop where
  reg : RegionAt d o r
  fr : ∀ s ∈ regVs, NewBlk m.dmem 0 0 (blkR d (o + BitVec.ofNat 64 s.1) s.2)

/-- The frame words from the children's loop on (24 holds each child's sums' block): the counts, the entry's pointers,
the leanSPHINCS claims' block `S` (104), the raw claims' counts (120, 160), the lists' vector (304 to 320, its block
`L`), the leanXMSS claims' block `P` (560), `vars` (640), the cover array's regions less 48 (648, 656). -/
def wsK (m : MachineData) (L P S : BitVec 64) : List (Nat × BitVec 64) :=
  [(32, rxH m), (48, rsH m), (80, outOf m), (88, reg m .rcx), (96, chP m),
    (104, S), (120, BitVec.ofNat 64 (nRx m)), (160, BitVec.ofNat 64 (nRs m)), (184, gP m), (240, nTblW m),
    (248, tblP m), (304, reg m .rcx), (312, L), (320, reg m .rcx), (560, P),
    (640, BitVec.ofNat 64 (vars (inOf m))), (648, fa m 752), (656, fa m 848)]

/-- **The memory from the children's loop on** (564 to 764): `wsK`; both raw claims' blocks with their claims, apart
from each other and from the lists'; the root, the lists; both regions in the cover array (704, 800). -/
structure MK (m : MachineData) (d : DataMem) (L P S : BitVec 64) : Prop where
  ws : WordsAt d (G m) (wsK m L P S)
  xblk : nRx m ≠ 0 → Blk m d P (64 * nRx m)
  xraw : RawAt m d P (ptrAt m.dmem (rxH m)) 2468 (nRx m)
  sblk : nRs m ≠ 0 → Blk m d S (64 * nRs m)
  sraw : RawAt m d S (ptrAt m.dmem (rsH m)) 7804 (nRs m)
  vsep : Sep ((S, if nRs m = 0 then 0 else 64 * nRs m) :: (P, if nRx m = 0 then 0 else 64 * nRx m) ::
    (L, 48 * nCh m) :: lBlks d L (nCh m))
  ne : (d.get? (fa m 6)).getD 0 = if nCh m = 0 then 0 else 1
  da : daFr m d = daRoot m
  ls : ListsAt m d L (nCh m) (nCh m)
  blk : nCh m ≠ 0 → Blk m d L (48 * nCh m)
  rx : RegFresh m d (fa m 704) (rgX F m)
  rs : RegFresh m d (fa m 800) (rgS F m)

/-- `MK`'s blocks: the raw claims' (`S`, `P`), the lists' and their vectors', both regions' vectors'. -/
def mkBlks (m : MachineData) (d : DataMem) (L P S : BitVec 64) : List (BitVec 64 × Nat) :=
  (S, if nRs m = 0 then 0 else 64 * nRs m) :: (P, if nRx m = 0 then 0 else 64 * nRx m) :: (L, 48 * nCh m) ::
    (lBlks d L (nCh m) ++ (regVs.map fun s => blkR d (fa m 704 + BitVec.ofNat 64 s.1) s.2) ++
      regVs.map fun s => blkR d (fa m 800 + BitVec.ofNat 64 s.1) s.2)

/-- Child `j`'s deferred claims' slot at offset `s` (0 the fresh claim's, 40 the carried one's). -/
def cSlot (m : MachineData) (d : DataMem) (j s : Nat) : BitVec 64 := ptrAt d (fa m 256) + BitVec.ofNat 64 (80 * j + s)

/-- The children's vectors' blocks: the statements' (192), the deferred claims' (256), the sums' (280), children
`< i`'s carried points'. -/
def vsBlks (m : MachineData) (d : DataMem) (i : Nat) : List (BitVec 64 × Nat) :=
  (ptrAt d (fa m 192), 32 * nCh m) :: (ptrAt d (fa m 256), 80 * nCh m) :: blkR d (fa m 280) 16 ::
    (List.range i).map fun j => blkR d (cSlot m d j 40) 16

/-- **The blocks `ex` and the children's vectors' apart**, from each other and from `MK`'s blocks. -/
def VSepX (m : MachineData) (d : DataMem) (L P S : BitVec 64) (i : Nat) (ex : List (BitVec 64 × Nat)) : Prop :=
  Sep (ex ++ vsBlks m d i) ∧
    ∀ r ∈ mkBlks m d L P S, ∀ b ∈ ex ++ vsBlks m d i, b.2 ≠ 0 → r.2 ≠ 0 → Apart b.1 b.2 r.1 r.2

/-- The children's vectors' blocks apart. -/
abbrev VSep (m : MachineData) (d : DataMem) (L P S : BitVec 64) (i : Nat) : Prop := VSepX m d L P S i []

/-- The sums vector's elements after children `ss`: each child's as many zeros (its fresh claim's, filled in later),
then its carried claim's sums. -/
def sumsOf (ss : List (List V)) : List V := ss.flatMap fun s => List.replicate s.length 0 ++ s

/-- **The statements and the deferred claims, children `< i` done**: the statements at 192 (capacity the count,
length `i`, children `< i`'s), the deferred claims at 256 (capacity twice the count, length `2 i`, its block also at
72; each child's fresh slot the empty claim, its carried slot its carried claim, the point's block new since the
entry); the blocks allocated when there is a child. -/
structure VP (m : MachineData) (d : DataMem) (i : Nat) : Prop where
  pcap : capAt d (fa m 192) = nCh m
  plen : lenAt d (fa m 192) = i
  pblk : nCh m ≠ 0 → Blk m d (ptrAt d (fa m 192)) (32 * nCh m)
  pv : ∀ j < i, elV d (ptrAt d (fa m 192) + BitVec.ofNat 64 (32 * j)) 2 = (pisM F m).getD j []
  ccap : capAt d (fa m 256) = 2 * nCh m
  clen : lenAt d (fa m 256) = 2 * i
  cblk : nCh m ≠ 0 → Blk m d (ptrAt d (fa m 256)) (80 * nCh m)
  w72 : word d (fa m 72) = ptrAt d (fa m 256)
  ev : ∀ j < i, WordsAt d (cSlot m d j 0) [(0, 0), (8, 8), (16, 0), (24, 0), (32, 0)]
  car : ∀ j < i, DeferAt d (cSlot m d j 40) ((carried F m).getD j ([], 0)) ∧
    NewBlk m.dmem 0 0 (blkR d (cSlot m d j 40) 16)

/-- **The children's vectors, children `< i` done**: `VP`; the sums at 280 (`sumsOf` children `< i`'s), the block new
since the entry; those children's sums' lengths. -/
structure VS (m : MachineData) (d : DataMem) (i : Nat) : Prop where
  vp : VP F m d i
  sv : VecAt d (fa m 280) 16
  sc : vecV d (fa m 280) = sumsOf ((cSumsM F m).take i)
  sfr : NewBlk m.dmem 0 0 (blkR d (fa m 280) 16)
  /-- Children `< i`'s sums have 1024 elements each (`bytecode_sums`' result). -/
  sl : ∀ j < i, ((cSumsM F m).getD j []).length = 1024

/-- **At 564** (child `i` next): the children in RSI, `80 i` (its claims' offset) in RBP, `2 i` in R14, `da_pick` in
R12; the lists' cursor at 8, the count left plus one at 16, the child's root's address at 40, the bytes left at 56;
`MK`, `VS`, `VSep`. -/
structure L564 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  rsi : d.regs.get64 .rsi = chP m
  rbp : d.regs.get64 .rbp = BitVec.ofNat 64 (80 * i)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (2 * i)
  w8 : word d.dmem (fa m 8) = word d.dmem (fa m 312) + BitVec.ofNat 64 (48 * i)
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m + 1 - i)
  w40 : word d.dmem (fa m 40) = chP m + BitVec.ofNat 64 (160 * i + 48)
  w56 : word d.dmem (fa m 56) = BitVec.ofNat 64 (160 * (nCh m - i))
  mem : MK F m d.dmem (word d.dmem (fa m 312)) (word d.dmem (fa m 560)) (word d.dmem (fa m 104))
  vs : VS F m d.dmem i
  sep : VSep m d.dmem (word d.dmem (fa m 312)) (word d.dmem (fa m 560)) (word d.dmem (fa m 104)) i

/-- **At 691** (`dispatch`'s setup, every child done): the raw headers in RBX and R14, the count in RCX, the children
in RSI, `da_pick` in R12, `2 n` at 64; `MK`, `VS` of every child, `VSep`. -/
structure L691 (m : MachineData) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = rxH m
  rcx : d.regs.get64 .rcx = reg m .rcx
  rsi : d.regs.get64 .rsi = chP m
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r14 : d.regs.get64 .r14 = rsH m
  w64 : word d.dmem (fa m 64) = BitVec.ofNat 64 (2 * nCh m)
  mem : MK F m d.dmem (word d.dmem (fa m 312)) (word d.dmem (fa m 560)) (word d.dmem (fa m 104))
  vs : VS F m d.dmem (nCh m)
  sep : VSep m d.dmem (word d.dmem (fa m 312)) (word d.dmem (fa m 560)) (word d.dmem (fa m 104)) (nCh m)

/-! ## The cuts' facts -/

/-- Children `< i`'s points of `vars` coordinates. -/
def ILen (m : MachineData) (i : Nat) (d : MachineData) : Prop :=
  i ≤ nC m ∧ (∀ j < i, (childOf m j).point.length = vars (inOf m)) ∧ L56 m i d

/-- All points checked, children `< i` without a root, child `i` next. -/
def IDa (m : MachineData) (i : Nat) (d : MachineData) : Prop :=
  (∀ j < nC m, (childOf m j).point.length = vars (inOf m)) ∧ i < nC m ∧ (∀ j < i, (childOf m j).da = none) ∧
    L81 m i d

/-- Children `< i`'s claim lists in the vector at 384. -/
def ILists (m : MachineData) (i : Nat) (d : MachineData) : Prop :=
  (∀ j < nC m, (childOf m j).point.length = vars (inOf m)) ∧ i < nC m ∧
    ListsAt m d.dmem (word d.dmem (fa m 392)) (nCh m) i ∧ L141 m i d

/-- Children `< j`'s lists sorted. -/
def ISort (m : MachineData) (j : Nat) (d : MachineData) : Prop :=
  j ≤ nC m ∧ (∀ i < j, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ L174 m j d

/-- Every child's lists sorted; the raw leanXMSS claims' vector reserved. -/
def IResX (m : MachineData) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ L273 m d

/-- The raw leanXMSS claims `< j` copied. -/
def IRawX (m : MachineData) (j : Nat) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ j < nRx m ∧ L287 m j d

/-- Every raw leanXMSS claim copied. -/
def IXDone (m : MachineData) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ L311 m d

/-- The raw leanSPHINCS claims' vector reserved. -/
def IResS (m : MachineData) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ L349 m d

/-- The raw leanSPHINCS claims `< j` copied. -/
def IRawS (m : MachineData) (j : Nat) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ j < nRs m ∧ L362 m j d

/-- Every raw leanSPHINCS claim copied. -/
def ISDone (m : MachineData) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ L383 m d

/-- After the plans, child `i` next. -/
def IChild (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L564 F m i d

/-- Every child done, `dispatch` next. -/
def IDisp (m : MachineData) (d : MachineData) : Prop := L691 F m d

/-- After `dispatch`: witnesses `< i` checked. -/
def IScan (m : MachineData) (i : Nat) (_ : MachineData) : Prop :=
  i ≤ nC m + (rgX F m).rawOrder.length + (rgS F m).rawOrder.length ∧ ∀ j < i, (itemM F m j).isSome

/-- The hints at 128. -/
def IHs (m : MachineData) (hs : List Strm) (d : MachineData) : Prop := HintsAt d.dmem (fa m 128) hs

def IReg (m : MachineData) (r : Nat) (d : MachineData) : Prop := r < 2 ∧ IHs m (hsReg F m r) d
def IDup (m : MachineData) (r : Nat) (d : MachineData) : Prop := r < 2 ∧ IHs m (hsDup F m r) d
/-- The raw signatures' pushes of regions `< r`: `hsHead` when `r = 2`. -/
def IRaw (m : MachineData) (r : Nat) (d : MachineData) : Prop :=
  r < 2 ∧ ∃ hs, IHs m hs d ∧ (r = 0 → hs = hsDup F m 2)

/-- Children `< i`'s pushes. -/
def IWit (m : MachineData) (i : Nat) (d : MachineData) : Prop :=
  i < nC m ∧ IHs m ((childHints F { inOf m with children := (inOf m).children.take i } (rgX F m) (rgS F m)
    (carried F m) (dasM F m) (((wits F m).take i).map (·.2)) (hsHead F m))) d

/-- All the children's pushes. -/
def IDefer (m : MachineData) (d : MachineData) : Prop :=
  IHs m (childHints F (inOf m) (rgX F m) (rgS F m) (carried F m) (dasM F m) (((wits F m).take (nC m)).map (·.2))
    (hsHead F m)) d

/-- The contract's goal. -/
def Done (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K F m st.data

/-! ## The steps -/

variable (k K Kc D : Nat)

/-- After the raw claims: the plans, the checks, the vectors (`__rust_alloc`), to the children's loop or, with no
child, to `dispatch`'s setup (691). -/
def Mid (m : MachineData) (st : MachineState) : Prop :=
  At k K m 564 (IChild F m 0) st ∨ (nC m = 0 ∧ At k K m 691 (IDisp F m) st)

/-! ## The composition -/

variable {F k K Kc D}


end

end

end X86.Pilot.NodeAggCuts
