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
public import X86.Code.F.Node_aggregate_with
public import X86.Code.F.Plan
public import X86.Code.F.Deferred_bytecode_sums
public import X86.Code.F.From_sums
public import X86.Code.F.Statement_statement_digest
public import X86.Code.F.Push
public import X86.Code.F.Push_count
public import X86.Code.F.Extend
public import X86.Code.F.New_call
public import X86.Code.F.Prove_2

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
open X86.Code.F.Node_aggregate_with (code)

@[expose] public section

section
variable [XHost] [AllocModel]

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

/-- **The callees' contracts**: the unproved ones over the models `F` (`Kc` bytes of stack each), the proved ones as
their program theorems state them, `dispatch`'s for every task family, libc's allocator; the registry nonempty, `Kc`
at least 328. -/
structure Calls (F : Fns) (Kc D : Nat) : Prop where
  plan : Spec (Labels.label X86.Code.F.Plan.sym) (PlanH.Pre F Kc) (PlanH.Post F Kc)
  bsums : Spec (Labels.label X86.Code.F.Deferred_bytecode_sums.sym) (BSumsH.Pre F Kc) (BSumsH.Post F Kc)
  fsums : Spec (Labels.label X86.Code.F.From_sums.sym) (FromSumsH.Pre F Kc) (FromSumsH.Post F Kc)
  cells : Spec (Labels.label X86.Code.F.Cells.sym) (CellsH.Pre Kc) (CellsH.Post F Kc)
  sd : Spec (Labels.label X86.Code.F.Statement_statement_digest.sym) (SdH.Pre F Kc) (SdH.Post F Kc)
  da : Spec (Labels.label X86.Code.F.Da_digest.sym) (DaH.Pre F Kc) (DaH.Post F Kc)
  push : ∀ hs, Spec (Labels.label X86.Code.F.Push.sym) (HPush.Pre Kc hs) (HPush.Post Kc hs)
  pushCount : ∀ hs, Spec (Labels.label X86.Code.F.Push_count.sym) (PushCountH.Pre Kc hs) (PushCountH.Post F Kc hs)
  extend : ∀ hs os, Spec (Labels.label X86.Code.F.Extend.sym) (ExtendH.Pre Kc hs os) (ExtendH.Post Kc hs os)
  task : Spec (Labels.label X86.Code.F.New_call.sym) (TaskH.Pre F) (TaskH.Post F)
  batch : Spec (Labels.label X86.Code.F.Deferred_aggregate_deferred_claims.sym) (BatchH.Pre F Kc) (BatchH.Post F Kc)
  prove : ∀ v hs, Spec (Labels.label X86.Code.F.Prove_2.sym) (ProveH.Pre F Kc v hs) (ProveH.Post F Kc hs)
  dsp : DispatchKit.DispatchSpec D
  clists : Spec (Labels.label X86.Code.F.Statement_claim_lists.sym) ClaimLists.Pre ClaimLists.Post
  ccells : Spec (Labels.label X86.Code.F.Statement_claim_cells.sym) ClaimCells.Pre ClaimCells.Post
  split : Spec (Labels.label X86.Code.F.Statement_list_split.sym) ListSplit.Pre ListSplit.Post
  h2s : Spec (Labels.label X86.Code.F.Merkle_hash_to_scalars.sym) HashScalars.Pre HashScalars.Post
  gp : Spec (Labels.label X86.Code.F.Field_g_pow.sym) GPow.Pre GPow.Post
  tv : Spec (Labels.label X86.Code.F.To_vec.sym) ToVec.Pre ToVec.Post
  cl : Spec (Labels.label X86.Code.F.Clone.sym) VecClone.Pre VecClone.Post
  ra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc.sym) RustAlloc.Pre (NonNull RustAlloc.Post)
  rs1 : Spec (Labels.label X86.Code.F.Reserve.sym) (Reserve.PreNN 1 64) (Reserve.Post 1 64)
  rs2 : Spec (Labels.label X86.Code.F.Reserve_2.sym) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
  g5 : Spec (Labels.label X86.Code.F.Grow_one_5.sym) (GrowOne.PreNN 8 32) (GrowOne.Post 8 32)
  g6 : Spec (Labels.label X86.Code.F.Grow_one_6.sym) (GrowOne.PreNN 8 40) (GrowOne.Post 8 40)
  sew : Spec (Labels.label X86.Code.F.Spec_extend_with.sym) SpecExtendWith.Pre SewPost
  fe : Spec (Labels.label X86.Code.F.From_elem_2.sym) FromElemF128.Pre FromElemF128.Post
  fi : Spec (Labels.label X86.Code.F.From_iter_2.sym) FromIter2.Pre FromIter2.Post
  me : Spec (Labels.label X86.Code.F.Map_err.sym) MapErr.Pre MapErr.Post
  d3 : Spec (Labels.label X86.Code.F.Ptr_drop_glue_3.sym) (DropLoop.Pre DropLoop.claims) (DropLoop.Post DropLoop.claims)
  d4 : Spec (Labels.label X86.Code.F.Ptr_drop_glue_4.sym) (DropFields.Pre DropFields.regions)
    (DropFields.Post DropFields.regions)
  d5 : Spec (Labels.label X86.Code.F.Ptr_drop_glue_5.sym) (DropCallSeq.Pre DropCallSeq.vecPairs vecPairsC)
    (DropCallSeq.Post DropCallSeq.vecPairs vecPairsC)
  d6 : Spec (Labels.label X86.Code.F.Ptr_drop_glue_6.sym) (DropCallSeq.Pre memDrop memDropC)
    (DropCallSeq.Post memDrop memDropC)
  dmem : Spec (Labels.label X86.Code.F.Mem_drop.sym) (DropCallSeq.Pre memDrop memDropC)
    (DropCallSeq.Post memDrop memDropC)
  dv : Spec (Labels.label X86.Code.F.Drop.sym) (DropLoop.Pre DropLoop.pairs) (DropLoop.Post DropLoop.pairs)
  dv5 : Spec (Labels.label X86.Code.F.Drop_5.sym) Drop5.Pre Drop5.Post
  mc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
  mal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)
  fr : Spec (Labels.label "free") FreePre FreePost
  /-- The registry is nonempty; the callees' stack holds `Hints::push`'s. -/
  sz : 0 < AllocModel.size
  kc : 328 ≤ Kc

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

omit [XHost] in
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

/-- The steps' common hypotheses. -/
def Step (P : MachineData → Prop) : Prop := Placed code k → Calls F Kc D → ∀ m, Pre K Kc F m → P m

/-- **The entry** (0 to 56): the rate's and the count's checks. -/
def EntryOk : Prop := Step F k K Kc D fun m =>
  Eventually stepX (At k K m 56 (ILen m 0)) ⟨m, Host.addrOf k⟩

/-- **A point's length** (56 to 56, or past the last to the root's search, or with no child to the sort). -/
def LenOk : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 56 (ILen m i) st →
  Eventually stepX (fun st' => At k K m 56 (ILen m (i + 1)) st' ∨ At k K m 81 (IDa m 0) st' ∨
    (nC m = 0 ∧ At k K m 174 (ISort m 0) st')) st

/-- **The root's search** (81 to 81, or `__rust_alloc` of the lists' vector, to 141). -/
def DaOk : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 81 (IDa m i) st →
  Eventually stepX (fun st' => At k K m 81 (IDa m (i + 1)) st' ∨ At k K m 141 (ILists m 0) st') st

/-- **A child's claim lists** (141 to 141 or 174): `claim_lists`. -/
def ListsOk : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 141 (ILists m i) st →
  Eventually stepX (fun st' => At k K m 141 (ILists m (i + 1)) st' ∨ At k K m 174 (ISort m 0) st') st

/-- After the raw claims: the plans, the checks, the vectors (`__rust_alloc`), to the children's loop or, with no
child, to `dispatch`'s setup (691). -/
def Mid (m : MachineData) (st : MachineState) : Prop :=
  At k K m 564 (IChild F m 0) st ∨ (nC m = 0 ∧ At k K m 691 (IDisp F m) st)

/-- **A child's lists sorted** (174 to 174, a child left). -/
def SortOk : Prop := Step F k K Kc D fun m => ∀ j st, At k K m 174 (ISort m j) st → j < nC m →
  Eventually stepX (At k K m 174 (ISort m (j + 1))) st

/-- **Past the last child** (174): the raw leanXMSS claims' vector, `__rust_alloc` and `reserve`, to 273. -/
def SortEndOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 174 (ISort m (nC m)) st →
  Eventually stepX (At k K m 273 (IResX m)) st

/-- **The raw leanXMSS claims' vector reserved** (273: to the copy's loop, or with none, to 311). -/
def ResXOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 273 (IResX m) st →
  Eventually stepX (fun st' => At k K m 287 (IRawX m 0) st' ∨ At k K m 311 (IXDone m) st') st

/-- **A raw leanXMSS claim** (287; past the last, to 311). -/
def RawXOk : Prop := Step F k K Kc D fun m => ∀ j st, At k K m 287 (IRawX m j) st →
  Eventually stepX (fun st' => At k K m 287 (IRawX m (j + 1)) st' ∨ At k K m 311 (IXDone m) st') st

/-- **The raw leanXMSS claims copied** (311): the raw leanSPHINCS claims' vector, `__rust_alloc` and `reserve`, to
349. -/
def XDoneOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 311 (IXDone m) st →
  Eventually stepX (At k K m 349 (IResS m)) st

/-- **The raw leanSPHINCS claims' vector reserved** (349: to the copy's loop, or with none, to 383). -/
def ResSOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 349 (IResS m) st →
  Eventually stepX (fun st' => At k K m 362 (IRawS m 0) st' ∨ At k K m 383 (ISDone m) st') st

/-- **A raw leanSPHINCS claim** (362; past the last, to 383). -/
def RawSOk : Prop := Step F k K Kc D fun m => ∀ j st, At k K m 362 (IRawS m j) st →
  Eventually stepX (fun st' => At k K m 362 (IRawS m (j + 1)) st' ∨ At k K m 383 (ISDone m) st') st

/-- **Both raw claims' vectors built** (383): both `Region::plan`s, the checks, the vectors. -/
def PlanOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 383 (ISDone m) st → Eventually stepX (Mid F k K m) st

/-- **A child's carried claim** (564): `bytecode_sums`, `clone`, `from_sums`, `statement_digest`, the pushes
(`grow_one`), the sums (`spec_extend_with`, `reserve`, `memcpy`, `free`); past the last, to 691. -/
def ChildOk : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 564 (IChild F m i) st →
  Eventually stepX (fun st' => At k K m 564 (IChild F m (i + 1)) st' ∨ At k K m 691 (IDisp F m) st') st

/-- **`dispatch`** (691 to 764): the witnesses' vector (`__rust_alloc`), the pool's closure, `dispatch`. -/
def DispOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 691 (IDisp F m) st →
  Eventually stepX (At k K m 764 (IScan F m 0)) st

/-- **A witness checked** (764; past the last: `malloc`, the counts (`g_pow`), `meta` and `fs_seed` pushed). -/
def ScanOk : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 764 (IScan F m i) st →
  Eventually stepX (fun st' => At k K m 764 (IScan F m (i + 1)) st' ∨ At k K m 865 (IReg F m 0) st') st

/-- **A region's declared claims** (865: `list_split`, `claim_cells`, `push`). -/
def RegOk : Prop := Step F k K Kc D fun m => ∀ r st, At k K m 865 (IReg F m r) st →
  Eventually stepX (fun st' => At k K m 865 (IReg F m (r + 1)) st' ∨ At k K m 900 (IDup F m 0) st') st

/-- **A region's duplicates** (900). -/
def DupOk : Prop := Step F k K Kc D fun m => ∀ r st, At k K m 900 (IDup F m r) st →
  Eventually stepX (fun st' => At k K m 900 (IDup F m (r + 1)) st' ∨ At k K m 946 (IRaw F m 0) st') st

/-- **A region's raw signatures** (946: `push_count`, `extend`); past the last, to the children's pushes or, with no
child, the witnesses dropped. -/
def RawOk : Prop := Step F k K Kc D fun m => ∀ r st, At k K m 946 (IRaw F m r) st →
  Eventually stepX (fun st' => At k K m 946 (IRaw F m (r + 1)) st' ∨ At k K m 1015 (IWit F m 0) st' ∨
    At k K m 1251 (IDefer F m) st') st

/-- **A child's pushes** (1015): the meta, the slots, the carried claim (`cells`), the DA digest (`da::digest`,
`hash_to_scalars`), the witness (`extend`), the fresh claim (`bytecode_sums`, `memcpy`, `from_sums`). -/
def WitOk : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 1015 (IWit F m i) st →
  Eventually stepX (fun st' => At k K m 1015 (IWit F m (i + 1)) st' ∨ At k K m 1251 (IDefer F m) st') st

/-- **The exit** (1251 to the return): the deferred claim (`aggregate_deferred_claims` and `extend`, or the leaf's
`from_elem`, `malloc`, `push`), `da_pick`, `statement_digest`, `prove`, `map_err`, the claims (`from_iter`), the
result, the drops and frees. -/
def ExitOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 1251 (IDefer F m) st → Eventually stepX (Done F K m) st

/-! ## The composition -/

variable {F k K Kc D}

/-- **The steps left**, together. -/
structure Steps (F : Fns) (k K Kc D : Nat) : Prop where
  entry : EntryOk F k K Kc D
  len : LenOk F k K Kc D
  da : DaOk F k K Kc D
  lists : ListsOk F k K Kc D
  sort : SortOk F k K Kc D
  sortEnd : SortEndOk F k K Kc D
  resX : ResXOk F k K Kc D
  rawX : RawXOk F k K Kc D
  xDone : XDoneOk F k K Kc D
  resS : ResSOk F k K Kc D
  rawS : RawSOk F k K Kc D
  plan : PlanOk F k K Kc D
  child : ChildOk F k K Kc D
  disp : DispOk F k K Kc D
  scan : ScanOk F k K Kc D
  reg : RegOk F k K Kc D
  dup : DupOk F k K Kc D
  raw : RawOk F k K Kc D
  wit : WitOk F k K Kc D
  exit : ExitOk F k K Kc D

section Comp
variable (hs : Steps F k K Kc D) (hp : Placed code k) (hc : Calls F Kc D) {m : MachineData} (hpre : Pre K Kc F m)
include hs hp hc hpre

theorem fromDefer {st : MachineState} (h : At k K m 1251 (IDefer F m) st) : Eventually stepX (Done F K m) st :=
  hs.exit hp hc m hpre st h

theorem fromWit {i : Nat} {st : MachineState} (h : At k K m 1015 (IWit F m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (nC m) (fun _ _ h => Nat.le_of_lt h.inv.1) (hs.wit hp hc m hpre) h)
    fun _ h => fromDefer hs hp hc hpre h

theorem fromRaw {r : Nat} {st : MachineState} (h : At k K m 946 (IRaw F m r) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 1015 (IWit F m 0) st ∨ At k K m 1251 (IDefer F m) st) 2
    (fun _ _ h => Nat.le_of_lt h.inv.1)
    (fun i st h => Eventually.mono (hs.raw hp hc m hpre i st h) fun _ h' =>
      h'.elim .inl fun h' => .inr h') h)
    fun _ h => h.elim (fromWit hs hp hc hpre) (fromDefer hs hp hc hpre)

theorem fromDup {r : Nat} {st : MachineState} (h : At k K m 900 (IDup F m r) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo 2 (fun _ _ h => Nat.le_of_lt h.inv.1) (hs.dup hp hc m hpre) h)
    fun _ h => fromRaw hs hp hc hpre h

theorem fromReg {r : Nat} {st : MachineState} (h : At k K m 865 (IReg F m r) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo 2 (fun _ _ h => Nat.le_of_lt h.inv.1) (hs.reg hp hc m hpre) h)
    fun _ h => fromDup hs hp hc hpre h

theorem fromScan {i : Nat} {st : MachineState} (h : At k K m 764 (IScan F m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo _ (fun _ _ h => h.inv.1) (hs.scan hp hc m hpre) h) fun _ h => fromReg hs hp hc hpre h

theorem fromDisp {st : MachineState} (h : At k K m 691 (IDisp F m) st) : Eventually stepX (Done F K m) st :=
  Eventually.bind (hs.disp hp hc m hpre st h) fun _ h => fromScan hs hp hc hpre h

theorem fromChild {i : Nat} {st : MachineState} (h : At k K m 564 (IChild F m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (nC m) (fun _ _ h => Nat.le_of_lt h.inv.1) (hs.child hp hc m hpre) h)
    fun _ h => fromDisp hs hp hc hpre h

theorem fromMid {st : MachineState} (h : Mid F k K m st) : Eventually stepX (Done F K m) st :=
  h.elim (fromChild hs hp hc hpre) fun h => fromDisp hs hp hc hpre h.2

theorem fromSDone {st : MachineState} (h : At k K m 383 (ISDone m) st) : Eventually stepX (Done F K m) st :=
  Eventually.bind (hs.plan hp hc m hpre st h) fun _ h => fromMid hs hp hc hpre h

theorem fromRawS {j : Nat} {st : MachineState} (h : At k K m 362 (IRawS m j) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo _ (fun _ _ h => Nat.le_of_lt h.inv.2.1) (hs.rawS hp hc m hpre) h)
    fun _ h => fromSDone hs hp hc hpre h

theorem fromResS {st : MachineState} (h : At k K m 349 (IResS m) st) : Eventually stepX (Done F K m) st :=
  Eventually.bind (hs.resS hp hc m hpre st h) fun _ h =>
    h.elim (fromRawS hs hp hc hpre) (fromSDone hs hp hc hpre)

theorem fromXDone {st : MachineState} (h : At k K m 311 (IXDone m) st) : Eventually stepX (Done F K m) st :=
  Eventually.bind (hs.xDone hp hc m hpre st h) fun _ h => fromResS hs hp hc hpre h

theorem fromRawX {j : Nat} {st : MachineState} (h : At k K m 287 (IRawX m j) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo _ (fun _ _ h => Nat.le_of_lt h.inv.2.1) (hs.rawX hp hc m hpre) h)
    fun _ h => fromXDone hs hp hc hpre h

theorem fromResX {st : MachineState} (h : At k K m 273 (IResX m) st) : Eventually stepX (Done F K m) st :=
  Eventually.bind (hs.resX hp hc m hpre st h) fun _ h => h.elim (fromRawX hs hp hc hpre) (fromXDone hs hp hc hpre)

theorem fromSort {j : Nat} {st : MachineState} (h : At k K m 174 (ISort m j) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (Q := At k K m 273 (IResX m)) _ (fun _ _ h => h.inv.1)
    (fun i st h => if hi : i < nC m then Eventually.mono (hs.sort hp hc m hpre i st h hi) fun _ h => .inl h
      else Eventually.mono (hs.sortEnd hp hc m hpre st (by rwa [show i = nC m by have := h.inv.1; omega] at h))
        fun _ h => .inr h) h)
    fun _ h => fromResX hs hp hc hpre h

theorem fromLists {i : Nat} {st : MachineState} (h : At k K m 141 (ILists m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (nC m) (fun _ _ h => Nat.le_of_lt h.inv.2.1) (hs.lists hp hc m hpre) h)
    fun _ h => fromSort hs hp hc hpre h

theorem fromDa {i : Nat} {st : MachineState} (h : At k K m 81 (IDa m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (nC m) (fun _ _ h => Nat.le_of_lt h.inv.2.1) (hs.da hp hc m hpre) h)
    fun _ h => fromLists hs hp hc hpre h

theorem fromLen {i : Nat} {st : MachineState} (h : At k K m 56 (ILen m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 81 (IDa m 0) st ∨ (nC m = 0 ∧ At k K m 174 (ISort m 0) st))
    (nC m) (fun _ _ h => h.inv.1)
    (fun i st h => Eventually.mono (hs.len hp hc m hpre i st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromDa hs hp hc hpre) fun h => fromSort hs hp hc hpre h.2

end Comp

/-- **The contract from the steps.** -/
theorem spec (hp : Placed code k) (hc : Calls F Kc D) (hs : Steps F k K Kc D) :
    Spec (Host.addrOf k) (Pre K Kc F) (Post K F) := by
  intro m hpre
  exact Eventually.bind (hs.entry hp hc m hpre) fun _ h => fromLen hs hp hc hpre h

end

end

end X86.Pilot.NodeAggCuts
