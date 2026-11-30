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
- `CRawX j`, `CRawS j` (287, 362): the raw signers' claims `< j`;
- `CChild i` (564): after both `Region::plan`s, children `< i`'s carried claims, statements and sums;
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

/-- **The callees' contracts**: the unproved ones over the models `F` (`Kc` bytes of stack each), the proved ones as
their program theorems state them, `dispatch`'s for every task family, libc's allocator. -/
structure Calls (F : Fns) (Kc D : Nat) : Prop where
  plan : Spec (Labels.label X86.Code.F.Plan.sym) (PlanH.Pre F Kc) (PlanH.Post F Kc)
  bsums : Spec (Labels.label X86.Code.F.Deferred_bytecode_sums.sym) (BSumsH.Pre Kc) (BSumsH.Post F Kc)
  fsums : Spec (Labels.label X86.Code.F.From_sums.sym) (FromSumsH.Pre Kc) (FromSumsH.Post F Kc)
  cells : Spec (Labels.label X86.Code.F.Cells.sym) (CellsH.Pre Kc) (CellsH.Post F Kc)
  sd : Spec (Labels.label X86.Code.F.Statement_statement_digest.sym) (SdH.Pre Kc) (SdH.Post F Kc)
  da : Spec (Labels.label X86.Code.F.Da_digest.sym) (DaH.Pre Kc) (DaH.Post F Kc)
  push : ∀ hs, Spec (Labels.label X86.Code.F.Push.sym) (HPush.Pre Kc hs) (HPush.Post Kc hs)
  pushCount : ∀ hs, Spec (Labels.label X86.Code.F.Push_count.sym) (PushCountH.Pre Kc hs) (PushCountH.Post F Kc hs)
  extend : ∀ hs os, Spec (Labels.label X86.Code.F.Extend.sym) (ExtendH.Pre Kc hs os) (ExtendH.Post Kc hs os)
  task : Spec (Labels.label X86.Code.F.New_call.sym) (TaskH.Pre Kc) (TaskH.Post F Kc)
  batch : Spec (Labels.label X86.Code.F.Deferred_aggregate_deferred_claims.sym) (BatchH.Pre F Kc) (BatchH.Post F Kc)
  prove : Spec (Labels.label X86.Code.F.Prove_2.sym) (ProveH.Pre F Kc) (ProveH.Post F Kc)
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
  sew : Spec (Labels.label X86.Code.F.Spec_extend_with.sym) SpecExtendWith.Pre SpecExtendWith.Post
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
and bytes not data memory as at the entry; data memory outside the raw blocks kept. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = G m
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  arg : word st.data.dmem (rspOf m + 8#64) = word m.dmem (rspOf m + 8#64)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)
  ko : KeptOut m.dmem st.data.dmem (InAny (rawBlks m))

/-- A cut at directive `p`: the pc, `Body`, the cut's facts `I`. -/
structure At (k K : Nat) (m : MachineData) (p : Nat) (I : DataMem → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  bd : Body K m st
  inv : I st.data.dmem

/-! ## The model's partial states -/

variable (F : Fns)

/-- The children. -/
def nC (m : MachineData) : Nat := (inOf m).children.length

/-- The two regions, as `run` computes them (from the success in `Pre`). -/
def rgX (m : MachineData) : Region := (F.plan (inOf m).xmss ((inOf m).children.map (·.xmss))).getD ⟨[], [], [], []⟩
def rgS (m : MachineData) : Region :=
  (F.plan (inOf m).sphincs ((inOf m).children.map (·.sphincs))).getD ⟨[], [], [], []⟩

/-- The pool's results. -/
def wits (m : MachineData) : List (List V × List Strm) :=
  (List.range (nC m + (rgX F m).rawOrder.length + (rgS F m).rawOrder.length)).map fun i => (F.wit i).getD ([], [])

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

/-- The carried claims. -/
def carried (m : MachineData) : List Defer :=
  (inOf m).children.map fun c => (c.point, F.value c.point (F.sums c.point))

/-! ## The cuts' facts -/

/-- Children `< i`'s points of `vars` coordinates. -/
def ILen (m : MachineData) (i : Nat) (_ : DataMem) : Prop :=
  i ≤ nC m ∧ ∀ j < i, (childOf m j).point.length = vars (inOf m)

/-- All points checked, children `< i` without a root. -/
def IDa (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ILen m (nC m) d ∧ i ≤ nC m ∧ ∀ j < i, (childOf m j).da = none

/-- Children `< i`'s claim lists in the vector at 384. -/
def ILists (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  ILen m (nC m) d ∧ i < nC m ∧ ∀ j < i,
    claimsV d (ptrAt d (fa m 384) + BitVec.ofNat 64 (48 * j)) = (childOf m j).xmss ∧
    claimsV d (ptrAt d (fa m 384) + BitVec.ofNat 64 (48 * j + 24)) = (childOf m j).sphincs

/-- Children `< j`'s lists sorted. -/
def ISort (m : MachineData) (j : Nat) (_ : DataMem) : Prop :=
  j ≤ nC m ∧ ∀ i < j, sorted (childOf m i).xmss && sorted (childOf m i).sphincs

/-- The raw signers' claims `< j` collected (leanXMSS, then leanSPHINCS). -/
def IRawX (m : MachineData) (j : Nat) (d : DataMem) : Prop := ISort m (nC m) d ∧ j < (inOf m).xmss.length
def IRawS (m : MachineData) (j : Nat) (d : DataMem) : Prop := ISort m (nC m) d ∧ j < (inOf m).sphincs.length

/-- After the plans: the claims vector at 192 holds children `< i`'s placeholder and carried claims. -/
def IChild (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  i < nC m ∧ lenAt d (fa m 192) = 2 * i ∧ ∀ j < i, ∀ c, (carried F m)[j]? = some c →
    vecV d (ptrAt d (fa m 192) + BitVec.ofNat 64 (80 * j + 40)) = c.1 ∧
    word128 d (ptrAt d (fa m 192) + BitVec.ofNat 64 (80 * j + 64)) = c.2

/-- After `dispatch`: witnesses `< i` checked. -/
def IScan (m : MachineData) (i : Nat) (_ : DataMem) : Prop :=
  i ≤ nC m + (rgX F m).rawOrder.length + (rgS F m).rawOrder.length ∧ ∀ j < i, (F.wit j).isSome

/-- The hints at 128. -/
def IHs (m : MachineData) (hs : List Strm) (d : DataMem) : Prop := HintsAt d (fa m 128) hs

def IReg (m : MachineData) (r : Nat) (d : DataMem) : Prop := r < 2 ∧ IHs m (hsReg F m r) d
def IDup (m : MachineData) (r : Nat) (d : DataMem) : Prop := r < 2 ∧ IHs m (hsDup F m r) d
/-- The raw signatures' pushes of regions `< r`: `hsHead` when `r = 2`. -/
def IRaw (m : MachineData) (r : Nat) (d : DataMem) : Prop :=
  r < 2 ∧ ∃ hs, IHs m hs d ∧ (r = 0 → hs = hsDup F m 2)

/-- Children `< i`'s pushes. -/
def IWit (m : MachineData) (i : Nat) (d : DataMem) : Prop :=
  i < nC m ∧ IHs m ((childHints F { inOf m with children := (inOf m).children.take i } (rgX F m) (rgS F m)
    (carried F m) (((wits F m).take i).map (·.2)) (hsHead F m))) d

/-- All the children's pushes. -/
def IDefer (m : MachineData) (d : DataMem) : Prop :=
  IHs m (childHints F (inOf m) (rgX F m) (rgS F m) (carried F m) (((wits F m).take (nC m)).map (·.2))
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
child, `dispatch` and the scan. -/
def Mid (m : MachineData) (st : MachineState) : Prop :=
  At k K m 564 (IChild F m 0) st ∨ (nC m = 0 ∧ At k K m 764 (IScan F m 0) st)

/-- **A child's lists sorted** (174 to 174, or past the last: the raw claims' vectors, to 287, 362 or `Mid`). -/
def SortOk : Prop := Step F k K Kc D fun m => ∀ j st, At k K m 174 (ISort m j) st →
  Eventually stepX (fun st' => At k K m 174 (ISort m (j + 1)) st' ∨ At k K m 287 (IRawX m 0) st' ∨
    At k K m 362 (IRawS m 0) st' ∨ Mid F k K m st') st

/-- **A raw leanXMSS claim** (287). -/
def RawXOk : Prop := Step F k K Kc D fun m => ∀ j st, At k K m 287 (IRawX m j) st →
  Eventually stepX (fun st' => At k K m 287 (IRawX m (j + 1)) st' ∨ At k K m 362 (IRawS m 0) st' ∨
    Mid F k K m st') st

/-- **A raw leanSPHINCS claim** (362; past the last: both `Region::plan`s, the checks, the vectors). -/
def RawSOk : Prop := Step F k K Kc D fun m => ∀ j st, At k K m 362 (IRawS m j) st →
  Eventually stepX (fun st' => At k K m 362 (IRawS m (j + 1)) st' ∨ Mid F k K m st') st

/-- **A child's carried claim** (564): `bytecode_sums`, `clone`, `from_sums`, `statement_digest`, the pushes
(`grow_one`), the sums (`spec_extend_with`, `reserve`, `memcpy`, `free`); past the last: `dispatch`. -/
def ChildOk : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 564 (IChild F m i) st →
  Eventually stepX (fun st' => At k K m 564 (IChild F m (i + 1)) st' ∨ At k K m 764 (IScan F m 0) st') st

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
  rawX : RawXOk F k K Kc D
  rawS : RawSOk F k K Kc D
  child : ChildOk F k K Kc D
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

theorem fromChild {i : Nat} {st : MachineState} (h : At k K m 564 (IChild F m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (nC m) (fun _ _ h => Nat.le_of_lt h.inv.1) (hs.child hp hc m hpre) h)
    fun _ h => fromScan hs hp hc hpre h

theorem fromMid {st : MachineState} (h : Mid F k K m st) : Eventually stepX (Done F K m) st :=
  h.elim (fromChild hs hp hc hpre) fun h => fromScan hs hp hc hpre h.2

theorem fromRawS {j : Nat} {st : MachineState} (h : At k K m 362 (IRawS m j) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo _ (fun _ _ h => Nat.le_of_lt h.inv.2) (hs.rawS hp hc m hpre) h)
    fun _ h => fromMid hs hp hc hpre h

theorem fromRawX {j : Nat} {st : MachineState} (h : At k K m 287 (IRawX m j) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 362 (IRawS m 0) st ∨ Mid F k K m st) _
    (fun _ _ h => Nat.le_of_lt h.inv.2)
    (fun i st h => Eventually.mono (hs.rawX hp hc m hpre i st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromRawS hs hp hc hpre) (fromMid hs hp hc hpre)

theorem fromSort {j : Nat} {st : MachineState} (h : At k K m 174 (ISort m j) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 287 (IRawX m 0) st ∨ At k K m 362 (IRawS m 0) st ∨
    Mid F k K m st) _ (fun _ _ h => h.inv.1)
    (fun i st h => Eventually.mono (hs.sort hp hc m hpre i st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromRawX hs hp hc hpre) fun h => h.elim (fromRawS hs hp hc hpre) (fromMid hs hp hc hpre)

theorem fromLists {i : Nat} {st : MachineState} (h : At k K m 141 (ILists m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (nC m) (fun _ _ h => Nat.le_of_lt h.inv.2.1) (hs.lists hp hc m hpre) h)
    fun _ h => fromSort hs hp hc hpre h

theorem fromDa {i : Nat} {st : MachineState} (h : At k K m 81 (IDa m i) st) :
    Eventually stepX (Done F K m) st :=
  Eventually.bind (loopTo (nC m) (fun _ _ h => h.inv.2.1) (hs.da hp hc m hpre) h)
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
