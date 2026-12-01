module

public import X86.Pilot.ADDefs
public import X86.Pilot.ADRound
public import X86.Pilot.FsAbsorb
public import X86.Pilot.FirstNonceSpec
public import X86.Pilot.Permute
public import X86.Pilot.Memcpy
public import X86.Pilot.GrowNNReserve
public import X86.Pilot.FromElemF128Defs
public import X86.Pilot.FieldAxpy
public import X86.Pilot.FromIter4Defs
public import X86.Pilot.RustAlloc
public import X86.Pilot.DispatchInline
public import X86.Pilot.DotRowsTask
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Code.F.Absorb_b294ecf2
public import X86.Code.F.Reserve_7affa5a9
public import X86.Code.F.From_elem_7ea7f35c
public import X86.Code.F.From_iter_d085f9ef

/-!
# `aggregate_deferred_claims`: the interface (cuts, steps, composition)

The function (`Deferred_aggregate_deferred_claims`, 594 directives) is cut at its loops' heads, each holding the
model's state reached so far (`ADModel`), the frame's words, the vectors' headers and blocks (`Heap`) and what every
cut keeps (`Body`). RSP is `G m` (1000 below the entry's) at every cut; frame offsets are from `G m`.

- `C1 i` (77, `.L…_5`): the transcript loop at child `i`, the cells of the count and children `< i` observed;
- `C2` (158, `.L…_14`): the cells observed (`f1`);
- `C3 n i P` (274, `.L…_18`): after the grind (nonce `n`) and `powers` (block `P`), the low weights of claims `< i`
  (`i < nc`: the loop is entered only with a claim and left from its foot);
- `C4 n j` (326, `.L…_28`): the low rounds' loop at round `j < 10`;
- `C5 n i` (472, `.L…_47`): after the rows (`eq_table_serial`, `from_iter`, `dot_rows`), the weights of claims `< i`;
- `C6 n j` (514, `.L…_53`): the high rounds' loop at round `j < vars - 10`;
- `C7 n` (527, `.L…_55`): the rounds done.

The steps (`EntryOk` to `ExitOk`) each run from one cut to the next ones; `spec_of_steps` composes them, by `Sym.loop`
over each loop's remaining count, into the contract. The callees' contracts are `Calls` (three of them, `ADCallees`, not
yet proved).
-/

namespace X86.Pilot.ADCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADModel
open X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.SampleVecModel
open X86.Code.F.Deferred_aggregate_deferred_claims_4926358f (code)

@[expose] public section

/-! ## The model's partial states -/

/-- Child `i`'s cells, padded. -/
def childC (I : In) (i : Nat) : List V :=
  pad ([I.pi i 0, I.pi i 1] ++ I.pt (2 * i) ++ [I.val (2 * i)] ++ I.pt (2 * i + 1) ++ [I.val (2 * i + 1)])

/-- The count's cells and children `< i`'s. -/
def cellsTo (I : In) (i : Nat) : List V := pad [I.cnt] ++ (List.range i).flatMap (childC I)

theorem cells_eq (I : In) : cells I = cellsTo I I.npi := rfl

/-- The seeded state. -/
def f0 (I : In) : Fs := fsNew I.h fun _ => 0

section
variable (g : V)

/-- The low weights of claims `< i`. -/
def lowWTo (I : In) (lam : V) (i : Nat) : List V :=
  (List.range I.sums.length).map fun j =>
    if j / blk < i then
      0 ^^^ mulF128 g (FieldPowers.powF g lam (j / blk)) ((eqT g ((I.pt (j / blk)).take 10)).getD (j % blk) 0)
    else 0

theorem lowW_eq (I : In) (lam : V) : lowW g I lam = lowWTo g I lam I.nc := rfl

/-- The weights of claims `< i`. -/
def wtsTo (I : In) (lw : List V) (i : Nat) : List V :=
  (List.range i).foldl (fun w i => (List.range w.length).map fun r =>
    w.getD r 0 ^^^ mulF128 g (lw.getD i 0) ((eqT g ((I.pt i).drop 10)).getD r 0))
    (List.replicate (I.nW / blk) 0)

theorem weights_eq (I : In) (lw : List V) : weights g I lw = wtsTo g I lw I.nc := rfl

/-- The grind's state and challenge at nonce `n`. -/
def gl (I : In) (n : Nat) : Fs × V := grindS (f1 I) n

/-- The low rounds after `j`. -/
def rlo (I : In) (n j : Nat) : List V × List V × Fs × List V × List V :=
  roundsM g j (gl I n).1 I.sums (lowW g I (gl I n).2)

/-- The rows before the high rounds. -/
def rows0 (I : In) (n : Nat) : List V := rowsV I (eqT g (rlo g I n 10).2.1)

/-- The high rounds after `j`. -/
def rhi (I : In) (n j : Nat) : List V × List V × Fs × List V × List V :=
  roundsM g j (rlo g I n 10).2.2.1 (rows0 g I n) (weights g I (rlo g I n 10).2.2.2.2)

theorem run_eq (I : In) (n : Nat) : run g I n =
    ⟨ofW (BitVec.ofNat 64 n) :: (rlo g I n 10).1 ++ (rhi g I n (Nat.log2 I.nW - 10)).1,
      (rlo g I n 10).2.1 ++ (rhi g I n (Nat.log2 I.nW - 10)).2.1,
      (rhi g I n (Nat.log2 I.nW - 10)).2.2.2.1.getD 0 0⟩ := rfl

end

/-! ## The callees -/

def hfsL : Label := "_RNvCsdMKr2rK1sPb_9keccak25615hash_from_state"
def kfL : Label := "_RNvCsdMKr2rK1sPb_9keccak2568keccak_f"
def gpL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"
def abL : Label := X86.Code.F.Absorb_b294ecf2.sym
def fnL : Label := "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes11first_nonce"
def rsL : Label := X86.Code.F.Reserve_7affa5a9.sym
def feL : Label := X86.Code.F.From_elem_7ea7f35c.sym
def pwL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field6powers"
def eqL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives11multilinear15eq_table_serial"
def axL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field4axpy"
def rdL : Label := "_RNvNtCs8qCRhfCNfKk_11aggregation8deferred5round"
def fiL : Label := X86.Code.F.From_iter_d085f9ef.sym
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def hpL : Label := "_RNvMNtCs8qCRhfCNfKk_11aggregation5hintsNtB2_5Hints4push"

section
variable [XHostV] [AllocModel]

/-- `from_elem`'s Post with every registry entry at a byte of data memory kept but the new block's (`NC35Body.FeLv`,
proved in the program by `fromElemF128Lv`). -/
def FeLv (m m' : MachineData) : Prop :=
  FromElemF128.Post m m' ∧
    ∀ q, (FromElemF128.nOf m ≠ 0 → q ≠ FromElemF128.ptrO m m') → (m.dmem.get? q).isSome →
    live m'.dmem q = live m.dmem q

/-- **The callees' contracts**: the proved ones as their program theorems state them (`from_elem` as `FeLv`),
`dispatch`'s single-thread contract for every task family (`DispatchSpecI`, `D` its frames' stack), the dot
product's task, `ADCallees`' `EqT` (48 bytes of
stack), `round` (`ADRound`, `DRd`'s contract) and `HPush` (`Kc` bytes each). -/
structure Calls (Kc D : Nat) : Prop where
  hfs : Spec (Labels.label hfsL) HashFromState.Pre HashFromState.Post
  kf : Spec (Labels.label kfL) Permute.Pre Permute.Post
  mc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
  gp : Spec (Labels.label gpL) GPow.Pre GPow.Post
  ab : Spec (Labels.label abL) FsAbsorb.Pre FsAbsorb.Post
  fn : Spec (Labels.label fnL) FirstNonce.Pre FirstNonce.Post
  rs : Spec (Labels.label rsL) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
  fe : Spec (Labels.label feL) FromElemF128.Pre FeLv
  pw : Spec (Labels.label pwL) FieldPowers.Pre FieldPowers.Post
  eq : Spec (Labels.label eqL) (EqT.Pre 48) (EqT.Post 48)
  ax : Spec (Labels.label axL) FieldAxpy.Pre FieldAxpy.Post
  rd : Spec (Labels.label rdL) (ADRound.Pre Kc) (ADRound.Post Kc)
  fi : Spec (Labels.label fiL) FromIter4.Pre FromIter4.Post
  ra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)
  dsp : DispatchKit.DispatchSpecI D
  task : Spec (Labels.label X86.Code.F.New_call_69122d05.sym) DotRowsTask.Pre DotRowsTask.Post
  hp : ∀ hs, Spec (Labels.label hpL) (HPush.Pre Kc hs) (HPush.Post Kc hs)
  mal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)
  fr : Spec (Labels.label "free") FreePre FreePost

/-! ## What every cut keeps -/

/-- The saves' base and the frame's. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - 48#64
def G (m : MachineData) : BitVec 64 := rspOf m - 1000#64

/-- The caller's words: the six saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]

/-- Frame address `o`. -/
def fa (m : MachineData) (o : Nat) : BitVec 64 := G m + BitVec.ofNat 64 o

/-- **What every cut keeps**: RSP, the caller's words, the stack arguments, DF; every byte outside the writable
ranges and bytes not data memory as at the entry; data memory and the registry outside `sums`' block kept. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = G m
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  args : word st.data.dmem (rspOf m + 8#64) = word m.dmem (rspOf m + 8#64) ∧ word st.data.dmem (rspOf m + 16#64) = sv m
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)
  ko : KeptOut m.dmem st.data.dmem (InRange (sBlk m).1 (sBlk m).2)
  lv : ∀ q, (m.dmem.get? q).isSome → ¬InRange (sBlk m).1 (sBlk m).2 q → live st.data.dmem q = live m.dmem q

/-- **The vectors at a cut**: the headers `hs` vectors of elements; their blocks and the extra blocks `ex` pairwise
apart and apart from the stack, the registry, the slot, `sums`' header and the stack arguments; each block `sums`'
entry block or bytes not data memory at the entry; each extra block live. -/
structure Heap (K : Nat) (m : MachineData) (d : DataMem) (hs : List (BitVec 64)) (ex : List (BitVec 64 × Nat)) :
    Prop where
  vec : ∀ v ∈ hs, VecAt d v 16
  sep : Sep (hs.map (blkR d · 16) ++ ex ++
    [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)])
  new : ∀ r ∈ hs.map (blkR d · 16) ++ ex, NewBlk m.dmem (sBlk m).1 (sBlk m).2 r
  exLive : ∀ r ∈ ex, r.2 ≠ 0 → live d r.1 = some r.2

/-- `sums`' header and block as at the entry. -/
def SumsAt (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, InRange (sv m) 24 q ∨ InRange (sBlk m).1 (sBlk m).2 q → d.get? q = m.dmem.get? q

/-- The transcript's state in the frame, its held challenge's word zero. -/
def FsAt (m : MachineData) (d : DataMem) (f : Fs) : Prop := fsOf d (fa m 488) = f ∧ word d (fa m 488) = 0

/-- The words every cut after the transcript keeps: the table's length, the claims, the slot, the table. -/
def wsT (m : MachineData) : List (Nat × BitVec 64) := [(32, reg m .rdx), (40, clP m), (152, outOf m), (168, tbP m)]

/-- `wsT` without the table's length (its slot holds the low `eq` table's pointer after the rows). -/
def wsU (m : MachineData) : List (Nat × BitVec 64) := [(40, clP m), (152, outOf m), (168, tbP m)]

/-! ## The cuts -/

/-- **The transcript loop** (77) at child `i`. -/
structure C1 (k K : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 77)
  bd : Body K m st
  lt : i < npi m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = fa m 488
  ws : WordsAt st.data.dmem (G m) ((16, piP m) :: (24, BitVec.ofNat 64 (npi m)) :: wsT m)
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) (cellsTo (inOf m) i))
  hp : Heap K m st.data.dmem [sv m] []
  sm : SumsAt m st.data.dmem

/-- **The cells observed** (158). -/
structure C2 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 158)
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) (wsT m)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  hp : Heap K m st.data.dmem [sv m] []
  sm : SumsAt m st.data.dmem

/-- The vectors after the grind: the messages (232), the challenges (56), the low weights (104). -/
def hs3 (m : MachineData) : List (BitVec 64) := [sv m, fa m 232, fa m 56, fa m 104]

/-- **The low weights' loop** (274) at claim `i`, nonce `n`, `powers`' block `P` (pointer, capacity). -/
structure C3 (k K : Nat) (m : MachineData) (n i : Nat) (P : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 274)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : i < nc m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (1024 * i)
  r15 : st.data.regs.get64 .r15 = P.1 + BitVec.ofNat 64 (16 * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * (nc m - i))
  ws : WordsAt st.data.dmem (G m) ((0, BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * i)) ::
    (8, ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)) :: (16, BitVec.ofNat 64 (1024 * nc m)) ::
    (24, BitVec.ofNat 64 (40 * nc m)) :: (48, P.1) :: (160, BitVec.ofNat 64 (vars m)) ::
    (176, BitVec.ofNat 64 P.2) :: wsT m)
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  pw : nc m ≤ P.2 ∧ ∀ t < nc m,
    word128 st.data.dmem (P.1 + BitVec.ofNat 64 (16 * t)) = FieldPowers.powF gS (gl (inOf m) n).2 t
  hp : Heap K m st.data.dmem (hs3 m) [(P.1, 16 * P.2)]
  pnw : NoWrap P.1 (16 * P.2)
  pmap : Mapped st.data.dmem P.1 (16 * P.2)
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lw : vecV st.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 i
  sm : SumsAt m st.data.dmem

/-- **The low rounds' loop** (326) at round `j`. -/
structure C4 (k K : Nat) (m : MachineData) (n j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 326)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : j < 10
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (10 - j)
  rbx : st.data.regs.get64 .rbx = fa m 488
  r14 : st.data.regs.get64 .r14 = fa m 232
  r12 : st.data.regs.get64 .r12 = fa m 56
  r13 : st.data.regs.get64 .r13 = fa m 104
  rbp : st.data.regs.get64 .rbp = sv m
  ws : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m)
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n j).2.2.1
  hp : Heap K m st.data.dmem (hs3 m) []
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n j).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n j).2.1
  us : vecV st.data.dmem (sv m) = (rlo gS (inOf m) n j).2.2.2.1
  lw : vecV st.data.dmem (fa m 104) = (rlo gS (inOf m) n j).2.2.2.2

/-- The vectors after the rows: also the rows (128), the low challenges' `eq` table (208), the weights (80). -/
def hs5 (m : MachineData) : List (BitVec 64) := hs3 m ++ [fa m 128, fa m 208, fa m 80]

/-- What the cuts after the low rounds keep of them and the rows. -/
structure Lo (m : MachineData) (n : Nat) (d : DataMem) : Prop where
  us : vecV d (sv m) = (rlo gS (inOf m) n 10).2.2.2.1
  lw : vecV d (fa m 104) = (rlo gS (inOf m) n 10).2.2.2.2
  le : vecV d (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1

/-- **The weights' loop** (472) at claim `i`. -/
structure C5 (k K : Nat) (m : MachineData) (n i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 472)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : i < nc m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * i)
  r12 : st.data.regs.get64 .r12 = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (8 + 16 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * nc m)
  ws : WordsAt st.data.dmem (G m) ((0, ptrAt st.data.dmem (fa m 80)) ::
    (8, BitVec.ofNat 64 (lenAt st.data.dmem (fa m 80))) :: (16, ptrAt st.data.dmem (fa m 104)) ::
    (24, BitVec.ofNat 64 (lenAt st.data.dmem (fa m 128))) :: (32, ptrAt st.data.dmem (fa m 208)) ::
    (160, BitVec.ofNat 64 (vars m)) :: wsU m)
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n 10).2.2.1
  hp : Heap K m st.data.dmem (hs5 m) []
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1
  lo : Lo m n st.data.dmem
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  wt : vecV st.data.dmem (fa m 80) = wtsTo gS (inOf m) (rlo gS (inOf m) n 10).2.2.2.2 i

/-- The words the cuts after the weights keep: the low weights' and the `eq` table's pointers, the slot. -/
def ws6 (m : MachineData) (d : DataMem) : List (Nat × BitVec 64) :=
  [(16, ptrAt d (fa m 104)), (32, ptrAt d (fa m 208)), (152, outOf m)]

/-- **The high rounds' loop** (514) at round `j`. -/
structure C6 (k K : Nat) (m : MachineData) (n j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 514)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : 10 + j < vars m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (vars m - 10 - j)
  rbx : st.data.regs.get64 .rbx = fa m 488
  r14 : st.data.regs.get64 .r14 = fa m 232
  r15 : st.data.regs.get64 .r15 = fa m 56
  r12 : st.data.regs.get64 .r12 = fa m 128
  r13 : st.data.regs.get64 .r13 = fa m 80
  ws : WordsAt st.data.dmem (G m) (ws6 m st.data.dmem)
  fs : FsAt m st.data.dmem (rhi gS (inOf m) n j).2.2.1
  hp : Heap K m st.data.dmem (hs5 m) []
  ms : vecV st.data.dmem (fa m 232) =
    ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1 ++ (rhi gS (inOf m) n j).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1 ++ (rhi gS (inOf m) n j).2.1
  lo : Lo m n st.data.dmem
  rw : vecV st.data.dmem (fa m 128) = (rhi gS (inOf m) n j).2.2.2.1
  wt : vecV st.data.dmem (fa m 80) = (rhi gS (inOf m) n j).2.2.2.2

/-- **The rounds done** (527): RCX the rows' length, RBP `sums`' header. -/
structure C7 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 527)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (lenAt st.data.dmem (fa m 128))
  rbp : st.data.regs.get64 .rbp = sv m
  ws : WordsAt st.data.dmem (G m) (ws6 m st.data.dmem)
  hp : Heap K m st.data.dmem (hs5 m) []
  ms : vecV st.data.dmem (fa m 232) = (run gS (inOf m) n).msgs
  cs : vecV st.data.dmem (fa m 56) = (run gS (inOf m) n).chs
  lo : Lo m n st.data.dmem
  rw : vecV st.data.dmem (fa m 128) = (rhi gS (inOf m) n (vars m - 10)).2.2.2.1
  wt : vecV st.data.dmem (fa m 80) = (rhi gS (inOf m) n (vars m - 10)).2.2.2.2

/-- The contract's goal. -/
def Done (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K m st.data

/-! ## The steps -/

variable (k K Kc D : Nat)

/-- **The entry** (0 to 77 or 158): `from_label` (`hash_from_state`, `keccak_f`, `memcpy`), the count (`g_pow`,
`absorb`) and its padding (three `absorb`s). -/
def EntryOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m →
  Eventually stepX (fun st => C1 k K m 0 st ∨ C2 k K m st) ⟨m, Host.addrOf k⟩

/-- **A child** (77 to 77 or 158): its public input, its two claims' points and values, its padding (`absorb`s). -/
def ChildOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ i st, C1 k K m i st →
  Eventually stepX (fun st' => C1 k K m (i + 1) st' ∨ C2 k K m st') st

/-- **The grind and `powers`** (158 to 274 or 326): the state copied (`memcpy`), the nonce absorbed (`absorb`), the
search (`first_nonce`), the nonce absorbed and permuted (`absorb`, `keccak_f`), the challenge sampled, the messages
(`reserve`), the low weights (`from_elem`), `powers`. -/
def GrindOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ st, C2 k K m st →
  Eventually stepX (fun st' => ∃ n, (∃ P, C3 k K m n 0 P st') ∨ (nc m = 0 ∧ C4 k K m n 0 st')) st

/-- **A low weight** (274 to 274 or 326): `eq_table_serial` of the point's low coordinates, `axpy` into the claim's
block, `free`; past the last, `powers`' block freed. -/
def LowOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ n i P st, C3 k K m n i P st →
  Eventually stepX (fun st' => C3 k K m n (i + 1) P st' ∨ C4 k K m n 0 st') st

/-- **A low round** (326 to 326, or past the tenth: the rows (`from_elem`, `eq_table_serial`, `from_iter`, `free`,
`__rust_alloc`, `dispatch`, the copy, `free`) and the weights' vector (`from_elem`), to 472 or 514). -/
def LowRoundOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ n j st, C4 k K m n j st →
  Eventually stepX (fun st' => C4 k K m n (j + 1) st' ∨ (j = 9 ∧ (C5 k K m n 0 st' ∨ (nc m = 0 ∧ C6 k K m n 0 st'))))
    st

/-- **A weight** (472 to 472 or 514): `eq_table_serial` of the point's high coordinates, `axpy`, `free`. -/
def WeightOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ n i st, C5 k K m n i st →
  Eventually stepX (fun st' => C5 k K m n (i + 1) st' ∨ (i + 1 = nc m ∧ C6 k K m n 0 st')) st

/-- **A high round** (514 to 514 or 527). -/
def HighRoundOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ n j st, C6 k K m n j st →
  Eventually stepX (fun st' => C6 k K m n (j + 1) st' ∨ (10 + j + 1 = vars m ∧ C7 k K m n st')) st

/-- **The exit** (527 to the return): the value, the two pushes (`Hints::push`, `malloc`), the result, the frees. -/
def ExitOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ n st, C7 k K m n st →
  Eventually stepX (Done K m) st

/-! ## The composition -/

variable {k K Kc D}

theorem childLoop (hc1 : ChildOk k K Kc D) (hp : Placed code k) (hc : Calls Kc D) {m : MachineData}
    (hpre : Pre K Kc m) {i : Nat} {st : MachineState} (h : C1 k K m i st) : Eventually stepX (C2 k K m) st :=
  Sym.loop (Q := C2 k K m) (fun r st => ∃ i, r = npi m - i ∧ C1 k K m i st)
    (fun _ st ⟨i, hr, hi⟩ => Eventually.mono (hc1 hp hc m hpre i st hi) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hi.lt; have := h'.lt; omega, i + 1, rfl, h'⟩) .inl)
    ⟨i, rfl, h⟩

theorem lowLoop (hl : LowOk k K Kc D) (hp : Placed code k) (hc : Calls Kc D) {m : MachineData} (hpre : Pre K Kc m)
    {n i : Nat} {P : BitVec 64 × Nat} {st : MachineState} (h : C3 k K m n i P st) :
    Eventually stepX (C4 k K m n 0) st :=
  Sym.loop (Q := C4 k K m n 0) (fun r st => ∃ i, r = nc m - i ∧ C3 k K m n i P st)
    (fun _ st ⟨i, hr, hi⟩ => Eventually.mono (hl hp hc m hpre n i P st hi) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hi.lt; have := h'.lt; omega, i + 1, rfl, h'⟩) .inl)
    ⟨i, rfl, h⟩

theorem weightLoop (hw : WeightOk k K Kc D) (hp : Placed code k) (hc : Calls Kc D) {m : MachineData}
    (hpre : Pre K Kc m) {n i : Nat} {st : MachineState} (h : C5 k K m n i st) :
    Eventually stepX (C6 k K m n 0) st :=
  Sym.loop (Q := C6 k K m n 0) (fun r st => ∃ i, r = nc m - i ∧ C5 k K m n i st)
    (fun _ st ⟨i, hr, hi⟩ => Eventually.mono (hw hp hc m hpre n i st hi) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hi.lt; have := h'.lt; omega, i + 1, rfl, h'⟩) fun h' => .inl h'.2)
    ⟨i, rfl, h⟩

theorem highLoop (hh : HighRoundOk k K Kc D) (hp : Placed code k) (hc : Calls Kc D) {m : MachineData}
    (hpre : Pre K Kc m) {n j : Nat} {st : MachineState} (h : C6 k K m n j st) :
    Eventually stepX (C7 k K m n) st :=
  Sym.loop (Q := C7 k K m n) (fun r st => ∃ j, r = vars m - j ∧ C6 k K m n j st)
    (fun _ st ⟨j, hr, hj⟩ => Eventually.mono (hh hp hc m hpre n j st hj) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hj.lt; have := h'.lt; omega, j + 1, rfl, h'⟩) fun h' => .inl h'.2)
    ⟨j, rfl, h⟩

/-- From the low rounds' head to the high rounds' head. -/
theorem lowRoundLoop (hr : LowRoundOk k K Kc D) (hw : WeightOk k K Kc D) (hp : Placed code k) (hc : Calls Kc D)
    {m : MachineData} (hpre : Pre K Kc m) {n j : Nat} {st : MachineState} (h : C4 k K m n j st) :
    Eventually stepX (C6 k K m n 0) st :=
  Eventually.bind (Sym.loop (Q := fun st => C5 k K m n 0 st ∨ C6 k K m n 0 st)
    (fun r st => ∃ j, r = 10 - j ∧ C4 k K m n j st)
    (fun _ st ⟨j, hr', hj⟩ => Eventually.mono (hr hp hc m hpre n j st hj) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hj.lt; have := h'.lt; omega, j + 1, rfl, h'⟩)
        fun h' => .inl (h'.2.elim .inl fun h'' => .inr h''.2))
    ⟨j, rfl, h⟩) fun st' h' => h'.elim (weightLoop hw hp hc hpre) fun h'' => .done _ h''

/-- **The contract from the steps.** -/
theorem spec_of_steps (hp : Placed code k) (hc : Calls Kc D) (he : EntryOk k K Kc D) (hch : ChildOk k K Kc D)
    (hg : GrindOk k K Kc D) (hl : LowOk k K Kc D) (hr : LowRoundOk k K Kc D) (hw : WeightOk k K Kc D)
    (hh : HighRoundOk k K Kc D) (hx : ExitOk k K Kc D) : Spec (Host.addrOf k) (Pre K Kc) (Post K) := by
  intro m hpre
  refine Eventually.bind (he hp hc m hpre) fun st1 h1 => ?_
  have h2 : Eventually stepX (C2 k K m) st1 := h1.elim (childLoop hch hp hc hpre) fun h => .done _ h
  refine Eventually.bind h2 fun st2 h2 => Eventually.bind (hg hp hc m hpre st2 h2) fun st3 ⟨n, h3⟩ => ?_
  have h4 : Eventually stepX (C4 k K m n 0) st3 := h3.elim (fun ⟨_, h⟩ => lowLoop hl hp hc hpre h) fun h => .done _ h.2
  exact Eventually.bind h4 fun st4 h4 => Eventually.bind (lowRoundLoop hr hw hp hc hpre h4) fun st6 h6 =>
    Eventually.bind (highLoop hh hp hc hpre h6) fun st7 h7 => hx hp hc m hpre n st7 h7


/-- **The steps left**, together. -/
structure Steps (k K Kc D : Nat) : Prop where
  entry : EntryOk k K Kc D
  child : ChildOk k K Kc D
  grind : GrindOk k K Kc D
  low : LowOk k K Kc D
  lowRound : LowRoundOk k K Kc D
  weight : WeightOk k K Kc D
  highRound : HighRoundOk k K Kc D
  exit : ExitOk k K Kc D

/-- **The contract** from the steps and the callees' contracts. -/
theorem spec (hp : Placed code k) (hc : Calls Kc D) (hs : Steps k K Kc D) :
    Spec (Host.addrOf k) (Pre K Kc) (Post K) :=
  spec_of_steps hp hc hs.entry hs.child hs.grind hs.low hs.lowRound hs.weight hs.highRound hs.exit

end

end

end X86.Pilot.ADCuts
