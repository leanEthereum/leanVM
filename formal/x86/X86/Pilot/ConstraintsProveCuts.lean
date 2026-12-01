module

public import X86.Pilot.ConstraintsProveDefs
public import X86.Pilot.FieldMul
public import X86.Pilot.F128Inv
public import X86.Pilot.PolyEvalFrame
public import X86.Auto.PEDefs
public import X86.Auto.FInvDefs
public import X86.Pilot.Sample
public import X86.Pilot.RoundPolyDefs
public import X86.Pilot.AddScalarsDefs
public import X86.Pilot.SpecExtend2Defs
public import X86.Pilot.FromElemF128Lc
public import X86.Pilot.UnpackDefs
public import X86.Pilot.ExpandModel
public import X86.Pilot.MessageModel
public import X86.Pilot.FoldStateTask
public import X86.Pilot.RustAlloc
public import X86.Pilot.RustAllocNN
public import X86.Pilot.DispatchInline
public import X86.Pilot.EqTabModel
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.F.Multilinear_eq_table_522dbc3e
public import X86.Code.F.From_elem_7ea7f35c
public import X86.Code.F.Constraints_unpack_f164af3b
public import X86.Code.F.Field_mul_34eb0621
public import X86.Code.F.Inv_26c87f07
public import X86.Code.F.Add_round_poly_7884dce4
public import X86.Code.F.Sample_373eccbb
public import X86.Code.F.Multilinear_poly_eval_b6010970
public import X86.Code.F.Multilinear_eq_sums_30834eaa
public import X86.Code.F.Add_scalars_7c6020c4
public import X86.Code.F.Spec_extend_a429291e
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7

/-!
# `constraints::prove`: the callees, what every cut keeps, the cuts

The function (`Constraints_prove`, 843 directives) is cut at its loops' heads and four joins (the walks of
`ConstraintsProveWalks{A..G}`); RSP is `G m` at every cut (the pushes at `SA m`, the frame aligned down to 32 bytes,
then 800 below), RBP `SA m + 40`, frame offsets from `G m`. The cuts:

- `C36 i` (36, `.L…_5`): `n`'s maximum at air `i + 1` (two airs or more);
- `C44` (44, `.L…_6`): `n` in R12, the tables' `__rust_alloc` next;
- `C54 i` (54, `.L…_8`): the tables' loop at air `i`;
- `C71` (71, `.L…_10`): the tables built (`eq_table`, `from_elem` for `chi` next);
- `C102 j s` (102, `.L…_30`): round `j` (variable `m = n - 1 - j`) from the model's state `s`;
- `C159 j s t` (159, `.L…_32`): the tables' messages at table `t`;
- `C366 j s t b` (366, `.L…_76`): table `t`'s message, its tasks' sums combined up to block `b`;
- `C406 j s t` (406, `.L…_79`): table `t`'s three sums combined;
- `C512 j s i` (512, `.L…_41`): `shrink_eq_high` at row `i`;
- `C520 j s` (520, `.L…_42`): the `eq` table shrunk (`round_polynomial`, `add_round_poly`, `sample`, `poly_eval`
  next);
- `C656 j s r t` (656, `.L…_51`): the binds at table `t`, the challenge `r`;
- `C766 s t` (766, `.L…_15`): the evaluations at table `t`;
- `C819 t` (819, `.L…_23`): the states freed up to table `t`, the result written.

Each holds `Body` (the frame, the caller's words, what is written), the tables (`TabAt`), the owned blocks (`Heap`),
the frame's words and the transcript's rest (`Cont`). The internal cuts of a table's message (`C366`, `C406`) are
drafts of what `TableOk`'s proof will need.
-/

namespace X86.Pilot.ConstraintsProveCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveCallees
open X86.Pilot.ConstraintsProveDefs
open X86.Pilot.StackOpenDefs (psOf PSOk PsBytes at')

@[expose] public section

/-! ## The callees -/

def raL : Label := X86.Code.F.Rustc_rust_alloc_f38707ec.sym
def eqtL : Label := X86.Code.F.Multilinear_eq_table_522dbc3e.sym
def feL : Label := X86.Code.F.From_elem_7ea7f35c.sym
def upL : Label := X86.Code.F.Constraints_unpack_f164af3b.sym
def mulL : Label := X86.Code.F.Field_mul_34eb0621.sym
def invL : Label := X86.Code.F.Inv_26c87f07.sym
def arpL : Label := X86.Code.F.Add_round_poly_7884dce4.sym
def smpL : Label := X86.Code.F.Sample_373eccbb.sym
def peL : Label := X86.Code.F.Multilinear_poly_eval_b6010970.sym
def eqsL : Label := X86.Code.F.Multilinear_eq_sums_30834eaa.sym
def asL : Label := X86.Code.F.Add_scalars_7c6020c4.sym
def seL : Label := X86.Code.F.Spec_extend_a429291e.sym

section
variable [XHostV] [AllocModel]

/-- **The callees' contracts**: the proved ones as their program theorems state them (`from_elem`'s with the
registry kept), `eq_table`'s with the pool's frames `D` and `eq_sums`' of `ConstraintsProveCallees` (`Kc` bytes of
stack), both from their preconditions with the single-thread ambient state (`Amb`: both reach `dispatch`),
`dispatch`'s single-thread contract for every task family (`DispatchSpecI`, `D` its frames' stack), the three pool
tasks (`expand`, `message_joined`, `fold_state`). -/
structure Calls (Kc D : Nat) : Prop where
  ra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)
  eqt : Spec (Labels.label eqtL)
    (fun m => X86.Pilot.EqTab.Pre D m ∧ Amb (X86.Pilot.EqTab.Z D (EqTableSerial.nOf m)) m) (X86.Pilot.EqTab.Post D)
  fe : Spec (Labels.label feL) FromElemF128.Pre FromElemF128.PostLv
  pm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk
  dsp : DispatchKit.DispatchSpecI D
  ex : Spec (Labels.label X86.Code.F.New_call_50580ca7.sym) ExpandModel.Pre ExpandModel.Post
  up : Spec (Labels.label upL) Unpack.Pre Unpack.Post
  fr : Spec (Labels.label "free") FreePre FreePost
  msg : Spec (Labels.label X86.Code.F.New_call_9c1f59df.sym) MessageModel.Pre MessageModel.Post
  mul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post
  inv : Spec (Labels.label invL) X86.Auto.FInv.Pre F128Inv.Post
  arp : Spec (Labels.label arpL) RoundPoly.Pre RoundPoly.Post
  smp : Spec (Labels.label smpL) Sample.Pre Sample.Post
  pe : Spec (Labels.label peL) X86.Auto.PE.Pre X86.Auto.PE.Post
  fs : Spec (Labels.label X86.Code.F.New_call_f5c4ae36.sym) FoldStateTask.PreR FoldStateTask.PostR
  eqs : Spec (Labels.label eqsL) (fun m => ConstraintsProveCallees.EqSums.Pre Kc m ∧ Amb (AllocModel.stack + Kc) m)
    (ConstraintsProveCallees.EqSums.Post Kc)
  ads : Spec (Labels.label asL) AddScalars.Pre AddScalars.Post
  se : Spec (Labels.label seL) SpecExtend2.Pre SpecExtend2.Post

/-! ## The frame -/

/-- The pushes' base (RBX at 0 up to RBP at 40, the return address at 48) and RSP in the body. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - 48#64
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - 800#64

/-- Frame address `o`. -/
def fa (m : MachineData) (o : Nat) : BitVec 64 := G m + BitVec.ofNat 64 o

/-- The caller's words: the six saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]

/-- The stream's block and the hints' block at `d`. -/
def SBk (d : DataMem) (p q : BitVec 64) : Prop := InRange (ptrAt d (at' p 232)) (16 * capAt d (at' p 232)) q
def MBk (d : DataMem) (p q : BitVec 64) : Prop := InRange (ptrAt d (at' p 256)) (24 * capAt d (at' p 256)) q

/-- The transcript's vectors' blocks (their capacities). -/
def PsCap (d : DataMem) (p q : BitVec 64) : Prop :=
  InRange (ptrAt d (at' p 232)) (16 * capAt d (at' p 232)) q ∨
    InRange (ptrAt d (at' p 256)) (24 * capAt d (at' p 256)) q

/-- **What every cut keeps**: RSP, RBP, the caller's words, DF; every byte outside `Wr` as at the entry; data memory
and the registry outside the prover state's old blocks kept; the prover state's vectors well formed, its bytes off the
stack below the saves and the slot, nothing held, at most four scalars pending, its blocks `OldFree`. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = G m
  rbp : reg st.data .rbp = SA m + 40#64
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (Wr K m)
  ko : KeptOut m.dmem st.data.dmem (PsBlocks m)
  lv : ∀ q, (m.dmem.get? q).isSome → ¬PsBlocks m q → live st.data.dmem q = live m.dmem q
  psOk : PSOk st.data.dmem (psP m)
  /-- The transcript's bytes miss the stack below the saves. -/
  psSt : ∀ q, PsBytes st.data.dmem (psP m) q → ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
  /-- They are data memory, outside the registry. -/
  psD : ∀ q, PsBytes st.data.dmem (psP m) q → (st.data.dmem.get? q).isSome ∧ ¬InRange base size q
  /-- They miss the slot. -/
  psO : ∀ q, PsBytes st.data.dmem (psP m) q → ¬InRange (outP m) 48 q
  /-- No challenge held: the tag's word zero. -/
  gw : word st.data.dmem (psP m) = 0
  /-- At most four scalars pending. -/
  n4 : (psOf st.data.dmem (psP m)).t.n ≤ 4
  /-- Its vectors' blocks were not data memory at the entry, or were its old blocks. -/
  pcO : ∀ q, PsCap st.data.dmem (psP m) q → OldFree m q
  /-- The stream's block misses the hints' bytes and block. -/
  sm : ∀ q, SBk st.data.dmem (psP m) q → ¬StackOpenHead.MkBytes st.data.dmem (psP m) q ∧ ¬MBk st.data.dmem (psP m) q
  /-- The hints' bytes miss the state's first 256. -/
  mkO : ∀ q, StackOpenHead.MkBytes st.data.dmem (psP m) q → ¬InRange (psP m) 256 q

/-- **The blocks the call owns at a cut** (`bs`): pairwise apart and apart from the writable ranges, not data memory
at the entry (or the prover state's old blocks), data memory now, live, apart from the transcript's bytes. -/
structure Heap (K : Nat) (m : MachineData) (d : DataMem) (bs : List (BitVec 64 × Nat)) : Prop where
  sep : Sep (bs ++ wrL K m)
  new : ∀ r ∈ bs, ∀ i < r.2, OldFree m (r.1 + BitVec.ofNat 64 i)
  map : ∀ r ∈ bs, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2
  live : ∀ r ∈ bs, r.2 ≠ 0 → live d r.1 = some r.2
  /-- The transcript's bytes miss them. -/
  ps : ∀ r ∈ bs, ∀ q, PsBytes d (psP m) q → ¬InRange r.1 r.2 q
  /-- So do its vectors' blocks. -/
  pc : ∀ r ∈ bs, ∀ q, PsCap d (psP m) q → ¬InRange r.1 r.2 q
  /-- The nonempty ones miss the registry, even when it is empty. -/
  rg : ∀ r ∈ bs, r.2 ≠ 0 → Apart r.1 r.2 base size

/-! ## Values in the frame -/

/-- An `E` value's words at `o` (low) and `o'` (high). -/
def eW (o o' : Nat) (x : V) : List (Nat × BitVec 64) := [(o, FieldPowers.lo x), (o', FieldPowers.hi x)]

/-- The words fixed once the tables are built: the count, `zeta`'s length, the tables' bytes and pointer, `zeta`,
`ps`, the airs' count, the slot. -/
def wsS (m : MachineData) (tp : BitVec 64) : List (Nat × BitVec 64) :=
  [(72, BitVec.ofNat 64 (nA m)), (168, BitVec.ofNat 64 (zN m)), (176, BitVec.ofNat 64 (72 * nA m)), (184, tp),
    (280, zP m), (312, psP m), (608, BitVec.ofNat 64 (nA m)), (616, outP m)]

/-- The words fixed in the rounds: the tables' end, `n - 1`. -/
def wsN (m : MachineData) (tp : BitVec 64) : List (Nat × BitVec 64) :=
  [(160, tp + BitVec.ofNat 64 (72 * nA m)), (624, BitVec.ofNat 64 (nOf m - 1))]

/-! ## A round's shapes (variable `mm`) -/

/-- `half / per`'s log, `per` (rows per vector), the vectors, `chunk`, the tasks, the blocks, the vectors per column
at the join (`rows.div_ceil(8)`). -/
def lvOf (mm : Nat) : Nat := if 3 ≤ mm then mm - 3 else mm
def perOf (mm : Nat) : Nat := if mm < 3 then 1 else 8
def vecsOf (mm : Nat) : Nat := 2 ^ lvOf mm
def chunkOf (mm : Nat) : Nat := if vecsOf mm < 1024 then vecsOf mm else 128
def tasksOf (mm : Nat) : Nat := vecsOf mm / chunkOf mm
def blocksOf (mm : Nat) : Nat := min (tasksOf mm) 128
def vpcOf (mm : Nat) : Nat := 2 * 2 ^ mm / 8 + (if mm < 2 then 1 else 0)

/-- The words fixed in round `mm`. -/
def wsR (m : MachineData) (mm : Nat) : List (Nat × BitVec 64) :=
  [(24, zP m + BitVec.ofNat 64 (16 * mm)), (64, BitVec.ofNat 64 (tasksOf mm)),
    (88, BitVec.ofNat 64 (48 * blocksOf mm)), (120, BitVec.ofNat 64 (perOf mm)), (192, BitVec.ofNat 64 mm),
    (272, BitVec.ofNat 64 (2 * 2 ^ mm)), (632, BitVec.ofNat 64 (vpcOf mm)), (664, BitVec.ofNat 64 (blocksOf mm)),
    (672, BitVec.ofNat 64 (chunkOf mm)), (680, BitVec.ofNat 64 (16 * mm))]

/-! ## The tables in memory -/

/-- Table `t`'s address in the tables' block at `tp`. -/
def tabA (tp : BitVec 64) (t : Nat) : BitVec 64 := at' tp (72 * t)

/-- **A joined state at `p`** (`len` vectors of eight `E` values): `w` columns of `rows` rows, by vectors of eight
rows above eight rows (`state[b·w + c]`, row `8 b + l` in lane `l`), else one row per vector in lane 0. -/
def StateAt (d : DataMem) (p : BitVec 64) (len w rows : Nat) (st : State) : Prop :=
  st.length = w ∧ (∀ c < w, (st.getD c []).length = rows) ∧
    if 8 < rows then len = rows / 8 * w ∧
      ∀ c < w, ∀ i < rows, word128 d (at' p (128 * (i / 8 * w + c) + 16 * (i % 8))) = stAt st c i
    else len = rows * w ∧ ∀ c < w, ∀ i < rows, word128 d (at' p (128 * (i * w + c))) = stAt st c i

/-- **Table `t` at `p`** (72 bytes), its air at `a` (read on the entry's memory `d0`): the state's `Vec` at 0 (`-1` at
0 when there is none), the air's address at 24, its columns' slice at 32 and 40, `tau` at 48, the weight at 56; a
state of `rows` rows, its length within its capacity, its block 32-byte aligned (`F128x8`'s). -/
structure TabAt (d0 d : DataMem) (p a : BitVec 64) (t : Tab) (rows : Nat) : Prop where
  air : t.air = airAt d0 a
  form : word d (at' p 24) = a
  cols : word d (at' p 32) = word d0 (at' a 64) ∧ word d (at' p 40) = word d0 (at' a 72)
  tau : word d (at' p 48) = word d0 (at' a 80)
  weight : word128 d (at' p 56) = t.weight
  state : match t.state with
    | none => word d p = BitVec.allOnes 64
    | some st => word d p ≠ BitVec.allOnes 64 ∧ lenAt d p ≤ capAt d p ∧ (ptrAt d p).toNat % 32 = 0 ∧
      StateAt d (ptrAt d p) (lenAt d p) t.air.form.width rows st

/-- The blocks of the joined states among tables `lo ≤ i < hi`. -/
def stBlksIn (d : DataMem) (tp : BitVec 64) (lo hi : Nat) : List (BitVec 64 × Nat) :=
  (List.range' lo (hi - lo)).filterMap fun i => if word d (tabA tp i) = BitVec.allOnes 64 then none else
    some (blkR d (tabA tp i) 128)

/-- The blocks of the joined states among the first `n` tables. -/
def stBlks (d : DataMem) (tp : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := stBlksIn d tp 0 n

/-- A placeholder table. -/
def tab0 : Tab := ⟨⟨0, [], ⟨0, [], []⟩⟩, 0, none⟩

/-- **The tables `ts` at `tp`**: table `i` at `tabA tp i` with air `i`, a state iff `tau > kj i`, of `rows i`
rows. -/
structure TabsAt (m : MachineData) (d : DataMem) (tp : BitVec 64) (ts : List Tab) (kj rows : Nat → Nat) : Prop where
  len : ts.length = nA m
  tab : ∀ i < nA m, TabAt m.dmem d (tabA tp i) (airA m i) (ts.getD i tab0) (rows i)
  joined : ∀ i < nA m, ((ts.getD i tab0).state.isSome ↔ kj i < (ts.getD i tab0).air.tau)

/-- The owned blocks in the rounds: the tables, the `eq` table, `chi`, the joined states. -/
def blks (m : MachineData) (d : DataMem) (tp : BitVec 64) : List (BitVec 64 × Nat) :=
  [(tp, 72 * nA m), blkR d (fa m 472) 16, blkR d (fa m 584) 16] ++ stBlks d tp (nA m)

/-! ## The transcript's rest -/

/-- The run of `rest` from `σ` ends, and each end is one of `whole`'s from `s0`. -/
def Cont {α : Type} (whole : Mv α) (s0 : PS) (rest : Mv α) (σ : PS) : Prop :=
  (∃ a s', Runs rest σ a s') ∧ ∀ a s', Runs rest σ a s' → Runs whole s0 a s'

/-- After the rounds: the evaluations, the result. -/
def fin (s : RS) : Mv (List V × List V) := (evalsM s.chi s.tabs).bind fun ev => pure (s.chi, ev)

/-- From a round head with `k` rounds left. -/
def restR (zeta : List V) (k : Nat) (s : RS) : Mv (List V × List V) := (roundsM zeta k s).bind fin

/-- From the evaluations of tables `ts`, `acc` sent. -/
def restE (chi : List V) (ts : List Tab) (acc : List V) : Mv (List V × List V) :=
  (evalsM chi ts).bind fun ev => pure (chi, acc ++ ev)

/-- The transcript's state at the entry and at `d`. -/
def s0 (m : MachineData) : PS := psOf m.dmem (psP m)
def psAt (m : MachineData) (d : DataMem) : PS := psOf d (psP m)

/-! ## The cuts -/

/-- The words the entry stored: `ps`, `zeta`'s length and pointer, the slot. -/
def ws0 (m : MachineData) : List (Nat × BitVec 64) :=
  [(168, BitVec.ofNat 64 (zN m)), (280, zP m), (312, psP m), (616, outP m)]

/-- The largest `tau` among airs `< i`. -/
def tauMax (m : MachineData) (i : Nat) : Nat := maxTau ((airsOf m).take i)

/-- **`n`'s maximum** (36) at air `i + 1 < nA`: the count left in RAX, the next `tau`'s address in RCX, the maximum so
far in R12. -/
structure C36 (k K : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  bd : Body K m st
  lt : i + 1 < nA m
  rax : reg st.data .rax = BitVec.ofNat 64 (nA m - 1 - i)
  rcx : reg st.data .rcx = at' (airP m) (88 * (i + 1) + 80)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tauMax m (i + 1))
  r14 : reg st.data .r14 = airP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nA m)
  ws : WordsAt st.data.dmem (G m) (ws0 m)
  hp : Heap K m st.data.dmem []
  ps : psAt m st.data.dmem = s0 m

/-- **`n` found** (44): `n` in R12, the airs in R14 and R15. -/
structure C44 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  bd : Body K m st
  pos : 0 < nA m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r14 : reg st.data .r14 = airP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nA m)
  ws : WordsAt st.data.dmem (G m) (ws0 m)
  hp : Heap K m st.data.dmem []
  ps : psAt m st.data.dmem = s0 m

/-- **The tables' loop** (54) at air `i`: the tables' block in R13 (from `__rust_alloc`), tables `< i` written. -/
structure C54 (k K : Nat) (m : MachineData) (tp : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  bd : Body K m st
  lt : i < nA m
  rax : reg st.data .rax = BitVec.ofNat 64 (72 * i)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * nA m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = tp
  r14 : reg st.data .r14 = airA m i
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nA m)
  ws : WordsAt st.data.dmem (G m) (ws0 m)
  tabs : ∀ t < i, TabAt m.dmem st.data.dmem (tabA tp t) (airA m t) (Tab.new ((airsOf m).getD t tab0.air)) 0
  hp : Heap K m st.data.dmem [(tp, 72 * nA m)]
  ps : psAt m st.data.dmem = s0 m

/-- **The tables built** (71): the count in RAX, `n` in RBX, the tables in R13 (a dangling 8 without airs), the airs'
count in R15. -/
structure C71 (k K : Nat) (m : MachineData) (tp : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 71)
  bd : Body K m st
  rax : reg st.data .rax = BitVec.ofNat 64 (nA m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = tp
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nA m)
  ws : WordsAt st.data.dmem (G m) (ws0 m)
  tabs : TabsAt m st.data.dmem tp ((airsOf m).map Tab.new) (fun _ => nOf m) fun _ => 0
  hp : Heap K m st.data.dmem [(tp, 72 * nA m)]
  ps : psAt m st.data.dmem = s0 m

/-- **What the rounds and the evaluations keep**: the words, the tables of `ts` (table `i` a state iff
`tau > kj i`, of `rows i` rows), the owned blocks, the `eq` table (at 472) and `chi` (at 584). -/
structure InRounds (K : Nat) (m : MachineData) (tp : BitVec 64) (d : DataMem) (ts : List Tab) (kj rows : Nat → Nat)
    (eqr chi : List V) : Prop where
  ws : WordsAt d (G m) (wsS m tp)
  tabs : TabsAt m d tp ts kj rows
  hp : Heap K m d (blks m d tp)
  eqV : VecAt d (fa m 472) 16 ∧ vecV d (fa m 472) = eqr
  chiV : VecAt d (fa m 584) 16 ∧ vecV d (fa m 584) = chi
  /-- `chi` has `n` entries. -/
  chiL : chi.length = nOf m

/-- **Round `j`'s head** (102), `kk = n - j` rounds left (variable `kk - 1`), the model's state `s`: `kk` in R15, the
claim in RAX and R11, the tables in R13 and RBX, `u` at 40 and 32; the joined tables' states of `2^kk` rows. -/
structure C102 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 102)
  bd : Body K m st
  lt : j < nOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nOf m - j)
  rax : reg st.data .rax = FieldPowers.lo s.claim
  r11 : reg st.data .r11 = FieldPowers.hi s.claim
  r13 : reg st.data .r13 = tp
  rbx : reg st.data .rbx = tp + BitVec.ofNat 64 (72 * nA m)
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ eW 40 32 s.u)
  rd : InRounds K m tp st.data.dmem s.tabs (fun _ => nOf m - j) (fun _ => 2 ^ (nOf m - j)) s.eqr s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- The variable round `j` binds. -/
def mOf (m : MachineData) (j : Nat) : Nat := nOf m - 1 - j

/-- The messages' fold over the first `t` tables of round `j`. -/
def accOf (m : MachineData) (j : Nat) (s : RS) (t : Nat) : (V × V) × List Tab × V :=
  (s.tabs.take t).foldl (msgStep s.eqr (mOf m j) ((zetaOf m).getD (mOf m j) 0)) ((0, 0), [], s.u)

/-- The tables during round `j`'s messages at table `t`: the first `t` messaged, the rest as at the round's head. -/
def tabsAt (m : MachineData) (j : Nat) (s : RS) (t : Nat) : List Tab := (accOf m j s t).2.1 ++ s.tabs.drop t

/-- **Round `j`'s messages at table `t`** (159): the cursor in R13, the end in RBX, the variable in R15, the vectors in
R8, the claim's high limb in R11; `p` at 16, 736 (the endpoint) and 296, 304 (the quadratic coefficient), `u` at 40
and 32, the claim at 96 and 128; the round's words. The tables messaged have joined: every table with `tau > m` has a
state of `2^(m+1)` rows. -/
structure C159 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 159)
  bd : Body K m st
  lt : j < nOf m
  le : t ≤ nA m
  r13 : reg st.data .r13 = tabA tp t
  rbx : reg st.data .rbx = tp + BitVec.ofNat 64 (72 * nA m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (vecsOf (mOf m j))
  r11 : reg st.data .r11 = FieldPowers.hi s.claim
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s t).1.1 ++
    eW 296 304 (accOf m j s t).1.2 ++ eW 40 32 (accOf m j s t).2.2 ++ eW 96 128 s.claim)
  rd : InRounds K m tp st.data.dmem (tabsAt m j s t) (fun i => if i < t then mOf m j else nOf m - j)
    (fun _ => 2 ^ (nOf m - j)) s.eqr s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- Table `t`'s message's three sums (`messageJ` on its state at round `j`). -/
def sumsOf (m : MachineData) (j : Nat) (s : RS) (t : Nat) : V × V × V :=
  let tb := s.tabs.getD t tab0
  let mm := mOf m j
  let zm := (zetaOf m).getD mm 0
  let first := tb.state.isNone
  let atOne := decide (zm = 0)
  messageJ tb.air.form (tb.state.getD (expand tb.air.form tb.air.cols (2 * 2 ^ mm))) s.eqr (2 ^ mm)
    (first || !atOne, first || atOne)

/-- The table `t` joined (its state written): the tables as after its message. -/
def tabsMsg (m : MachineData) (j : Nat) (s : RS) (t : Nat) : List Tab :=
  (accOf m j s (t + 1)).2.1 ++ s.tabs.drop (t + 1)

/-- The XOR of the triples of `E` values of blocks `< b` at `buf` (48 bytes each). -/
def trips (d : DataMem) (buf : BitVec 64) (b : Nat) : V × V × V :=
  (List.range b).foldl (fun a i => (a.1 ^^^ word128 d (at' buf (48 * i)), a.2.1 ^^^ word128 d (at' buf (48 * i + 16)),
    a.2.2 ^^^ word128 d (at' buf (48 * i + 32)))) (0, 0, 0)

/-- The words table `t`'s accumulation reads: the next table's address, the vectors, `zeta_m`, the form's constant,
`zeta_m`'s limbs or'ed (zero iff `zeta_m = 0`). -/
def wsM (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (t : Nat) : List (Nat × BitVec 64) :=
  [(656, tabA tp (t + 1)), (288, BitVec.ofNat 64 (vecsOf (mOf m j))),
    (144, FieldPowers.lo ((zetaOf m).getD (mOf m j) 0)), (136, FieldPowers.hi ((zetaOf m).getD (mOf m j) 0)),
    (112, FieldPowers.lo (s.tabs.getD t tab0).air.form.constant),
    (104, FieldPowers.hi (s.tabs.getD t tab0).air.form.constant),
    (648, FieldPowers.lo ((zetaOf m).getD (mOf m j) 0) ||| FieldPowers.hi ((zetaOf m).getD (mOf m j) 0))]

/-- **Table `t`'s tasks' sums, combined up to block `b`** (366, a draft): the buffer at `buf` (its `blocksOf m`
triples, which XOR to `sumsOf`), also in RDI, the cursor in RCX, its end in RAX, the six partial sums in R14, RBX,
R15, R13, RSI, RDX, frame 368 in R8; the table at R12, joined. -/
structure C366 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (t : Nat) (buf : BitVec 64)
    (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 366)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  bl : b < blocksOf (mOf m j)
  joins : mOf m j < (s.tabs.getD t tab0).air.tau
  rcx : reg st.data .rcx = at' buf (48 * b)
  rax : reg st.data .rax = at' buf (48 * blocksOf (mOf m j))
  rdi : reg st.data .rdi = buf
  r8 : reg st.data .r8 = fa m 368
  r12 : reg st.data .r12 = tabA tp t
  acc : [reg st.data .r14, reg st.data .rbx, reg st.data .r15, reg st.data .r13, reg st.data .rsi,
    reg st.data .rdx] = [FieldPowers.lo (trips st.data.dmem buf b).1, FieldPowers.hi (trips st.data.dmem buf b).1,
      FieldPowers.lo (trips st.data.dmem buf b).2.1, FieldPowers.hi (trips st.data.dmem buf b).2.1,
      FieldPowers.lo (trips st.data.dmem buf b).2.2, FieldPowers.hi (trips st.data.dmem buf b).2.2]
  sums : trips st.data.dmem buf (blocksOf (mOf m j)) = sumsOf m j s t
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s t).1.1 ++
    eW 296 304 (accOf m j s t).1.2 ++ eW 40 32 (accOf m j s t).2.2 ++ eW 96 128 s.claim)
  rd : InRounds K m tp st.data.dmem (tabsMsg m j s t)
    (fun i => if i ≤ t then mOf m j else nOf m - j) (fun _ => 2 ^ (nOf m - j)) s.eqr s.chi
  bufH : Heap K m st.data.dmem ((buf, 48 * blocksOf (mOf m j)) :: blks m st.data.dmem tp)
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)
  wm : WordsAt st.data.dmem (G m) (wsM m tp j s t)
  /-- Frame 80 holds the table's word 0 before its message: `-1` iff it had no state. -/
  first : word st.data.dmem (fa m 80) = BitVec.allOnes 64 ↔ (s.tabs.getD t tab0).state = none

/-- **Table `t`'s sums combined** (406, a draft): the three sums in R14, RBX, R15, R13, RSI, RDX; the buffer (to free
when its word at 56 is nonzero) in RDI; the table at R12, joined. -/
structure C406 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 406)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  joins : mOf m j < (s.tabs.getD t tab0).air.tau
  r12 : reg st.data .r12 = tabA tp t
  acc : [reg st.data .r14, reg st.data .rbx, reg st.data .r15, reg st.data .r13, reg st.data .rsi,
    reg st.data .rdx] = [FieldPowers.lo (sumsOf m j s t).1, FieldPowers.hi (sumsOf m j s t).1,
      FieldPowers.lo (sumsOf m j s t).2.1, FieldPowers.hi (sumsOf m j s t).2.1,
      FieldPowers.lo (sumsOf m j s t).2.2, FieldPowers.hi (sumsOf m j s t).2.2]
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s t).1.1 ++
    eW 296 304 (accOf m j s t).1.2 ++ eW 40 32 (accOf m j s t).2.2 ++ eW 96 128 s.claim)
  buf : word st.data.dmem (fa m 56) ≠ 0 → Heap K m st.data.dmem
    ((reg st.data .rdi, 48 * blocksOf (mOf m j)) :: blks m st.data.dmem tp)
  rd : InRounds K m tp st.data.dmem (tabsMsg m j s t)
    (fun i => if i ≤ t then mOf m j else nOf m - j) (fun _ => 2 ^ (nOf m - j)) s.eqr s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)
  wm : WordsAt st.data.dmem (G m) (wsM m tp j s t)
  first : word st.data.dmem (fa m 80) = BitVec.allOnes 64 ↔ (s.tabs.getD t tab0).state = none

/-- What the end of a round's messages keeps: the words, the tables messaged. -/
def EndMsgs (K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (d : DataMem) (eqr : List V) : Prop :=
  WordsAt d (G m) (wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s (nA m)).1.1 ++
    eW 296 304 (accOf m j s (nA m)).1.2 ++ eW 40 32 (accOf m j s (nA m)).2.2 ++ eW 96 128 s.claim) ∧
  InRounds K m tp d (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j)) eqr s.chi

/-- **`shrink_eq_high` at row `i`** (512): the halves' cursors in RSI and RDI (8 past the rows), the offset `16 i` in
R8, `16 half` in RDX, the length in RCX, `half` in RAX, the claim's high limb in R11, the variable in R15; rows `< i`
summed in place. -/
structure C512 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 512)
  bd : Body K m st
  lt : j < nOf m
  il : i < s.eqr.length / 2
  rsi : reg st.data .rsi = at' (ptrAt st.data.dmem (fa m 472)) 8
  rdi : reg st.data .rdi = at' (ptrAt st.data.dmem (fa m 472)) (16 * (s.eqr.length / 2) + 8)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (16 * i)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (16 * (s.eqr.length / 2))
  rcx : reg st.data .rcx = BitVec.ofNat 64 s.eqr.length
  rax : reg st.data .rax = BitVec.ofNat 64 (s.eqr.length / 2)
  r11 : reg st.data .r11 = FieldPowers.hi s.claim
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  em : EndMsgs K m tp j s st.data.dmem ((shrink s.eqr).take i ++ s.eqr.drop i)
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- **The `eq` table shrunk** (520): its first half summed, its length (still `2^m`) in RCX, `half` in RAX, the claim's
high limb in R11, the variable in R15. -/
structure C520 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 520)
  bd : Body K m st
  lt : j < nOf m
  rcx : reg st.data .rcx = BitVec.ofNat 64 s.eqr.length
  rax : reg st.data .rax = BitVec.ofNat 64 (s.eqr.length / 2)
  r11 : reg st.data .r11 = FieldPowers.hi s.claim
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  em : EndMsgs K m tp j s st.data.dmem (shrink s.eqr ++ s.eqr.drop (s.eqr.length / 2))
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- Round `j`'s end from the round's state `s` and its challenge `r`: the messages' result and the next state. -/
def nextOf (m : MachineData) (j : Nat) (s : RS) (r : V) : RS :=
  let mm := mOf m j
  let zm := (zetaOf m).getD mm 0
  let p := msgs s.eqr mm zm s.tabs s.u
  let h := roundPoly p.1.1 p.1.2 zm s.claim p.2.2
  ⟨p.2.1.map (bindStep mm zm r), shrink s.eqr, s.chi.set mm r, PolyEval.polyEval StackOpenModel.gS h r, mulE p.2.2 r⟩

/-- **The binds at table `t`** (656), round `j`'s challenge `r`: the cursor in R13, `72 (nA - t)` in RBX, the
variable in R15, `r`'s high limb in RCX, its low in RDX and at 16, `1 + zeta_m + r` at 64 and 24, `splat(r)` at 736;
tables `< t` bound, the rest messaged; the next round's claim and `u` written; the rest from the next round. -/
structure C656 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 656)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  sl : s.tabs.length = nA m
  r13 : reg st.data .r13 = tabA tp t
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * (nA m - t))
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  rcx : reg st.data .rcx = FieldPowers.hi r
  rdx : reg st.data .rdx = FieldPowers.lo r
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (16, FieldPowers.lo r)] ++
    eW 64 24 (oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r) ++ eW 736 744 r ++ eW 752 760 r ++
    eW 96 128 (nextOf m j s r).claim ++ eW 40 32 (nextOf m j s r).u)
  rd : InRounds K m tp st.data.dmem ((nextOf m j s r).tabs.take t ++ (tabsAt m j s (nA m)).drop t)
    (fun _ => mOf m j) (fun i => if i < t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) (nextOf m j s r).eqr
    (nextOf m j s r).chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j - 1) (nextOf m j s r)) (psAt m st.data.dmem)

/-- **The evaluations at table `t`** (766), the rounds' end state `s`: the offset `72 t` in R15, the tables in R13,
`chi` in RBX and R14; the evaluations so far at 200 (`acc`); the rest from table `t`. -/
structure C766 (k K : Nat) (m : MachineData) (tp : BitVec 64) (s : RS) (t : Nat) (acc : List V)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 766)
  bd : Body K m st
  tl : t < nA m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (72 * t)
  r13 : reg st.data .r13 = tp
  rbx : reg st.data .rbx = ptrAt st.data.dmem (fa m 584)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (nOf m)
  rd : InRounds K m tp st.data.dmem s.tabs (fun _ => 0) (fun _ => 1) s.eqr s.chi
  ev : VecAt st.data.dmem (fa m 200) 16 ∧ vecV st.data.dmem (fa m 200) = acc
  evH : Heap K m st.data.dmem (blkR st.data.dmem (fa m 200) 16 :: blks m st.data.dmem tp)
  cont : Cont (whole m) (s0 m) (restE s.chi (s.tabs.drop t) acc) (psAt m st.data.dmem)

/-- **The states freed up to table `t`** (819): the offset `72 t` in R14, `72 nA` in RBX, the tables in R13, the airs'
count in R15; the result at the slot, the run done; the owned blocks the tables, the result's two vectors' and the
states' from table `t`. -/
structure C819 (k K : Nat) (m : MachineData) (tp : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 819)
  bd : Body K m st
  tl : t < nA m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (72 * t)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * nA m)
  r13 : reg st.data .r13 = tp
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nA m)
  out : ∃ chi evals, Runs (whole m) (s0 m) (chi, evals) (psAt m st.data.dmem) ∧
    OutAt m st.data.dmem (outP m) chi evals
  hp : Heap K m st.data.dmem ((tp, 72 * nA m) :: blkR st.data.dmem (outP m) 16 ::
    blkR st.data.dmem (at' (outP m) 24) 16 :: stBlksIn st.data.dmem tp t (nA m))

/-- The contract's goal. -/
def Done (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K m st.data

end

end

end X86.Pilot.ConstraintsProveCuts
