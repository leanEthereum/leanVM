module

public import X86.Pilot.NC10Model

/-!
# `New_call_10`'s stage body: its cuts

The stage (directives 86 to 463) computes its `sl` rows into `staged` (the rows loop, head 116, a turn being one
inlined `row` or the padding) and then copies them to the columns (the column loop, head 414, its rows loop at 440).
`At116`, `At404` (rows done), `At414`, `At440` are the cuts; `RowOk` is one turn of the rows loop, the hypothesis
`stageOk` takes. Frame offsets as in `NC10Model` (`n(%rsp)` is offset `n + 8`).
-/

namespace X86.Pilot.NC10StageModel

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model

@[expose] public section

/-- Stage `j`'s rows. -/
def sl (m : MachineData) (t j : Nat) : Nat := min 64 (lenOf m t - 64 * j)

/-- The chunks' end. -/
def chE (m : MachineData) (t : Nat) : BitVec 64 := chP m t + BitVec.ofNat 64 (16 * nch m t)

/-- What the stage needs of `BP`: a nonzero width, no more columns than the width, a task's columns apart, its
chunks apart from the width, their end below `2 ^ 64` (a slice's end pointer). -/
structure BPc (m : MachineData) : Prop where
  wPos : 0 < widthOf m
  nchW : ∀ t, InT m t → nch m t ≤ widthOf m
  colA : ∀ t, InT m t → ∀ k < nch m t, ∀ k' < nch m t, k ≠ k' →
    Apart (colP m t k) (8 * colN m t k) (colP m t k') (8 * colN m t k')
  chW : ∀ t, InT m t → Apart (chP m t) (16 * nch m t) (widthP m) 8
  chLt : ∀ t, InT m t → (chP m t).toNat + 16 * nch m t < 2 ^ 64

/-- The rows loop's words: the row count, `64 j`, `j`, the width, the first row. -/
def wsR (m : MachineData) (t j : Nat) : List (Nat × BitVec 64) :=
  [(56, BitVec.ofNat 64 (sl m t j)), (64, BitVec.ofNat 64 (64 * j)), (96, BitVec.ofNat 64 j),
    (224, BitVec.ofNat 64 (widthOf m)), (248, BitVec.ofNat 64 (4096 * t + 64 * j))]

/-- At row `i`: four times the row. -/
def wsI (t j i : Nat) : List (Nat × BitVec 64) := [(104, BitVec.ofNat 64 (4 * (4096 * t + 64 * j + i)))]

/-- The column loop's words: the row count, `64 j`, `j + 1`. -/
def wsC (m : MachineData) (t j : Nat) : List (Nat × BitVec 64) :=
  [(56, BitVec.ofNat 64 (sl m t j)), (64, BitVec.ofNat 64 (64 * j)), (96, BitVec.ofNat 64 (j + 1))]

/-- `staged`'s rows before `i`: row `i'`'s column `k` is `cv` of row `4096 t + 64 j + i'`. -/
def Staged (cv : Cv) (m : MachineData) (t j : Nat) (p : BitVec 64) (i : Nat) (d : DataMem) : Prop :=
  ∀ i' < i, ∀ k < nch m t,
    word d (p + BitVec.ofNat 64 (8 * (widthOf m * i' + k))) = cv m (4096 * t + 64 * j + i') k

/-- Columns before `q`: the stage's rows written. -/
def ColsW (cv : Cv) (m : MachineData) (t j q : Nat) (d : DataMem) : Prop :=
  ∀ k < q, ∀ i < sl m t j, word d (colP m t k + BitVec.ofNat 64 (8 * (64 * j + i))) = cv m (4096 * t + 64 * j + i) k

/-- Column `q`'s rows of the stage before `i`. -/
def ColI (cv : Cv) (m : MachineData) (t j q i : Nat) (d : DataMem) : Prop :=
  ∀ i' < i, word d (colP m t q + BitVec.ofNat 64 (8 * (64 * j + i'))) = cv m (4096 * t + 64 * j + i') q

section
variable [AllocModel] [Host]

/-- What every cut of the stage keeps from `At86`. -/
structure Base (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (st : MachineState) : Prop where
  lo : sOf m ≤ t
  hi : t < eOf m
  jlt : j < nst m t
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = chE m t
  stg : Stg m st.data.dmem c p
  frame : SameOutside m.dmem st.data.dmem (XT m (t + 1))
  done : ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') st.data.dmem
  cur : DoneR cv m t (64 * j) st.data.dmem

/-- **The rows loop's head** (116), row `i` of stage `j`: R9 `i`, R12 the rows left, RCX `staged`'s words left, R13
row `i`'s values, RBX the width, RDX `&padding`; rows before `i` staged. -/
structure At116 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 116)
  base : Base cv m t j c p st
  ilt : i < sl m t j
  r9 : reg st.data .r9 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (64 * widthOf m - widthOf m * i)
  r13 : reg st.data .r13 = p + BitVec.ofNat 64 (8 * (widthOf m * i))
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rdx : reg st.data .rdx = cw m 64
  cf : CallFrame m (G m) (wsJ m t c p j ++ wsR m t j ++ wsI t j i) st.data
  stgd : Staged cv m t j p i st.data.dmem

/-- **The rows done** (404): every row of the stage staged. -/
structure At404 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 404)
  base : Base cv m t j c p st
  cf : CallFrame m (G m) (wsJ m t c p j ++ wsR m t j) st.data
  stgd : Staged cv m t j p (sl m t j) st.data.dmem

/-- **One row** (the hypothesis `stageOk` takes): from row `i`'s head, its values staged, to the next row's head or,
after the last, the rows' end. -/
def RowOk (k : Nat) (cv : Cv) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ t j c p i st, At116 k cv m t j c p i st →
    Eventually (step1 Host.exe) (fun st' => At116 k cv m t j c p (i + 1) st' ∨ At404 k cv m t j c p st') st

/-- **The column loop's head** (414), column `q`: RAX `64 j`, RCX its end, RSI column `q` of `staged`'s first row,
RDI `q`, R8 its chunk; the columns before `q` written. -/
structure At414 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (q : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 414)
  base : Base cv m t j c p st
  qlt : q < nch m t
  rax : reg st.data .rax = BitVec.ofNat 64 (64 * j)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (64 * j + sl m t j)
  rsi : reg st.data .rsi = p + BitVec.ofNat 64 (8 * q)
  rdi : reg st.data .rdi = BitVec.ofNat 64 q
  r8 : reg st.data .r8 = chP m t + BitVec.ofNat 64 (16 * q)
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  cf : CallFrame m (G m) (wsJ m t c p j ++ wsC m t j) st.data
  stgd : Staged cv m t j p (sl m t j) st.data.dmem
  cols : ColsW cv m t j q st.data.dmem

/-- **The column's rows loop** (440), row `i` of column `q`: RAX the rows, RBX row `i`'s value, RDX a row's bytes in
`staged`, R9 the width, R10 the column's stage, R11 `staged`'s words left, R14 `i`. -/
structure At440 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (q i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 440)
  base : Base cv m t j c p st
  qlt : q < nch m t
  ilt : i < sl m t j
  rax : reg st.data .rax = BitVec.ofNat 64 (sl m t j)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (64 * j + sl m t j)
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (8 * (widthOf m * i + q))
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * widthOf m)
  rsi : reg st.data .rsi = p + BitVec.ofNat 64 (8 * q)
  rdi : reg st.data .rdi = BitVec.ofNat 64 q
  r8 : reg st.data .r8 = chP m t + BitVec.ofNat 64 (16 * q)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (widthOf m)
  r10 : reg st.data .r10 = colP m t q + BitVec.ofNat 64 (512 * j)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (64 * widthOf m - widthOf m * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  cf : CallFrame m (G m) (wsJ m t c p j ++ wsC m t j) st.data
  stgd : Staged cv m t j p (sl m t j) st.data.dmem
  cols : ColsW cv m t j q st.data.dmem
  coli : ColI cv m t j q i st.data.dmem

end

end

end X86.Pilot.NC10StageModel
