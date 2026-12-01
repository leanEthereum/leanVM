module

public import X86.Pilot.ConstraintsProveCallees
public import X86.Pilot.StackOpenDefs
public import X86.Pilot.AccReduce
public import X86.Pilot.EqTabModel
public import X86.Pilot.ConstraintsProveLen
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7

/-!
# `constraints::prove` (`Constraints_prove`): the arguments in memory, the contract

The entry (System V, LTO's argument order): the result's slot in RDI (`Claims`, 48 bytes: `chi` at 0, `evals` at 24,
each a `Vec` capacity, pointer, length), `airs` in RSI and RDX, `zeta` in RCX and R8, `ps` in R9. Layouts (bytes):

- `Air` (88): `form` at 0, `cols` (`&[&[F64]]`: pointer at 64, length at 72), `tau` at 80. A column header is 16 bytes
  (pointer, length).
- `Form` (64): `lin` (`Vec<(usize, F128)>`: pointer at 8, length at 16), `groups` (`Vec<(usize, Lin)>`: pointer at 32,
  length at 40), `constant` at 48. A term is 24 bytes (column at 0, weight at 8); a group 32 (column at 0, its
  `Lin`'s pointer at 16, length at 24).
- `ProverState`: `StackOpenDefs.psOf`.

The contract: the transcript after the call is a run (`Runs`) of `proveM airs zeta` from the one before, whose result
is the claims written to the slot; the call allocates and frees its tables, `eq` table and states, and leaves the
claims' vectors in blocks that were not data memory, or were the prover state's old blocks.
-/

namespace X86.Pilot.ConstraintsProveDefs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel
open X86.Pilot.StackOpenDefs (psOf PsBytes PSOk at')
open X86.Pilot.ConstraintsProveCallees

@[expose] public section

/-! ## Rust values in memory -/

/-- The `Lin` whose terms are at `p`, `n` of them. -/
def linAt (d : DataMem) (p : BitVec 64) (n : Nat) : Lin :=
  (List.range n).map fun t => ((word d (at' p (24 * t))).toNat, word128 d (at' p (24 * t + 8)))

/-- **The `Form` at `f`.** -/
def formAt (d : DataMem) (f : BitVec 64) : Form where
  constant := word128 d (at' f 48)
  lin := linAt d (word d (at' f 8)) (word d (at' f 16)).toNat
  groups := (List.range (word d (at' f 40)).toNat).map fun g =>
    let e := at' (word d (at' f 32)) (32 * g)
    ((word d e).toNat, linAt d (word d (at' e 16)) (word d (at' e 24)).toNat)

/-- **The `Air` at `a`.** -/
def airAt (d : DataMem) (a : BitVec 64) : Air where
  tau := (word d (at' a 80)).toNat
  cols := colsV d (word d (at' a 64)) (word d (at' a 72)).toNat
  form := formAt d a

/-! ## The entry -/

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def airP (m : MachineData) : BitVec 64 := reg m .rsi
def nA (m : MachineData) : Nat := (reg m .rdx).toNat
def zP (m : MachineData) : BitVec 64 := reg m .rcx
def zN (m : MachineData) : Nat := (reg m .r8).toNat
def psP (m : MachineData) : BitVec 64 := reg m .r9

/-- Air `i`'s address. -/
def airA (m : MachineData) (i : Nat) : BitVec 64 := at' (airP m) (88 * i)

def airsOf (m : MachineData) : List Air := (List.range (nA m)).map fun i => airAt m.dmem (airA m i)
def zetaOf (m : MachineData) : List V := elV m.dmem (zP m) (zN m)
/-- `n`, the rounds. -/
def nOf (m : MachineData) : Nat := maxTau (airsOf m)

/-- **The program the call runs.** -/
def whole (m : MachineData) : Mv (List V × List V) := proveM (airsOf m) (zetaOf m)

/-! ## The objects `prove` reads -/

/-- A form's column indices. -/
def formCols (f : Form) : List Nat :=
  f.lin.map Prod.fst ++ f.groups.flatMap fun g => g.1 :: g.2.map Prod.fst

/-- The ranges air `i` reads (at the entry `d`): its terms, groups, groups' terms, column headers, columns. -/
def airR (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  let ng := (word d (at' a 40)).toNat
  let nc := (word d (at' a 72)).toNat
  (word d (at' a 8), 24 * (word d (at' a 16)).toNat) :: (word d (at' a 32), 32 * ng) ::
    (word d (at' a 64), 16 * nc) ::
    ((List.range ng).map fun g => let e := at' (word d (at' a 32)) (32 * g);
      (word d (at' e 16), 24 * (word d (at' e 24)).toNat)) ++
    (List.range nc).map fun c => (colP d (word d (at' a 64)) c, 8 * colN d (word d (at' a 64)) c)

section
variable [XHostV] [AllocModel]

/-- The blocks of the prover state's vectors at the entry, which pushes may reallocate. -/
def PsBlocks (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (at' (psP m) 232)) (16 * capAt m.dmem (at' (psP m) 232)) q ∨
    InRange (ptrAt m.dmem (at' (psP m) 256)) (24 * capAt m.dmem (at' (psP m) 256)) q

/-- A byte not data memory at the entry, or of the prover state's old blocks (which a push may free). -/
def OldFree (m : MachineData) (q : BitVec 64) : Prop := m.dmem.get? q = none ∨ PsBlocks m q

/-- The result `(chi, evals)` at the slot `o`: two vectors, live, in blocks not data memory at the entry or of the
prover state's old blocks (`OldFree`: a push may free one and a later allocation reuse it). -/
def OutAt (m : MachineData) (d : DataMem) (o : BitVec 64) (chi evals : List V) : Prop :=
  VecAt d o 16 ∧ vecV d o = chi ∧ VecAt d (at' o 24) 16 ∧ vecV d (at' o 24) = evals ∧
    ∀ v ∈ [o, at' o 24], (∀ i < blkAt d v 16, OldFree m (ptrAt d v + BitVec.ofNat 64 i)) ∧
      (blkAt d v 16 ≠ 0 → live d (ptrAt d v) = some (blkAt d v 16))

/-- The stack the body and its callees use: the pushes, the aligned frame (at most 832 bytes below the pushes),
`K - 880` bytes below it for the callees, and the window an allocator call may write. -/
def Stack (K : Nat) (m : MachineData) : BitVec 64 × Nat := (W K m, stack + K + 8)

/-- The read-only ranges: the airs, `zeta`, each air's, and the tables the callees read (`G_SPILL`s, the round
constants, `inv`'s two, `eq_table`'s reduction tables). -/
def roL (m : MachineData) : List (BitVec 64 × Nat) :=
  [(airP m, 88 * nA m), (zP m, 16 * zN m), (FieldMul.tableAddr, 16), (PolyEval.tableAddr, 16), (AccReduce.T, 16),
    ((Labels.label F128Inv.tL).toBitVec, 16), (F64Inv.T, 128), (KeccakF.tbl KeccakF.rcL, 192), (EqTab.T1, 16),
    (EqTab.T2, 16), (EqTab.T3, 16)] ++
    (List.range (nA m)).flatMap fun i => airR m.dmem (airA m i)

/-- The ranges the call may write in place: the slot, the stack, the prover state, the registry. -/
def wrL (K : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(outP m, 48), Stack K m, (psP m, 280), (base, size)]

/-- What the call may write: the slot, the stack, the prover state, the registry, bytes not data memory at the entry,
and the prover state's vectors' old blocks. -/
def Wr (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InAny (wrL K m) q ∨ m.dmem.get? q = none ∨ PsBlocks m q

/-- An air's shape: `tau ≤ 40`, its state within `2^50` rows by columns, its columns at least `2^tau` words, its
form's columns inside. -/
structure AirOk (a : Air) : Prop where
  tau : a.tau ≤ 40
  sz : a.form.width * 2 ^ a.tau ≤ 2 ^ 50
  len : ∀ c ∈ a.cols, 2 ^ a.tau ≤ c.length
  idx : ∀ c ∈ formCols a.form, c < a.cols.length

/-- **The precondition**, for `K` bytes of stack below the return address and `Kc` for each callee (the pool's frames
`D` and a task's): the stack, aligned as at a call; the image loaded; the airs' shapes, at most `2^32` of them, `n`
coordinates of `zeta` at least; nothing held and at most four scalars pending; the run of the model ends; the
transcript's bytes and the prover state's 280 bytes data memory, apart from the stack and the registry, its vectors
well formed, their blocks apart from the other ranges; the read-only ranges data memory, apart from the writable
ones; those pairwise apart; `eq_table`'s reduction tables and task label; `zeta` apart from the stack and the
registry; `field::mul`'s, `poly_eval`'s and `F128::inv`'s tables aligned; the stream's block apart from the hints'
bytes and block, the hints' bytes off the state's first 256; the round constants and the state apart from the
registry; the stream short enough for every send. -/
structure Pre (K Kc D : Nat) (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  kLo : 1000 + Kc ≤ K
  dLo : D + 4096 ≤ Kc
  img : X86.Code.ImageLoaded m
  airs : ∀ a ∈ airsOf m, AirOk a
  n32 : nA m < 2 ^ 32
  zl : nOf m ≤ zN m
  ground : word m.dmem (psP m) = 0
  n4 : (ProverTr.tOf m.dmem (psP m)).n ≤ 4
  run : ∃ r s', Runs (whole m) (psOf m.dmem (psP m)) r s'
  psR : ∀ q, PsBytes m.dmem (psP m) q →
    (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧
      ¬InRange (outP m) 48 q
  psOk : PSOk m.dmem (psP m)
  /-- The prover state's blocks miss the writable ranges and the read-only ones. -/
  psBlk : ∀ q, PsBlocks m q → (∀ r ∈ wrL K m, ¬InRange r.1 r.2 q) ∧ ∀ r ∈ roL m, ¬InRange r.1 r.2 q
  wMap : ∀ r ∈ [(outP m, 48), Stack K m, (psP m, 280)], Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  wSep : Sep (wrL K m)
  roMap : ∀ r ∈ roL m, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  roSep : ∀ r ∈ roL m, ∀ w ∈ wrL K m, r.2 ≠ 0 → w.2 ≠ 0 → Apart r.1 r.2 w.1 w.2
  df : m.df = false
  /-- `eq_table`'s reduction tables: 16-byte aligned, holding `G_SPILL`, apart from the registry. -/
  tb : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3], t.toNat % 16 = 0 ∧ word m.dmem t = BitVec.ofNat 64 VecLanes.G0 ∧
    word m.dmem (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 ∧ Apart t 16 base size
  /-- `zeta`'s range apart from the stack and the registry, even when empty. -/
  zS : Apart (zP m) (16 * zN m) (W K m) (stack + K + 8) ∧ Apart (zP m) (16 * zN m) base size
  /-- `eq_table`'s task label below `2 ^ 32` (`movl`). -/
  z32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32
  /-- `field::mul`'s table 16-byte aligned. -/
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  /-- `poly_eval`'s and `F128::inv`'s tables 16-byte aligned. -/
  peAl : PolyEval.tableAddr.toNat % 16 = 0
  ivAl : F128Inv.G.toNat % 16 = 0
  /-- The stream's block misses the hints' bytes and block. -/
  sm : ∀ q, InRange (ptrAt m.dmem (at' (psP m) 232)) (16 * capAt m.dmem (at' (psP m) 232)) q →
    ¬StackOpenHead.MkBytes m.dmem (psP m) q ∧
      ¬InRange (ptrAt m.dmem (at' (psP m) 256)) (24 * capAt m.dmem (at' (psP m) 256)) q
  /-- The hints' bytes miss the state's first 256. -/
  mkO : ∀ q, StackOpenHead.MkBytes m.dmem (psP m) q → ¬InRange (psP m) 256 q
  /-- The round constants and the prover state apart from the registry, even when it is empty. -/
  rcG : Apart (KeccakF.tbl KeccakF.rcL) 192 base size
  pG : Apart (psP m) 280 base size
  /-- The stream stays below `2 ^ 58` elements through the call's sends. -/
  sfit : lenAt m.dmem (at' (psP m) 232) + ConstraintsProveLen.sendsB (airsOf m) + 2 < 2 ^ 58
  /-- The `dispatch` task labels below `2 ^ 32` (`movl`): `fold_state`'s, `message`'s, `expand`'s. -/
  z12 : (Labels.label X86.Code.F.New_call_f5c4ae36.sym).toBitVec.toNat < 2 ^ 32
  z14 : (Labels.label X86.Code.F.New_call_9c1f59df.sym).toBitVec.toNat < 2 ^ 32
  z23 : (Labels.label X86.Code.F.New_call_50580ca7.sym).toBitVec.toNat < 2 ^ 32

/-- **The postcondition**: the transcript after the call is a run of the model from the one before, its result the
claims at the slot; the prover state's vectors well formed; every byte outside `Wr` as it was; the callee-saved
registers, DF and every data byte outside the prover state's old blocks kept. -/
def Post (K : Nat) (m m' : MachineData) : Prop :=
  (∃ chi evals, Runs (whole m) (psOf m.dmem (psP m)) (chi, evals) (psOf m'.dmem (psP m)) ∧
    OutAt m m'.dmem (outP m) chi evals) ∧
  PSOk m'.dmem (psP m) ∧ SameOutside m.dmem m'.dmem (Wr K m) ∧ SavedOut m m' (PsBlocks m)

end

end

end X86.Pilot.ConstraintsProveDefs
