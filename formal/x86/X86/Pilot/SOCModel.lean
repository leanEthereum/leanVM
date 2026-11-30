module

public import X86.Pilot.StackOpenSpec
public import X86.Pilot.StackOpenHeadPs
public import X86.Pilot.LeafBalanceCallees
public import X86.Pilot.WhirCommitDefs
public import X86.Pilot.SampleVec
public import X86.Pilot.AddScalarsDefs
public import X86.Pilot.HashScalars
public import X86.Pilot.ADCallees

/-!
# `stable_pcs::stack_open::commit`: the model and the contract

`commit(ps, stack, log_n, log_inv_rate)` (`crates/stable_prover/pcs/src/stack_open.rs`): `whir::commit(stack, log_n,
log_inv_rate)` (inlined: its assertions, then `commit_words(stack, n_lanes, 64, log_n - 6 + log_inv_rate,
log_inv_rate, true)`), the root sent (`hash_to_scalars`, `add_scalars`), `grind(15)`, `low_point = sample_vec(log_n)`,
`eq_sums(&low_point, &[stack])[0]` sent, its vector freed; the result `Committed` (112 bytes through RDI): the
`ProverData` at 0 (`PDAt`), the OOD claim's point at 64 and offset 0 at 88, `log_n` at 96, `log_inv_rate` at 104.

The arguments: RDI the result, RSI `ps`, RDX and RCX the stack (pointer, length in words), R8 `log_n`, R9
`log_inv_rate`. The frame: six pushes and 152 bytes, the region `R 224 m` from 24 below the body's RSP (the call's
stack arguments) to the return address; the callees' stack `K` bytes below it.
-/

namespace X86.Pilot.SOCModel

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.StackOpenDefs (psOf PsBytes esAt wsAt vecE at' PSOk)
open X86.Pilot.LeafBalanceModel (eqSumsV)
open X86.Pilot.WhirCommit (Blk LevelAt)
open X86.Pilot.ADCallees (blkR)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

/-! ## The model -/

/-- The root of a commitment's tree: the one node of its top level `ld`. -/
def rootOf (a : WhirCommit.Args) : Hash := (List.range 4).map (a.nodeW a.ld 0)

/-- **`commit`'s transcript**: the root's two scalars, a grind of 15 bits, the OOD point of `log_n` challenges, the
stack's sum against `eq` at it sent; the point returned. -/
def commitM (root : Hash) (logN : Nat) (stack : List (BitVec 64)) : Mv (List V) :=
  (Mv.sendAll (hashToScalars root)).bind fun _ => (Mv.grindE 15).bind fun _ => (Mv.sampleN logN).bind fun z =>
    (Mv.sendE ((eqSumsV z [stack]).headD 0)).bind fun _ => .ret z

/-! ## The arguments -/

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def psA (m : MachineData) : BitVec 64 := reg m .rsi
def stP (m : MachineData) : BitVec 64 := reg m .rdx
def stN (m : MachineData) : Nat := (reg m .rcx).toNat
def lnOf (m : MachineData) : Nat := (reg m .r8).toNat
def rtOf (m : MachineData) : Nat := (reg m .r9).toNat

/-- The stack's words. -/
def stackOf (m : MachineData) : List (BitVec 64) := wsAt m.dmem (stP m) (stN m)
/-- The lanes that carry data: whole blocks of `2^(log_n - 6)` words. -/
def nLanes (m : MachineData) : Nat := stN m / 2 ^ (lnOf m - 6)

/-- `commit_words`' arguments: `n_lanes` words a row, leaves of 64, `2^(log_n - 6 + log_inv_rate)` rows, lane major. -/
def argsOf (m : MachineData) : WhirCommit.Args where
  rw := nLanes m
  lw := 64
  ld := lnOf m - 6 + rtOf m
  lir := rtOf m
  ml := stN m
  msg := fun i => word m.dmem (stP m + BitVec.ofNat 64 (8 * i))
  lm := true

/-- The stream's header in `ps`, and its block at the entry, which pushes may reallocate. -/
def strV (m : MachineData) : BitVec 64 := at' (psA m) 232
def PsBlk (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (strV m)) (16 * capAt m.dmem (strV m)) q

section
variable [XHost] [AllocModel]

/-! ## The result -/

/-- **A `ProverData` at `o`** (`WhirCommit.Res` at any address): the codeword's header and words, the levels' header,
each level's nodes, `row_words` and `leaf_words`; its blocks fresh since `d0`. -/
structure PDAt (a : WhirCommit.Args) (d0 d : DataMem) (o : BitVec 64) : Prop where
  cap : word d o = BitVec.ofNat 64 a.cwCap
  len : word d (at' o 16) = BitVec.ofNat 64 a.cwLen
  nlv : word d (at' o 40) = BitVec.ofNat 64 (a.ld + 1)
  rw : word d (at' o 48) = BitVec.ofNat 64 a.rw
  lw : word d (at' o 56) = BitVec.ofNat 64 a.lw
  cwB : Blk d0 d (word d (at' o 8)) (8 * a.cwCap)
  cw : ∀ i < a.cwLen, word d (at' (word d (at' o 8)) (8 * i)) = a.cwM i
  lcap : a.ld + 1 ≤ (word d (at' o 24)).toNat
  lvB : Blk d0 d (word d (at' o 32)) (24 * (word d (at' o 24)).toNat)
  lv : ∀ k ≤ a.ld, LevelAt a d0 d (word d (at' o 32)) k

/-- The bytes of the blocks of a `ProverData` at `o`. -/
def PDB (a : WhirCommit.Args) (d : DataMem) (o q : BitVec 64) : Prop :=
  InRange (word d (at' o 8)) (8 * a.cwCap) q ∨ InRange (word d (at' o 32)) (24 * (word d (at' o 24)).toNat) q ∨
    ∃ k ≤ a.ld, InRange (word d (at' (word d (at' o 32)) (24 * k + 8))) (32 * 2 ^ (a.ld - k)) q

/-- **A block new since the entry**: its bytes not data memory at the entry or in the stream's block there (which a
push may have freed), data memory at `d`, not wrapping, apart from the registry. -/
def FreshO (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  NoWrap p n ∧ (∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none ∨ PsBlk m (p + BitVec.ofNat 64 i)) ∧
    Mapped d p n ∧ Apart p n base size

/-! ## The contract -/

/-- The stack the body and its callees use: `K` bytes below the frame, the frame, the return address. -/
def Stack (K : Nat) (m : MachineData) : BitVec 64 × Nat := (W (224 + K) m, stack + 232 + K)

/-- No byte of the loaded image satisfies `R`. -/
def ImgSep (R : BitVec 64 → Prop) : Prop :=
  X86.Code.image.All fun l ds _ => ∀ i < usizes ds, ¬R ((Labels.label l).toBitVec + BitVec.ofNat 64 i)

/-- The stream's block at the entry, as a range. -/
def sBlk (m : MachineData) : BitVec 64 × Nat := blkR m.dmem (strV m) 16

/-- The hints' header in `ps`. -/
def mkV (m : MachineData) : BitVec 64 := at' (psA m) 256

/-- No registry entry at a byte that is not data memory. -/
def Reg0 (d : DataMem) : Prop := ∀ q, d.get? q = none → live d q = none

/-- **The precondition**, for `K` bytes of stack below the frame: the stack, aligned as at a call; the image loaded,
apart from what the call writes; `whir::commit`'s assertions (`7 ≤ log_n`, `1 ≤ log_inv_rate`, the stack whole lane
blocks, one to 64 of them) and the callees' bounds (`log_n ≤ 40`, `log_n + log_inv_rate ≤ 56`); nothing held, at most
four scalars pending, the stream far from full; the prover state's bytes data memory, apart from the stack, the
registry and the result, its vectors well formed, the hints apart from the stream's block; the result's 112 bytes and
the stack's words data memory, apart from each other, the stack, the registry, `ps` and the stream's block;
`commit_words`' tables; the hints' bytes outside `ps`'s first 256 and the stream's block, the hints' block apart from
the stream's; no registry entry at a byte that is not data memory; a passing nonce for the grind after the root. -/
structure Pre (K : Nat) (m : MachineData) : Prop where
  stk : Stk (224 + K) m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  imgSep : ImgSep fun q => InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ InRange (outP m) 112 q ∨
    InRange (psA m) 280 q ∨ PsBlk m q
  ln7 : 7 ≤ lnOf m
  ln40 : lnOf m ≤ 40
  rt1 : 1 ≤ rtOf m
  lnrt : lnOf m + rtOf m ≤ 56
  lanes : stN m = nLanes m * 2 ^ (lnOf m - 6)
  nl1 : 1 ≤ nLanes m
  nl64 : nLanes m ≤ 64
  ground : word m.dmem (psA m) = 0
  n4 : (psOf m.dmem (psA m)).t.n ≤ 4
  fit : lenAt m.dmem (strV m) + 8 < 2 ^ 57
  psM : Mapped m.dmem (psA m) 280
  psN : NoWrap (psA m) 280
  psS : Apart (psA m) 280 (Stack K m).1 (Stack K m).2
  psG : Apart (psA m) 280 base size
  psR : ∀ q, PsBytes m.dmem (psA m) q →
    (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧
      ¬InRange (outP m) 112 q
  psOk : PSOk m.dmem (psA m)
  mkB : ∀ q, MkBytes m.dmem (psA m) q → ¬PsBlk m q
  mkP : ∀ q, MkBytes m.dmem (psA m) q → ¬InRange (psA m) 256 q
  sbH : capAt m.dmem (strV m) ≠ 0 → capAt m.dmem (mkV m) ≠ 0 →
    Apart (ptrAt m.dmem (strV m)) (capAt m.dmem (strV m) * 16) (ptrAt m.dmem (mkV m)) (capAt m.dmem (mkV m) * 24)
  r0 : Reg0 m.dmem
  gx : ∀ s, Runs (Mv.sendAll (hashToScalars (rootOf (argsOf m)))) (psOf m.dmem (psA m)) () s →
    ∃ n, n + 1 < 2 ^ 64 ∧ GrindN.passes s.t 15 n
  sbS : capAt m.dmem (strV m) ≠ 0 → Apart (sBlk m).1 (sBlk m).2 (psA m) 280
  sbK : capAt m.dmem (strV m) ≠ 0 → Apart (sBlk m).1 (sBlk m).2 (Stack K m).1 (Stack K m).2
  oM : Mapped m.dmem (outP m) 112
  oN : NoWrap (outP m) 112
  oS : Apart (outP m) 112 (Stack K m).1 (Stack K m).2
  oG : Apart (outP m) 112 base size
  oP : Apart (outP m) 112 (psA m) 280
  oB : capAt m.dmem (strV m) ≠ 0 → Apart (outP m) 112 (sBlk m).1 (sBlk m).2
  sM : Mapped m.dmem (stP m) (8 * stN m)
  sN : NoWrap (stP m) (8 * stN m)
  sS : Apart (stP m) (8 * stN m) (Stack K m).1 (Stack K m).2
  sG : Apart (stP m) (8 * stN m) base size
  sO : Apart (stP m) (8 * stN m) (outP m) 112
  sP : Apart (stP m) (8 * stN m) (psA m) 280
  sB : capAt m.dmem (strV m) ≠ 0 → Apart (stP m) (8 * stN m) (sBlk m).1 (sBlk m).2
  tabs : HashManyCall.Tabs m.dmem
  tS : HashManyCall.TabsAp (Stack K m).1 (Stack K m).2
  tG : HashManyCall.TabsAp base size
  ivAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  ivNw : NoWrap F64Inv.T 128
  ivS : Apart F64Inv.T 128 (Stack K m).1 (Stack K m).2
  ivG : Apart F64Inv.T 128 base size
  zAt : BytesAt m.dmem (KeccakF.tbl WhirCommit.zsL) (List.replicate 200 0)
  zNw : NoWrap (KeccakF.tbl WhirCommit.zsL) 200
  zS : Apart (KeccakF.tbl WhirCommit.zsL) 200 (Stack K m).1 (Stack K m).2
  zG : Apart (KeccakF.tbl WhirCommit.zsL) 200 base size

/-- What the call may write: the result, `ps`, the stack below the return address, the registry, bytes not data
memory at the entry, the stream's old block. -/
def Wr (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outP m) 112 q ∨ InRange (psA m) 280 q ∨ InRange (Stack K m).1 (stack + 224 + K) q ∨ InRange base size q ∨
    m.dmem.get? q = none ∨ PsBlk m q

/-- **The postcondition**: the transcript after the call is `commitM`'s run from the one before, its result the OOD
point at 64; the prover state's vectors well formed; the `ProverData` at 0 (`PDAt`); the point a vector of `log_n`
elements in a block new since the entry (`FreshO`); the offset 0, `log_n`, `log_inv_rate`; the registry's entries of
the entry's data bytes outside the stream's block kept; every byte outside `Wr` as it was; the callee-saved
registers, DF and every data byte outside the stream's old block kept. -/
def Post (K : Nat) (m m' : MachineData) : Prop :=
  Runs (commitM (rootOf (argsOf m)) (lnOf m) (stackOf m)) (psOf m.dmem (psA m)) (vecE m'.dmem (at' (outP m) 64))
      (psOf m'.dmem (psA m)) ∧
    PSOk m'.dmem (psA m) ∧ PDAt (argsOf m) m.dmem m'.dmem (outP m) ∧
    VecAt m'.dmem (at' (outP m) 64) 16 ∧ lenAt m'.dmem (at' (outP m) 64) = lnOf m ∧
    FreshO m m'.dmem (ptrAt m'.dmem (at' (outP m) 64)) (blkAt m'.dmem (at' (outP m) 64) 16) ∧
    word m'.dmem (at' (outP m) 88) = 0 ∧ word m'.dmem (at' (outP m) 96) = reg m .r8 ∧
    word m'.dmem (at' (outP m) 104) = reg m .r9 ∧
    (∀ q, (m.dmem.get? q).isSome → ¬PsBlk m q → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (Wr K m) ∧ SavedOut m m' (PsBlk m)

def Ret (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K m st.data

end

end

end X86.Pilot.SOCModel
