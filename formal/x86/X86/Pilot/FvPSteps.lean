module

public import X86.Pilot.FvPCallees

/-!
# `leanvm_fv_prove`: the steps and their composition

The cut at 1547 (`ITB`, both encodings returned) with what the tail of drops needs: the encodings' vectors (`EncAt`),
the frame's words (the children's vector, the output), the pending drops (`dropsT`). The steps (`GuestOk` to
`RetOk`) each run from one cut to the next ones; `spec` composes them, by `loopTo` over each loop's count, into the
contract. The cuts' registers and frame words beyond `Body` are to be added as the steps are proved; the callees'
contracts enter each step's proof as hypotheses (`SweepFVProgram` lists the ones in the program).
-/

namespace X86.Pilot.FvPCuts

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (szOf)
open X86.Code.F.Leanvm_fv_prove (code)

@[expose] public section

/-! ## The drops of the tail -/

section
variable [XHost] [AllocModel]

/-- A free of the block at `a`. -/
def frP (a : BitVec 64) : Pd := ⟨freeC, a, 0, 0, 0⟩
/-- A free of the block at `a` if the capacity `c` is not zero. -/
def optF (c a : BitVec 64) : List Pd := if c = 0 then [] else [frP a]
/-- The drop of the proof at 1920. -/
def apP (m : MachineData) : Pd := ⟨apC, fa m 1920, 0, 1920, 72⟩
/-- The drop of the claims at 11792. -/
def clP (m : MachineData) : Pd := ⟨clC, fa m 11792, 0, 11792, 40⟩
/-- The drop of the children's `n` elements at `a`. -/
def chP (a n : BitVec 64) : Pd := ⟨chC, a, n, 0, 0⟩
/-- The drop of the program at 6152. -/
def pgP (m : MachineData) : Pd := ⟨FvPPgm.pgmC, fa m 6152, 0, 6152, 232⟩

/-- The drops after the encodings' buffers: the proof, the claims, the children (`n` at `a`, capacity `c`) and their
buffer, the program. -/
def dropsT (m : MachineData) (a n c : BitVec 64) : List Pd := [apP m, clP m, chP a n] ++ optF c a ++ [pgP m]

/-- An encoding's vector at frame offset `o`: its capacity nonzero, its length and bytes `bs`, within its block. -/
structure EncAt (m d : MachineData) (o : Nat) (bs : List UInt8) : Prop where
  cap : word d.dmem (fa m o) ≠ 0
  len : word d.dmem (fa m (o + 16)) = BitVec.ofNat 64 bs.length
  bytes : BytesAt d.dmem (word d.dmem (fa m (o + 8))) bs
  le : bs.length ≤ szOf d.dmem (word d.dmem (fa m (o + 8)))

end

section
variable [XHost] [AllocModel]
variable (M : Ms)

/-- **At 1547**: the claims' bytes at 6384, the proof's at 456, the output's length an address; the children's vector
(pointer, length) at 24 and 40, its capacity in RBP; the output's pointer and capacity at 256 and 264; RBX and R12 the
encodings' vectors; pending, the encodings' buffers, then `dropsT`. -/
def ITB (K : Nat) (m d : MachineData) : Prop :=
  ∃ c i o, compiledOf (guestOf m) = some c ∧ decodeW (inputOf m) = some i ∧ run M.F (nodeIn (M.prog c) i) = some o ∧
    EncAt m d 6384 (claimsBytes o) ∧ EncAt m d 456 (proofBytesO o) ∧
    4 + (claimsBytes o).length + (proofBytesO o).length < 2 ^ 64 ∧
    ∃ a n, WordsAt d.dmem (G m) [(24, a), (40, n), (256, oP m), (264, reg m .r9)] ∧
      reg d .rbx = fa m 6384 ∧ reg d .r12 = fa m 456 ∧
      Own K m d ([frP (word d.dmem (fa m 464)), frP (word d.dmem (fa m 6392))] ++ dropsT m a n (reg d .rbp))

/-! ## The steps -/

variable (k K Kn Kc : Nat)

/-- The steps' common hypotheses (each step's callees enter its proof). -/
def Step (P : MachineData → Prop) : Prop := Placed code k → FvPCalls.Calls M Kn Kc → ∀ m, Pre K Kn M m → P m

/-- An error exit. -/
def Err' (m : MachineData) (e : Err) (st : MachineState) : Prop := At k K m 1102 (IErr M m e) st

/-- **The guest** (0 to 556): `Program::from_bytes` (`Reader::fill`, `Reader::string`, the vectors' `grow_one`,
`malloc`, the checks, `Program::from`, `memcpy`), or its error with the vectors dropped. -/
def GuestOk : Prop := Step M k K Kn Kc fun m =>
  Eventually stepX (fun st => At k K m 556 (IDec M m) st ∨ Err' M k K m .guest st) ⟨m, Host.addrOf k⟩

/-- **The input's head** (556): the rate and the children's count; with no child, the leanXMSS count. -/
def DecOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 556 (IDec M m) st →
  Eventually stepX (fun st' => At k K m 584 (IChild M m 0) st' ∨ At k K m 1133 (IX M m 0) st' ∨
    At k K m 1262 (IS0 M m) st' ∨ Err' M k K m .decode st') st

/-- **A child** (584): its claims (`__rust_alloc`, the pairs), its DA root, its proof (the point and stream: `reserve`;
the phases and paths: `grow_one`, `memcpy`), the push (`grow_one`); past the last, the leanXMSS count. -/
def ChildOk : Prop := Step M k K Kn Kc fun m => ∀ i st, At k K m 584 (IChild M m i) st →
  Eventually stepX (fun st' => At k K m 584 (IChild M m (i + 1)) st' ∨ At k K m 1133 (IX M m 0) st' ∨
    At k K m 1262 (IS0 M m) st' ∨ Err' M k K m .decode st') st

/-- **A leanXMSS signer** (1133): the key, the message, the signature (`LayerSignature::read` twice), the push. -/
def XOk : Prop := Step M k K Kn Kc fun m => ∀ j st, At k K m 1133 (IX M m j) st →
  Eventually stepX (fun st' => At k K m 1133 (IX M m (j + 1)) st' ∨ At k K m 1262 (IS0 M m) st' ∨
    Err' M k K m .decode st') st

/-- **The leanSPHINCS count** (1262). -/
def S0Ok : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1262 (IS0 M m) st →
  Eventually stepX (fun st' => At k K m 1279 (ISp M m 0) st' ∨ At k K m 1480 (IEnd M m) st' ∨
    Err' M k K m .decode st') st

/-- **A leanSPHINCS signer** (1279): the key, the message, the signature (FORS, `path_range`, the layers through
`memcpy`), the push. -/
def SpOk : Prop := Step M k K Kn Kc fun m => ∀ j st, At k K m 1279 (ISp M m j) st →
  Eventually stepX (fun st' => At k K m 1279 (ISp M m (j + 1)) st' ∨ At k K m 1480 (IEnd M m) st' ∨
    Err' M k K m .decode st') st

/-- **The node** (1480): the trailing bytes' check, `__aggregate_with` (its error refuted by `Pre.ok`). -/
def NodeOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1480 (IEnd M m) st →
  Eventually stepX (fun st' => At k K m 1513 (INR M m) st' ∨ Err' M k K m .decode st') st

/-- **The encodings** (1513): the result split (`memcpy`), `AggregateClaims::to_bytes`, `AggregateProof::to_bytes`. -/
def TBOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1513 (INR M m) st →
  Eventually stepX (At k K m 1547 (ITB M K m)) st

/-- **The output** (1547): the checks, the writes (`memcpy` twice), the frees and drops; or `OutputTooSmall`. -/
def OutOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1547 (ITB M K m) st →
  Eventually stepX (fun st' => At k K m 1104 (IRet M m) st' ∨ Err' M k K m .outputTooSmall st') st

/-- **An error's code** (1102): the code table's load. -/
def ErrOk : Prop := Step M k K Kn Kc fun m => ∀ e st, Err' M k K m e st →
  Eventually stepX (At k K m 1104 (IRet M m)) st

/-- **The epilogue** (1104): the answer in RAX, the saves popped, the return. -/
def RetOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1104 (IRet M m) st → Eventually stepX (Done M K m) st

/-! ## The composition -/

variable {M k K Kn Kc}

/-- **The steps**, together. -/
structure Steps (M : Ms) (k K Kn Kc : Nat) : Prop where
  guest : GuestOk M k K Kn Kc
  dec : DecOk M k K Kn Kc
  child : ChildOk M k K Kn Kc
  x : XOk M k K Kn Kc
  s0 : S0Ok M k K Kn Kc
  sp : SpOk M k K Kn Kc
  node : NodeOk M k K Kn Kc
  tb : TBOk M k K Kn Kc
  out : OutOk M k K Kn Kc
  err : ErrOk M k K Kn Kc
  ret : RetOk M k K Kn Kc

section Comp
variable (hs : Steps M k K Kn Kc) (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) {m : MachineData}
  (hpre : Pre K Kn M m)
include hs hp hc hpre

theorem fromRet {st : MachineState} (h : At k K m 1104 (IRet M m) st) : Eventually stepX (Done M K m) st :=
  hs.ret hp hc m hpre st h

theorem fromErr {e : Err} {st : MachineState} (h : Err' M k K m e st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.err hp hc m hpre e st h) fun _ h => fromRet hs hp hc hpre h

theorem fromTB {st : MachineState} (h : At k K m 1547 (ITB M K m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.out hp hc m hpre st h) fun _ h => h.elim (fromRet hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromNR {st : MachineState} (h : At k K m 1513 (INR M m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.tb hp hc m hpre st h) fun _ h => fromTB hs hp hc hpre h

theorem fromEnd {st : MachineState} (h : At k K m 1480 (IEnd M m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.node hp hc m hpre st h) fun _ h => h.elim (fromNR hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromSp {j : Nat} {st : MachineState} (h : At k K m 1279 (ISp M m j) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 1480 (IEnd M m) st ∨ Err' M k K m .decode st) (nS m)
    (fun _ _ h => Nat.le_of_lt h.inv.2.1)
    (fun j st h => Eventually.mono (hs.sp hp hc m hpre j st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromEnd hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromS0 {st : MachineState} (h : At k K m 1262 (IS0 M m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.s0 hp hc m hpre st h) fun _ h =>
    h.elim (fromSp hs hp hc hpre) fun h => h.elim (fromEnd hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromX {j : Nat} {st : MachineState} (h : At k K m 1133 (IX M m j) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 1262 (IS0 M m) st ∨ Err' M k K m .decode st) (nX m)
    (fun _ _ h => Nat.le_of_lt h.inv.2.1)
    (fun j st h => Eventually.mono (hs.x hp hc m hpre j st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromS0 hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromChild {i : Nat} {st : MachineState} (h : At k K m 584 (IChild M m i) st) :
    Eventually stepX (Done M K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 1133 (IX M m 0) st ∨ At k K m 1262 (IS0 M m) st ∨
    Err' M k K m .decode st) (nCh m) (fun _ _ h => Nat.le_of_lt h.inv.2.1)
    (fun i st h => Eventually.mono (hs.child hp hc m hpre i st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromX hs hp hc hpre) fun h => h.elim (fromS0 hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromDec {st : MachineState} (h : At k K m 556 (IDec M m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.dec hp hc m hpre st h) fun _ h =>
    h.elim (fromChild hs hp hc hpre) fun h => h.elim (fromX hs hp hc hpre) fun h =>
      h.elim (fromS0 hs hp hc hpre) (fromErr hs hp hc hpre)

end Comp

/-- **The contract from the steps.** -/
theorem spec (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hs : Steps M k K Kn Kc) :
    Spec (Host.addrOf k) (Pre K Kn M) (Post K M) := by
  intro m hpre
  exact Eventually.bind (hs.guest hp hc m hpre) fun _ h => h.elim (fromDec hs hp hc hpre) (fromErr hs hp hc hpre)

end

end

end X86.Pilot.FvPCuts
