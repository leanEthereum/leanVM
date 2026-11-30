module

public import X86.Pilot.FvPCallees

/-!
# `leanvm_fv_prove`: the steps and their composition

The cuts at 1480 (`IEndO`: `IEnd` with what the node and the trailing check's error need), 1513 (`INRO`: the node's
`Post` passed on) and 1547 (`ITB`, both encodings returned) with what the tail of drops needs: the encodings'
vectors (`EncAt`), the frame's words (the children's vector, the output), the pending drops (`dropsT`). The steps
(`GuestOk` to `RetOk`) each run from one cut to the next ones; `spec` composes them, by `loopTo` over each loop's
count, into the contract. The cuts' registers and frame words beyond `Body` are to be added as the steps are proved;
the callees' contracts enter each step's proof as hypotheses (`SweepFVProgram` lists the ones in the program).
-/

namespace X86.Pilot.FvPCuts

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Pilot.FvPOwn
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
  ∃ c i o, compiledOf (guestOf m) = some c ∧ decodeW (inputOf m) = some i ∧
    run M.F (guestOfC c) (nodeIn (progOf c) i) = some o ∧ EncAt m d 6384 (claimsBytes o) ∧
    EncAt m d 456 (proofBytesO o) ∧
    4 + (claimsBytes o).length + (proofBytesO o).length < 2 ^ 64 ∧
    ∃ a n, WordsAt d.dmem (G m) [(24, a), (40, n), (256, oP m), (264, reg m .r9)] ∧
      reg d .rbx = fa m 6384 ∧ reg d .r12 = fa m 456 ∧
      Own K m d ([frP (word d.dmem (fa m 464)), frP (word d.dmem (fa m 6392))] ++ dropsT m a n (reg d .rbp))

/-- `Own` with each pending drop's bytes data memory and each of its blocks' start one of its bytes (what a callee
whose frame holds the bytes that were not data memory keeps). -/
structure OwnX (K : Nat) (m d : MachineData) (ps : List Pd) : Prop where
  own : Own K m d ps
  fm : ∀ p ∈ ps, ∀ x ∈ p.C.foot (vm m d p), ∀ i < x.2, (d.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome
  bf : ∀ p ∈ ps, ∀ b ∈ p.C.blk (vm m d p), ∃ x ∈ p.C.foot (vm m d p), ∃ i < x.2, x.1 + BitVec.ofNat 64 i = b.1

/-- **At 556**: the program; the input's pointer and length at 48 and 88, the output's at 256 and 264; the program's
drop pending. -/
def IDec (K : Nat) (m d : MachineData) : Prop :=
  IProg m d ∧ WordsAt d.dmem (G m) [(48, iP m), (88, reg m .rcx), (256, oP m), (264, reg m .r9)] ∧
    OwnX K m d [pgP m]

/-- The heap blocks the node reads or frees (`NodeAggDefs.roL`, `rawBlks`): the stacked bytecode's (its vector at
6256), the children's buffer, each child's three vectors', the raw signers' vectors'. -/
def hpL (m : MachineData) (d : DataMem) : List (BitVec 64 × Nat) :=
  [blkR d (fa m 6256) 8, blkR d (fa m 120) 160] ++
    ((List.range (lenAt d (fa m 120))).flatMap fun i =>
      [blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i)) 64,
        blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 24#64) 64,
        blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 88#64) 16]) ++
    [blkR d (fa m 144) 2468, blkR d (fa m 168) 7804]

/-- **The heap blocks at 1480**: apart, none data memory at the entry. -/
structure NF (m : MachineData) (d : DataMem) : Prop where
  sep : Sep (hpL m d)
  fresh : ∀ b ∈ hpL m d, ∀ t < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 t) = none

/-- The drops pending at 1480, in the trailing check's error's order: the leanSPHINCS and leanXMSS vectors' buffers
(capacities `cs`, `cx`), the children (`n` at `a`) and their buffer (capacity `c`), the program. -/
def dropsE (m : MachineData) (cs ps cx px a n c : BitVec 64) : List Pd :=
  optF cs ps ++ optF cx px ++ chP a n :: optF c a ++ [pgP m]

/-- The children's proofs' bytes past their records. -/
def proofsFoot (d : DataMem) (v : BitVec 64) : List (BitVec 64 × Nat) :=
  (List.range (lenAt d v)).flatMap fun j => (proofFoot d (ptrAt d v + BitVec.ofNat 64 (160 * j) + 112#64)).tail

/-- **What the node's callees read of the decoded data at 1480**, past what the node itself reads: the guest as
`prove` reads it (`progV`, each hint by `RHint.rhintOf` of its layout); the raw signers' elements as laid out; the bytes
the guest and the children's proofs are read through past the program's first 160 and the proofs' records, not
wrapping, apart from the registry and the raw signers' blocks, data memory fresh since the entry; the labels below
`2 ^ 32`. -/
structure NXd (m d : MachineData) (c : CompiledV) (r : InputW) : Prop where
  guest : progV M.F d.dmem (fa m 6152) = guestOfC c
  xEl : VecOf (fun d a s => bytesAt d a 2468 = xElem s) 2468 d.dmem (fa m 144) r.xmss
  sEl : VecOf (fun d a s => bytesAt d a 7804 = sElem s) 7804 d.dmem (fa m 168) r.sphincs
  foot : ∀ b ∈ (guestFoot d.dmem (fa m 6152)).tail ++ proofsFoot d.dmem (fa m 120), NoWrap b.1 b.2 ∧
    Apart b.1 b.2 base size ∧
    (∀ w ∈ [blkR d.dmem (fa m 144) 2468, blkR d.dmem (fa m 168) 7804], b.2 ≠ 0 → w.2 ≠ 0 → Apart b.1 b.2 w.1 w.2) ∧
    ∀ t < b.2, (d.dmem.get? (b.1 + BitVec.ofNat 64 t)).isSome ∧ m.dmem.get? (b.1 + BitVec.ofNat 64 t) = none
  lab : LabelsLow

/-- **At 1480**, all the node and the trailing check need: the reads (`inputW`, bytes `rest` left, their count in
R13, the rate a byte), the program, the three vectors, the heap blocks (`NF`); the frame's words (the children's
pointer and length
copied at 24 and 40, the rate at 80, the vectors' headers, the output); the pending drops (`dropsE`, `OwnX`). -/
def IEndO (K : Nat) (m d : MachineData) : Prop :=
  ∃ r rest, inputW.run (inputOf m) = some (r, rest) ∧ r.logInvRate < 256 ∧ IProg m d ∧
    VecOf ChildAt 160 d.dmem (fa m 120) r.children ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.xmss ∧
    VecOf SignerAt 7804 d.dmem (fa m 168) r.sphincs ∧ NF m d.dmem ∧
    (∀ c, compiledOf (guestOf m) = some c → NXd M m d c r) ∧ (reg d .r13).toNat = rest.length ∧
    ∃ cs ps cx px a n c, WordsAt d.dmem (G m) [(24, a), (40, n), (80, BitVec.ofNat 64 r.logInvRate), (120, c),
      (128, a), (136, n), (144, cx), (152, px), (168, cs), (176, ps), (256, oP m), (264, reg m .r9)] ∧
      OwnX K m d (dropsE m cs ps cx px a n c)

/-- **At 1513**: the node returned (`NodeAggDefs.Post` from its entry `mn`, whose input is the model's and whose raw
blocks were not data memory at the entry); RBX the result's slot, RBP the children's capacity; the frame's words; the
children, their buffer and the program pending (`OwnX`). -/
def INRO (K Kn : Nat) (m d : MachineData) : Prop :=
  ∃ c i mn, compiledOf (guestOf m) = some c ∧ decodeW (inputOf m) = some i ∧
    NodeAggDefs.inOf mn = nodeIn (progOf c) i ∧ progV M.F mn.dmem (NodeAggDefs.gP mn) = guestOfC c ∧
    NodeAggDefs.outOf mn = fa m 11792 ∧ rspOf mn = G m - 8#64 ∧
    Kept m.dmem mn.dmem ∧ NodeAggDefs.Post Kn M.F mn d ∧
    (∀ b ∈ NodeAggDefs.rawBlks mn, ∀ t < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 t) = none) ∧
    ∃ a n c, WordsAt d.dmem (G m) [(24, a), (40, n), (256, oP m), (264, reg m .r9)] ∧ reg d .rbx = fa m 11792 ∧
      reg d .rbp = c ∧ OwnX K m d (chP a n :: optF c a ++ [pgP m])

/-! ## The steps -/

variable (k K Kn Kc : Nat)

/-- The steps' common hypotheses (each step's callees enter its proof). -/
def Step (P : MachineData → Prop) : Prop := Placed code k → FvPCalls.Calls M Kn Kc → ∀ m, Pre K Kn M m → P m

/-- An error exit. -/
def Err' (m : MachineData) (e : Err) (st : MachineState) : Prop := At k K m 1102 (IErr M m e) st

/-- **The guest** (0 to 556): `Program::from_bytes` (`Reader::fill`, `Reader::string`, the vectors' `grow_one`,
`malloc`, the checks, `Program::from`, `memcpy`), or its error with the vectors dropped. -/
def GuestOk : Prop := Step M k K Kn Kc fun m =>
  Eventually stepX (fun st => At k K m 556 (IDec K m) st ∨ Err' M k K m .guest st) ⟨m, Host.addrOf k⟩

/-- **The input's head** (556): the rate and the children's count; with no child, the leanXMSS count. -/
def DecOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 556 (IDec K m) st →
  Eventually stepX (fun st' => At k K m 584 (IChild m 0) st' ∨ At k K m 1133 (IX m 0) st' ∨
    At k K m 1262 (IS0 m) st' ∨ Err' M k K m .decode st') st

/-- **A child** (584): its claims (`__rust_alloc`, the pairs), its DA root, its proof (the point and stream: `reserve`;
the phases and paths: `grow_one`, `memcpy`), the push (`grow_one`); past the last, the leanXMSS count. -/
def ChildOk : Prop := Step M k K Kn Kc fun m => ∀ i st, At k K m 584 (IChild m i) st →
  Eventually stepX (fun st' => At k K m 584 (IChild m (i + 1)) st' ∨ At k K m 1133 (IX m 0) st' ∨
    At k K m 1262 (IS0 m) st' ∨ Err' M k K m .decode st') st

/-- **A leanXMSS signer** (1133): the key, the message, the signature (`LayerSignature::read` twice), the push. -/
def XOk : Prop := Step M k K Kn Kc fun m => ∀ j st, At k K m 1133 (IX m j) st →
  Eventually stepX (fun st' => At k K m 1133 (IX m (j + 1)) st' ∨ At k K m 1262 (IS0 m) st' ∨
    Err' M k K m .decode st') st

/-- **The leanSPHINCS count** (1262). -/
def S0Ok : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1262 (IS0 m) st →
  Eventually stepX (fun st' => At k K m 1279 (ISp m 0) st' ∨ At k K m 1480 (IEndO M K m) st' ∨
    Err' M k K m .decode st') st

/-- **A leanSPHINCS signer** (1279): the key, the message, the signature (FORS, `path_range`, the layers through
`memcpy`), the push. -/
def SpOk : Prop := Step M k K Kn Kc fun m => ∀ j st, At k K m 1279 (ISp m j) st →
  Eventually stepX (fun st' => At k K m 1279 (ISp m (j + 1)) st' ∨ At k K m 1480 (IEndO M K m) st' ∨
    Err' M k K m .decode st') st

/-- **The node** (1480): the trailing bytes' check, `__aggregate_with` (its error refuted by `Pre.ok`). -/
def NodeOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1480 (IEndO M K m) st →
  Eventually stepX (fun st' => At k K m 1513 (INRO M K Kn m) st' ∨ Err' M k K m .decode st') st

/-- **The encodings** (1513): the result split (`memcpy`), `AggregateClaims::to_bytes`, `AggregateProof::to_bytes`. -/
def TBOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1513 (INRO M K Kn m) st →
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

theorem fromNR {st : MachineState} (h : At k K m 1513 (INRO M K Kn m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.tb hp hc m hpre st h) fun _ h => fromTB hs hp hc hpre h

theorem fromEnd {st : MachineState} (h : At k K m 1480 (IEndO M K m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.node hp hc m hpre st h) fun _ h => h.elim (fromNR hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromSp {j : Nat} {st : MachineState} (h : At k K m 1279 (ISp m j) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 1480 (IEndO M K m) st ∨ Err' M k K m .decode st) (nS m)
    (fun _ _ h => Nat.le_of_lt h.inv.2.1)
    (fun j st h => Eventually.mono (hs.sp hp hc m hpre j st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromEnd hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromS0 {st : MachineState} (h : At k K m 1262 (IS0 m) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (hs.s0 hp hc m hpre st h) fun _ h =>
    h.elim (fromSp hs hp hc hpre) fun h => h.elim (fromEnd hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromX {j : Nat} {st : MachineState} (h : At k K m 1133 (IX m j) st) : Eventually stepX (Done M K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 1262 (IS0 m) st ∨ Err' M k K m .decode st) (nX m)
    (fun _ _ h => Nat.le_of_lt h.inv.2.1)
    (fun j st h => Eventually.mono (hs.x hp hc m hpre j st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromS0 hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromChild {i : Nat} {st : MachineState} (h : At k K m 584 (IChild m i) st) :
    Eventually stepX (Done M K m) st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 1133 (IX m 0) st ∨ At k K m 1262 (IS0 m) st ∨
    Err' M k K m .decode st) (nCh m) (fun _ _ h => Nat.le_of_lt h.inv.2.1)
    (fun i st h => Eventually.mono (hs.child hp hc m hpre i st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (fromX hs hp hc hpre) fun h => h.elim (fromS0 hs hp hc hpre) (fromErr hs hp hc hpre)

theorem fromDec {st : MachineState} (h : At k K m 556 (IDec K m) st) : Eventually stepX (Done M K m) st :=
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
