module

public import X86.Pilot.FvPMem
public import X86.Pilot.FvPCalls
public import X86.Code.F.Leanvm_fv_prove

/-!
# `leanvm_fv_prove`: the interface (cuts, steps, composition)

The function (`Leanvm_fv_prove`, 1660 directives) is cut where its phases meet and at its outer loops' heads, each cut
holding what the model has computed so far and what every cut keeps (`Body`: RSP `G m`, 19656 below the entry's, the
six saves and the return address, DF, the frame, the data memory). Frame offsets are from `G m`.

- 556 (`IDec`): the guest decoded (`Program::from_bytes`, `Program::from`), the program at 6152;
- 584 (`IChild i`): the children's loop, children `< i` in the vector at 120;
- 1133 (`IX j`): the leanXMSS signers' loop, signers `< j` in the vector at 144;
- 1262 (`IS0`): the leanXMSS signers read; 1279 (`ISp j`): the leanSPHINCS signers' loop, the vector at 168;
- 1480 (`IEnd`): every read done, the trailing bytes' check next;
- 1513 (`INR`): `__aggregate_with` returned, its result at 11792;
- 1547 (`ITB`): both `to_bytes` returned, the claims' bytes at 6384, the proof's at 456;
- 1102 (`IErr e`): every block freed, the error's index in RAX (the code table's load next);
- 1104 (`IRet`): the answer's word in RBX, the epilogue next.

The steps (`GuestOk` to `RetOk`) each run from one cut to the next ones; `spec` composes them, by `loopTo` over each
loop's count, into the contract. The cuts' registers and frame words beyond `Body` (the reader's position, the
vectors' ownership the drops need) are to be added as the steps are proved; the callees' contracts enter each step's
proof as hypotheses (`SweepFVProgram` lists the ones in the program).
-/

namespace X86.Pilot.FvPCuts

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Code.F.Leanvm_fv_prove (code)

@[expose] public section

/-! ## A loop over a count -/

/-- From any point `C i` of a loop whose turn reaches `C (i + 1)` or the exit, with `i ≤ N` at every point, the exit
is reached. -/
theorem loopTo [XHost] {C : Nat → MachineState → Prop} {Q : MachineState → Prop} (N : Nat)
    (hle : ∀ i st, C i st → i ≤ N)
    (step : ∀ i st, C i st → Eventually stepX (fun st' => C (i + 1) st' ∨ Q st') st) {i : Nat} {st : MachineState}
    (h : C i st) : Eventually stepX Q st :=
  Sym.loop (Q := Q) (fun r st => ∃ i, r = N + 1 - i ∧ C i st)
    (fun _ st ⟨i, hr, hi⟩ => Eventually.mono (step i st hi) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hle i st hi; have := hle _ _ h'; omega, i + 1, rfl, h'⟩) .inl)
    ⟨i, rfl, h⟩

/-! ## The model's partial reads -/

/-- `R` read from the input's start succeeds with a value and the bytes left satisfying `P`. -/
def Got {α : Type} (R : Rd α) (m : MachineData) (P : α → List UInt8 → Prop) : Prop :=
  ∃ a rest, R.run (inputOf m) = some (a, rest) ∧ P a rest

/-- The inverse rate's byte. -/
def rateR : Rd Nat := do return ((← takeR 1).headD 0).toNat

/-- The reads before the children's turn `i`: the rate, the count, children `< i`. -/
def chPre (i : Nat) : Rd (Nat × List (ClaimsW × ProofW)) := do
  let _ ← rateR
  let n ← lenR
  return (n, ← loopR childW i [])

/-- The reads before the leanXMSS signers' turn `j`: the rate, the children, the count, signers `< j`. -/
def xPre (j : Nat) : Rd (List (ClaimsW × ProofW) × Nat × List (List UInt8 × List UInt8 × List UInt8)) := do
  let _ ← rateR
  let cs ← childrenW
  let n ← lenR
  return (cs, n, ← loopR (signerW 2404) j [])

/-- The reads before the leanSPHINCS count. -/
def s0Pre : Rd (List (ClaimsW × ProofW) × List (List UInt8 × List UInt8 × List UInt8)) := do
  let _ ← rateR
  let cs ← childrenW
  return (cs, ← signersW 2404)

/-- The reads before the leanSPHINCS signers' turn `j`. -/
def sPre (j : Nat) : Rd (List (ClaimsW × ProofW) × List (List UInt8 × List UInt8 × List UInt8) × Nat ×
    List (List UInt8 × List UInt8 × List UInt8)) := do
  let _ ← rateR
  let cs ← childrenW
  let xs ← signersW 2404
  let n ← lenR
  return (cs, xs, n, ← loopR (signerW 7740) j [])

/-- The counts the loops run to (zero where the reads before them fail). -/
def nCh (m : MachineData) : Nat := match (chPre 0).run (inputOf m) with | some ((n, _), _) => n | none => 0
def nX (m : MachineData) : Nat := match (xPre 0).run (inputOf m) with | some ((_, n, _), _) => n | none => 0
def nS (m : MachineData) : Nat := match (sPre 0).run (inputOf m) with | some ((_, _, n, _), _) => n | none => 0

/-! ## What every cut keeps -/

def SA (m : MachineData) : BitVec 64 := rspOf m - 48#64
def G (m : MachineData) : BitVec 64 := rspOf m - 19656#64

/-- Frame address `o`. -/
def fa (m : MachineData) (o : Nat) : BitVec 64 := G m + BitVec.ofNat 64 o

/-- The caller's words: the six saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, reg m .rbx), (8, reg m .r12), (16, reg m .r13), (24, reg m .r14), (32, reg m .r15), (40, reg m .rbp),
    (48, word m.dmem (rspOf m))]

section
variable [XHost] [AllocModel]

/-- **What every cut keeps**: RSP, the caller's words, DF; every byte outside the writable ranges and bytes not data
memory as at the entry; the entry's data memory. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = G m
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)
  kept : Kept m.dmem st.data.dmem

/-- A cut at directive `p`: the pc, `Body`, the cut's facts `I`. -/
structure At (k K : Nat) (m : MachineData) (p : Nat) (I : MachineData → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  bd : Body K m st
  inv : I st.data

/-! ## The cuts' facts -/

variable (M : Ms)

/-- The guest decoded, the program at 6152. -/
def IProg (m d : MachineData) : Prop :=
  ∃ c, compiledOf (guestOf m) = some c ∧ ProgAt d.dmem (fa m 6152) (M.prog c)

/-- **At 556**: the program; the input's pointer and length at 48 and 88, the output's at 256 and 264. -/
def IDec (m d : MachineData) : Prop :=
  IProg M m d ∧ WordsAt d.dmem (G m) [(48, iP m), (88, reg m .rcx), (256, oP m), (264, reg m .r9)]

/-- **At 584**: children `< i` read and in the vector at 120, more to read. -/
def IChild (m : MachineData) (i : Nat) (d : MachineData) : Prop :=
  IProg M m d ∧ i < nCh m ∧ Got (chPre i) m fun r _ => VecOf ChildAt 160 d.dmem (fa m 120) r.2

/-- **At 1133**: the children read, leanXMSS signers `< j` in the vector at 144, more to read. -/
def IX (m : MachineData) (j : Nat) (d : MachineData) : Prop :=
  IProg M m d ∧ j < nX m ∧ Got (xPre j) m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.1 ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.2.2

/-- **At 1262**: the leanXMSS signers read. -/
def IS0 (m d : MachineData) : Prop :=
  IProg M m d ∧ Got s0Pre m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.1 ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.2

/-- **At 1279**: leanSPHINCS signers `< j` in the vector at 168, more to read. -/
def ISp (m : MachineData) (j : Nat) (d : MachineData) : Prop :=
  IProg M m d ∧ j < nS m ∧ Got (sPre j) m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.1 ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.2.1 ∧
      VecOf SignerAt 7804 d.dmem (fa m 168) r.2.2.2

/-- **At 1480**: every read done; the trailing bytes' check next. -/
def IEnd (m d : MachineData) : Prop :=
  IProg M m d ∧ Got inputW m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.children ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.xmss ∧
      VecOf SignerAt 7804 d.dmem (fa m 168) r.sphincs

/-- **At 1513**: the node's result at 11792. -/
def INR (m d : MachineData) : Prop :=
  ∃ c i o, compiledOf (guestOf m) = some c ∧ decodeW (inputOf m) = some i ∧
    run M.F (nodeIn (M.prog c) i) = some o ∧ NodeAggDefs.OutAt d.dmem (fa m 11792) o

/-- **At 1547**: the claims' bytes at 6384, the proof's at 456. -/
def ITB (m d : MachineData) : Prop :=
  ∃ c i o, compiledOf (guestOf m) = some c ∧ decodeW (inputOf m) = some i ∧
    run M.F (nodeIn (M.prog c) i) = some o ∧ BytesVec d.dmem (fa m 6384) (claimsBytes o) ∧
      BytesVec d.dmem (fa m 456) (proofBytesO o)

/-- **At 1102**: the answer is the error `e`, its index in RAX. -/
def IErr (m : MachineData) (e : Err) (d : MachineData) : Prop :=
  ans M m = .error e ∧ reg d .rax = BitVec.ofNat 64 e.idx

/-- **At 1104**: the answer's word in RBX, the output written on success. -/
def IRet (m d : MachineData) : Prop :=
  reg d .rbx = retW (ans M m) ∧ ∀ out, ans M m = .ok out → BytesAt d.dmem (oP m) out

/-- The contract's goal. -/
def Done (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K M m st.data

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
  Eventually stepX (At k K m 1547 (ITB M m)) st

/-- **The output** (1547): the checks, the writes (`memcpy` twice), the frees and drops; or `OutputTooSmall`. -/
def OutOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 1547 (ITB M m) st →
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

theorem fromTB {st : MachineState} (h : At k K m 1547 (ITB M m) st) : Eventually stepX (Done M K m) st :=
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
