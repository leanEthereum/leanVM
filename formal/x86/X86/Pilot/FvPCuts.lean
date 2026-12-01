module

public import X86.Pilot.FvPMem
public import X86.Pilot.FvPCalls
public import X86.Code.F.Leanvm_fv_prove

/-!
# `leanvm_fv_prove`: the cuts

The function (`Leanvm_fv_prove`, 1660 directives) is cut where its phases meet and at its outer loops' heads, each cut
holding what the model has computed so far and what every cut keeps (`Body`: RSP `G m`, 19656 below the entry's, the
six saves and the return address, DF, the frame, the data memory). Frame offsets are from `G m`.

- 556 (`IDec`): the guest decoded (`Program::from_bytes`, `Program::from`), the program at 6152;
- 584 (`IChild i`): the children's loop, children `< i` in the vector at 120;
- 1133 (`IX j`): the leanXMSS signers' loop, signers `< j` in the vector at 144;
- 1262 (`IS0`): the leanXMSS signers read; 1279 (`ISp j`): the leanSPHINCS signers' loop, the vector at 168;
- 1480 (`IEnd`): every read done, the trailing bytes' check next;
- 1513 (`INR`): `__aggregate_with` returned, its result at 11792;
- 1547 (`FvPSteps.ITB`): both `to_bytes` returned, the claims' bytes at 6384, the proof's at 456;
- 1102 (`IErr e`): every block freed, the error's index in RAX (the code table's load next);
- 1104 (`IRet`): the answer's word in RBX, the epilogue next.

The steps between them and their composition are `FvPSteps`'s. The cuts' registers and frame words beyond `Body` (the
reader's position, the pending drops) are to be added as the steps are proved.
-/

namespace X86.Pilot.FvPCuts

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Code.F.Leanvm_fv_prove (code)

@[expose] public section

/-! ## A loop over a count -/

/-- From any point `C i` of a loop whose turn reaches `C (i + 1)` or the exit, with `i ≤ N` at every point, the exit
is reached. -/
theorem loopTo [XHostV] {C : Nat → MachineState → Prop} {Q : MachineState → Prop} (N : Nat)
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

/-- The number of variables `decode` checks each child's point against: the decoded guest's (`varsOf`). -/
def vG (m : MachineData) : Nat := ((compiledOf (guestOf m)).map varsOf).getD 0

/-- The inverse rate's byte. -/
def rateR : Rd Nat := do return ((← takeR 1).headD 0).toNat

/-- The reads before the children's turn `i`: the rate, the count, children `< i`. -/
def chPre (v i : Nat) : Rd (Nat × List (ClaimsW × ProofW)) := do
  let _ ← rateR
  let n ← lenR
  return (n, ← loopR (childW v) i [])

/-- The reads before the leanXMSS signers' turn `j`: the rate, the children, the count, signers `< j`. -/
def xPre (v j : Nat) : Rd (List (ClaimsW × ProofW) × Nat × List (List UInt8 × List UInt8 × List UInt8)) := do
  let _ ← rateR
  let cs ← childrenW v
  let n ← lenR
  return (cs, n, ← loopR (signerW 2404) j [])

/-- The reads before the leanSPHINCS count. -/
def s0Pre (v : Nat) : Rd (List (ClaimsW × ProofW) × List (List UInt8 × List UInt8 × List UInt8)) := do
  let _ ← rateR
  let cs ← childrenW v
  return (cs, ← signersW 2404)

/-- The reads before the leanSPHINCS signers' turn `j`. -/
def sPre (v j : Nat) : Rd (List (ClaimsW × ProofW) × List (List UInt8 × List UInt8 × List UInt8) × Nat ×
    List (List UInt8 × List UInt8 × List UInt8)) := do
  let _ ← rateR
  let cs ← childrenW v
  let xs ← signersW 2404
  let n ← lenR
  return (cs, xs, n, ← loopR (signerW 7740) j [])

/-- The counts the loops run to (zero where the reads before them fail). -/
def nCh (m : MachineData) : Nat := match (chPre (vG m) 0).run (inputOf m) with | some ((n, _), _) => n | none => 0
def nX (m : MachineData) : Nat := match (xPre (vG m) 0).run (inputOf m) with | some ((_, n, _), _) => n | none => 0
def nS (m : MachineData) : Nat :=
  match (sPre (vG m) 0).run (inputOf m) with | some ((_, _, n, _), _) => n | none => 0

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
variable [XHostV] [AllocModel]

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
  ∃ c, compiledOf (guestOf m) = some c ∧ ProgAt d.dmem (fa m 6152) (progOf c)

/-- **At 584**: children `< i` read and in the vector at 120, more to read. -/
def IChild (m : MachineData) (i : Nat) (d : MachineData) : Prop :=
  IProg m d ∧ i < nCh m ∧ Got (chPre (vG m) i) m fun r _ => VecOf ChildAt 160 d.dmem (fa m 120) r.2

/-- **At 1133**: the children read, leanXMSS signers `< j` in the vector at 144, more to read. -/
def IX (m : MachineData) (j : Nat) (d : MachineData) : Prop :=
  IProg m d ∧ j < nX m ∧ Got (xPre (vG m) j) m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.1 ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.2.2

/-- **At 1262**: the leanXMSS signers read. -/
def IS0 (m d : MachineData) : Prop :=
  IProg m d ∧ Got (s0Pre (vG m)) m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.1 ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.2

/-- **At 1279**: leanSPHINCS signers `< j` in the vector at 168, more to read. -/
def ISp (m : MachineData) (j : Nat) (d : MachineData) : Prop :=
  IProg m d ∧ j < nS m ∧ Got (sPre (vG m) j) m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.1 ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.2.1 ∧
      VecOf SignerAt 7804 d.dmem (fa m 168) r.2.2.2

/-- **At 1480**: every read done; the trailing bytes' check next. -/
def IEnd (m d : MachineData) : Prop :=
  IProg m d ∧ Got (inputW (vG m)) m fun r _ =>
    VecOf ChildAt 160 d.dmem (fa m 120) r.children ∧ VecOf SignerAt 2468 d.dmem (fa m 144) r.xmss ∧
      VecOf SignerAt 7804 d.dmem (fa m 168) r.sphincs

/-- **At 1513**: the node's result at 11792. -/
def INR (m d : MachineData) : Prop :=
  ∃ c i o, compiledOf (guestOf m) = some c ∧ decodeW (varsOf c) (inputOf m) = some i ∧
    run M.F (guestOfC c) (nodeIn (progOf c) i) = some o ∧ NodeAggDefs.OutAt d.dmem (fa m 11792) o

/-- **At 1102**: the answer is the error `e`, its index in RAX. -/
def IErr (m : MachineData) (e : Err) (d : MachineData) : Prop :=
  ans M m = .error e ∧ reg d .rax = BitVec.ofNat 64 e.idx

/-- **At 1104**: the answer's word in RBX, the output written on success. -/
def IRet (m d : MachineData) : Prop :=
  reg d .rbx = retW (ans M m) ∧ ∀ out, ans M m = .ok out → BytesAt d.dmem (oP m) out

/-- The contract's goal. -/
def Done (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K M m st.data

end

end

end X86.Pilot.FvPCuts
