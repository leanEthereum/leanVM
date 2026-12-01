module

public import X86.Pilot.Prove2Defs
public import X86.Pilot.StackOpenCuts

/-!
# `StableProver::prove`: the cuts and the steps between them

The body (directives of `X86.Code.F.Prove_2`), one step per phase callee, each from the return of one to the return
of the next:

1. **`ExecOk`** (0 to 31): the statement copied to frame 856, the rate checked (`InvalidRate`), `execute_scalars`.
2. **`LayoutOk`** (31 to 150): the run's result moved to frame 1824 (`memcpy`), the unconstrained reads refused
   (`UnconstrainedReads`: the vector moved into the result, the run's other blocks freed, `Trace`'s drop glue),
   `log2_strict_usize` twice (`ud2`), `row_counts` (six `div`s by the switch table), `layout_of`.
3. **`BuildOk`** (150 to 240): the size checked (`WitnessOutOfRange`: `Layout`'s and the run's drops),
   `committed_size`, the `Stats`' words, `build`.
4. **`CommitOk`** (240 to 361): `drop(exec)` (`memcpy`, `free`s, `Trace`'s drop glue), `ProverState::new` at frame
   1536 (`keccak_f`, `memcpy`), `announce_public` (eight `add_scalar`s), `pcs::commit`.
5. **`BalanceOk`** (361 to 518): `Witness::columns` (`malloc`, 174 slices, `grow_amortized`, `ud2`s),
   `prove_balance`.
6. **`XiOk`** (518 to 545): `xi_form_base`, the grind, `xi` (`sample`), `powers`.
7. **`TableOk`** (545 to 940): `airs` (`__rust_alloc`, the tables' forms by `add_term`, `add_product`; the bus's by
   `Formula::new`, `field::mul`, `add_product`, `add_term`; `free`s), `constraints::prove`, the airs and the columns
   dropped, the bus moved to frame 512 (`memcpy`), `w.virt` taken and freed.
8. **`ClaimsOk`** (940 to 952): `r_pi` (`sample`), `finish_claims`.
9. **`KeccakOk`** (952 to 1085): `keccak_output_claim` (`__rust_alloc`, `memcpy`), `Witness::from_committed`
   (`malloc`, the pool's `run_blocks`), `Witness::prove`.
10. **`OpenOk`** (1085 to 1156): the blocks freed, `into_pcs_claims` (`malloc`, `grow_amortized`), `pcs::open`.
11. **`FinOk`** (1156 to the return): `into_proof`, `Ok` written, the frees, `Layout`'s drop glue.

A cut keeps `Body` (the frame, the caller's words, what is written, the registry) and, before the transcript starts,
the run's values; from step 4 on, the rest of the model's program from the transcript in memory (`ContR`). Frame
offsets are from `B m`, RSP in the body; the objects' offsets are read from the listing, to be confirmed by each
step's proof.
-/

namespace X86.Pilot.Prove2Cuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.Prove2Model
  X86.Pilot.Prove2Defs
open X86.Pilot.StackOpenDefs (at' wsAt vecE claimAt psOf PSOk)
open X86.Pilot.StackOpenHead (StBytes MkBytes)
open X86.Pilot.StackOpenModel hiding Callees

@[expose] public section

/-! ## The run's values -/

variable [AllocModel] (C : Callees) (R : Rep C)

/-- The program and the witness at the entry. -/
def xOf (m : MachineData) : C.In := R.inOf m.dmem (progP m) (witP m) (witN m)

/-- `log_mem`. -/
def logMem (e : C.Ex) : Nat := Nat.log2 (C.memLen e)

/-- The layout `layout_of` returns. -/
def laOf (m : MachineData) (e : C.Ex) : C.La :=
  C.layoutOf (Nat.log2 (progLenOf m)) (logMem C e) (rowCounts (C.rowLens e))

/-- The witness `build` returns. -/
def wOf (m : MachineData) (e : C.Ex) : C.Wt := C.build (xOf C R m) e (laOf C m e)

/-- The `Stats`. -/
def stOf (m : MachineData) (e : C.Ex) : Stats :=
  ⟨C.cycles e, C.rows (laOf C m e), committedSize (C.places (laOf C m e)), C.memUsed e⟩

/-- The run ran: the rate valid, `execute_scalars` returned `e`. -/
structure Ran (m : MachineData) (e : C.Ex) : Prop where
  rate : 1 ≤ rateOf m ∧ rateOf m ≤ 4
  ex : C.exec (xOf C R m) (piOf m) = some e

/-- Past the size checks: no unconstrained read, the memory and the bytecode powers of two, `mu` at most 30. -/
structure Sized (m : MachineData) (e : C.Ex) : Prop where
  ran : Ran C R m e
  unread : C.unread e = []
  p2 : IsPow2 (C.memLen e) ∧ IsPow2 (progLenOf m)
  mu : ¬30 < C.mu (laOf C m e)

/-- What a cut keeps of the transcript: the run of `rest` from `σ` ends, and each end is one of `whole`'s from
`s0`. -/
def ContR (whole : Mv Res) (s0 : PS) (rest : Mv Res) (σ : PS) : Prop :=
  (∃ r s', Runs rest σ r s') ∧ ∀ r s', Runs rest σ r s' → Runs whole s0 r s'

/-! ## What every cut keeps -/

section
variable [XHostV]

/-- **What every cut keeps** (relative to the entry `m`, `K` bytes of the callees' stack): RSP at `B m`; the caller's
words, DF and data memory (`CallFrame`); only `Wr` written; the registry's entries at the entry's data bytes. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m
  cf : CallFrame m (B m) (svWs m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr K m)
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

/-- The `Stats`' words: `cycles` at 336, `memory_used` at 344, `total_committed` at 352, `table_heights` from 1488. -/
def StatsW (d : DataMem) (b : BitVec 64) (st : Stats) : Prop :=
  (word d (at' b 336)).toNat = st.cycles ∧ (word d (at' b 344)).toNat = st.memUsed ∧
    (word d (at' b 352)).toNat = st.committed ∧ ∀ t < 6, (word d (at' b (1488 + 8 * t))).toNat = st.heights.getD t 0

/-- **An object at frame offset `o`** (`n` bytes): its representation there; the bytes it reads data memory, off the
registry, in its slot or off the stack. -/
structure ObjAt {α : Type} (K : Nat) (m : MachineData) (ob : Obj α) (d : DataMem) (o n : Nat) (x : α) : Prop where
  at_ : ob.at_ d (at' (B m) o) x
  foot : ∀ q, ob.foot d (at' (B m) o) x q → (d.get? q).isSome ∧ ¬InRange base size q ∧
    (InRange (at' (B m) o) n q ∨ ¬InRange (Stack K m).1 (Stack K m).2 q)

/-- **The transcript's vectors' bytes** (the stream's and the hints', `StBytes`, `MkBytes`): data memory, off the
registry, in the headers (in the frame) or off the stack. -/
def PsHeap (K : Nat) (m : MachineData) (d : DataMem) (p : BitVec 64) : Prop :=
  ∀ q, (StBytes d p q ∨ MkBytes d p q) → (d.get? q).isSome ∧ ¬InRange base size q ∧
    (InRange (at' p 232) 48 q ∨ ¬InRange (Stack K m).1 (Stack K m).2 q)

/-- The transcript from frame 1536 on: the rest `rest` of the model, the prover state's vectors well formed and
apart (`PsHeap`). -/
def TrAt (K : Nat) (m : MachineData) (rest : Mv Res) (st : MachineState) : Prop :=
  ContR (whole C R m) (ps0 m) rest (psOf st.data.dmem (at' (B m) 1536)) ∧ PSOk st.data.dmem (at' (B m) 1536) ∧
    PsHeap K m st.data.dmem (at' (B m) 1536)

/-- `StackClaim`s at `p`. -/
def claimsAt (d : DataMem) (p : BitVec 64) (n : Nat) : List Claim :=
  (List.range n).map fun i => claimAt d (at' p (32 * i))

/-- `Openings` at `p` (48 bytes): `inputs` at 0, `outputs` at 24 (`None` the niche `-1`). -/
def OpeningsAt (d : DataMem) (p : BitVec 64) (o : Openings) : Prop :=
  VecAt d p 16 ∧ vecE d p = o.inputs ∧
    match o.outputs with
    | none => word d (at' p 24) = BitVec.allOnes 64
    | some q => word d (at' p 24) ≠ BitVec.allOnes 64 ∧ VecAt d (at' p 24) 16 ∧ vecE d (at' p 24) = q

/-! ## The cuts -/

/-- **Cut 31**, back from `execute_scalars`: its `Execution` `e` at frame 1176 (its address in RBX); the result in
R12, the program in RBP, the rate in R14; the statement's words at 856. -/
structure At31 (K k : Nat) (m : MachineData) (e : C.Ex) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  bd : Body K m st
  ran : Ran C R m e
  exAt : ObjAt K m R.ex st.data.dmem 1176 248 e
  rbx : reg st.data .rbx = at' (B m) 1176
  r12 : reg st.data .r12 = outP m
  rbp : reg st.data .rbp = progP m
  r14 : reg st.data .r14 = reg m .r9
  pw : wsAt st.data.dmem (at' (B m) 856) 4 = pwOf m

/-- **Cut 150**, back from `layout_of`: the run at frame 1824 (its first word in R13), the layout at 2072; `log_mem`
in R15. -/
structure At150 (K k : Nat) (m : MachineData) (e : C.Ex) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 150)
  bd : Body K m st
  ran : Ran C R m e
  unread : C.unread e = []
  p2 : IsPow2 (C.memLen e) ∧ IsPow2 (progLenOf m)
  exAt : ObjAt K m R.ex st.data.dmem 1824 248 e
  laAt : ObjAt K m R.la st.data.dmem 2072 208 (laOf C m e)
  r12 : reg st.data .r12 = outP m
  rbp : reg st.data .rbp = progP m
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = BitVec.ofNat 64 (logMem C e)
  r13 : reg st.data .r13 = word st.data.dmem (at' (B m) 1824)
  pw : wsAt st.data.dmem (at' (B m) 856) 4 = pwOf m

/-- **Cut 240**, back from `build`: the witness at frame 888, the run still at 1824; the `Stats`' words; the result's
address at 360. -/
structure At240 (K k : Nat) (m : MachineData) (e : C.Ex) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 240)
  bd : Body K m st
  sz : Sized C R m e
  wtAt : ObjAt K m R.wt st.data.dmem 888 288 (wOf C R m e)
  exAt : ObjAt K m R.ex st.data.dmem 1824 248 e
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m
  rbp : reg st.data .rbp = progP m
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = BitVec.ofNat 64 (logMem C e)
  pw : wsAt st.data.dmem (at' (B m) 856) 4 = pwOf m

/-- **Cut 361**, back from `pcs::commit`: the commitment at frame 2280; the rest from the bus on. -/
structure At361 (K k : Nat) (m : MachineData) (e : C.Ex) (cm : C.Cm) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 361)
  bd : Body K m st
  sz : Sized C R m e
  tr : TrAt C R K m (restCommit C (xOf C R m) cm (wOf C R m e) (stOf C m e)) st
  cmAt : ObjAt K m R.cm st.data.dmem 2280 112 cm
  wtAt : ObjAt K m R.wt st.data.dmem 888 288 (wOf C R m e)
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m
  rbp : reg st.data .rbp = progP m

/-- **Cut 518**, back from `prove_balance`: the bus proof at frame 1176; the columns' buffer (its pointer at 144,
its capacity at 384); the prover state's address in RBX; the rest from the grind on. -/
structure At518 (K k : Nat) (m : MachineData) (e : C.Ex) (cm : C.Cm) (bu : C.Bu) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 518)
  bd : Body K m st
  sz : Sized C R m e
  tr : TrAt C R K m (restBus C cm (wOf C R m e) bu (stOf C m e)) st
  rbx : reg st.data .rbx = at' (B m) 1536
  buAt : ObjAt K m R.bu st.data.dmem 1176 312 bu
  cmAt : ObjAt K m R.cm st.data.dmem 2280 112 cm
  wtAt : ObjAt K m R.wt st.data.dmem 888 288 (wOf C R m e)
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m

/-- **Cut 545**, back from `powers`: `xi`'s five powers at frame 288; the prover state's address in RBX; the rest from
the table sumcheck on. -/
structure At545 (K k : Nat) (m : MachineData) (e : C.Ex) (cm : C.Cm) (bu : C.Bu) (xi : V) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 545)
  bd : Body K m st
  sz : Sized C R m e
  tr : TrAt C R K m (restXi C cm (wOf C R m e) bu xi (stOf C m e)) st
  rbx : reg st.data .rbx = at' (B m) 1536
  pows : VecAt st.data.dmem (at' (B m) 288) 16 ∧ vecE st.data.dmem (at' (B m) 288) = powersE xi (xiBase + 3)
  buAt : ObjAt K m R.bu st.data.dmem 1176 312 bu
  cmAt : ObjAt K m R.cm st.data.dmem 2280 112 cm
  wtAt : ObjAt K m R.wt st.data.dmem 888 288 (wOf C R m e)
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m

/-- **Cut 940**, the airs and the columns dropped, the bus at frame 512, `w.virt` freed: the table sumcheck's claims
at 464; the rest from `r_pi` on. -/
structure At940 (K k : Nat) (m : MachineData) (e : C.Ex) (cm : C.Cm) (bu : C.Bu) (cl : C.Cl) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 940)
  bd : Body K m st
  sz : Sized C R m e
  tr : TrAt C R K m (restClaims C cm (C.noVirt (wOf C R m e)) bu cl (stOf C m e)) st
  clAt : ObjAt K m R.cl st.data.dmem 464 48 cl
  buAt : ObjAt K m R.bu st.data.dmem 512 312 bu
  cmAt : ObjAt K m R.cm st.data.dmem 2280 112 cm
  wtAt : ObjAt K m R.wt st.data.dmem 888 288 (C.noVirt (wOf C R m e))
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m

/-- **Cut 952**, back from `finish_claims`: the slots at frame 168 (`r_pi`'s); the rest from the Keccak reduction
on. -/
structure At952 (K k : Nat) (m : MachineData) (e : C.Ex) (cm : C.Cm) (bu : C.Bu) (cl : C.Cl) (rpi : V)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 952)
  bd : Body K m st
  sz : Sized C R m e
  tr : TrAt C R K m (restSlots C cm (C.noVirt (wOf C R m e)) cl (C.slots (C.noVirt (wOf C R m e)) bu cl rpi)
    (stOf C m e)) st
  slV : VecAt st.data.dmem (at' (B m) 168) 32
  sl : claimsAt st.data.dmem (ptrAt st.data.dmem (at' (B m) 168)) (lenAt st.data.dmem (at' (B m) 168)) =
    C.slots (C.noVirt (wOf C R m e)) bu cl rpi
  clAt : ObjAt K m R.cl st.data.dmem 464 48 cl
  buAt : ObjAt K m R.bu st.data.dmem 512 312 bu
  cmAt : ObjAt K m R.cm st.data.dmem 2280 112 cm
  wtAt : ObjAt K m R.wt st.data.dmem 888 288 (C.noVirt (wOf C R m e))
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m

/-- **Cut 1085**, back from `Witness::prove`: its `Openings` at frame 288; the slots at 168; the rest the opening. -/
structure At1085 (K k : Nat) (m : MachineData) (e : C.Ex) (cm : C.Cm) (bu : C.Bu) (cl : C.Cl) (rpi : V)
    (o : Openings) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1085)
  bd : Body K m st
  sz : Sized C R m e
  tr : TrAt C R K m (restOpen C cm (C.noVirt (wOf C R m e))
    (C.slots (C.noVirt (wOf C R m e)) bu cl rpi ++ (intoPcs o (C.qOff (C.noVirt (wOf C R m e)))).1)
    (intoPcs o (C.qOff (C.noVirt (wOf C R m e)))).2 (stOf C m e)) st
  opAt : OpeningsAt st.data.dmem (at' (B m) 288) o
  slV : VecAt st.data.dmem (at' (B m) 168) 32
  sl : claimsAt st.data.dmem (ptrAt st.data.dmem (at' (B m) 168)) (lenAt st.data.dmem (at' (B m) 168)) =
    C.slots (C.noVirt (wOf C R m e)) bu cl rpi
  buAt : ObjAt K m R.bu st.data.dmem 512 312 bu
  cmAt : ObjAt K m R.cm st.data.dmem 2280 112 cm
  wtAt : ObjAt K m R.wt st.data.dmem 888 288 (C.noVirt (wOf C R m e))
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m

/-- **Cut 1156**, back from `pcs::open`: the transcript done; the result's address at 360. -/
structure At1156 (K k : Nat) (m : MachineData) (e : C.Ex) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1156)
  bd : Body K m st
  sz : Sized C R m e
  tr : TrAt C R K m (.ret (.ok (stOf C m e))) st
  stats : StatsW st.data.dmem (B m) (stOf C m e)
  out : word st.data.dmem (at' (B m) 360) = outP m

/-- The return: `Spec`'s goal. -/
def Ret (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post C R K m st.data

/-! ## The steps -/

/-- **`execute_scalars`** (0 to 31), or `InvalidRate`. -/
def ExecOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m →
    Eventually stepX (fun st => (∃ e, At31 C R K k m e st) ∨ Ret C R K m st) ⟨m, Host.addrOf k⟩

/-- **`layout_of`** (31 to 150), or `UnconstrainedReads`. -/
def LayoutOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e st, At31 C R K k m e st →
    Eventually stepX (fun st' => At150 C R K k m e st' ∨ Ret C R K m st') st

/-- **`build`** (150 to 240), or `WitnessOutOfRange`. -/
def BuildOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e st, At150 C R K k m e st →
    Eventually stepX (fun st' => At240 C R K k m e st' ∨ Ret C R K m st') st

/-- **`pcs::commit`** (240 to 361): the run dropped, the transcript seeded, the sizes announced, the commitment. -/
def CommitOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e st, At240 C R K k m e st →
    Eventually stepX (fun st' => ∃ cm, At361 C R K k m e cm st') st

/-- **`prove_balance`** (361 to 518): the columns, the bus. -/
def BalanceOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e cm st, At361 C R K k m e cm st →
    Eventually stepX (fun st' => ∃ bu, At518 C R K k m e cm bu st') st

/-- **`powers`** (518 to 545): the grind, `xi`, its powers. -/
def XiOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e cm bu st, At518 C R K k m e cm bu st →
    Eventually stepX (fun st' => ∃ xi, At545 C R K k m e cm bu xi st') st

/-- **`constraints::prove`** (545 to 940): the airs, the table sumcheck, the drops. -/
def TableOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e cm bu xi st, At545 C R K k m e cm bu xi st →
    Eventually stepX (fun st' => ∃ cl, At940 C R K k m e cm bu cl st') st

/-- **`finish_claims`** (940 to 952): `r_pi`, the slots. -/
def ClaimsOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e cm bu cl st, At940 C R K k m e cm bu cl st →
    Eventually stepX (fun st' => ∃ rpi, At952 C R K k m e cm bu cl rpi st') st

/-- **`Witness::prove`** (952 to 1085): the Keccak claim, the witness rebuilt by the pool, the reduction. -/
def KeccakOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e cm bu cl rpi st, At952 C R K k m e cm bu cl rpi st →
    Eventually stepX (fun st' => ∃ o, At1085 C R K k m e cm bu cl rpi o st') st

/-- **`pcs::open`** (1085 to 1156): the claims assembled, the opening. -/
def OpenOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e cm bu cl rpi o st, At1085 C R K k m e cm bu cl rpi o st →
    Eventually stepX (At1156 C R K k m e) st

/-- **The end** (1156 to the return): the result, the frees, the pops. -/
def FinOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ e st, At1156 C R K k m e st → Eventually stepX (Ret C R K m) st

/-- **The eleven steps.** -/
structure Steps (K k : Nat) : Prop where
  exec : ExecOk C R K k
  layout : LayoutOk C R K k
  build : BuildOk C R K k
  commit : CommitOk C R K k
  balance : BalanceOk C R K k
  xi : XiOk C R K k
  table : TableOk C R K k
  claims : ClaimsOk C R K k
  keccak : KeccakOk C R K k
  open_ : OpenOk C R K k
  fin : FinOk C R K k

end

end

end X86.Pilot.Prove2Cuts
