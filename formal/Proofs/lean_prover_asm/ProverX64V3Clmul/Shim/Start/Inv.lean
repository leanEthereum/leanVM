module

public import ProverX64V3Clmul.Shim.Start.Cuts
public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.Shim.Inv
public import ProverX64V3Clmul.Shim.ProgramNew.Contract
public import ProverX64V3Clmul.Shim.Drop.Hints.Spec
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Model.Shim.StartSteps
public import ProverAsm.Model.Shim.Main
public import ProverAsm.Model.End.Repr

/-!
# `start`'s walk: its call, its callees and what its boundary cuts hold

- `SC`: a call of `start`: its code at `k`, its entry state `m0`, the runtime `rt` at `σ₀` with
  `S` bytes of stack for the callees below the frame, the input `x` in `R` with its areas `A` and
  pointers, the output's buffer, the hasher `H` the hint map's contracts use;
- `SHyp`: `StartPre` at the entry with `S + fsz` bytes of stack, and the input's words spelled by
  `A` and its pointers (`InputWith`, the body of `InputAt`);
- `StartCallees`: the callees' contracts, each a field;
- `SBase`: what every cut past phase A holds: the direction flag clear, the runtime with the blocks
  `start` owns (`Rt`, `Shim/Inv.lean`, on `SC.rc`), the input's areas as at the entry;
- the boundary cuts' facts: `PGroup` (phase F's start), `PTail` (phase H's start), `PErrMap` and
  `PErrWit` (the failures), each with an oracle prefix `o` and what `start` leads to on it
  (`Leads`);
- `Final`: the run's end `StartSpecStop` asks: `start`'s return with `StartPostM`, or a stop entry.

A walk between boundary cuts is stated in continuation form: from `At2 … A (PA c) g s`, given
`Eventually (step1 Host.exe) Q` from each cut it may reach, `Eventually (step1 Host.exe) Q s`, for
any `Q`.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy block)
open ProverX64V3Clmul.Shim.Drop (Within)
open LeanVM.Parameters (E)

@[expose] public section

/-! ## The call -/

/-- **A call of `start`**: its code at `k`, its entry state `m0`, the runtime `rt` at `σ₀`, `S`
bytes of stack for its callees below its frame, the input `x` in `R` (its areas `A` and their
pointers), the output's buffer `buf` of `cap` bytes, the hasher `H`, the statics memory `SM` its
callees may write (`StartSMApart`). -/
structure SC where
  k : Nat
  m0 : MachineData
  rt : Runtime
  S : Nat
  σ₀ : RtState
  x : Input
  R : BitVec 64 → Prop
  buf : BitVec 64
  cap : Nat
  H : Hasher
  SM : BitVec 64 → Prop
  A : Areas
  pI : Nat
  pH : Nat
  pA : Nat
  pNB : Nat
  pNL : Nat
  pS : Nat
  pE : Nat
  pV : Nat

namespace SC

/-- The result slot's address. -/
def res (c : SC) : BitVec 64 := reg c.m0 .rdi

/-- The input's address. -/
def inp (c : SC) : BitVec 64 := reg c.m0 .rsi

/-- The output's address. -/
def outp (c : SC) : BitVec 64 := reg c.m0 .rdx

/-- The frame's base: `fsz` below the entry's RSP. -/
def base (c : SC) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 fsz

/-- The callees' stack, the `S` bytes below the frame. -/
def Below (c : SC) (a : BitVec 64) : Prop := InRange (c.base - BitVec.ofNat 64 c.S) c.S a

/-- The outer memory of `start`'s cuts: the runtime's at the entry, the callees' stack, the statics
memory. -/
def Out (c : SC) (a : BitVec 64) : Prop := c.σ₀.own a ∨ c.Below a ∨ c.SM a

/-- The runtime's context (`Shim/Inv.lean`'s `Rt`, `RtNow`, `TodoOk` read its fields `m0`, `rt`,
`S`, `σ₀`). -/
def rc (c : SC) : Ctx := ⟨c.k, c.m0, c.rt, c.S, c.σ₀, c.buf, c.cap⟩

/-- The model's header. -/
def hd (c : SC) : Header := Header.ofInput c.x c.A c.pI c.pH c.pA c.pNB c.pNL c.pS c.pE c.pV

/-- The model's contents. -/
def ct (c : SC) : Contents := Contents.ofAreas c.A

/-- The hint map's address, `608(%rsp)`. -/
def mapA (c : SC) : BitVec 64 := c.base + BitVec.ofNat 64 (slot 608)

/-- The witness's `Vec`'s address, `240(%rsp)`. -/
def witA (c : SC) : BitVec 64 := c.base + BitVec.ofNat 64 (slot 240)

end SC

/-- An area's pointer as `start` keeps it: the input's, or the dangling `dflt` of an empty one. -/
def areaPtr (p n dflt : Nat) : Nat := if n = 0 then dflt else p

/-- **The input's words spelled by `A` and the pointers**: `InputAt`'s body for them. -/
def InputWith (c : SC) : Prop :=
  let d := c.m0.dmem; let A := c.A
  Encodes c.x A ∧
    WordsAt c.R d c.inp
      ([c.pI, A.instructions.length, c.pH, A.hints.length, c.pA, A.armSizes.length,
        c.pNB, (nameBytes A.names).length, c.pNL, A.names.length, c.pS, A.streams.length,
        c.pE, A.entries.length, c.pV, A.values.length, c.x.adv.mainFrame] ++
        publicInputWords c.x.input ++ [c.x.rho]) ∧
    WordArea c.R d c.pI A.instructions.length A.instructions.flatten ∧
    WordArea c.R d c.pH A.hints.length A.hints.flatten ∧
    WordArea c.R d c.pA A.armSizes.length A.armSizes ∧
    ByteArea c.R d c.pNB (nameBytes A.names) ∧
    WordArea c.R d c.pNL A.names.length (A.names.map (·.toUTF8.size)) ∧
    WordArea c.R d c.pS A.streams.length (A.streams.flatMap fun r ↦ [r.1, r.2]) ∧
    WordArea c.R d c.pE A.entries.length A.entries ∧
    WordArea c.R d c.pV A.values.length (A.values.flatMap limbWords)

/-- **`start`'s entry**: `StartPre` with `S + fsz` bytes of stack (the frame and the callees'), the
input's words spelled by `A` and the pointers. -/
structure SHyp [Host] (c : SC) : Prop where
  pre : StartPre c.rt (c.S + fsz) c.SM c.σ₀ c.x c.R c.buf c.cap c.m0
  input : InputWith c

/-! ## The callees -/

/-- `drop_glue::<HashMap<u32, Vec<RHint>>>`'s callees' stack within `S`: its frame and return
address below. -/
abbrev hintsDropS (S : Nat) : Nat := S - (Drop.Hints.hF.P + 8)

/-- **`start`'s callees' contracts**, with `S` bytes of stack, for the hasher `H`, the statics
memory `SM`. -/
structure StartCallees [Host] (rt : Runtime) (S : Nat) (H : Hasher) (SM : BitVec 64 → Prop) :
    Prop where
  /-- The pin's `finish_grow`, for the names' `Vec<&str>` (`vec_with` inlined). -/
  finishGrow : ProverAsm.Runtime.X64.FinishGrow.FgSpec ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym rt S 16
  /-- `vec_with::<Op>`, also the witness's (an identical copy). -/
  vecOp : Callees.VecWith.VwSpec Callees.VecWith.opSym 48 rt S
  vecRHint : Callees.VecWith.VwSpec Callees.VecWith.rhintSym 40 rt S
  vecF192 : Callees.VecWith.VwSpec Callees.VecWith.f192VecSym 24 rt S
  /-- `decode_op`'s code placed at its label (its contract is `DecodeOp.decode_op_spec`). -/
  decodeOpAt : ∃ kd, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code kd ∧
    Kraken.label! "_RNvCs4d0hOShpCcT_17leanvm_prover_pin9decode_op" = Host.addrOf kd
  fromUtf8 : FromUtf8Spec S
  randomState : RandomStateSpec rt S SM
  rehash : HintsRehashSpec H rt S
  insert : HintsInsertSpec H rt S
  decodeHint : DecodeHintSpec rt S
  stringOf : StringOfSpec rt S
  extend : ExtendLimbsSpec rt S
  pushRHint : PushMutSpec ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 rt S
  pushCol : PushMutSpec ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 rt S
  pushElem : PushMutSpec ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 rt S
  optRHintVecDrop : OptRHintVecDropSpec rt S
  rhintVecDrop : RHintVecDropSpec rt S
  f192VecVecDrop : F192VecVecDropSpec rt S
  witnessVecDrop : WitnessVecDropSpec rt S
  hintsDropFits : Drop.Hints.hF.P + 8 ≤ S
  hintsDrop : Drop.Hints.HintsDropSpec rt (hintsDropS S)
  programNew : ProgramNew.ProgramNewSpec rt S
  free : FreeSpec rt S

/-! ## What the cuts hold -/

section
variable [Kraken.Labels]

/-- **The live blocks from the entry's**: every block live at the entry still live, every live
block live at the entry or fresh (`Program::new`'s precondition reads the live set). -/
def LiveFrom (c : SC) (σ : RtState) : Prop :=
  (∀ b ∈ c.σ₀.live, b ∈ σ.live) ∧ ∀ b ∈ σ.live, b ∈ c.σ₀.live ∨ ProverX64V3Clmul.Shim.FreshB c.rc b

/-- **Every cut past phase A**: the direction flag clear; the runtime with the blocks `todo` that
`start` owns, the live set (`LiveFrom`), the entry's threads; the input's areas' bytes that were data memory at the
entry as they were. -/
def SBase (c : SC) (todo : List HeapBlock) (d : MachineData) : Prop :=
  d.df = false ∧
    (∃ σ, ProverX64V3Clmul.Shim.RtNow c.rc σ d.dmem ∧
      ProverX64V3Clmul.Shim.TodoOk c.rc σ todo d.dmem d.dmem ∧ LiveFrom c σ ∧
      SameThreads c.σ₀ σ) ∧
    ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d.dmem.get? p = c.m0.dmem.get? p

/-- The names' `Vec<&str>` (ghosts `30` to `32`) holds `names`, its capacity the names' count,
each name's bytes in the input's areas and data memory at the entry (`from_utf8` gives slices of
the names' bytes). -/
def NamesVec (c : SC) (d : DataMem) (g : Nat → BitVec 64) (names : List String) : Prop :=
  (g 32).toNat = names.length ∧ (g 30).toNat = c.A.names.length ∧ names.length ≤ (g 30).toNat ∧
    16 * (g 30).toNat < 2 ^ 63 ∧ NamesAt d (g 31) names ∧
    ∀ j (h : j < names.length), ∀ i < names[j].toUTF8.size,
      c.R (BitVec.ofNat 64 (fieldOf d (g 31 + BitVec.ofNat 64 (16 * j)) 0) + BitVec.ofNat 64 i) ∧
        (c.m0.dmem.get? (BitVec.ofNat 64 (fieldOf d (g 31 + BitVec.ofNat 64 (16 * j)) 0) +
          BitVec.ofNat 64 i)).isSome

/-- The instructions' `Vec<Op>` (ghosts `33` to `35`) holds `prog`. -/
def OpsVec (d : DataMem) (g : Nat → BitVec 64) (prog : List Op) : Prop :=
  (g 35).toNat = prog.length ∧ VecBody d 48 8 (DecodeOp.OpAt d) (g 33).toNat (g 34).toNat prog

/-- The names' and the instructions' buffers. -/
def nameOpBlocks (g : Nat → BitVec 64) : List HeapBlock :=
  vecBlock 16 (g 30).toNat (g 31).toNat ++ vecBlock 48 (g 33).toNat (g 34).toNat

/-- The areas' words `start` keeps (ghosts `36` to `43`, `50`, `51`): the stream records', value
counts', values', arm sizes' and hint records' pointers (`areaPtr`) and counts. -/
def AreasW (c : SC) (g : Nat → BitVec 64) : Prop :=
  (g 36).toNat = areaPtr c.pS c.A.streams.length 8 ∧ (g 37).toNat = c.A.streams.length ∧
    (g 38).toNat = areaPtr c.pE c.A.entries.length 8 ∧ (g 39).toNat = c.A.entries.length ∧
    (g 40).toNat = areaPtr c.pV c.A.values.length 8 ∧ (g 41).toNat = c.A.values.length ∧
    (g 42).toNat = areaPtr c.pA c.A.armSizes.length 8 ∧ (g 43).toNat = c.A.armSizes.length ∧
    (g 50).toNat = c.A.hints.length ∧ (g 51).toNat = areaPtr c.pH c.A.hints.length 8

/-- **At `group`** (phase F's start): for some oracle prefix `o`, the names `names`, the
instructions `prog` and the count of lists `lists` (`checkPcs`'s), `start` leads to phase F's loop
head on the empty map (`leads_group`); the names', the instructions' and the table's blocks
`start`'s; the hint map an empty table (the static one, or one `reserve_rehash` grew) with room for
`lists` entries, under the keys at `640(%rsp)`; the areas' words. -/
def PGroup (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (lists : Nat)
    (t : RawTable UInt32 VecWords),
    Leads (start c.hd c.ct) o (hintsAt names [] c.ct.hints c.ct.armSizes >>= restF c.hd c.ct names prog) ∧
    checkPcs prog.length c.ct.hints none 0 [] = .ok (lists, []) ∧
    SBase c (nameOpBlocks g ++ block 32 (g 44) t.mask) d ∧
    NamesVec c d.dmem g names ∧ OpsVec d.dmem g prog ∧
    RawTableAtBy 32 hintE d.dmem c.mapA (g 44) t ∧ t.Rep (c.H (g 48) (g 49)) (fun _ ↦ none) ∧
    lists ≤ t.growth ∧ AreasW c g

/-- **The hint map at `a` holds the entries `byPc`** (its table at `a`, `RandomState`'s keys at
`a + 32`): the table well formed (`HintsTableOk`, the drop's) and for some map `mp` (`Rep`), as many
full buckets as entries, the entries' `pc`s distinct and below `2 ^ 32`, each full bucket's key a
`pc` of `byPc` and its `Vec<RHint>` that `pc`'s list. -/
def MapHolds (c : SC) (d : DataMem) (a : BitVec 64) (byPc : List (Nat × List RHint)) : Prop :=
  ∃ (ctrl : BitVec 64) (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords),
    RawTableAtBy 32 hintE d a ctrl t ∧
    t.Rep (c.H (BitVec.ofNat 64 (fieldOf d a 4)) (BitVec.ofNat 64 (fieldOf d a 5))) mp ∧
    HintsTableOk d a ∧ t.items = byPc.length ∧ (byPc.map (·.1)).Nodup ∧ (∀ e ∈ byPc, e.1 < 2 ^ 32) ∧
    ∀ i ≤ t.mask, t.Full i → ∃ e ∈ byPc, (t.key i).toNat = e.1 ∧ (t.val i).2.2 = e.2.length ∧
      VecBody d 40 8 (RHintAt d) (t.val i).1 (t.val i).2.1 e.2

/-- The witness's `Vec` (ghosts `52` to `54`) holds `w`: its elements (`witnessElem` of
`shimRepr`), within its capacity, their shape. -/
def WitVec (d : DataMem) (g : Nat → BitVec 64) (w : List (String × List (List E))) : Prop :=
  SliceAt 48 8 shimRepr.witnessElem d (g 53).toNat w ∧ (g 54).toNat = w.length ∧
    (g 54).toNat ≤ (g 52).toNat ∧ (g 52).toNat < 2 ^ 63 ∧ WitnessShape d (g 53).toNat (g 54).toNat

/-- **At `tail`** (phase H's start): for some oracle prefix `o`, the instructions `prog`, the hint
map's entries `byPc`, the witness `w` and the value counts and values left `es`, `vs`, `start`
leads to `restH`; the names', the instructions', the hint map's and the witness's blocks
`start`'s; the instructions, the hint map holding `byPc`, the witness; the counts left. -/
def PTail (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (es : List Nat) (vs : List (List Nat)),
    Leads (start c.hd c.ct) o (restH c.hd prog byPc (w, es, vs)) ∧
    SBase c (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d ∧
    (g 30).toNat = c.A.names.length ∧ 16 * (g 30).toNat < 2 ^ 63 ∧ OpsVec d.dmem g prog ∧
    MapHolds c d.dmem c.mapA byPc ∧ WitVec d.dmem g w ∧
    (g 39).toNat = es.length ∧ (g 41).toNat = vs.length

/-- **At `errMap`** (a failure with the hint map): for some oracle prefix `o` and status `s` (R15,
ghost `29`), `start` leads to `fail s`; the names', the instructions' and the hint map's blocks
`start`'s; the hint map's table well formed. -/
def PErrMap (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (s : Nat), Leads (start c.hd c.ct) o (fail s) ∧ (g 29).toNat = s ∧ s < 2 ^ 32 ∧
    SBase c (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA) d ∧ HintsTableOk d.dmem c.mapA

/-- **At `errWit`** (a failure with the witness): as `errMap`, and the witness's blocks `wbl`
`start`'s, the ones its drop frees, covering what it reads. -/
def PErrWit (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (s : Nat) (wbl : List HeapBlock), Leads (start c.hd c.ct) o (fail s) ∧
    (g 29).toNat = s ∧ s < 2 ^ 32 ∧ SBase c (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks d.dmem c.mapA ++ wbl) d ∧
    HintsTableOk d.dmem c.mapA ∧ WitnessVecOk d.dmem c.witA ∧
    wbl.map (·.1) = witnessVecFree d.dmem c.witA ∧
    ∀ r ∈ witnessVecReads d.dmem c.witA, ∃ b ∈ wbl, Within r.1 r.2 b.1 b.2

/-- **At `errOps`** (a failure with the instructions' buffer): for some oracle prefix `o` and status
`s` (R15, ghost `29`), `start` leads to `fail s`; the names' and the instructions' buffers
`start`'s. -/
def PErrOps (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (s : Nat), Leads (start c.hd c.ct) o (fail s) ∧ (g 29).toNat = s ∧ s < 2 ^ 32 ∧
    SBase c (nameOpBlocks g) d

/-- **At `errNames`** (a failure with the names' buffer): for some oracle prefix `o` and status `s`
(R15, ghost `29`), `start` leads to `fail s`; the names' buffer `start`'s. -/
def PErrNames (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (s : Nat), Leads (start c.hd c.ct) o (fail s) ∧ (g 29).toNat = s ∧ s < 2 ^ 32 ∧
    SBase c (vecBlock 16 (g 30).toNat (g 31).toNat) d

end

/-- **The run's end** `StartSpecStop` asks of a call of `start` with `S + fsz` bytes of stack: the
return with `StartPostM`, or a stop entry. -/
def Final [Host] (c : SC) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      StartPostM shimRepr c.rt (c.S + fsz) c.SM c.σ₀ c.x c.m0 st.data) ∨ AtStop st

/-- **At a cut of `start`'s walk**, `At2` with its frame, outer memory and no heap part. -/
abbrev AtS [Host] (c : SC) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (s : MachineState) : Prop :=
  At2 c.k c.m0 fsz c.Out (fun _ _ ↦ False) A P g s (rtRel c.σ₀.own)

/-- **Phases F and G's walk** (`group` to `tail`, `errMap` or `errWit`), in continuation form: for
any `Q`, given `Q` eventually from each cut the phases end at, `Q` eventually from `group`. -/
def FGWalk [Host] (c : SC) : Prop :=
  ∀ Q : MachineState → Prop,
    (∀ g s, AtS c tail (PTail c) g s → Eventually (step1 Host.exe) Q s) →
    (∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s) →
    (∀ g s, AtS c errWit (PErrWit c) g s → Eventually (step1 Host.exe) Q s) →
    ∀ g s, AtS c group (PGroup c) g s → Eventually (step1 Host.exe) Q s

end

end ProverX64V3Clmul.Shim.Start
