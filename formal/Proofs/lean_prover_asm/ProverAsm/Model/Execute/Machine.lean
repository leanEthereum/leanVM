module

public import ProverAsm.Model.Execute.Model

/-!
# The interpreter over a machine

The Rust's `walk` is generic over its machine (`trait Machine`, `execute.rs:494`): memory
(`walk::<Mem>`) or a segment (`walk::<Segment>`, `cpu/segments.rs`). `Machine` is that trait, and
`runHintM`, `runOpM`, `stepAtM`, `walkStepM` and `walkM` are the interpreter over it, for the
segment executor's model. `Mem T` is an instance, and on it each is the `Mem` interpreter of
`ProverAsm.Model.Execute.Model` (`runHint_eq_M`, `runOp_eq_M`, `stepAt_eq_M`, `walkStep_eq_M`,
`walk_eq_M`), whose proofs then hold of `walk::<Mem>`. The trait's `at_pc` and `hint`, which only
name a conflict's site, are not modelled; `row` takes the table only.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-- `trait Machine` (`execute.rs:494`): what the interpreter reads and writes. -/
class Machine (M : Type) where
  /-- Cover cell `idx`. -/
  ensure : M → Nat → M
  /-- Whether a cell is written, when a hint or an instruction decides on it. -/
  written : M → Nat → Bool × M
  /-- A hint's read. -/
  get : M → Nat → E × M
  /-- An instruction's read: the word, the access count before it, the machine after. -/
  read : M → Nat → E × Nat × M
  /-- Write-once store. -/
  put : M → Nat → E → Except Fault M
  /-- Read the access count and advance it. -/
  bump : M → Nat → Nat × M
  /-- `DEREF` in cell mode. -/
  derefCell : M → Nat → Nat → Except Fault M
  /-- The counts read since the last call went to a row of table `t`. -/
  row : M → Nat → M := fun m _ ↦ m
  /-- Whether the walk has to stop. -/
  abandoned : M → Bool := fun _ ↦ false
  gNote : M → Nat → M
  gGrow : M → Nat → M
  gPow : M → Nat → K × M
  gLogBelow : M → K → Nat → Option Nat × M

namespace Machine

variable {M : Type} [Machine M]

/-- `Machine::put_counted`. -/
def putCounted (m : M) (c : Nat) (v : E) : Except Fault (Nat × M) := do
  let m ← put m c v
  pure (bump m c)

/-- `g_log_below`, or `fault` where there is no logarithm. -/
def gLogOr (m : M) (x : K) (bound : Nat) (fault : Fault) : Except Fault (Nat × M) :=
  match gLogBelow m x bound with
  | (some k, m) => pure (k, m)
  | (none, _) => throw fault

end Machine

/-- `walk::<Mem>`'s machine. -/
instance {T : Type} [GPowTable T] : Machine (Mem T) where
  ensure := Mem.ensure
  written m c := (m.isWritten c, m)
  get m c := (m.word c, m)
  read := Mem.read
  put := Mem.put
  bump := Mem.bump
  derefCell := Mem.derefCell
  gNote := Mem.gNote
  gGrow := Mem.gGrow
  gPow m k := (m.gPow k, m)
  gLogBelow := Mem.gLogBelow

section Generic

variable {M : Type} [Machine M]

/-- `heap_base` over a machine (`heapBase_eq_M`). -/
def heapBaseM (m : M) (cell : Nat) : Except Fault (Nat × M) := do
  let (w, m) := Machine.get m cell
  let p ← inK w
  Machine.gLogOr m p maxCells (.notAGPower p)

/-- `bits_base` over a machine (`bitsBase_eq_M`). -/
def bitsBaseM (m : M) (fp : Nat) (dest : Exec.BitsDest) (len : Nat) :
    Except Fault (Nat × M) :=
  match dest with
  | .stack base => return (← runAt fp base len, m)
  | .heap ptr => do
    let (h, m) ← heapBaseM m (← cellAt fp ptr)
    return (← runAt h 0 len, m)

/-- `putRun` over a machine (`putRun_eq_M`). -/
def putRunM (m : M) (b : Nat) (vs : List E) : Except Fault (M) :=
  vs.zipIdx.foldlM (fun m (v, k) ↦ Machine.put m (b + k) v) m

/-- `putEach` over a machine (`putEach_eq_M`). -/
def putEachM (m : M) (b n : Nat) (f : Nat → E) : Except Fault (M) :=
  (List.range n).foldlM (fun m j ↦ Machine.put m (b + j) (f j)) m

/-- An allocation over a machine (`allocate_eq_M`). -/
def allocateM (m : M) (r : Run) (ptr size : Nat) : Except Fault (M × Run) := do
  let cell ← cellAt r.fp ptr
  let base := r.nextFree
  let nextFree ← runAt base size 0
  let m := Machine.gGrow m nextFree
  let m := Machine.gNote m base
  let m := if base < nextFree then Machine.ensure m (nextFree - 1) else m
  let (p, m) := Machine.gPow m base
  let m ← Machine.put m cell (ofK p)
  pure (m, { r with nextFree })

/-- The words of the cells `cs`, read in order with `Machine.get` (`getsM_mem`). -/
def getsM (m : M) : List Nat → List E × M
  | [] => ([], m)
  | c :: cs =>
    let (v, m) := Machine.get m c
    let (vs, m) := getsM m cs
    (v :: vs, m)

/-- `Log2Ceil`'s word over a machine: bit `j` set where cell `b + j` is nonzero, the cells read
in order (`log2CeilWordM_mem`). -/
def log2CeilWordM (m : M) (b nbits : Nat) : Nat × M :=
  (List.range nbits).foldl (fun (w, m) j ↦
    let (v, m) := Machine.get m (b + j)
    (if v = 0 then w else w ||| 1 <<< j, m)) (0, m)


/-- A hint over a machine (`execute.rs:1004-1211`; `runHint_eq_M`). -/
def runHintM (m : M) (r : Run) (h : RHint) (sid : Nat) : Except Fault (M × Run) :=
  let fp := r.fp
  match h with
  | .frameAddress offset => do
    let c ← cellAt fp offset
    pure (Machine.gNote m c, r)
  | .cellAddress ptr cell => do
    let c ← cellAt fp cell
    let m := Machine.gGrow m c
    let (a, m) := Machine.gPow m c
    let p ← cellAt fp ptr
    pure (← Machine.put m p (ofK a), r)
  | .alloc ptr size => allocateM m r ptr size
  | .allocFrames ptr size stop startInverse tail => do
    let (w, m) := Machine.get m (← cellAt fp stop)
    let span := (← inK w) * startInverse
    if span = 0 then throw (.notAGPower span)
    let (n, m) ← Machine.gLogOr m span maxCells (.notAGPower span)
    if size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32 then allocateM m r ptr (size * n + tail)
    else throw .outOfMemory
  | .allocDyn ptr size => do
    let (w, m) := Machine.get m (← cellAt fp size)
    let sz ← inK w
    let (n, m) ← Machine.gLogOr m sz maxCells (.notAGPower sz)
    allocateM m r ptr n
  | .allocArm ptr sel sizes => do
    let (w, m) := Machine.get m (← cellAt fp sel)
    let x ← inK w
    let (k, m) ← Machine.gLogOr m x maxCells (.notAGPower x)
    let some n := sizes[k]? | throw (.notAGPower x)
    allocateM m r ptr n
  | .print cell => do
    -- The word is only printed.
    let c ← cellAt fp cell
    let (w, m) := Machine.written m c
    if w then pure ((Machine.get m c).2, r) else pure (m, r)
  | .witnessStack _ base len => do
    let b ← runAt fp base len
    let (vs, streams) ← popStream r.streams sid len
    pure (← putRunM m b vs, { r with streams })
  | .witnessHeap _ ptr lo len => do
    let (h, m) ← heapBaseM m (← cellAt fp ptr)
    let b ← runAt h lo len
    let (vs, streams) ← popStream r.streams sid len
    pure (← putRunM m b vs, { r with streams })
  | .log2Ceil bits dst nbits floor => do
    let (b, m) ← bitsBaseM m fp bits nbits
    let (word, m) := log2CeilWordM m b nbits
    -- `u128::BITS - (word - 1).leading_zeros()`.
    let cl := if word ≤ 1 then 0 else Nat.log2 (word - 1) + 1
    let d ← cellAt fp dst
    pure (← Machine.put m d (ofK (g ^ max cl floor)), r)
  | .bitDecompose value bits nbits => do
    let (v, m) := Machine.get m (← cellAt fp value)
    let (bb, m) ← bitsBaseM m fp bits nbits
    pure (← putEachM m bb nbits fun j ↦ wordOf (wordBit v j), r)
  | .bitDecomposeExp value bits nbits => do
    let (w, m) := Machine.get m (← cellAt fp value)
    let x ← inK w
    let some n := Exec.boundedDlog x nbits | throw (.notAGPower x)
    let (bb, m) ← bitsBaseM m fp bits nbits
    pure (← putEachM m bb nbits fun j ↦ wordOf (n >>> j &&& 1), r)
  | .windowsExp value dest pos start width count => do
    let (v, m) := Machine.get m (← cellAt fp value)
    let (bb, m) ← bitsBaseM m fp dest (min (pos + count) (2 ^ 32 - 1))
    pure (← putEachM m (bb + pos) count fun i ↦ ofK (g ^ window v start width i), r)
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => do
    let (w, m) := Machine.get m (← cellAt fp value)
    let x ← inK w
    let some n := Exec.boundedDlog x nbits | throw (.notAGPower x)
    let (s, m) ← match startCell with
      | none => pure (start, m)
      | some c => do
        let (w, m) := Machine.get m (← cellAt fp c)
        let y ← inK w
        let some s := Exec.boundedDlog y 7 | throw (.notAGPower y)
        pure (s, m)
    let (bb, m) ← bitsBaseM m fp dst ndigits
    let mask := 2 ^ digitBits - 1
    pure (← putEachM m bb ndigits fun j ↦
      let fr := s + digitBits * j
      ofK (g ^ if 128 ≤ fr then 0 else n >>> fr &&& mask), r)
  | .fieldLimbs value base len => do
    let (v, m) := Machine.get m (← cellAt fp value)
    let b ← runAt fp base len
    pure (← putEachM m b len fun j ↦ ofK ([v.c0, v.c1, v.c2].getD j 0), r)
  | .inverse value dst => do
    let (v, m) := Machine.get m (← cellAt fp value)
    let d ← cellAt fp dst
    pure (← Machine.put m d (if v = 0 then 0 else v⁻¹), r)


/-- `XOR` and `MUL` over a machine, the row recorded in table `0` or `1` (`runArith_eq_M`). -/
def runArithM (isXor : Bool) (m : M) (r : Run) (a b c : Nat) : Except Fault (M × Run) := do
  let fp := r.fp
  let aa ← cellAt fp a
  let ab ← cellAt fp b
  let ac ← cellAt fp c
  let m ← if isXor then pure m else
    let (wc, m) := Machine.written m ac
    if wc then
      let (ha, m) := Machine.written m aa
      let (hb, m) := Machine.written m ab
      if ha != hb then do
        let (vk, m) := Machine.get m (if ha then aa else ab)
        if vk = 0 then throw .backSolveThroughZero
        let (vc, m) := Machine.get m ac
        Machine.put m (if ha then ab else aa) (vc * vk⁻¹)
      else pure m
    else pure m
  let (va, _, m) := Machine.read m aa
  let (vb, _, m) := Machine.read m ab
  let (_, m) ← Machine.putCounted m ac (if isXor then va + vb else va * vb)
  let m := Machine.row m (if isXor then 0 else 1)
  pure (m, { r with pc := r.pc + 1 })

/-- `KECCAK`'s reads over a machine (`keccakReads_eq_M`). -/
def keccakReadsM (m : M) : List Nat → Except Fault (List (K × K) × M)
  | [] => pure ([], m)
  | c :: cs => do
    let (w, _, m) := Machine.read m c
    if w.c2 ≠ 0 then throw .keccakInput
    let (ws, m) ← keccakReadsM m cs
    pure ((w.c0, w.c1) :: ws, m)

/-- `KECCAK`'s writes over a machine (`keccakWrite_eq_M`). -/
def keccakWriteM (m : M) (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    Except Fault (M) :=
  match flags.place with
  | some c => do
    let outs ← (List.range flags.written).mapM fun j ↦ cellAt base j
    let (words, m) := getsM m outs
    let prior := words.map fun w ↦ (w.c0, w.c1)
    (outs.zip (placeValue prior output c)).foldlM
      (fun m (a, (w0, w1)) ↦ do let (_, m) ← Machine.putCounted m a (E.ofLimbs w0 w1 0); pure m) m
  | none => (List.range flags.written).foldlM (fun m j ↦ do
      let (_, m) ← Machine.putCounted m (← cellAt base j)
        (cellsOfState output flags.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)
      pure m) m

/-- An instruction over a machine (`execute.rs:1216-1450`), its row recorded in the table of its opcode (`RowSet`'s order: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`) where the Rust calls `Machine::row` (`runOp_eq_M`). -/
def runOpM (plan : Plan) (ks : Array KeccakState) (m : M) (r : Run) :
    Op → Except Fault (M × Run × Array KeccakState)
  | .xor a b c => do
    let (m, r) ← runArithM true m r a b c
    pure (m, r, ks)
  | .mul a b c => do
    let (m, r) ← runArithM false m r a b c
    pure (m, r, ks)
  | .set o k => do
    let (_, m) ← Machine.putCounted m (← cellAt r.fp o) k
    let m := Machine.row m 2
    pure (m, { r with pc := r.pc + 1 }, ks)
  | .deref o1 o2 o3 mode => do
    let fp := r.fp
    let a1 ← cellAt fp o1
    let (p, _, m) := Machine.read m a1
    let some pAddr := asBase p | throw (.wildPointer p)
    let (a2, m) ← match Machine.gLogBelow m pAddr maxCells with
      | (some b, m) =>
        if b + o2 < maxCells then pure (b + o2, m)
        else Machine.gLogOr m (pAddr * g ^ o2) maxCells (.wildPointer p)
      | (none, m) => Machine.gLogOr m (pAddr * g ^ o2) maxCells (.wildPointer p)
    let a3 ← cellAt fp o3
    let m ← match mode with
      | .cell => Machine.derefCell m a2 a3
      | .pc =>
        let (v, m) := Machine.gPow (Machine.gNote m (r.pc + 2)) (r.pc + 2)
        Machine.put m a2 (ofK v)
      | .fp =>
        let (v, m) := Machine.gPow (Machine.gNote m fp) fp
        Machine.put m a2 (ofK v)
    let (_, m) := Machine.bump m a2
    let (_, m) := Machine.bump m a3
    let m := Machine.row m 3
    pure (m, { r with pc := r.pc + 1 }, ks)
  | .jump oc od of => do
    let fp := r.fp
    let ac ← cellAt fp oc
    let ad ← cellAt fp od
    let af ← cellAt fp of
    let (vc, _, m) := Machine.read m ac
    let c ← inK vc
    let (vd, _, m) := Machine.read m ad
    let d ← inK vd
    let (vf, _, m) := Machine.read m af
    let f ← inK vf
    let m := Machine.row m 4
    if c ≠ 0 then
      let (pc, m) ← Machine.gLogOr m d plan.prog.size (.notAGPower d)
      let (fp, m) ← Machine.gLogOr m f maxCells (.notAGPower f)
      pure (m, { r with pc, fp }, ks)
    else pure (m, { r with pc := r.pc + 1 }, ks)
  | .keccak mo tail b8 cap out x flags => do
    let fp := r.fp
    let offsets := keccakOffsets mo tail b8 cap out x
    let cells ← (List.range 17).mapM fun c ↦ do
      let (o, s) := cellParts offsets c
      cellAt (← cellAt fp o) s
    let (reads, m) ← keccakReadsM m cells
    let some lanes := keccakInputOf flags reads | throw .keccakInput
    let base ← cellAt fp out
    let m ← keccakWriteM m base flags (keccakF1600 lanes)
    let m := Machine.row m 5
    pure (m, { r with pc := r.pc + 1 }, ks.push lanes)

/-- One step of `walk` past its checks, over a machine (`stepAt_eq_M`). -/
def stepAtM (plan : Plan) (ks : Array KeccakState) (m : M) (r : Run) :
    Except Fault (M × Run × Array KeccakState) := do
  let (m, r) ← (plan.hintsAt r.pc).foldlM (fun (m, r) (h, sid) ↦ runHintM m r h sid) (m, r)
  let m := Machine.gGrow m (max (r.pc + 2) r.fp)
  let r := { r with bytecodeCount := fun i ↦ if i = r.pc then r.bytecodeCount i + 1 else r.bytecodeCount i }
  runOpM plan ks m r plan.prog[r.pc]!


/-- One pass of `walk`'s loop over a machine: the step limit or a machine giving up (`execute.rs:983`), then `stepAtM` (`walkStep_eq_M`). -/
def walkStepM (plan : Plan) (ks : Array KeccakState) (m : M) (r : Run) :
    Except ExecError (M × Run × Array KeccakState) :=
  if maxSteps ≤ r.steps ∨ Machine.abandoned m = true then throw ⟨r.pc, .stepLimit⟩
  else
    match stepAtM plan ks m r with
    | .error f => throw ⟨r.pc, f⟩
    | .ok (m', r', ks') => pure (m', { r' with steps := r.steps + 1 }, ks')


/-- `walkStepM` advances the step count by one. -/
theorem walkStepM_steps {plan : Plan} {ks ks' : Array KeccakState} {m m' : M} {r r' : Run}
    (h : walkStepM plan ks m r = .ok (m', r', ks')) : r'.steps = r.steps + 1 ∧ r.steps < maxSteps := by
  unfold walkStepM at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, by omega⟩

/-- `walk::<M>` (`execute.rs:938`) (`walk_eq_M`). -/
def walkM (plan : Plan) (stop : Stop) (ks : Array KeccakState) (m : M) (r : Run) :
    Except ExecError (Bool × M × Run × Array KeccakState) :=
  match walkHead plan r with
  | .error e => throw e
  | .ok true => pure (false, m, r, ks)
  | .ok false =>
    if plan.reached stop r then pure (true, m, r, ks)
    else
      match hs : walkStepM plan ks m r with
      | .error e => throw e
      | .ok (m', r', ks') =>
        have := walkStepM_steps hs
        walkM plan stop ks' m' r'
termination_by maxSteps - r.steps
decreasing_by omega

end Generic

/-! ## On `Mem`, the `Mem` interpreter -/

section Bridge

variable {T : Type} [GPowTable T]

@[simp] theorem Machine.ensure_mem (m : Mem T) (c : Nat) : Machine.ensure m c = m.ensure c := rfl
@[simp] theorem Machine.written_mem (m : Mem T) (c : Nat) :
    Machine.written m c = (m.isWritten c, m) := rfl
@[simp] theorem Machine.get_mem (m : Mem T) (c : Nat) : Machine.get m c = (m.word c, m) := rfl
@[simp] theorem Machine.read_mem (m : Mem T) (c : Nat) : Machine.read m c = m.read c := rfl
@[simp] theorem Machine.put_mem (m : Mem T) (c : Nat) (v : E) : Machine.put m c v = m.put c v := rfl
@[simp] theorem Machine.bump_mem (m : Mem T) (c : Nat) : Machine.bump m c = m.bump c := rfl
@[simp] theorem Machine.derefCell_mem (m : Mem T) (a b : Nat) :
    Machine.derefCell m a b = m.derefCell a b := rfl
@[simp] theorem Machine.row_mem (m : Mem T) (t : Nat) : Machine.row m t = m := rfl
@[simp] theorem Machine.abandoned_mem (m : Mem T) : Machine.abandoned m = false := rfl
@[simp] theorem Machine.gNote_mem (m : Mem T) (k : Nat) : Machine.gNote m k = m.gNote k := rfl
@[simp] theorem Machine.gGrow_mem (m : Mem T) (k : Nat) : Machine.gGrow m k = m.gGrow k := rfl
@[simp] theorem Machine.gPow_mem (m : Mem T) (k : Nat) : Machine.gPow m k = (m.gPow k, m) := rfl
@[simp] theorem Machine.gLogBelow_mem (m : Mem T) (x : K) (b : Nat) :
    Machine.gLogBelow m x b = m.gLogBelow x b := rfl
@[simp] theorem Machine.putCounted_mem (m : Mem T) (c : Nat) (v : E) :
    Machine.putCounted m c v = m.putCounted c v := by
  unfold Machine.putCounted Mem.putCounted; simp
@[simp] theorem Machine.gLogOr_mem (m : Mem T) (x : K) (b : Nat) (f : Fault) :
    Machine.gLogOr m x b f = m.gLogOr x b f := by
  unfold Machine.gLogOr Mem.gLogOr
  rw [Machine.gLogBelow_mem]
  rcases m.gLogBelow x b with ⟨_ | k, m'⟩ <;> rfl

theorem heapBase_eq_M (m : Mem T) (c : Nat) : heapBaseM m c = heapBase m c := by
  simp [heapBaseM, heapBase]

theorem bitsBase_eq_M (m : Mem T) (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    bitsBaseM m fp d len = bitsBase m fp d len := by
  cases d <;> simp [bitsBaseM, bitsBase, heapBase_eq_M]

theorem putRun_eq_M (m : Mem T) (b : Nat) (vs : List E) : putRunM m b vs = putRun m b vs := by
  simp [putRunM, putRun]

theorem putEach_eq_M (m : Mem T) (b n : Nat) (f : Nat → E) : putEachM m b n f = putEach m b n f := by
  simp [putEachM, putEach]

theorem allocate_eq_M (m : Mem T) (r : Run) (ptr size : Nat) :
    allocateM m r ptr size = allocate m r ptr size := by
  simp [allocateM, allocate]

theorem getsM_mem (m : Mem T) (cs : List Nat) : getsM m cs = (cs.map m.word, m) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [getsM, Machine.get_mem, ih, List.map_cons]

theorem log2CeilWordM_mem (m : Mem T) (b nbits : Nat) :
    log2CeilWordM m b nbits =
      ((List.range nbits).foldl (fun w j ↦ if m.word (b + j) = 0 then w else w ||| 1 <<< j) 0, m) := by
  unfold log2CeilWordM
  generalize List.range nbits = l
  generalize 0 = w
  induction l generalizing w with
  | nil => rfl
  | cons j l ih => exact ih _

theorem runHint_eq_M (m : Mem T) (r : Run) (h : RHint) (sid : Nat) :
    runHintM m r h sid = runHint m r h sid := by
  cases h <;> simp only [runHintM, runHint, Machine.get_mem, Machine.written_mem, Machine.put_mem,
    Machine.gNote_mem, Machine.gGrow_mem, Machine.gPow_mem, Machine.gLogOr_mem, allocate_eq_M,
    putRun_eq_M, putEach_eq_M, heapBase_eq_M, bitsBase_eq_M, log2CeilWordM_mem, ite_self]
  -- Each copy compiles its own `match`; both reduce alike on each case of the matched value.
  case allocArm _ _ sizes =>
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun p ↦ ?_
    rcases sizes[p.1]? with _ | n <;> rfl
  case bitDecomposeExp _ _ nbits =>
    refine bind_congr fun _ ↦ bind_congr fun x ↦ ?_
    rcases Exec.boundedDlog x nbits with _ | n <;> rfl
  case digitDecomposeExp _ _ nbits _ _ _ startCell =>
    refine bind_congr fun _ ↦ bind_congr fun x ↦ ?_
    rcases Exec.boundedDlog x nbits with _ | n
    · rfl
    · cases startCell
      · rfl
      · dsimp only
        refine bind_congr fun _ ↦ bind_congr fun y ↦ ?_
        rcases Exec.boundedDlog y 7 with _ | s <;> rfl

theorem runArith_eq_M (isXor : Bool) (m : Mem T) (r : Run) (a b c : Nat) :
    runArithM isXor m r a b c = runArith isXor m r a b c := by
  cases isXor <;> simp only [runArithM, runArith, Machine.written_mem, Machine.get_mem,
    Machine.put_mem, Machine.read_mem, Machine.putCounted_mem, Machine.row_mem, Bool.not_true,
    Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

theorem keccakReads_eq_M (m : Mem T) (cs : List Nat) : keccakReadsM m cs = keccakReads m cs := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih => simp only [keccakReadsM, keccakReads, ih, Machine.read_mem]

theorem keccakWrite_eq_M (m : Mem T) (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    keccakWriteM m base flags output = keccakWrite m base flags output := by
  simp only [keccakWriteM, keccakWrite, getsM_mem, List.map_map, Function.comp_def,
    Machine.putCounted_mem]
  rcases flags.place with _ | c <;> rfl

theorem runOp_eq_M (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (op : Op) :
    runOpM plan ks m r op = runOp plan ks m r op := by
  cases op <;> simp only [runOpM, runOp, runArith_eq_M, keccakReads_eq_M, keccakWrite_eq_M,
    Machine.read_mem, Machine.put_mem, Machine.putCounted_mem, Machine.row_mem, Machine.bump_mem,
    Machine.derefCell_mem, Machine.gNote_mem, Machine.gPow_mem, Machine.gLogOr_mem,
    Machine.gLogBelow_mem]
  -- Each copy compiles its own `match`es; both reduce alike on each case of the matched value.
  case deref _ _ _ mode =>
    refine bind_congr fun a1 ↦ ?_
    rcases asBase (m.read a1).1 with _ | pAddr
    · rfl
    · dsimp only
      rcases (m.read a1).2.2.gLogBelow pAddr maxCells with ⟨_ | b, m'⟩ <;> cases mode <;> rfl
  case keccak _ _ _ _ _ _ flags =>
    refine bind_congr fun _ ↦ bind_congr fun p ↦ ?_
    rcases keccakInputOf flags p.1 with _ | lanes <;> rfl

theorem stepAt_eq_M (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    stepAtM plan ks m r = stepAt plan ks m r := by
  simp only [stepAtM, stepAt, runHint_eq_M, runOp_eq_M, Machine.gGrow_mem]

theorem walkStep_eq_M (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    walkStepM plan ks m r = walkStep plan ks m r := by
  unfold walkStepM walkStep
  rw [stepAt_eq_M]
  simp only [Machine.abandoned_mem, Bool.false_eq_true, or_false]
  rcases stepAt plan ks m r with _ | ⟨_, _, _⟩ <;> rfl

theorem walk_eq_M (plan : Plan) (stop : Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    walkM plan stop ks m r = walk plan stop ks m r := by
  rw [walkM, walk]
  rcases walkHead plan r with e | _ | _
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · rename_i e he
        split
        · rename_i e' he'
          rw [walkStep_eq_M, he'] at he; cases he; rfl
        · rename_i m' r' ks' he'
          rw [walkStep_eq_M, he'] at he; cases he
      · rename_i m' r' ks' he
        rw [walkStep_eq_M] at he
        split
        · rename_i e he'; rw [he'] at he; cases he
        · rename_i m'' r'' ks'' he'
          have := walkStep_steps he'
          rw [he'] at he; cases he
          exact walk_eq_M plan stop _ _ _
  · rfl
termination_by maxSteps - r.steps
decreasing_by omega

end Bridge

end

end ProverAsm.Model.Execute
