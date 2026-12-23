module

public import ProverAsm.Model.Execute.Model
import Mathlib.Tactic.SplitIfs

/-!
# The interpreter over a machine

The Rust's `walk` is generic over its machine (`trait Machine`, `execute.rs:494`): memory
(`walk::<Mem>`) or a segment (`walk::<Segment>`, `cpu/segments.rs`). `Machine` is that trait. The
interpreter over it is written in the state monad over the machine with faults (`MachineM`), whose
primitives are the trait's methods (`Machine.getS`, `Machine.putS`, ...): `runHintS`, `runOpS`,
`stepAtS`, and the loop's pass `walkStepM` and the loop `walkM`, for the segment executor's model.
What the interpreter keeps or how two machines step alike then follows the monad's structure
(`ProverAsm.Model.Segments.Preserve`, `ProverAsm.Model.Segments.Simulate`).

`Mem T` is an instance, and on it each is the `Mem` interpreter of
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


/-- A computation of the interpreter over the machine `M`: it changes the machine and may fault. -/
abbrev MachineM (M : Type) : Type → Type := StateT M (Except Fault)

namespace Machine

variable {M : Type} [Machine M]

/-- `ensure` in the monad. -/
def ensureS (c : Nat) : MachineM M Unit := fun m ↦ pure ((), ensure m c)
/-- `written` in the monad. -/
def writtenS (c : Nat) : MachineM M Bool := fun m ↦ pure (written m c)
/-- `get` in the monad. -/
def getS (c : Nat) : MachineM M E := fun m ↦ pure (get m c)
/-- `read` in the monad: the word. The count before it goes to a row, which the model does not
record. -/
def readS (c : Nat) : MachineM M E := fun m ↦ pure ((read m c).1, (read m c).2.2)
/-- `put` in the monad. -/
def putS (c : Nat) (v : E) : MachineM M Unit := fun m ↦ (put m c v).map ((), ·)
/-- `bump` in the monad. The count before it goes to a row, which the model does not record. -/
def bumpS (c : Nat) : MachineM M Unit := fun m ↦ pure ((), (bump m c).2)
/-- `deref_cell` in the monad. -/
def derefCellS (a b : Nat) : MachineM M Unit := fun m ↦ (derefCell m a b).map ((), ·)
/-- `row` in the monad. -/
def rowS (t : Nat) : MachineM M Unit := fun m ↦ pure ((), row m t)
/-- `g_note` in the monad. -/
def gNoteS (k : Nat) : MachineM M Unit := fun m ↦ pure ((), gNote m k)
/-- `g_grow` in the monad. -/
def gGrowS (k : Nat) : MachineM M Unit := fun m ↦ pure ((), gGrow m k)
/-- `g_pow` in the monad. -/
def gPowS (k : Nat) : MachineM M K := fun m ↦ pure (gPow m k)
/-- `g_note`, then `g_pow` of the noted index: every `g_pow` the executor makes follows a
`g_note` or a `g_grow` of its index, which a simulation needs together. -/
def gNotePowS (k : Nat) : MachineM M K := fun m ↦ pure (gPow (gNote m k) k)
/-- `g_grow`, then `g_pow` of the grown index. -/
def gGrowPowS (k : Nat) : MachineM M K := fun m ↦ pure (gPow (gGrow m k) k)
/-- `g_log_below` in the monad. -/
def gLogBelowS (x : K) (bound : Nat) : MachineM M (Option Nat) := fun m ↦ pure (gLogBelow m x bound)

/-- `Machine::put_counted`, the count to a row. -/
def putCountedS (c : Nat) (v : E) : MachineM M Unit := do
  putS c v
  bumpS c

/-- `g_log_below`, or `fault` where there is no logarithm. -/
def gLogOrS (x : K) (bound : Nat) (fault : Fault) : MachineM M Nat := do
  match ← gLogBelowS x bound with
  | some k => pure k
  | none => throw fault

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

open Machine

/-- `heap_base` over a machine (`heapBase_eq_M`). -/
def heapBaseS (cell : Nat) : MachineM M Nat := do
  let p ← inK (← getS cell)
  gLogOrS p maxCells (.notAGPower p)

/-- `bits_base` over a machine (`bitsBase_eq_M`). -/
def bitsBaseS (fp : Nat) (dest : Exec.BitsDest) (len : Nat) : MachineM M Nat :=
  match dest with
  | .stack base => runAt fp base len
  | .heap ptr => do runAt (← heapBaseS (← cellAt fp ptr)) 0 len

/-- `putRun` over a machine (`putRun_eq_M`). -/
def putRunS (b : Nat) (vs : List E) : MachineM M Unit :=
  vs.zipIdx.forM fun (v, k) ↦ putS (b + k) v

/-- `putEach` over a machine (`putEach_eq_M`). -/
def putEachS (b n : Nat) (f : Nat → E) : MachineM M Unit :=
  (List.range n).forM fun j ↦ putS (b + j) (f j)

/-- An allocation over a machine (`allocate_eq_M`). -/
def allocateS (r : Run) (ptr size : Nat) : MachineM M Run := do
  let cell ← cellAt r.fp ptr
  let base := r.nextFree
  let nextFree ← runAt base size 0
  gGrowS nextFree
  let p ← gNotePowS base
  if base < nextFree then ensureS (nextFree - 1)
  putS cell (ofK p)
  pure { r with nextFree }

/-- `Log2Ceil`'s word over a machine: bit `j` set where cell `b + j` is nonzero, the cells read
in order (`log2CeilWord_eq_M`). -/
def log2CeilWordS (b nbits : Nat) : MachineM M Nat :=
  (List.range nbits).foldlM (fun w j ↦ do
    let v ← getS (b + j)
    pure (if v = 0 then w else w ||| 1 <<< j)) 0

/-- A hint over a machine (`execute.rs:1004-1211`; `runHint_eq_M`). -/
def runHintS (r : Run) (h : RHint) (sid : Nat) : MachineM M Run :=
  let fp := r.fp
  match h with
  | .frameAddress offset => do
    gNoteS (← cellAt fp offset)
    pure r
  | .cellAddress ptr cell => do
    let c ← cellAt fp cell
    let a ← gGrowPowS c
    putS (← cellAt fp ptr) (ofK a)
    pure r
  | .alloc ptr size => allocateS r ptr size
  | .allocFrames ptr size stop startInverse tail => do
    let span := (← inK (← getS (← cellAt fp stop))) * startInverse
    if span = 0 then throw (.notAGPower span)
    let n ← gLogOrS span maxCells (.notAGPower span)
    if size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32 then allocateS r ptr (size * n + tail)
    else throw .outOfMemory
  | .allocDyn ptr size => do
    let sz ← inK (← getS (← cellAt fp size))
    allocateS r ptr (← gLogOrS sz maxCells (.notAGPower sz))
  | .allocArm ptr sel sizes => do
    let x ← inK (← getS (← cellAt fp sel))
    let k ← gLogOrS x maxCells (.notAGPower x)
    let some n := sizes[k]? | throw (.notAGPower x)
    allocateS r ptr n
  | .print cell => do
    -- The word is only printed.
    let c ← cellAt fp cell
    if ← writtenS c then discard (getS c)
    pure r
  | .witnessStack _ base len => do
    let b ← runAt fp base len
    let (vs, streams) ← popStream r.streams sid len
    putRunS b vs
    pure { r with streams }
  | .witnessHeap _ ptr lo len => do
    let h ← heapBaseS (← cellAt fp ptr)
    let b ← runAt h lo len
    let (vs, streams) ← popStream r.streams sid len
    putRunS b vs
    pure { r with streams }
  | .log2Ceil bits dst nbits floor => do
    let b ← bitsBaseS fp bits nbits
    let word ← log2CeilWordS b nbits
    -- `u128::BITS - (word - 1).leading_zeros()`.
    let cl := if word ≤ 1 then 0 else Nat.log2 (word - 1) + 1
    putS (← cellAt fp dst) (ofK (g ^ max cl floor))
    pure r
  | .bitDecompose value bits nbits => do
    let v ← getS (← cellAt fp value)
    let bb ← bitsBaseS fp bits nbits
    putEachS bb nbits fun j ↦ wordOf (wordBit v j)
    pure r
  | .bitDecomposeExp value bits nbits => do
    let x ← inK (← getS (← cellAt fp value))
    let some n := Exec.boundedDlog x nbits | throw (.notAGPower x)
    let bb ← bitsBaseS fp bits nbits
    putEachS bb nbits fun j ↦ wordOf (n >>> j &&& 1)
    pure r
  | .windowsExp value dest pos start width count => do
    let v ← getS (← cellAt fp value)
    let bb ← bitsBaseS fp dest (min (pos + count) (2 ^ 32 - 1))
    putEachS (bb + pos) count fun i ↦ ofK (g ^ window v start width i)
    pure r
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => do
    let x ← inK (← getS (← cellAt fp value))
    let some n := Exec.boundedDlog x nbits | throw (.notAGPower x)
    let s ← match startCell with
      | none => pure start
      | some c => do
        let y ← inK (← getS (← cellAt fp c))
        let some s := Exec.boundedDlog y 7 | throw (.notAGPower y)
        pure s
    let bb ← bitsBaseS fp dst ndigits
    let mask := 2 ^ digitBits - 1
    putEachS bb ndigits fun j ↦
      let fr := s + digitBits * j
      ofK (g ^ if 128 ≤ fr then 0 else n >>> fr &&& mask)
    pure r
  | .fieldLimbs value base len => do
    let v ← getS (← cellAt fp value)
    let b ← runAt fp base len
    putEachS b len fun j ↦ ofK ([v.c0, v.c1, v.c2].getD j 0)
    pure r
  | .inverse value dst => do
    let v ← getS (← cellAt fp value)
    putS (← cellAt fp dst) (if v = 0 then 0 else v⁻¹)
    pure r

/-- `XOR` and `MUL` over a machine, the row recorded in table `0` or `1` (`runArith_eq_M`). -/
def runArithS (isXor : Bool) (r : Run) (a b c : Nat) : MachineM M Run := do
  let fp := r.fp
  let aa ← cellAt fp a
  let ab ← cellAt fp b
  let ac ← cellAt fp c
  if !isXor then
    if ← writtenS ac then
      let ha ← writtenS aa
      let hb ← writtenS ab
      if ha != hb then
        let vk ← getS (if ha then aa else ab)
        if vk = 0 then throw .backSolveThroughZero
        let vc ← getS ac
        putS (if ha then ab else aa) (vc * vk⁻¹)
  let va ← readS aa
  let vb ← readS ab
  putCountedS ac (if isXor then va + vb else va * vb)
  rowS (if isXor then 0 else 1)
  pure { r with pc := r.pc + 1 }

/-- `KECCAK`'s reads over a machine (`keccakReads_eq_M`). -/
def keccakReadsS : List Nat → MachineM M (List (K × K))
  | [] => pure []
  | c :: cs => do
    let w ← readS c
    if w.c2 ≠ 0 then throw .keccakInput
    let ws ← keccakReadsS cs
    pure ((w.c0, w.c1) :: ws)

/-- `KECCAK`'s writes over a machine (`keccakWrite_eq_M`). -/
def keccakWriteS (base : Nat) (flags : KeccakFlags) (output : KeccakState) : MachineM M Unit :=
  match flags.place with
  | some c => do
    let outs ← ((List.range flags.written).mapM fun j ↦ cellAt base j : Except Fault (List Nat))
    let words ← outs.mapM getS
    let prior := words.map fun w ↦ (w.c0, w.c1)
    (outs.zip (placeValue prior output c)).forM fun (a, (w0, w1)) ↦
      putCountedS a (E.ofLimbs w0 w1 0)
  | none => (List.range flags.written).forM fun j ↦ do
      putCountedS (← cellAt base j)
        (cellsOfState output flags.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)

/-- An instruction over a machine (`execute.rs:1216-1450`), its row recorded in the table of its
opcode (`RowSet`'s order: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`) where the Rust calls
`Machine::row` (`runOp_eq_M`). -/
def runOpS (plan : Plan) (ks : Array KeccakState) (r : Run) :
    Op → MachineM M (Run × Array KeccakState)
  | .xor a b c => do pure (← runArithS true r a b c, ks)
  | .mul a b c => do pure (← runArithS false r a b c, ks)
  | .set o k => do
    putCountedS (← cellAt r.fp o) k
    rowS 2
    pure ({ r with pc := r.pc + 1 }, ks)
  | .deref o1 o2 o3 mode => do
    let fp := r.fp
    let a1 ← cellAt fp o1
    let p ← readS a1
    let some pAddr := asBase p | throw (.wildPointer p)
    let a2 ← match ← gLogBelowS pAddr maxCells with
      | some b =>
        if b + o2 < maxCells then pure (b + o2)
        else gLogOrS (pAddr * g ^ o2) maxCells (.wildPointer p)
      | none => gLogOrS (pAddr * g ^ o2) maxCells (.wildPointer p)
    let a3 ← cellAt fp o3
    match mode with
      | .cell => derefCellS a2 a3
      | .pc => do
        putS a2 (ofK (← gNotePowS (r.pc + 2)))
      | .fp => do
        putS a2 (ofK (← gNotePowS fp))
    bumpS a2
    bumpS a3
    rowS 3
    pure ({ r with pc := r.pc + 1 }, ks)
  | .jump oc od of => do
    let fp := r.fp
    let ac ← cellAt fp oc
    let ad ← cellAt fp od
    let af ← cellAt fp of
    let c ← inK (← readS ac)
    let d ← inK (← readS ad)
    let f ← inK (← readS af)
    rowS 4
    if c ≠ 0 then
      let pc ← gLogOrS d plan.prog.size (.notAGPower d)
      let fp ← gLogOrS f maxCells (.notAGPower f)
      pure ({ r with pc, fp }, ks)
    else pure ({ r with pc := r.pc + 1 }, ks)
  | .keccak mo tail b8 cap out x flags => do
    let fp := r.fp
    let offsets := keccakOffsets mo tail b8 cap out x
    let cells ← ((List.range 17).mapM fun c ↦ do
      let (o, s) := cellParts offsets c
      cellAt (← cellAt fp o) s : Except Fault (List Nat))
    let reads ← keccakReadsS cells
    let some lanes := keccakInputOf flags reads | throw .keccakInput
    let base ← cellAt fp out
    keccakWriteS base flags (keccakF1600 lanes)
    rowS 5
    pure ({ r with pc := r.pc + 1 }, ks.push lanes)

/-- One step of `walk` past its checks, over a machine (`stepAt_eq_M`). -/
def stepAtS (plan : Plan) (ks : Array KeccakState) (r : Run) :
    MachineM M (Run × Array KeccakState) := do
  let r ← (plan.hintsAt r.pc).foldlM (fun r (h, sid) ↦ runHintS r h sid) r
  gGrowS (max (r.pc + 2) r.fp)
  let r := { r with bytecodeCount := fun i ↦
    if i = r.pc then r.bytecodeCount i + 1 else r.bytecodeCount i }
  runOpS plan ks r plan.prog[r.pc]!

/-- One pass of `walk`'s loop over a machine: the step limit or a machine giving up
(`execute.rs:983`), then `stepAtS` (`walkStep_eq_M`). -/
def walkStepM (plan : Plan) (ks : Array KeccakState) (m : M) (r : Run) :
    Except ExecError (M × Run × Array KeccakState) :=
  if maxSteps ≤ r.steps ∨ Machine.abandoned m = true then throw ⟨r.pc, .stepLimit⟩
  else
    match stepAtS plan ks r m with
    | .error f => throw ⟨r.pc, f⟩
    | .ok ((r', ks'), m') => pure (m', { r' with steps := r.steps + 1 }, ks')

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

open Machine

section Monad

variable {M : Type} {α β : Type}

@[simp] theorem MachineM.bind_apply (x : MachineM M α) (f : α → MachineM M β) (m : M) :
    (x >>= f) m = (x m).bind fun p ↦ f p.1 p.2 := by
  show (x m).bind (fun p ↦ match p with | (a, s) => f a s) = _
  congr 1
@[simp] theorem MachineM.pure_apply (a : α) (m : M) : (pure a : MachineM M α) m = .ok (a, m) := rfl
@[simp] theorem MachineM.lift_apply (x : Except Fault α) (m : M) :
    (liftM x : MachineM M α) m = x.bind fun a ↦ .ok (a, m) := rfl
@[simp] theorem MachineM.monadLift_apply (x : Except Fault α) (m : M) :
    (MonadLiftT.monadLift x : MachineM M α) m = x.bind fun a ↦ .ok (a, m) := rfl
@[simp] theorem MachineM.throw_apply (e : Fault) (m : M) :
    (throw e : MachineM M α) m = .error e := rfl
@[simp] theorem MachineM.map_apply (f : α → β) (x : MachineM M α) (m : M) :
    (f <$> x) m = (x m).bind fun p ↦ .ok (f p.1, p.2) := by
  show (x m).bind (fun p ↦ match p with | (a, s) => .ok (f a, s)) = _
  congr 1
@[simp] theorem MachineM.discard_apply (x : MachineM M α) (m : M) :
    (discard x) m = (x m).bind fun p ↦ .ok ((), p.2) := by
  show (x m).bind (fun p ↦ match p with | (_, s) => .ok ((), s)) = _
  congr 1
@[simp] theorem MachineM.ite_apply (c : Prop) [Decidable c] (x y : MachineM M α) (m : M) :
    (if c then x else y) m = if c then x m else y m := by
  split <;> rfl
@[simp] theorem MachineM.dite_unit_apply (c : Prop) [Decidable c] (x : MachineM M Unit) (m : M) :
    (if c then x else pure ()) m = if c then x m else .ok ((), m) := by
  split <;> rfl

variable {ε γ : Type}

/-- `Except`'s `do` as `Except.bind`, whose chains then compare. -/
@[simp] theorem Except.bind_eq' (x : Except ε α) (f : α → Except ε β) : x >>= f = x.bind f := rfl
@[simp] theorem Except.pure_eq' (a : α) : (pure a : Except ε α) = .ok a := rfl
@[simp] theorem Except.throw_eq' (e : ε) : (throw e : Except ε α) = .error e := rfl
@[simp] theorem Except.ok_bind' (a : α) (f : α → Except ε β) : (Except.ok a).bind f = f a := rfl
@[simp] theorem Except.error_bind' (e : ε) (f : α → Except ε β) :
    (Except.error e : Except ε α).bind f = .error e := rfl
@[simp] theorem Except.bind_assoc' (x : Except ε α) (f : α → Except ε β) (g : β → Except ε γ) :
    (x.bind f).bind g = x.bind fun a ↦ (f a).bind g := by
  cases x <;> rfl
@[simp] theorem Except.map_eq_bind' (x : Except ε α) (f : α → β) :
    x.map f = x.bind fun a ↦ .ok (f a) := by
  cases x <;> rfl
@[simp] theorem Except.ite_bind' (c : Prop) [Decidable c] (x y : Except ε α)
    (f : α → Except ε β) : (if c then x else y).bind f = if c then x.bind f else y.bind f := by
  split <;> rfl

theorem Except.bind_congr' {x : Except ε α} {f f' : α → Except ε β} (h : ∀ a, f a = f' a) :
    x.bind f = x.bind f' := by
  rw [funext h]

end Monad

/-- Close a bridge between the two interpreters once both are `Except.bind` chains: walk under
the binds, split the conditions and matches both share. -/
local macro "bridge_close" : tactic => `(tactic| repeat' (first
  | rfl
  | contradiction
  | (cases ‹some _ = some _›)
  | (refine Except.bind_congr' fun _ ↦ ?_)
  | split_ifs
  | split
  | (simp only [*])
  | (simp only [Except.ite_bind', Except.ok_bind', Except.error_bind', Except.bind_assoc',
      MachineM.bind_apply, MachineM.map_apply, MachineM.pure_apply, MachineM.throw_apply,
      MachineM.ite_apply])))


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

@[simp] theorem Machine.ensureS_mem (m : Mem T) (c : Nat) : ensureS c m = .ok ((), m.ensure c) := rfl
@[simp] theorem Machine.writtenS_mem (m : Mem T) (c : Nat) : writtenS c m = .ok (m.isWritten c, m) :=
  rfl
@[simp] theorem Machine.getS_mem (m : Mem T) (c : Nat) : getS c m = .ok (m.word c, m) := rfl
@[simp] theorem Machine.readS_mem (m : Mem T) (c : Nat) :
    readS c m = .ok ((m.read c).1, (m.read c).2.2) := rfl
@[simp] theorem Machine.putS_mem (m : Mem T) (c : Nat) (v : E) :
    putS c v m = (m.put c v).map ((), ·) := rfl
@[simp] theorem Machine.bumpS_mem (m : Mem T) (c : Nat) : bumpS c m = .ok ((), (m.bump c).2) := rfl
@[simp] theorem Machine.derefCellS_mem (m : Mem T) (a b : Nat) :
    derefCellS a b m = (m.derefCell a b).map ((), ·) := rfl
@[simp] theorem Machine.rowS_mem (m : Mem T) (t : Nat) : rowS t m = .ok ((), m) := rfl
@[simp] theorem Machine.gNoteS_mem (m : Mem T) (k : Nat) : gNoteS k m = .ok ((), m.gNote k) := rfl
@[simp] theorem Machine.gGrowS_mem (m : Mem T) (k : Nat) : gGrowS k m = .ok ((), m.gGrow k) := rfl
@[simp] theorem Machine.gPowS_mem (m : Mem T) (k : Nat) : gPowS k m = .ok (m.gPow k, m) := rfl
@[simp] theorem Machine.gNotePowS_mem (m : Mem T) (k : Nat) :
    gNotePowS k m = .ok ((m.gNote k).gPow k, m.gNote k) := rfl
@[simp] theorem Machine.gGrowPowS_mem (m : Mem T) (k : Nat) :
    gGrowPowS k m = .ok ((m.gGrow k).gPow k, m.gGrow k) := rfl
@[simp] theorem Mem.gPow_ensure (m : Mem T) (c k : Nat) : (m.ensure c).gPow k = m.gPow k := by
  unfold Mem.ensure; split <;> rfl
@[simp] theorem Machine.gLogBelowS_mem (m : Mem T) (x : K) (b : Nat) :
    gLogBelowS x b m = .ok (m.gLogBelow x b) := rfl

theorem Machine.putCountedS_mem (m : Mem T) (c : Nat) (v : E) :
    putCountedS c v m = (m.putCounted c v).map fun p ↦ ((), p.2) := by
  simp only [putCountedS, Mem.putCounted, MachineM.bind_apply, putS_mem, bumpS_mem]
  cases m.put c v <;> rfl

theorem Machine.gLogOrS_mem (m : Mem T) (x : K) (b : Nat) (f : Fault) :
    gLogOrS x b f m = m.gLogOr x b f := by
  simp only [gLogOrS, Mem.gLogOr, MachineM.bind_apply, gLogBelowS_mem]
  rcases m.gLogBelow x b with ⟨_ | k, m'⟩ <;> rfl

theorem heapBase_eq_M (m : Mem T) (c : Nat) : heapBaseS c m = heapBase m c := by
  simp only [heapBaseS, heapBase, MachineM.bind_apply, MachineM.monadLift_apply, getS_mem,
    Machine.gLogOrS_mem, Except.bind_eq', Except.ok_bind', Except.bind_assoc']

theorem bitsBase_eq_M (m : Mem T) (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    bitsBaseS fp d len m = bitsBase m fp d len := by
  cases d <;> simp [bitsBaseS, bitsBase, heapBase_eq_M]

omit [GPowTable T] in
/-- A `forM` over `Mem` whose every step is an `Except` step is that step's `foldlM`. -/
theorem forM_mem {α : Type} (l : List α) (f : α → MachineM (Mem T) Unit)
    (g : Mem T → α → Except Fault (Mem T)) (h : ∀ a m, f a m = (g m a).map ((), ·)) (m : Mem T) :
    l.forM f m = (l.foldlM g m).map ((), ·) := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forM, List.foldlM_cons, MachineM.bind_apply, h, ih, Except.bind_eq',
      Except.map_eq_bind', Except.bind_assoc', Except.ok_bind']

theorem putRun_eq_M (m : Mem T) (b : Nat) (vs : List E) :
    putRunS b vs m = (putRun m b vs).map ((), ·) :=
  forM_mem vs.zipIdx _ (fun m x ↦ m.put (b + x.2) x.1) (fun _ _ ↦ rfl) m

theorem putEach_eq_M (m : Mem T) (b n : Nat) (f : Nat → E) :
    putEachS b n f m = (putEach m b n f).map ((), ·) :=
  forM_mem (List.range n) _ (fun m j ↦ m.put (b + j) (f j)) (fun _ _ ↦ rfl) m

theorem allocate_eq_M (m : Mem T) (r : Run) (ptr size : Nat) :
    allocateS r ptr size m = (allocate m r ptr size).map Prod.swap := by
  simp [allocateS, allocate]
  bridge_close
  simp only [Mem.gPow_ensure]

theorem getsS_mem (m : Mem T) (cs : List Nat) : cs.mapM getS m = .ok (cs.map m.word, m) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mapM_cons, MachineM.bind_apply, getS_mem, ih, Except.ok_bind',
      MachineM.pure_apply, List.map_cons]

theorem log2CeilWord_eq_M (m : Mem T) (b nbits : Nat) :
    log2CeilWordS b nbits m =
      .ok ((List.range nbits).foldl (fun w j ↦ if m.word (b + j) = 0 then w else w ||| 1 <<< j) 0,
        m) := by
  unfold log2CeilWordS
  generalize List.range nbits = l
  generalize 0 = w
  induction l generalizing w with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldlM_cons, MachineM.bind_apply, getS_mem, Except.ok_bind',
      MachineM.pure_apply, List.foldl_cons, ih]

theorem runHint_eq_M (m : Mem T) (r : Run) (h : RHint) (sid : Nat) :
    runHintS r h sid m = (runHint m r h sid).map Prod.swap := by
  cases h <;> simp [runHintS, runHint, allocate_eq_M, putRun_eq_M, putEach_eq_M, heapBase_eq_M,
    bitsBase_eq_M, log2CeilWord_eq_M, Machine.gLogOrS_mem]
  -- The matches the first `simp` cannot pass, then what is under them.
  all_goals bridge_close
  all_goals simp [allocate_eq_M, putEach_eq_M, bitsBase_eq_M]
  bridge_close
  simp [putEach_eq_M, bitsBase_eq_M]

theorem runArith_eq_M (isXor : Bool) (m : Mem T) (r : Run) (a b c : Nat) :
    runArithS isXor r a b c m = (runArith isXor m r a b c).map Prod.swap := by
  cases isXor <;> simp [runArithS, runArith, Machine.putCountedS_mem]

theorem keccakReads_eq_M (m : Mem T) (cs : List Nat) : keccakReadsS cs m = keccakReads m cs := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    simp [keccakReadsS, keccakReads, ih]

theorem keccakWrite_eq_M (m : Mem T) (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    keccakWriteS base flags output m = (keccakWrite m base flags output).map ((), ·) := by
  unfold keccakWriteS keccakWrite
  cases hp : flags.place with
  | some c =>
    simp only [MachineM.bind_apply, MachineM.monadLift_apply, getsS_mem, List.map_map,
      Function.comp_def, Except.bind_eq', Except.map_eq_bind', Except.bind_assoc', Except.ok_bind']
    refine Except.bind_congr' fun outs ↦ ?_
    rw [forM_mem _ _ (fun m x ↦ (m.putCounted x.1 (E.ofLimbs x.2.1 x.2.2 0)).bind fun p ↦ .ok p.2)
      (fun _ _ ↦ by simp [Machine.putCountedS_mem])]
    simp only [Except.map_eq_bind']
    rfl
  | none =>
    dsimp only
    rw [forM_mem _ _ (fun m j ↦ (cellAt base j).bind fun a ↦ (m.putCounted a
        (cellsOfState output flags.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)).bind fun p ↦ .ok p.2)
      (fun _ _ ↦ by simp [Machine.putCountedS_mem])]
    rfl

theorem runOp_eq_M (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (op : Op) :
    runOpS plan ks r op m = (runOp plan ks m r op).map fun y ↦ ((y.2.1, y.2.2), y.1) := by
  cases op
  case keccak flags =>
    simp only [runOpS, runOp, keccakReads_eq_M, MachineM.bind_apply, MachineM.monadLift_apply,
      Except.bind_eq', Except.bind_assoc', Except.ok_bind', Except.map_eq_bind']
    refine Except.bind_congr' fun cells ↦ Except.bind_congr' fun p ↦ ?_
    -- `keccakF1600` stays folded: no check may evaluate it.
    rcases keccakInputOf flags p.1 with _ | lanes
    · rfl
    · generalize keccakF1600 lanes = out
      simp [keccakWrite_eq_M]
  case deref o1 o2 o3 mode =>
    simp only [runOpS, runOp, MachineM.bind_apply, MachineM.monadLift_apply, readS_mem,
      Except.bind_eq', Except.bind_assoc', Except.ok_bind', Except.map_eq_bind']
    refine Except.bind_congr' fun a1 ↦ ?_
    rcases asBase (m.read a1).1 with _ | pAddr
    · simp
    · rcases hl : (m.read a1).2.2.gLogBelow pAddr maxCells with ⟨_ | b, m'⟩ <;> cases mode <;>
        simp [hl, Machine.gLogOrS_mem]
  all_goals simp [runOpS, runOp, runArith_eq_M, Machine.putCountedS_mem, Machine.gLogOrS_mem]

theorem stepAt_eq_M (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    stepAtS plan ks r m = (stepAt plan ks m r).map fun y ↦ ((y.2.1, y.2.2), y.1) := by
  -- The hints' fold, then the instruction.
  have hfold : ∀ (l : List (RHint × Nat)) (r : Run) (m : Mem T),
      (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) r) m =
        (l.foldlM (fun (x : Mem T × Run) (h, sid) ↦ runHint x.1 x.2 h sid) (m, r)).map Prod.swap := by
    intro l
    induction l with
    | nil => intro r m; rfl
    | cons x l ih =>
      intro r m
      simp only [List.foldlM_cons, MachineM.bind_apply, runHint_eq_M, ih, Except.bind_eq',
        Except.map_eq_bind', Except.bind_assoc', Except.ok_bind', Prod.fst_swap, Prod.snd_swap]
  simp only [stepAtS, stepAt, MachineM.bind_apply, hfold, gGrowS_mem, runOp_eq_M, Except.bind_eq',
    Except.map_eq_bind', Except.bind_assoc', Except.ok_bind', Prod.fst_swap, Prod.snd_swap]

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
