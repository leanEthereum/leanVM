/-
  LeanVM.Compiler.Complete.ExecSpec

  The executor's completeness on the back end's programs (`ProgramExecCompleteStmt`): the trusted
  executor runs every program the checked back end accepts on the advice the back end assembles,
  for every core run that is moded, exact and whose streams are its pops on the honest memory
  extended by the words its hints write. And the pieces its proof is cut into, as statements.
-/

module

public import LeanVM.Compiler.Complete.ProgramChecked
public import LeanVM.Compiler.HintFor
public import LeanVM.Compiler.ModedSound
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Core.Memory.Moded
public import LeanVM.Core.Memory.Regions
public import LeanVM.Guest.Exact.Defs
public import LeanVM.Guest.Memory.HonestX
public import LeanVM.Guest.Memory.PlacedBytes

/-!
# The executor's completeness on the back end's programs

`ProgramExecCompleteStmt`: for a program `p` the back end's pipeline accepts (`compileTraced p =
.ok a`, its world `withConstTable p` accepted by the checked back end, so every function passes
`fnCheck`'s modedness check), and every core run `T` of `main` valid on a memory `M` with the
hypotheses of `program_complete_traced`, if there are words `X` (`ExecHyps`), each at a word of the
run's data or header and `M`'s word there (the words its hints write: the executor writes every one,
read later or not, where the honest memory holds only what something reads), such that for each
choice `ν` of the range checks' temporaries at which the honest memory extended by `X` is
consistent (`Guest.Memory.HonestX`), the re-chosen run `T'` is

* (a) moded (`Tree.Moded`),
* (b) exact (`Tree.Exact`) on the extended memory (`Guest.Memory.honestX`),
* (c) its pops on it grouped by stream are the advice's streams (`StreamsOf`),
* (d) its heap hint runs within the memory (`HeapRunsIn`),
* (e) its dynamic `HeapBuf` sizes powers of `g` (`DynBufsPow`),
* (f) its placed `KECCAK` writes' output values not known before them zero past the value
  (`Tree.PlacedZero`): the executor merges a placed value into its output cells as it finds them,
  zero where not written, as the honest interpreter merges it into the values' prior words,
* within `maxSteps` instructions at its budget,

## The cut

The proof is `Prover/ExecuteTrack.lean`'s `execute_of_track` on a tracked reference run (`TRun`)
of the extended honest memory: the temporaries re-chosen with `X` joining the words they read
(`honestAt_of_coreX`), `program_complete_covers` runs the program on it. Building the `TRun` is
cut into statements, each on any memory covering the honest writes (`Guest.Memory.Covers`):

* **B** `HintTableStmt`: the assembled program decodes, and the executor's table of hints at a
  function's instruction is that of the function's hoisted code, resolved.
* **C** `ReserveStmt`: each reservation an instance makes (its `HeapBuf`s, its callees' frames)
  finds its base cell holding the bump pointer where the honest memory puts it, and reserves the
  words the honest memory gives it (`ResVal`).
* **D/E** `HintWordsStmt`: each witness and computed hint finds in the honest memory the words it
  writes, a witness its stream's next entry (`WordVal`).
* **A/F** `TrackedRunStmt`: from B, C and D/E, the `TRun` itself, along the functions' placed
  bodies (`cplL`, the modedness check `modedB`) and the call tree.

`ExecReduce.lean` proves `ProgramExecCompleteStmt` from the four.

What a hint needs of the executor's track splits into its inputs being written (`HintIn`, which
the modedness check gives) and the words and positions it finds (`ResVal`, `WordVal`);
`hintAt_of_res` and `hintAt_of_word` put them together into `HintAt`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- The executor's hints. -/
abbrev XHint := LeanVM.Prover.Exec.Hint

/-! ## The advice -/

/-- **The executor's hint** of a resolved hint. -/
def execHint : RHint → XHint
  | .frameAddress o => .frameAddress o
  | .allocFrames ptr size bound si tail => .allocFrames ptr size bound (K.ofBits si) tail
  | .alloc ptr size => .alloc ptr size
  | .allocDyn ptr size => .allocDyn ptr size
  | .allocSel ptr sel sizes => .allocArm ptr sel sizes
  | .witnessStack s base len => .witnessStack s base len
  | .witnessHeap s ptr lo len => .witnessHeap s ptr lo len
  | .log2Ceil b dst nbits floor => .log2Ceil (destOf b) dst nbits floor
  | .bitDecompose v b nbits => .bitDecompose v (destOf b) nbits
  | .bitDecomposeExp v b nbits => .bitDecomposeExp v (destOf b) nbits
  | .digitDecomposeExp v d nbits nd db st sc => .digitDecomposeExp v (destOf d) nbits nd db st sc
  | .windowsExp v d skip start width count => .windowsExp v (destOf d) skip start width count
  | .fieldLimbs v base len => .fieldLimbs v base len
  | .inverse v dst => .inverse v dst
  | .cellAddress ptr cell => .cellAddress ptr cell

/-- **The advice of an assembled program**: `main`'s frame, its hints by pc, the streams. -/
def advOf (a : Assembled) (streams : List (String × List (List E))) : LeanVM.Prover.Exec.Advice :=
  ⟨a.mainFrame, a.hints.toList.map fun q => (q.1, q.2.map execHint), streams⟩

/-- **The streams are the pops**: one stream per name, each the pops of its name, in order. -/
def StreamsOf (ps : List Pop) (streams : List (String × List (List E))) : Prop :=
  (streams.map (·.1)).Nodup ∧ ∀ s, (ps.filter (·.1 == s)).map (·.2) = (streams.lookup s).getD []

/-- The heap run a hint writes or (a `log2Ceil`) reads: pointer, offset, length. -/
def hintHeapRun : Core.Hint → Option (V × ℕ × ℕ)
  | .log2Ceil (.heap p off _) nbits _ _ => some (p, off, nbits)
  | h => Memory.Hint.heapDest h

/-- **The heap runs of the hints are within `N` words**: each pointer a power `g^b` of the
generator, the run ending by word `N`. -/
def HeapRunsIn (P : Core.Program) (T : Tree) (N : ℕ) : Prop :=
  ∀ s ∈ T.steps P [], ∀ h, s.ev = .atom (.hint h) → ∀ p off len, hintHeapRun h = some (p, off, len) →
    ∃ b, s.σ p = ofK (g ^ b) ∧ b + off + len ≤ N

/-- **The dynamic `HeapBuf` sizes are powers of the generator**: each `allocDyn`'s size word is
`g^e`, `e < 2^64 - 1`. -/
def DynBufsPow (P : Core.Program) (T : Tree) : Prop :=
  ∀ s ∈ T.steps P [], ∀ d sz, s.ev = .atom (.hint (.allocDyn d sz)) →
    ∃ e, e < 2 ^ 64 - 1 ∧ s.σ sz = ofK (g ^ e)

/-- **A placed write's fresh outputs are zero past its value** at the step `s`: each output value
of a placed `KECCAK` not named before it has a word zero outside the value's bytes
(`Guest.Memory.PastZero`), as the honest interpreter's merge into the prior word `0` of a value not
yet known leaves it. -/
def _root_.LeanVM.Core.Memory.Step.PlacedZero (s : Step) : Prop :=
  ∀ ins outs f c, s.ev = .atom (.keccak ins outs f) → f.place = some c →
    ∀ j (hj : j < outs.length), ¬ s.Named outs[j] →
      LeanVM.Guest.Memory.PastZero c.val j (s.σ outs[j])

/-- **(f) The run's placed writes' fresh outputs are zero past their values**, at every step. -/
def _root_.LeanVM.Core.Memory.Tree.PlacedZero (P : Core.Program) (T : Tree) : Prop :=
  ∀ s ∈ T.steps P [], s.PlacedZero

/-- The `SET`s of the jump tables, before `main`. -/
def prologueOps {κ₀ : ℕ} (W : World κ₀) (op : Opcode) : ℕ := if op = .setConstant then W.slots.size else 0

/-- The re-chosen run at the temporaries `ν`. -/
noncomputable abbrev reT {κ₀ : ℕ} (W : World κ₀) (T : Tree) (ν : ℕ → FnId → Val → V → E) :
    Tree :=
  T.retemp W.core W.fsB ν (0, T.block W.fsB W.core.loop)

/-- The honest memory of the re-chosen run at `ν`, extended by the words `X`. -/
noncomputable abbrev honestXT {κ₀ : ℕ} (W : World κ₀) (hdr : E × E) (T : Tree)
    (ν : ℕ → FnId → Val → V → E) (X : List Write) : MemoryImage (logMem ((reT W T ν).total W.fsB)) :=
  LeanVM.Guest.Memory.honestX W.core W.fsB W.hdrB W.cellsB hdr (reT W T ν) X

/-- **What the executor needs of the run beyond `program_complete_traced`**, for each choice `ν`
of the temporaries: (a) moded, (d) its heap hint runs within the memory, (e) its dynamic `HeapBuf`
sizes powers of `g`, (f) its placed writes' fresh outputs zero past the value, its budget within
`maxSteps`; and words `X`, each at a word of the run's data
or header and the word of `M` (the memory the run is valid on) there, such that at each `ν` at
which the honest memory extended by `X` is consistent the run is (b) exact on the extended memory
and (c) its pops on it are the streams. -/
structure ExecHyps {κ₀ : ℕ} (W : World κ₀) (keyed : FnId → Bool) (hdr : E × E) (T : Tree)
    (M : MemoryImage (logMem (T.total W.fsB))) (streams : List (String × List (List E))) : Prop where
  moded : ∀ ν, (reT W T ν).Moded W.core
  heapRuns : ∀ ν, HeapRunsIn W.core (reT W T ν) (2 ^ logMem (T.total W.fsB))
  dynBufs : ∀ ν, DynBufsPow W.core (reT W T ν)
  placed : ∀ ν, (reT W T ν).PlacedZero W.core
  budget : ∀ ν, W.progCost keyed (reT W T ν) .xor + W.progCost keyed (reT W T ν) .mulNative +
    W.progCost keyed (reT W T ν) .setConstant + W.progCost keyed (reT W T ν) .deref +
    W.progCost keyed (reT W T ν) .jump + W.progCost keyed (reT W T ν) .keccak + W.slots.size ≤
    LeanVM.Prover.Exec.maxSteps
  ext : ∃ X : List Write, (∀ q ∈ X, (∃ i, q.1 = addressOfIndex i ∧
      (T.Data W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop) i ∨ i < 2)) ∧ M.read q.1 = some q.2) ∧
    ∀ ν (rd : Reader), LeanVM.Guest.Memory.HonestX W.core W.fsB W.hdrB W.cellsB hdr (reT W T ν) rd [] [] X →
      (reT W T ν).Exact W.core (honestXT W hdr T ν X).read ∧
      StreamsOf ((reT W T ν).pops W.core (honestXT W hdr T ν X).read) streams

/-- The hypotheses of `program_complete_traced` on the run, a memory of at most `2^28` words, and
`main`'s frame short of it. -/
structure RunHyps {κ₀ : ℕ} (W : World κ₀) (hdr : E × E) (T : Tree)
    (M : MemoryImage (logMem (T.total W.fsB))) : Prop where
  main : T.name = 1
  valid : T.Valid W.core M.read [] []
  bufs : T.BufsOk W.core
  placed : T.Placed W.core W.fsB W.cellB (0, T.block W.fsB W.core.loop)
  loads : T.LoadsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop)
  hdr0 : M.read (addressOfIndex 0) = some hdr.1
  hdr1 : M.read (addressOfIndex 1) = some hdr.2
  size : T.total W.fsB ≤ 2 ^ 30
  eqns : ∀ q ∈ T.eqns W.core, ∃ i : Fin (2 ^ logMem (T.total W.fsB)), q.1 = addressOfIndex i
  log28 : logMem (T.total W.fsB) ≤ 28
  /-- The words allocated fit below `2^28` (the executor's cells), so the frame past any instance's
  frame is a cell. -/
  total28 : T.total W.fsB < 2 ^ 28
  /-- `main`'s frame is not the whole memory (the executor needs a word past it). -/
  frame : W.fsB 1 < 2 ^ logMem (T.total W.fsB)

/-- **A placed write keeps the reference's bytes past its value** at a state agreeing with the
reference, each output cell written there or the reference's word there zero past the value
(`Guest.Memory.placed_bytes_ok`). -/
theorem keccakPlacedOk_of {M : ℕ → E} {s : LeanVM.Prover.Exec.St} {out : ℕ} {f : KeccakFlags} (hag : LeanVM.Prover.Exec.Agree s.mem M)
    (h : ∀ c, f.place = some c → ∀ j < placedCells c, s.mem.written (s.fp + (out + j)) = false →
      LeanVM.Guest.Memory.PastZero c.val j (M (s.fp + (out + j)))) :
    LeanVM.Prover.Exec.KeccakPlacedOk M s out f := by
  intro c hc
  have hpr : ∀ j < placedCells c, LeanVM.Guest.Memory.PriorOk c.val j
      (s.mem.peek (s.fp + (out + j))) (M (s.fp + (out + j))) := by
    intro j hj
    cases hw : s.mem.written (s.fp + (out + j))
    · refine Or.inr ⟨?_, h c hc j hj hw⟩
      simp only [LeanVM.Prover.Exec.Mem.written, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hw
      simp [LeanVM.Prover.Exec.Mem.peek, hw]
    · obtain ⟨v, hv⟩ := LeanVM.Prover.Exec.Mem.get_of_written hw
      exact Or.inl (by rw [LeanVM.Prover.Exec.Mem.peek_of_get hv, hag.get _ _ hv])
  have := LeanVM.Guest.Memory.placed_bytes_ok (a := fun j ↦ M (s.fp + (out + j)))
    (a' := fun j ↦ s.mem.peek (s.fp + (out + j))) hpr
  dsimp only
  rw [List.flatMap_map, List.flatMap_map]
  exact this

/-- **A placed write the check runs keeps the reference's bytes past its value** on the track `a`
holding the check's state: its output run written (on the track), or tied to its core atom, whose
output cells off the track hold words zero past the value (`hplz`). -/
theorem placed_of_opIn {cx : MCx} {cur : Option Atom} {st st' : MSt} {o : LOp}
    {op : LeanVM.Prover.Exec.Op} {M : ℕ → E} {fp : ℕ} {a : LeanVM.Prover.Exec.Track}
    (h : opIn cx cur st o = some st') (hof : LeanVM.Compiler.OpOf o op) (hm : MInv M fp st a)
    (hplz : ∀ m0 m1 m2 m3 tail b8 cap out x0 x1 f c,
      o = .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f → f.place = some c →
      cur.any (keccakTie cx out f) = true → ∀ j < placedCells c, ¬ a.W (fp + (out + j)) →
        LeanVM.Guest.Memory.PastZero c.val j (M (fp + (out + j)))) :
    ∀ ins out f, op = .keccak ins out f → ∀ s : LeanVM.Prover.Exec.St, s.fp = fp →
      LeanVM.Prover.Exec.Agree s.mem M → (∀ c, a.W c → s.mem.written c = true) →
      LeanVM.Prover.Exec.KeccakPlacedOk M s out f := by
  intro ins out f e s hfp hag hw
  subst e
  cases hof with
  | @keccak m0 m1 m2 m3 tail b8 cap _ x0 x1 _ _ _ =>
    obtain ⟨hb, -⟩ := need_some h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hb
    refine keccakPlacedOk_of hag fun c hc j hj hun => ?_
    rw [hfp] at hun ⊢
    have hna : ¬ a.W (fp + (out + j)) := fun h' => by rw [hw _ h'] at hun; cases hun
    have hwr : f.written = placedCells c := by simp [KeccakFlagBits.written, hc]
    rcases hb.2 with (hn | hrun) | htie
    · rw [hc] at hn; cases hn
    · exact absurd (hm.S _ (MSt.hasRun_iff.mp hrun j (by rw [keccakOutCount, hwr]; exact hj))) hna
    · exact hplz _ _ _ _ _ _ _ _ _ _ _ c rfl hc htie j hj hna

/-- **The executor's completeness on the back end's programs.** -/
def ProgramExecCompleteStmt : Prop :=
  ∀ (p : List TracedFn) (a : Assembled), compileTraced p = .ok a →
    ∀ {κ₀ : ℕ} (W : World κ₀), W.p = withConstTable p →
    compileChecked W.p = .ok (W.fns, W.slots) → a.size = 2 ^ W.logSize →
    ∀ (keyed : FnId → Bool) (hdr : E × E) (T : Tree) (M : MemoryImage (logMem (T.total W.fsB))),
      RunHyps W hdr T M →
    ∀ (streams : List (String × List (List E))), ExecHyps W keyed hdr T M streams →
    ∀ input : PublicInput, input.word0 = hdr.1 → input.word1 = hdr.2 →
      ∃ ν t, LeanVM.Prover.Exec.execute (a.program W.logSize W.hl) input (advOf a streams) = .ok t ∧
        ValidExecution (a.program W.logSize W.hl) input t ∧
        (∀ op, t.opcodeCount op ≤ W.progCost keyed (reT W T ν) op + prologueOps W op) ∧
        t.logMemorySize ≤ logMem (T.total W.fsB)

/-! ## What a hint finds -/

section Vals

open LeanVM.Prover.Exec

variable (C : LeanVM.Prover.Exec.Ctx) (M : ℕ → E) (U fp : ℕ)

/-- An allocation of `size` words at the bump pointer `n`, its base to cell `p`, within `U`. -/
def AllocV (n p size : ℕ) : Prop :=
  p < maxCells ∧ p < U ∧ n + size ≤ U ∧ U ≤ maxCells ∧ M p = ofK (g ^ n)

/-- Cell `c` holds `g^b`, `b < maxCells`. -/
def PtrV (c b : ℕ) : Prop := M c = ofK (g ^ b) ∧ b < maxCells

/-- **A reservation at the bump pointer `n` of `sz` words**: its base cell holds `g^n`, its size,
as the executor reads it, is `sz`. -/
def ResVal (n sz : ℕ) : XHint → Prop
  | .alloc ptr size => size = sz ∧ AllocV M U n (fp + ptr) sz
  | .allocDyn ptr size => PtrV M (fp + size) sz ∧ AllocV M U n (fp + ptr) sz
  | .allocArm ptr sel sizes => ∃ k, PtrV M (fp + sel) k ∧ sizes[k]? = some sz ∧ AllocV M U n (fp + ptr) sz
  | .allocFrames ptr size stop si tail => ∃ v m, M (fp + stop) = ofK v ∧ v * si = g ^ m ∧
      m < maxCells ∧ size * m + tail = sz ∧ AllocV M U n (fp + ptr) sz
  | _ => False

/-- Where a hint's run starts, from the frame `fp`. -/
def DestV (b : ℕ) : LeanVM.Prover.Exec.BitsDest → Prop
  | .stack base => b = fp + base
  | .heap ptr => PtrV M (fp + ptr) b

/-- The next entry of stream `name` at the cursors `cur` is `e`. -/
def StreamV (cur : String → ℕ) (name : String) (e : List E) : Prop :=
  ∃ entries, C.streams[name]? = some entries ∧ entries[cur name]? = some e

/-- **The words a witness or computed hint finds**: a witness, its stream's next entry, in the
memory where it writes it; a computed hint, its formula's words of the words it reads. -/
def WordVal (cur : String → ℕ) : XHint → Prop
  | .witnessStack name base len => ∃ e, StreamV C cur name e ∧ e.length = len ∧ 0 < len ∧
      RunA M U (fp + base) e
  | .witnessHeap name ptr lo len => ∃ b e, PtrV M (fp + ptr) b ∧ StreamV C cur name e ∧
      e.length = len ∧ 0 < len ∧ RunA M U (b + lo) e
  | .log2Ceil bits dst nbits floor => ∃ b, DestV M fp b bits ∧ b + nbits ≤ maxCells ∧
      fp + dst < maxCells ∧ fp + dst < U ∧ M (fp + dst) = ofK (g ^ max (log2CeilM M b nbits) floor)
  | .bitDecompose value bits nbits => 0 < nbits ∧ ∃ b, DestV M fp b bits ∧
      RunA M U b ((List.range nbits).map fun j ↦ bitWord ((wordNat (M (fp + value))).testBit j))
  | .bitDecomposeExp value bits nbits => nbits ≤ 62 ∧ 0 < nbits ∧ ∃ n b,
      M (fp + value) = ofK (g ^ n) ∧ n < 2 ^ nbits ∧ DestV M fp b bits ∧
      RunA M U b ((List.range nbits).map fun j ↦ bitWord (n.testBit j))
  | .windowsExp value dest pos start width count => 0 < count ∧ ∃ b, DestV M fp b dest ∧
      b + pos + count ≤ maxCells ∧
      RunA M U (b + pos) ((List.range count).map fun i ↦
        ofK (g ^ ((wordNat (M (fp + value)) >>> (start + i * width)) % 2 ^ width)))
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => nbits ≤ 62 ∧
      0 < ndigits ∧ ∃ n st b, M (fp + value) = ofK (g ^ n) ∧ n < 2 ^ nbits ∧
      (match startCell with
        | none => st = start
        | some c => M (fp + c) = ofK (g ^ st) ∧ st < 2 ^ 7) ∧
      DestV M fp b dst ∧
      RunA M U b ((List.range ndigits).map fun j ↦ ofK (g ^
        (if 128 ≤ st + digitBits * j then 0 else (n >>> (st + digitBits * j)) % 2 ^ digitBits)))
  | .fieldLimbs value base len => 0 < len ∧
      RunA M U (fp + base) ((List.range len).map fun j ↦
        ofK ([(M (fp + value)).limb 0, (M (fp + value)).limb 1, (M (fp + value)).limb 2].getD j 0))
  | .inverse value dst => fp + dst < maxCells ∧ fp + dst < U ∧
      M (fp + dst) = (if M (fp + value) = 0 then 0 else (M (fp + value))⁻¹)
  | _ => False

/-- A heap destination's pointer cell is written. -/
def DestIn (a : Track) : LeanVM.Prover.Exec.BitsDest → Prop
  | .stack _ => True
  | .heap ptr => a.W (fp + ptr)

/-- **The cells a hint reads are written** on the track `a`. -/
def HintIn (a : Track) : XHint → Prop
  | .allocDyn _ size => a.W (fp + size)
  | .allocArm _ sel _ => a.W (fp + sel)
  | .allocFrames _ _ stop _ _ => a.W (fp + stop)
  | .witnessHeap _ ptr _ _ => a.W (fp + ptr)
  | .log2Ceil bits _ nbits _ => DestIn fp a bits ∧ ∀ b, DestV M fp b bits → ∀ j < nbits, a.W (b + j)
  | .bitDecompose v bits _ => a.W (fp + v) ∧ DestIn fp a bits
  | .bitDecomposeExp v bits _ => a.W (fp + v) ∧ DestIn fp a bits
  | .windowsExp v bits .. => a.W (fp + v) ∧ DestIn fp a bits
  | .digitDecomposeExp v d _ _ _ _ sc => a.W (fp + v) ∧ (∀ c ∈ sc, a.W (fp + c)) ∧ DestIn fp a d
  | .fieldLimbs v _ _ => a.W (fp + v)
  | .inverse v _ => a.W (fp + v)
  | _ => True

end Vals

/-! ## The pieces -/

/-- **B. The hint table**: the assembled program's instructions decode; the executor's hints at
the jump tables' instructions are none, and at instruction `i` of a function those of its hoisted
code (`hoistFn` on its placed function, as `compileTraced` runs it), resolved at the layout. -/
def HintTableStmt : Prop :=
  ∀ (p : List TracedFn) (a : Assembled), compileTraced p = .ok a →
    ∀ {κ₀ : ℕ} (W : World κ₀), W.p = withConstTable p →
    compileChecked W.p = .ok (W.fns, W.slots) → a.size = 2 ^ W.logSize →
    (∀ i, LeanVM.Prover.Exec.Decodable ((a.program W.logSize W.hl).instructions i)) ∧
    ∀ (streams : List (String × List (List E))) (C : LeanVM.Prover.Exec.Ctx),
      LeanVM.Prover.Exec.Ctx.of (a.program W.logSize W.hl) (advOf a streams) = .ok C →
      (∀ i < W.slots.size, C.hints[i]? = some []) ∧
      ∀ tf ∈ W.p, ∀ pf, World.PlacedAs W tf pf →
        ∃ l, hoistFn (((sigTable W.p)[tf.core.id]?).map (·.1) |>.getD 0) pf.fn = .ok l ∧
          ∀ i (h : i < l.code.size), C.hints[W.ent tf.core.id + i]? =
            some (l.code[i].hints.map fun lh =>
              execHint (resolveHint W.layout (W.layout.frame.getD tf.core.id 0) lh))

/-- The `HeapBuf` hints of a path, in order. -/
def bufHints (es : List Ev) : List Core.Hint :=
  es.filterMap fun e => match e with
    | .atom (.hint h) => if isHeapBufB h then some h else none
    | _ => none

mutual
/-- **The iterations of a run of the loop helper `f`**: the instances of its chain that run, each
of `f` and continued by its last callee (its closing call), the chain ending in a phantom of `f`
(the untaken closing call); `none` for a tree that is no such chain. -/
def chainLen (f : FnId) : Tree → Option ℕ
  | .node f' _ _ kids => if f' = f then (chainLenLast f kids).map (· + 1) else none
  | .phantom f' _ => if f' = f then some 0 else none

/-- `chainLen` of the last of a list of subtrees. -/
def chainLenLast (f : FnId) : List Tree → Option ℕ
  | [] => none
  | [k] => chainLen f k
  | _ :: ks@(_ :: _) => chainLenLast f ks
end

/-- **What a call site reserves for a callee's run** `k`, on the memory `M` at the caller's frame
`fp`: a callee that is no loop helper for a call site with no loop count (`callRes`' `allocFrame`);
for a loop count, a loop helper whose run `k` is a chain of `L` iterations (`chainLen`): a constant
count `L + 1`, a bound in cell `cell` from `g^st` the word `g^(st + L)` there. -/
def LoopRes (lp : FnId → Bool) (M : ℕ → E) (fp : ℕ) (cs : CallSite) (k : Tree) : Prop :=
  match cs.loop with
  | none => lp cs.callee = false
  | some (.constant n) => lp cs.callee = true ∧ ∃ L, chainLen cs.callee k = some L ∧ L + 1 = n
  | some (.bound cell st) => lp cs.callee = true ∧ ∃ L, chainLen cs.callee k = some L ∧
      M (fp + cell) = ofK (g ^ (st + L)) ∧ st + L < LeanVM.Prover.Exec.maxCells

/-- **C. The reservations**: on a memory `L` covering the honest writes of a run, at an instance of `f` placed as `pf`
on its path `es`: its `k`-th `HeapBuf` hint, placed as `rh`, a dynamic one's size word `g^sz`,
finds its base cell holding its base `bases I.cur bufs` and reserves its size; the reservation of
the frame of its `j`-th callee, by a call site (taken, or with a loop count) or a fused dispatch of `pf` of that callee,
whose frame pointer cell holds the callee's frame and whose argument (selector) cells hold the
call's arguments (the dispatch's selector, below `maxCells`), finds its base cell holding that
frame and reserves the callee's block: a call site's loop count that of the callee's run
(`LoopRes`), a dispatch's callee no loop helper. The frame words of the values involved are
hypotheses (the frame family's). -/
def ReserveStmt : Prop :=
  ∀ {κ₀ : ℕ} (W : World κ₀), compileChecked W.p = .ok (W.fns, W.slots) →
    ∀ (hdr : E × E) (rd : Reader) (T : Tree), T.name = 1 →
    HonestAt W.core W.fsB W.hdrB W.cellsB hdr T W.cellB rd [] [] →
    ∀ L : MemoryImage (logMem (T.total W.fsB)), LeanVM.Guest.Memory.Covers W.core W.fsB W.hdrB W.cellsB hdr T L →
    logMem (T.total W.fsB) ≤ 28 →
    ∀ I ∈ honestInsts W.core W.fsB W.hdrB hdr T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ tf ∈ W.p, tf.core.id = f → ∀ pf, World.PlacedAs W tf pf →
    ∀ es vs, walk σ tf.core.body = .ret es vs →
      (∀ (k : ℕ) (ch : Core.Hint) (rh : RHint) (n sz : ℕ), (bufHints es)[k]? = some ch →
        bufForB pf.locs (constPow tf.core.body) ch rh = true →
        (∀ v ∈ hintUses ch, ∀ c, cellP pf.locs v = some c →
          LeanVM.Prover.Exec.refMem L (I.fp + c) = σ v) →
        (∀ d s, ch = .allocDyn d s → σ s = ofK (g ^ sz)) →
        (bases I.cur bufs)[k]? = some n → bufs[k]? = some sz →
        ResVal (LeanVM.Prover.Exec.refMem L) (2 ^ logMem (T.total W.fsB)) I.fp n sz
          (execHint rh)) ∧
      ∀ (j : ℕ) (c : Call) (k : Tree) (kp : ℕ × ℕ), (calls es)[j]? = some c → kids[j]? = some k →
        (kidPos W.fsB W.core.loop (I.fp, I.cur) f bufs (kids.map (Tree.sz W.fsB W.core.loop)))[j]? =
          some kp →
        (∀ cs ∈ callSites pf.fn.body, cs.callee = c.f → cs.args.length = c.args.length →
          (c.taken = true ∨ cs.loop.isSome = true) →
          LeanVM.Prover.Exec.refMem L (I.fp + cs.nfp) = ofK (g ^ kp.1) →
          (∀ i (hi : i < c.args.length) (hi' : i < cs.args.length),
            LeanVM.Prover.Exec.refMem L (I.fp + cs.args[i]) = σ c.args[i]) →
          LoopRes W.core.loop (LeanVM.Prover.Exec.refMem L) I.fp cs k →
          ResVal (LeanVM.Prover.Exec.refMem L) (2 ^ logMem (T.total W.fsB)) I.fp
            kp.1 (k.block W.fsB W.core.loop)
            (execHint (resolveHint W.layout (W.layout.frame.getD f 0) (callRes cs)))) ∧
        (c.taken = true → ∀ d ∈ dispatchSites pf.fn.body, ∀ i, d.1[i]? = some c.f → W.core.loop c.f = false →
          i < LeanVM.Prover.Exec.maxCells →
          LeanVM.Prover.Exec.refMem L (I.fp + d.2.1) = ofK (g ^ kp.1) →
          LeanVM.Prover.Exec.refMem L (I.fp + d.2.2) = ofK (g ^ i) →
          ResVal (LeanVM.Prover.Exec.refMem L) (2 ^ logMem (T.total W.fsB)) I.fp
            kp.1 (k.block W.fsB W.core.loop)
            (execHint (resolveHint W.layout (W.layout.frame.getD f 0)
              (.allocFrameSel d.2.1 d.2.2 d.1))))

/-- **D/E. The words of witness and computed hints**: a core hint but a `HeapBuf`, placed as `rh`
(`hintForB`), at the frame `fp` of a memory `M` that the reader `rd` reads, the words of its values
in their cells (or a cell's word, a power of `g`, shifted), its heap run within the memory, exact (`Hint.Exact`),
popping its entries after the pops `pre` of the streams `streams` (the executor's table `C` of
them) at the cursors `cur` that count `pre`, finds the words it writes (`WordVal`). -/
def HintWordsStmt : Prop :=
  ∀ (C : LeanVM.Prover.Exec.Ctx) (streams : List (String × List (List E))) (M : ℕ → E) (U fp : ℕ)
    (cur : String → ℕ) (rd : Reader) (σ : Val) (locs : VMap Loc) (ch : Core.Hint) (rh : RHint)
    (pre post : List Pop),
    U ≤ LeanVM.Prover.Exec.maxCells →
    C.streams = Std.HashMap.ofList (streams.map fun q => (q.1, q.2.toArray)) →
    hintForB locs ch rh = true → isHeapBufB ch = false →
    (∀ i < U, rd (addressOfIndex i) = some (M i)) →
    (∀ v ∈ hintUses ch, ∀ n, locs[v]? = some (.cell n) → fp + n < U ∧ M (fp + n) = σ v) →
    (∀ v, ptrOf (.hint ch) = some v → ∀ n e, locs[v]? = some (.shifted n e) →
      fp + n < U ∧ σ v = M (fp + n) * ofK (addressOfIndex e) ∧
        ∃ b', M (fp + n) = ofK (g ^ b') ∧ b' + e < LeanVM.Prover.Exec.maxCells) →
    (∀ p off len, hintHeapRun ch = some (p, off, len) → ∃ b, σ p = ofK (g ^ b) ∧ b + off + len ≤ U) →
    ch.Exact rd σ →
    StreamsOf (pre ++ ch.pops rd σ ++ post) streams →
    (∀ s, cur s = (pre.filter (·.1 == s)).length) →
    WordVal C M U fp cur (execHint rh)

/-- **A/F. The tracked run**: given B, C and D/E, for an accepted program and a run with the
executor's hypotheses there are temporaries `ν` and a memory `L` (the honest memory extended by
the words of `ExecHyps`) on which the program runs, counted, from the initial registers to the
final ones, which holds the header, `main`'s frame within it, and every run of the reference from
the initial registers to the final ones is tracked from the public input's cells, the bump pointer
at `main`'s frame and the streams' starts. -/
def TrackedRunStmt : Prop :=
  HintTableStmt → ReserveStmt → HintWordsStmt →
  ∀ (p : List TracedFn) (a : Assembled), compileTraced p = .ok a →
    ∀ {κ₀ : ℕ} (W : World κ₀), W.p = withConstTable p →
    compileChecked W.p = .ok (W.fns, W.slots) → a.size = 2 ^ W.logSize →
    ∀ (keyed : FnId → Bool) (hdr : E × E) (T : Tree) (M : MemoryImage (logMem (T.total W.fsB))),
      RunHyps W hdr T M →
    ∀ (streams : List (String × List (List E))), ExecHyps W keyed hdr T M streams →
      ∃ ν, ∃ L : MemoryImage (logMem ((reT W T ν).total W.fsB)), ∃ c,
        Core.RunC (a.program W.logSize W.hl) L Registers.initial
          (Registers.final (a.program W.logSize W.hl)) c ∧
        (∀ op, c op ≤ W.progCost keyed (reT W T ν) op + prologueOps W op) ∧
        L.read (addressOfIndex 0) = some hdr.1 ∧ L.read (addressOfIndex 1) = some hdr.2 ∧
        a.mainFrame < 2 ^ logMem (T.total W.fsB) ∧
        ∀ (C : LeanVM.Prover.Exec.Ctx) (n : ℕ),
          LeanVM.Prover.Exec.Ctx.of (a.program W.logSize W.hl) (advOf a streams) = .ok C →
          run (a.program W.logSize W.hl) L n Registers.initial =
            some (Registers.final (a.program W.logSize W.hl)) →
          LeanVM.Prover.Exec.TRun (a.program W.logSize W.hl) L C n 0 0
            ⟨(· < 2), a.mainFrame, fun _ ↦ 0⟩

/-! ## A hint on the track -/

section HintAt

open LeanVM.Prover.Exec

variable {C : LeanVM.Prover.Exec.Ctx} {M : ℕ → E} {U fp : ℕ} {a : Track}

/-- **A reservation on the track**: its inputs written and its base and size those `ResVal`
gives at the track's bump pointer, the track after it reserves `sz` words. -/
theorem hintAt_of_res {h : XHint} {sz : ℕ} (hin : HintIn M fp a h) (hv : ResVal M U fp a.next sz h) :
    ∃ a', HintAt C M U fp a h a' ∧ a'.next = a.next + sz ∧ a'.cur = a.cur := by
  cases h with
  | alloc ptr size =>
      obtain ⟨rfl, hA⟩ := hv
      exact ⟨_, ⟨hA, rfl⟩, rfl, rfl⟩
  | allocDyn ptr size =>
      obtain ⟨⟨hm, hlt⟩, hA⟩ := hv
      exact ⟨_, ⟨sz, ⟨hin, hm, hlt⟩, hA, rfl⟩, rfl, rfl⟩
  | allocArm ptr sel sizes =>
      obtain ⟨k, ⟨hm, hlt⟩, hk, hA⟩ := hv
      exact ⟨_, ⟨k, sz, ⟨hin, hm, hlt⟩, hk, hA, rfl⟩, rfl, rfl⟩
  | allocFrames ptr size stop si tail =>
      obtain ⟨v, m, hm, hv, hlt, rfl, hA⟩ := hv
      exact ⟨_, ⟨v, m, hin, hm, hv, hlt, hA, rfl⟩, rfl, rfl⟩
  | _ => exact hv.elim

theorem destA_of {b : ℕ} {d : LeanVM.Prover.Exec.BitsDest} (hin : DestIn fp a d) (hv : DestV M fp b d) :
    DestA M a fp b d := by
  cases d with
  | stack base => exact hv
  | heap ptr => exact ⟨hin, hv⟩

/-- **A witness or computed hint on the track**: its inputs written and its words those
`WordVal` gives at the track's cursors; the track after it keeps its bump pointer, a witness
moving its stream's cursor. -/
theorem hintAt_of_word {h : XHint} (hin : HintIn M fp a h) (hv : WordVal C M U fp a.cur h) :
    ∃ a', HintAt C M U fp a h a' ∧ a'.next = a.next := by
  cases h with
  | witnessStack name base len =>
      obtain ⟨e, he, hl, hp, hr⟩ := hv
      exact ⟨_, ⟨e, he, hl, hp, hr, rfl⟩, rfl⟩
  | witnessHeap name ptr lo len =>
      obtain ⟨b, e, ⟨hm, hlt⟩, he, hl, hp, hr⟩ := hv
      exact ⟨_, ⟨b, e, ⟨hin, hm, hlt⟩, he, hl, hp, hr, rfl⟩, rfl⟩
  | log2Ceil bits dst nbits floor =>
      obtain ⟨b, hd, h1, h2, h3, h4⟩ := hv
      exact ⟨_, ⟨b, destA_of hin.1 hd, hin.2 b hd, h1, h2, h3, h4, rfl⟩, rfl⟩
  | bitDecompose value bits nbits =>
      obtain ⟨h0, b, hd, hr⟩ := hv
      exact ⟨_, ⟨hin.1, h0, b, destA_of hin.2 hd, hr, rfl⟩, rfl⟩
  | bitDecomposeExp value bits nbits =>
      obtain ⟨h62, h0, n, b, hm, hn, hd, hr⟩ := hv
      exact ⟨_, ⟨h62, h0, n, b, hin.1, hm, hn, destA_of hin.2 hd, hr, rfl⟩, rfl⟩
  | windowsExp value dest pos start width count =>
      obtain ⟨h0, b, hd, hb, hr⟩ := hv
      exact ⟨_, ⟨hin.1, h0, b, destA_of hin.2 hd, hb, hr, rfl⟩, rfl⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
      obtain ⟨h62, h0, n, st, b, hm, hn, hs, hd, hr⟩ := hv
      refine ⟨_, ⟨h62, h0, n, st, b, hin.1, hm, hn, ?_, destA_of hin.2.2 hd, hr, rfl⟩, rfl⟩
      cases startCell with
      | none => exact hs
      | some c => exact ⟨hin.2.1 c rfl, hs⟩
  | fieldLimbs value base len =>
      obtain ⟨h0, hr⟩ := hv
      exact ⟨_, ⟨hin, h0, hr, rfl⟩, rfl⟩
  | inverse value dst =>
      obtain ⟨h1, h2, h3⟩ := hv
      exact ⟨_, ⟨hin, h1, h2, h3, rfl⟩, rfl⟩
  | _ => exact hv.elim

end HintAt

end
end LeanVM.Compiler.Complete
