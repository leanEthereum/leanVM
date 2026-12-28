module

public import LeanVM.Guest.DecodeR.Tables
public import LeanVM.Guest.Fast.Decode
public import LeanVM.Guest.Fast.PreTest
import LeanVM.Protocol.Extraction.Run
import LeanVM.Guest.Bytecode

/-!
# The fast decoder

`End.decode` (`Guest/EndDecode.lean`, by `Fast.decode_eq_numbered` its restated form) replays the
run checking every step, over a fuel of `2^128`, reads the memory and the bytecode by binary
search, and indexes the entries in a sorted map. `decodeR` computes the same decoding, on a valid
execution, with its tables in the dictionary (`DecodeR/Tables.lean`), every function of the replay
first-order with the dictionary an argument:

* the tables (`tablesR`): the lane table of the first `2^max(κ, logSize)` powers of `g`
  (`Ram.powTableD`): the memory read (`rdR`), the fetch (`fetchR`) and the logarithm (`dlR`, a
  fallback `dl₀` past the table); the pc table (`fillPcs`);
* **the replay, unchecked** (`replayR`): exactly the execution's `S` steps from the initial state,
  each step only following a `JUMP` (`stepR`); a valid execution's steps all succeed, so each is
  `step`'s (`stepR_eq`);
* **the entries, filed as the run goes** (`fileR`): each state, under the key of each function
  entered at its pc (the pc table), its frame, unless the key has one, if the function's
  self test passes (`selfR`, `selfR_eq`); the key packed as the
  frame is read (`entryAddrR`, `entryAddrR_eq`); the frame map reads the map (`framesR`).

**`decodeR_eq`**: on a valid execution of the guest, `decodeR` is `End.decode`, for any fallback
logarithm (`DiscreteLogSpec dl₀`) and any dictionary whose two tables are empty.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Located
open LeanVM.Guest.Fast LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Ram

attribute [local instance] lexOrd

@[expose] public section

/-! ## The self test -/

/-- **Function `j`'s self test at the frame `fp`** (`selfTest`): a callee, and a registered loop
helper's frame holding its own pointer past its arguments, the power `g^o` read off `Pw`
(`genPows`). -/
def selfR (d : Dict) {κ : ℕ} (L : MemoryImage κ) (Pw : Array E) (fp : K) (j : ℕ) : Bool :=
  decide (2 ≤ j) && decide (j < nFns) &&
    if Guest.DecoderTables.guestRegistered.getD j 0 = 1 then
      decide (wordR d L (fp * gpowAt Pw (2 + Guest.DecoderTables.guestArgCounts.getD j 0)) = ofK fp)
    else true

/-! ## The algorithm -/

/-- `acc` with the codes of the word `w` pushed (`codeDigits`). -/
def pushWord (acc : ℕ) (w : E) : ℕ :=
  ((acc * keyBase + laneCode (w.limb 0)) * keyBase + laneCode (w.limb 1)) * keyBase +
    laneCode (w.limb 2)

/-- The codes of the `n` words from `a` on (each address the last's times `g`) pushed onto
`acc`, with the address after. -/
def packWordsR (d : Dict) {κ : ℕ} (L : MemoryImage κ) : K → ℕ → ℕ → ℕ × K
  | a, 0, acc => (acc, a)
  | a, n + 1, acc => packWordsR d L (a * Parameters.g) n (pushWord acc (wordR d L a))

/-- **The entry map's key of function `j` entered at the frame `fp`** (`callAddr (entryKey …)`):
its arguments' and returns' words read off the frame from cell `2` on, packed as read. -/
def entryAddrR (d : Dict) {κ : ℕ} (L : MemoryImage κ) (fp : K) (j : ℕ) : ℕ :=
  let p := packWordsR d L (fp * Parameters.g * Parameters.g)
    (Guest.DecoderTables.guestArgCounts.getD j 0) (keyBase + j)
  tagKey tagEntries
    (packWordsR d L p.2 (Guest.DecoderTables.guestRetCounts.getD j 0) (p.1 * keyBase + keySep)).1

/-- **Function `j` filed at state `r`**: under its key, unless the key has a frame, the frame if
the precondition holds (`fileState`'s step). -/
def fileOne (d : Dict) {κ : ℕ} (L : MemoryImage κ) (Pw : Array E)
    (r : Registers K) (j : ℕ) : Dict :=
  let k := entryAddrR d L r.fp j
  if d.get k = 0 then
    if selfR d L Pw r.fp j then d.set k (laneCode r.fp + 1) else d
  else d

/-- The functions `js` filed at state `r`, in order. -/
def fileFns (d : Dict) {κ : ℕ} (L : MemoryImage κ) (Pw : Array E)
    (r : Registers K) : List ℕ → Dict
  | [] => d
  | j :: js => fileFns (fileOne d L Pw r j) L Pw r js

/-- **State `r` filed**: the functions entered at its pc, off the pc table (`fileState`). -/
def fileR (d : Dict) {κ : ℕ} (L : MemoryImage κ) (Pw : Array E)
    (r : Registers K) : Dict :=
  fileFns d L Pw r (unpackFns (d.get (pcKey (laneCode r.pc))))

/-- **One step, unchecked**: a taken `JUMP` moves to its words `(d, f)`, any other instruction to
the next; nothing is checked. -/
def stepR (d : Dict) (prog : LeanIsaProgram) {κ : ℕ} (L : MemoryImage κ) (r : Registers K) :
    Registers K :=
  match fetchR d prog r.pc with
  | some (.jump oc od of) =>
    if (rdR d L (r.fp * oc)).getD 0 = 0 then r.next
    else ⟨((rdR d L (r.fp * od)).getD 0).limb 0, ((rdR d L (r.fp * of)).getD 0).limb 0⟩
  | _ => r.next

/-- **The replay**: `n` unchecked steps from `r`, each state filed before its step, the last too. -/
def replayR (prog : LeanIsaProgram) {κ : ℕ} (L : MemoryImage κ)
    (Pw : Array E) : ℕ → Dict → Registers K → Dict
  | 0, d, r => fileR d L Pw r
  | n + 1, d, r =>
    let d := fileR d L Pw r
    replayR prog L Pw n d (stepR d prog L r)

/-- The tables the replay reads: the lane table of the first `2^max(κ, ℓ)` powers, the pc table. -/
def tablesR (d : Dict) (κ : ℕ) (prog : LeanIsaProgram) : Dict :=
  fillPcs (powTableD tagLanes d (2 ^ max κ prog.logSize) 0 1) 0 nFns

/-- **The frame map off the entry map** (`frameVFastN`). -/
noncomputable def framesR (d : Dict) {κ : ℕ} (L : MemoryImage κ) : NFrames :=
  fun j args rets ↦ match emGet d (callKey (canonIndex j) args rets) with
    | some fp => fun v ↦ placeWith (rdR d L) fp
        ((Guest.DecoderTables.guestPlaces.getD (canonIndex j) #[]).getD v.idx 0)
    | none => fun _ ↦ 0

/-- **The fast decoder**, of a dictionary `d`, a memory `L` and a step count `S`: the tables,
the replay of `S` steps filing the entries, then `End.decode`'s readers (`decode_eq_numbered`) at
the table's read, frame map and logarithm (the fallback `dl₀` past the table). -/
noncomputable def decodeR (d : Dict) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (S : ℕ) : Node.Decoding :=
  let d := replayR prog L genPows S (tablesR d κ prog) Registers.initial
  let rd := rdR d L
  let σ := End.mainValWith rd
  ⟨B1.Main.decIv σ, B1.Main.decStmt σ rd,
    decWitN (bytecodeWords prog) σ rd (framesR d L) (cursorLenWith (dlR d dl₀))⟩

/-! ## The self test is `selfTest` -/

/-- **The self test off the powers table is `selfTest`** at the table's read. -/
theorem selfR_eq (d : Dict) {κ : ℕ} (L : MemoryImage κ) (fp : K) (j : ℕ) :
    selfR d L genPows fp j = selfTest (rdR d L) j fp := by
  rw [selfR, selfTest, gpowAt_genPows]
  rfl

/-! ## The entry map's key, packed as read -/

theorem packWordsR_eq (d : Dict) {κ : ℕ} (L : MemoryImage κ) : ∀ (n : ℕ) (a : K) (acc : ℕ),
    packWordsR d L a n acc =
      (packF keyBase acc (codeDigits ((wordsFrom (rdR d L) a n).map wordCode)),
        a * Parameters.g ^ n)
  | 0, a, acc => by
    rw [packWordsR, pow_zero, mul_one]
    rfl
  | n + 1, a, acc => by
    rw [packWordsR, packWordsR_eq d L n, wordsFrom, List.map_cons, codeDigits, packF, packF, packF,
      pow_succ', mul_assoc]
    rfl

theorem wordsWith_eq_wordsFrom (rd : Reader) (fp : K) (o n : ℕ) :
    wordsWith rd fp o n = wordsFrom rd (fp * addressOfIndex o) n := by
  rw [wordsFrom_gpow, List.range'_eq_map_range, List.map_map]
  rfl

/-- **The key packed as read is the entry's** (`entryKeyT`). -/
theorem entryAddrR_eq (d : Dict) {κ : ℕ} (L : MemoryImage κ) (r : Registers K) (j : ℕ) :
    entryAddrR d L r.fp j = callAddr (Guest.DecoderTables.entryKeyT (rdR d L) r j) := by
  have h2 : r.fp * Parameters.g * Parameters.g = r.fp * addressOfIndex 2 := by
    rw [mul_assoc, ← pow_two]
  have h3 : r.fp * addressOfIndex 2 * Parameters.g ^ Guest.DecoderTables.guestArgCounts.getD j 0 =
      r.fp * addressOfIndex (2 + Guest.DecoderTables.guestArgCounts.getD j 0) := by
    rw [mul_assoc, addressOfIndex, addressOfIndex, ← pow_add]
  simp only [entryAddrR, packWordsR_eq, h2, h3, Guest.DecoderTables.entryKeyT, callAddr, callKey,
    keyDigits, wordsWith_eq_wordsFrom, packF, packF_append, Nat.one_mul]

/-- **Function `j` filed is the map's filing if absent** at the entry's key. -/
theorem fileOne_eq (d : Dict) {κ : ℕ} (L : MemoryImage κ) (Pw : Array E)
    (r : Registers K) (j : ℕ) :
    fileOne d L Pw r j =
      if (emGet d (Guest.DecoderTables.entryKeyT (rdR d L) r j)).isSome then d
      else if selfR d L Pw r.fp j then emSet d (Guest.DecoderTables.entryKeyT (rdR d L) r j) r.fp
      else d := by
  unfold fileOne emGet emSet
  rw [entryAddrR_eq]
  rcases h : d.get (callAddr (Guest.DecoderTables.entryKeyT (rdR d L) r j)) with _ | c <;> simp [h]

/-! ## The tables survive -/

section Survive

variable {d : Dict} {N : ℕ} {κ : ℕ} (L : MemoryImage κ) (Pw : Array E)
  (r : Registers K)

theorem powsOK_fileFns (hd : PowsOK d tagLanes N) :
    ∀ js, PowsOK (fileFns d L Pw r js) tagLanes N := by
  intro js
  induction js generalizing d with
  | nil => exact hd
  | cons j js ih =>
    rw [fileFns, fileOne_eq]
    exact ih (powsOK_fileIf hd _ _ _)

theorem pcsOK_fileFns (hd : PcsOK d) : ∀ js, PcsOK (fileFns d L Pw r js) := by
  intro js
  induction js generalizing d with
  | nil => exact hd
  | cons j js ih =>
    rw [fileFns, fileOne_eq]
    refine ih ?_
    split
    · exact hd
    · split
      · exact hd.set _ _
      · exact hd

theorem powsOK_fileR (hd : PowsOK d tagLanes N) : PowsOK (fileR d L Pw r) tagLanes N :=
  powsOK_fileFns L Pw r hd _

theorem pcsOK_fileR (hd : PcsOK d) : PcsOK (fileR d L Pw r) :=
  pcsOK_fileFns L Pw r hd _

end Survive

theorem tables_replayR (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (Pw : Array E) {N : ℕ} : ∀ (n : ℕ) {d : Dict} (r : Registers K),
      PowsOK d tagLanes N → PcsOK d →
        PowsOK (replayR prog L Pw n d r) tagLanes N ∧ PcsOK (replayR prog L Pw n d r)
  | 0, _, _, hd, hc => ⟨powsOK_fileR L Pw _ hd, pcsOK_fileR L Pw _ hc⟩
  | n + 1, _, _, hd, hc =>
    tables_replayR prog L Pw n _ (powsOK_fileR L Pw _ hd) (pcsOK_fileR L Pw _ hc)

/-- **The tables**: off a dictionary whose two tables are empty, the lane table of the first
`N = 2^max(κ, ℓ) ≤ 2^64 − 1` powers, the pc table, and an empty entry map. -/
theorem tablesR_ok {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries) {κ : ℕ}
    {prog : LeanIsaProgram} (hN : 2 ^ max κ prog.logSize ≤ 2 ^ 64 - 1) :
    PowsOK (tablesR d κ prog) tagLanes (2 ^ max κ prog.logSize) ∧ PcsOK (tablesR d κ prog) ∧
      ∀ k, emGet (tablesR d κ prog) k = none := by
  have h := powsOK_powTableD (t := tagLanes) (by decide) (2 ^ max κ prog.logSize)
    (powsOK_zero hl) (by omega)
  rw [Nat.zero_add, show addressOfIndex 0 = 1 from pow_zero _] at h
  have hf : Fresh (powTableD tagLanes d (2 ^ max κ prog.logSize) 0 1) tagEntries := fun k ↦
    (get_powTableD_of_ne (by decide) (by decide) (by decide) k _ d 0 1).trans (he k)
  refine ⟨fun x c ↦ ?_, pcsOK_fillPcs hf, fun k ↦ ?_⟩
  · rw [tablesR, get_fillPcs fun l _ h ↦ absurd ((tagKey_inj (by decide) (by decide)).mp h).1
      (by decide)]
    exact h x c
  · have h1 : (tablesR d κ prog).get (callAddr k) = 0 := by
      rw [tablesR, get_fillPcs fun l hl h ↦ pcKey_ne_callAddr hl k h.symm]
      exact hf (packF keyBase 1 (keyDigits k))
    rw [emGet, h1]

/-! ## On a valid execution, the replay files the run's states -/

theorem canonIndex_lt (j : ℕ) : canonIndex j < nFns := by
  unfold canonIndex isFunctionIndex nFns
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · omega

theorem findSome?_cons_or {α β : Type} (f : α → Option β) (a : α) (l : List α) :
    (a :: l).findSome? f = (f a).or (l.findSome? f) := by
  rw [List.findSome?_cons]
  cases f a <;> rfl

theorem ite_or_ite {α : Type} (a b : Bool) (x : α) :
    (if a = true then some x else none).or (if b = true then some x else none) =
      if (a || b) = true then some x else none := by
  cases a <;> cases b <;> rfl

/-- **A step that succeeds goes where the unchecked step goes**: a `JUMP` to its words `(d, f)`
when its condition word is nonzero, every other instruction to the next slot. -/
theorem executeWith_next {read : K → Option E} {r r' : Registers K} {ins : LeanIsaInstruction}
    (h : executeWith read r ins = some r') :
    r' = match ins with
      | .jump oc od of => if (read (r.fp * oc)).getD 0 = 0 then r.next
        else ⟨((read (r.fp * od)).getD 0).limb 0, ((read (r.fp * of)).getD 0).limb 0⟩
      | _ => r.next := by
  cases ins
  case jump oc od of =>
    rw [executeWith] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, d, hd, f, hf, _, _, h⟩ := h
    dsimp only
    rw [hc, hd, hf, ← h]
    rfl
  case keccak om otail ob8 ocap oout ox f =>
    rw [executeWith] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    revert h
    split <;>
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, forall_exists_index,
        and_imp] <;>
      intros <;> subst_vars <;> rfl
  all_goals
    rw [executeWith] at h
    revert h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      forall_exists_index, and_imp]
    intros
    subst_vars
    rfl

section Valid

variable {N : ℕ} {prog : LeanIsaProgram} {κ : ℕ} {L : MemoryImage κ}

/-- On a valid step, the unchecked step is the step. -/
theorem stepR_eq (hN : N ≤ 2 ^ 64 - 1) {d : Dict} (hd : PowsOK d tagLanes N) (hκ : 2 ^ κ ≤ N)
    (hp : 2 ^ prog.logSize ≤ N) {r r' : Registers K} (h : step prog L r = some r') :
    stepR d prog L r = r' := by
  obtain ⟨ins, hf, hx⟩ := Option.bind_eq_some_iff.mp h
  have hn := executeWith_next (read := L.read) hx
  unfold stepR
  rw [fetchR_eq hd hN hp, hf, rdR_eq hd hN hκ]
  cases ins <;> exact hn.symm

/-- **Filing a state is `fileState`**: the entry map gains what the state files (`stateHit`). -/
theorem emGet_fileR (hN : N ≤ 2 ^ 64 - 1) {d : Dict}
    (hd : PowsOK d tagLanes N) (hc : PcsOK d) (hκ : 2 ^ κ ≤ N) (r : Registers K) {k : CallKey}
    (hk : KeyOk k) :
    emGet (fileR d L genPows r) k = (emGet d k).or (stateHit (selfTest L.read) (L.read) r k) := by
  unfold fileR stateHit
  rw [hc (laneCode r.pc) (UInt64.toNat_lt_size _)]
  have hjs : ∀ j ∈ pcTable.getD (laneCode r.pc) [], j < nFns := fun j hj ↦ (mem_pcTable.mp hj).1
  generalize pcTable.getD (laneCode r.pc) [] = js at hjs
  induction js generalizing d with
  | nil => simp [fileFns]
  | cons j js ih =>
    have hj := hjs j List.mem_cons_self
    have hpre : selfR d L genPows r.fp j = selfTest L.read j r.fp := by
      rw [selfR_eq, rdR_eq hd hN hκ]
    have hkey : Guest.DecoderTables.entryKeyT (rdR d L) r j = entryKey (L.read) r j := by
      rw [Guest.DecoderTables.entryKeyT_eq _ _ hj, rdR_eq hd hN hκ]
    have hd' := powsOK_fileIf hd (entryKey (L.read) r j) (selfTest L.read j r.fp) r.fp
    have hc' : PcsOK (if (emGet d (entryKey (L.read) r j)).isSome then d
        else if selfTest L.read j r.fp then emSet d (entryKey (L.read) r j) r.fp else d) := by
      split
      · exact hc
      · split
        · exact hc.set _ _
        · exact hc
    rw [fileFns, fileOne_eq, hpre, hkey, ih hd' hc' fun j hj ↦ hjs j (List.mem_cons_of_mem _ hj),
      emGet_fileIf d (show KeyOk (entryKey (L.read) r j) from
        keyOk_callKey (hj.trans nFns_lt) _ _) hk, Option.or_assoc, ite_or_ite, List.any_cons]

/-- **The replay files the run's states**: from a state the run takes `S` steps to halt from, the
entry map gains what each state of the checked replay (`statesIn`) files, in order. -/
theorem emGet_replayR (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ κ ≤ N)
    (hp : 2 ^ prog.logSize ≤ N) {k : CallKey} (hk : KeyOk k) :
    ∀ (S : ℕ) {d : Dict} {r : Registers K} {fuel : ℕ}, PowsOK d tagLanes N → PcsOK d →
      run prog L S r = some (Registers.final prog) → S ≤ fuel →
      emGet (replayR prog L genPows S d r) k = (emGet d k).or
        ((statesIn (powIndex κ) (powIndex prog.logSize) prog L fuel r).findSome?
          fun s ↦ stateHit (selfTest L.read) (L.read) s k)
  | 0, d, r, fuel, hd, hc, hrun, _ => by
    obtain rfl : r = Registers.final prog := Option.some.inj hrun
    have hs : statesIn (powIndex κ) (powIndex prog.logSize) prog L fuel (Registers.final prog) =
        [Registers.final prog] := by
      cases fuel <;> simp [statesIn]
    rw [hs, replayR, emGet_fileR hN hd hc hκ _ hk, findSome?_cons_or, List.findSome?_nil,
      Option.or_none]
  | S + 1, d, r, fuel, hd, hc, hrun, hS => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hne := ne_final_of_run_succ hrun
    rw [run_succ_of_ne_final hne] at hrun
    obtain ⟨r', hr', hrun'⟩ := Option.bind_eq_some_iff.mp hrun
    have hd' := powsOK_fileR L genPows r hd
    have hc' := pcsOK_fileR L genPows r hc
    rw [replayR, stepR_eq hN hd' hκ hp hr',
      emGet_replayR hN hκ hp hk S (fuel := fuel) hd' hc' hrun' (by omega),
      emGet_fileR hN hd hc hκ _ hk, statesIn, ite_eq_right hne,
      Protocol.Halting.stepIn_powIndex (lt_64_of_pow_le hκ hN), hr', findSome?_cons_or,
      Option.or_assoc]

end Valid

/-! ## The fast decoder is the decoder -/

/-- **The replay's dictionary gives the run's frames**: on a valid execution of the guest, after
the replay the lane table holds the powers of `g`, and the frame map off the entry map is the
replayed one (`frameVFastN`). -/
theorem framesR_replay {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    PowsOK (replayR guestProgram t.memory genPows t.stepCount
        (tablesR d t.logMemorySize guestProgram) Registers.initial) tagLanes
        (2 ^ max t.logMemorySize guestProgram.logSize) ∧
      framesR (replayR guestProgram t.memory genPows t.stepCount
          (tablesR d t.logMemorySize guestProgram) Registers.initial) t.memory =
        frameVFastN (selfTest (readTable (powTable t.logMemorySize) t.memory))
          (statesTable (powTable t.logMemorySize) (powTable guestProgram.logSize) guestProgram
            t.memory replayFuel ⟨addressOfIndex 0, 1⟩)
          (readTable (powTable t.logMemorySize) t.memory) := by
  have hκ30 : t.logMemorySize ≤ 30 := hv.1.2.1
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  have hN : 2 ^ max t.logMemorySize guestProgram.logSize ≤ 2 ^ 64 - 1 :=
    (Nat.pow_le_pow_right (by omega) (show max t.logMemorySize guestProgram.logSize ≤ 63 by
      omega)).trans (by norm_num)
  have hκN : 2 ^ t.logMemorySize ≤ 2 ^ max t.logMemorySize guestProgram.logSize :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpN : 2 ^ guestProgram.logSize ≤ 2 ^ max t.logMemorySize guestProgram.logSize :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  obtain ⟨h0, hc0, he0⟩ := tablesR_ok hl he hN
  generalize hd : replayR guestProgram t.memory genPows t.stepCount
    (tablesR d t.logMemorySize guestProgram) Registers.initial = d'
  have hdF := hd ▸ (tables_replayR _ _ _ _ _ h0 hc0).1
  have hrd := rdR_eq hdF hN hκN t.memory
  have hκ64 : t.logMemorySize < 64 := by omega
  refine ⟨hdF, ?_⟩
  funext j args rets
  have hk := keyOk_callKey ((canonIndex_lt j).trans nFns_lt) args rets
  have hre := emGet_replayR hN hκN hpN hk t.stepCount h0 hc0 hv.2
    (steps_lt_replayFuel hv.2).le
  rw [hd, he0, Option.none_or] at hre
  rw [readTable_powTable hκ64, statesTable_eq hκ64, show (⟨addressOfIndex 0, 1⟩ : Registers K) =
    Registers.initial from congrArg (Registers.mk · 1) (pow_zero _)]
  unfold framesR frameVFastN entryTable
  rw [hrd, hre, get?_entryTable_foldl, SortedMap.get?_empty, Option.none_or]
  generalize List.findSome? _ _ = o
  cases o <;> rfl

/-- **On a valid execution of the guest, the fast decoder is `End.decode`**, for any fallback
logarithm and any dictionary whose two tables are empty. -/
theorem decodeR_eq {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    decodeR d dl₀ guestProgram t.memory t.stepCount = End.decode t.memory := by
  have hκ30 : t.logMemorySize ≤ 30 := hv.1.2.1
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  have hN : 2 ^ max t.logMemorySize guestProgram.logSize ≤ 2 ^ 64 - 1 :=
    (Nat.pow_le_pow_right (by omega) (show max t.logMemorySize guestProgram.logSize ≤ 63 by
      omega)).trans (by norm_num)
  have hκN : 2 ^ t.logMemorySize ≤ 2 ^ max t.logMemorySize guestProgram.logSize :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  obtain ⟨hdF, hframes⟩ := framesR_replay hl he hv
  have hrd := rdR_eq hdF hN hκN t.memory
  have hκ64 : t.logMemorySize < 64 := by omega
  rw [Fast.decode_eq_numbered (dlR_spec hdF hN hdl), decodeR]
  simp only [hframes, hrd, readTable_powTable hκ64]

end

end LeanVM.Guest.DecodeR
